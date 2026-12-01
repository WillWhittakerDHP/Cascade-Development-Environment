#!/usr/bin/env python3
"""Check the layering of the library on the compiled import graph.

usage: python3 scripts/check_imports.py GRAPH.tsv [--report REPORT.md]

GRAPH.tsv is the output of `lake env lean --run scripts/ModGraph.lean` (every module reachable from
the entry points, read from the compiled `.olean` headers).  META/modules.toml classifies every
module of the library into a layer: book (the entry points `BookI`, `BookII`), theory, technical,
interface, case or verification.  The rules,
each over *transitive* imports:

  R1  everything the book entry points `BookI.Families`, `BookI` and `BookII` reach in the library is a
      theory or technical module (no route, dispatcher, worked case or verification module);
  R2  everything a theory module reaches in the library is a theory module;
  R3  no interface or technical module, and neither `Cascade.Public` nor `Cascade.Technical`, reaches a
      case or verification module;
  R4  `Cascade.Public` reaches neither `Cascade.Technical` nor `Cascade.Cases`; `Cascade.Technical`
      does not reach `Cascade.Cases`;
  R5  every library module in the graph is classified, and every classified module is in the graph
      or is a verification module outside it;
  R6  the graph has no cycle.

Exit status 1 on any violation, with every violation printed; a report of the closure sizes is
printed (and written with --report).
"""
import sys, tomllib, pathlib, collections

# Every module outside the toolchain and the pinned dependencies counts as a module of the library and
# must be classified (R5); an unknown top-level namespace cannot slip past the rules.
EXTERNAL = ("Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
            "LeanSearchClient", "ImportGraph")

BOOKS = ("BookI.Families", "BookI", "BookII")
ENTRIES = BOOKS + ("Cascade.Public", "Cascade.Technical", "Cascade.Cases")

def is_lib(m):
    return m.split(".")[0] not in EXTERNAL

def main():
    args = sys.argv[1:]
    report_path = None
    if "--report" in args:
        i = args.index("--report"); report_path = args[i + 1]; args = args[:i] + args[i + 2:]
    graph_path = args[0]
    root = pathlib.Path(__file__).resolve().parent.parent
    layers = {m: v["layer"] for m, v in tomllib.load(open(root / "META" / "modules.toml", "rb")).items()}
    g = {}
    for line in open(graph_path, encoding="utf-8"):
        line = line.rstrip("\n")
        if not line: continue
        m, _, imps = line.partition("\t")
        g[m] = [x for x in imps.split(",") if x and x != m]
    bad = []
    # R6: cycles (iterative DFS)
    color = {}
    for s in g:
        if s in color: continue
        stack = [(s, iter(g.get(s, [])))]; color[s] = 1
        while stack:
            v, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                color[v] = 2; stack.pop(); continue
            c = color.get(nxt, 0)
            if c == 1: bad.append(f"R6 cycle through {v} -> {nxt}")
            elif c == 0:
                color[nxt] = 1; stack.append((nxt, iter(g.get(nxt, []))))
    memo = {}
    def closure(m):
        if m in memo: return memo[m]
        seen, stack = set(), [m]
        while stack:
            x = stack.pop()
            for y in g.get(x, []):
                if y not in seen:
                    seen.add(y); stack.append(y)
        memo[m] = seen
        return seen
    libmods = sorted(m for m in g if is_lib(m))
    # R5
    for m in libmods:
        if m not in layers: bad.append(f"R5 unclassified module {m}")
    for m, l in layers.items():
        if m not in g and l != "verification": bad.append(f"R5 classified module {m} is not in the compiled graph")
    def lay(m): return layers.get(m, "unclassified")
    # R1
    for b in BOOKS:
        if b in g:
            for y in sorted(closure(b)):
                if is_lib(y) and lay(y) not in ("book", "theory", "technical"):
                    bad.append(f"R1 book entry {b} reaches {y} ({lay(y)})")
    # R2
    for m in libmods:
        if lay(m) == "theory":
            for y in sorted(closure(m)):
                if is_lib(y) and lay(y) != "theory":
                    bad.append(f"R2 theory module {m} reaches {y} ({lay(y)})")
    # R3
    for m in libmods:
        if lay(m) in ("interface", "technical"):
            for y in sorted(closure(m)):
                if is_lib(y) and lay(y) in ("case", "verification"):
                    bad.append(f"R3 {lay(m)} module {m} reaches {y} ({lay(y)})")
    # R4
    for a, forbidden in (("Cascade.Public", ("Cascade.Technical", "Cascade.Cases")),
                         ("Cascade.Technical", ("Cascade.Cases",))):
        if a in g:
            for f in forbidden:
                if f in closure(a): bad.append(f"R4 {a} reaches {f}")
    for r in ENTRIES:
        if r not in g: bad.append(f"entry point {r} is not in the compiled graph")
    # report
    out = ["| entry point | library modules reached | of which theory / interface / technical / case | Mathlib modules | all modules (with Lean core) |",
           "|---|---|---|---|---|"]
    for r in ENTRIES:
        if r not in g: continue
        cl = closure(r) | {r}
        lib = [x for x in cl if is_lib(x)]
        cnt = collections.Counter(lay(x) for x in lib)
        out.append(f"| `{r}` | {len(lib)} | {cnt['theory']} / {cnt['interface']} / {cnt['technical']} / {cnt['case']} | "
                   f"{sum(1 for x in cl if x.startswith('Mathlib'))} | {len(cl)} |")
    text = "\n".join(out)
    print(text)
    if report_path: pathlib.Path(report_path).write_text(text + "\n", encoding="utf-8")
    if bad:
        print(f"\nIMPORT CHECK FAILED: {len(bad)} violation(s)")
        for b in bad[:200]: print("  " + b)
        sys.exit(1)
    print(f"\nIMPORT CHECK PASSED: {len(libmods)} library modules classified; rules R1–R6 hold")

main()
