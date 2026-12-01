#!/usr/bin/env python3
"""Check the boundary between the two books on the compiled import graph.

usage: lake env lean --run scripts/ModGraph.lean > .lake/graph.tsv
       python3 -I scripts/check_books.py .lake/graph.tsv [MORE.tsv …] [--root R] [--source FILE.lean [--layer L]]

The graph files (several are merged) are read from the compiled .olean headers; every rule is over
*transitive* imports.  `META/modules.toml` tags the modules of the answering layer with the book they
belong to: `book = "I"` (the generic contract and the settings of Book I), `book = "II"` (the settings
over interpreted organizations) or `book = "integration"` (the public entry that composes both).

  B1  the Book I root reaches no Book II module: no module of the Harel/higraph/organization family
      (Cascade.PriorArt.Harel, Cascade.Correspondence.Harel*, Cascade.FinHigraph*, Cascade.Org,
      Cascade.Syntax (exact), Cascade.Semantics, Cascade.Reorganization, Organization.*), hence no module
      that reaches one of them, and no module tagged `book = "II"` or `book = "integration"`;
  B2  the Book II root reaches the Book I root (Book II is built on Book I);
  B3  every library module reached from the Book II root is either in the Book I closure or reaches
      a Book II seed (no unclassified stray modules on the Book II side);
  B4  every module tagged `book = "I"` (Book I's answering layer: the route contract, settings as values,
      and the settings of Book I) is in the graph and reaches no module that B1 forbids: Book I's routes
      name no setting, route or constructor of Book II, because they cannot import one.
  B5  every module that reaches the route contract `Cascade.Answer.Contract`, in any layer but `case` and
      `verification` (worked examples and build-time checks), carries a `book` tag, so that no module of the
      answering layer escapes B4 by being untagged.
With `--root R`, rule B1 is checked for the root `R` instead of `BookI`.  With `--source FILE`, rules B1
and B4 are checked for the imports of a source file outside the library (the controls in `controls/`); with
`--source FILE --layer L`, the file is read as an untagged module of layer `L` and rule B5 is checked for it.
Exit status 1 on any violation.  The Book I module list is printed.
"""
import sys, re, pathlib, tomllib
EXTERNAL = ("Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
            "LeanSearchClient", "ImportGraph")
SEEDS_EXACT = {"Cascade.PriorArt.Harel", "Cascade.Org", "Cascade.Syntax", "Cascade.Semantics",
               "Cascade.Reorganization", "Cascade.FinHigraph"}
SEED_PREFIXES = ("Cascade.FinHigraph.", "Cascade.Correspondence.Harel", "Organization.")
ROOT = pathlib.Path(__file__).resolve().parent.parent
META = tomllib.load(open(ROOT / "META" / "modules.toml", "rb"))
BOOKS = {m: v.get("book") for m, v in META.items()}
LAYERS = {m: v.get("layer") for m, v in META.items()}
def is_lib(m): return m.split(".")[0] not in EXTERNAL
def is_seed(m): return m in SEEDS_EXACT or m.startswith(SEED_PREFIXES)
def forbidden_for_book_one(m): return is_seed(m) or BOOKS.get(m) in ("II", "integration")
def load(paths):
    g = {}
    for p in paths:
        for line in open(p, encoding="utf-8"):
            line = line.rstrip("\n")
            if not line: continue
            m, _, imps = line.partition("\t")
            g.setdefault(m, set()).update(i for i in imps.split(",") if i)
    return g
def closure(g, root):
    seen, stack = set(), [root]
    while stack:
        m = stack.pop()
        if m in seen: continue
        seen.add(m); stack.extend(g.get(m, ()))
    return seen
def source_imports(path):
    text = pathlib.Path(path).read_text(encoding="utf-8")
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return [m.group(1) for m in re.finditer(r"^import\s+(\S+)", text, re.M)]
def check_root(g, root, bad, rule="B1"):
    cl = closure(g, root)
    hits = sorted(m for m in cl if is_lib(m) and m != root and forbidden_for_book_one(m))
    if hits: bad.append(f"{rule}: {root} reaches Book II or integration modules: {hits}")
    return cl
def main():
    a = sys.argv[1:]
    root = source = None
    if "--root" in a:
        i = a.index("--root"); root = a[i + 1]; del a[i:i + 2]
    if "--source" in a:
        i = a.index("--source"); source = a[i + 1]; del a[i:i + 2]
    layer = None
    if "--layer" in a:
        i = a.index("--layer"); layer = a[i + 1]; del a[i:i + 2]
    g = load(a)
    bad = []
    if source is not None and layer is not None:
        node = f"<{source}>"
        missing = [m for m in source_imports(source) if m not in g]
        if missing: bad.append(f"{source}: imports not in the graph: {missing}")
        g[node] = set(source_imports(source))
        if layer not in ("case", "verification") and "Cascade.Answer.Contract" in closure(g, node):
            bad.append(f"B5: {source} (layer {layer}, no book tag) reaches the route contract")
        for b in bad: print("VIOLATION", b)
        print("OK" if not bad else f"FAILED ({len(bad)})")
        sys.exit(1 if bad else 0)
    if source is not None:
        node = f"<{source}>"
        missing = [m for m in source_imports(source) if m not in g]
        if missing: bad.append(f"{source}: imports not in the graph: {missing}")
        g[node] = set(source_imports(source))
        check_root(g, node, bad, "B1/B4")
        for b in bad: print("VIOLATION", b)
        print("OK" if not bad else f"FAILED ({len(bad)})")
        sys.exit(1 if bad else 0)
    if root is not None:
        cl = check_root(g, root, bad)
        if not bad: print(f"B1 for root {root}: {len([m for m in cl if is_lib(m)])} library modules, none of them organizational")
        for b in bad: print("VIOLATION", b)
        print("OK" if not bad else f"FAILED ({len(bad)})")
        sys.exit(1 if bad else 0)
    cI = check_root(g, "BookI", bad)
    libI = sorted(m for m in cI if is_lib(m))
    cII = closure(g, "BookII")
    if "BookII" not in g: bad.append("B2: BookII is not in the graph")
    elif "BookI" not in cII: bad.append("B2: BookII does not reach BookI")
    reachesSeed = {}
    def rs(m):
        if m in reachesSeed: return reachesSeed[m]
        reachesSeed[m] = False
        r = is_seed(m) or any(rs(i) for i in g.get(m, ()))
        reachesSeed[m] = r; return r
    stray = [m for m in cII if is_lib(m) and m not in cI and m != "BookII" and not rs(m)]
    if stray: bad.append(f"B3: Book II side has modules neither in Book I nor organizational: {sorted(stray)}")
    answersI = sorted(m for m, b in BOOKS.items() if b == "I")
    for m in answersI:
        if m not in g: bad.append(f"B4: {m} (book I) is not in the graph"); continue
        check_root(g, m, bad, "B4")
    untagged = sorted(m for m in g if is_lib(m) and LAYERS.get(m) not in ("case", "verification")
                      and BOOKS.get(m) is None and "Cascade.Answer.Contract" in closure(g, m))
    if untagged: bad.append(f"B5: modules of the answering layer without a book tag: {untagged}")
    print(f"Book I closure: {len(libI)} library modules (root BookI)")
    print("  " + " ".join(libI))
    libII = sorted(m for m in cII if is_lib(m) and m not in cI)
    print(f"Book II beyond Book I: {len(libII)} library modules")
    print(f"Book I answering layer (book = \"I\"): {len(answersI)} modules, each reaching no Book II or integration module")
    print("  " + " ".join(answersI))
    for b in bad: print("VIOLATION", b)
    print("OK" if not bad else f"FAILED ({len(bad)})")
    sys.exit(1 if bad else 0)
main()
