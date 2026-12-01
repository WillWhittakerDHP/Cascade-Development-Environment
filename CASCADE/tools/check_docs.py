#!/usr/bin/env python3
"""Check the documentation against the compiled library.

usage:  python3 -I tools/check_docs.py [--no-lean] [--examples]

Run from the directory that contains `LEAN/` after `cd LEAN && lake build`.  Without `--no-lean` the inputs are first
refreshed from the compiled library, as `gen_docs.py` does.  Checks, each reported separately:

  D1  every backticked qualified name in the public Markdown files is a declaration of the compiled
      library, a module of the compiled import graph, or a namespace of compiled declarations;
  D2  every backticked path (`LEAN/…`, `tests/…`, `scripts/…`, `clients/…`, `tools/…`, `BOOK/…`,
      `technical/…`, `GENERATED/…`, `META/…`, and any backticked relative path to a file) exists in the candidate;
  D3  every backticked route identifier (`polar/…`, `which/…`, …) is a route of the live registries;
  D4  every generated block, `BOOK/GENERATED/*.md`, `BOOK/INDEX.md` and `BOOK/SOURCES.sha256` equal what
      `gen_docs.py` would write now;
  D6  every module of `LEAN/META/modules.toml` has a source file;
  D7  (with --examples) every client in `LEAN/clients/` and the documentation examples
      `LEAN/tests/DocExamples.lean` compile without error;
  D8  every backticked short name that looks like a Lean declaration (lower-case start, containing an
      underscore or a capital), and every backticked dotted name, is the final part of some declaration name
      (a dotted name may also end a namespace or module name) of the compiled library, and
      every qualified name inside a fenced code block, or at the start of a backticked expression, is a
      declaration, module or namespace;
  D9  every relative Markdown link resolves to a file.

The checks establish that what the text names exists and that what is generated is current.  They do
not establish that the prose is true: that is what independent review is for.
"""
import pathlib, re, subprocess, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from docslib import Root, qualified_tokens, ROUTE_SETTINGS, TABLES, BLOCK
import gen_docs

EXTERNAL = {"Classical", "Quot", "Finset", "Setoid", "Set", "List", "Nat", "Option", "Bool", "Fin", "Function",
            "Relation", "Mathlib", "Lean", "Std", "Prod", "Sum", "Equiv", "Iff", "Eq"}
PATH_TOK = re.compile(r"`((?:LEAN|tests|scripts|clients|tools|BOOK|technical|GENERATED|META)/[^`\s]*)`"
                      r"|`((?:[A-Za-z_][\w.-]*/)+[\w.-]+\.(?:md|lean|py|toml|tsv|json|sh|txt|zip))`")


def main():
    R = Root(pathlib.Path(__file__).resolve().parent.parent)
    if "--no-lean" not in sys.argv: R.refresh()
    decls, graph, tables = R.decls(), R.graph(), R.tables()
    known = set(decls) | set(graph)
    namespaces = {n.rsplit(".", k)[0] for n in decls for k in range(1, n.count(".") + 1)}
    routes = R.route_ids(tables)
    fails = collections_defaultdict()
    for f in R.public_files():
        rel = f.relative_to(R.root).as_posix()
        text = f.read_text(encoding="utf-8")
        for tok in sorted(set(qualified_tokens(text))):
            if tok not in known and tok not in namespaces: fails["D1"].append(f"{rel}: `{tok}` is not a declaration or module of the compiled library")
        for tok in sorted({a or b for a, b in PATH_TOK.findall(text)}):
            p = tok.rstrip("/")
            cands = [R.root / p, R.lean / p, R.root / "BOOK" / p]
            if not any(c.exists() for c in cands): fails["D2"].append(f"{rel}: path `{tok}` does not exist")
        for tok in sorted(set(re.findall(rf"`((?:{'|'.join(ROUTE_SETTINGS)})/[a-z0-9-]+)`", text))):
            if tok not in routes: fails["D3"].append(f"{rel}: route `{tok}` is not in the live registries")
        _, errs = R.regenerate_text(text, tables)
        fails["D4"] += [f"{rel}: {e}" for e in errs]
        for m in BLOCK.finditer(text):
            try:
                if R.render(m.group("key"), tables) != m.group("body"):
                    fails["D4"].append(f"{rel}: generated block `{m.group('key')}` is out of date")
            except KeyError:
                pass
    for s in TABLES:
        p = R.root / "BOOK" / "GENERATED" / f"{s}.md"
        if not p.exists() or p.read_text(encoding="utf-8") != tables[s]:
            fails["D4"].append(f"BOOK/GENERATED/{s}.md differs from the live `cascade-docs {s}`")
    for k, v in gen_docs.index_files(R).items():
        p = R.root / "BOOK" / k
        if not p.exists() or p.read_text(encoding="utf-8") != v:
            fails["D4"].append(f"BOOK/{k} is not what the compiled library generates"
                               + (" (sources changed since it was generated)" if k == "SOURCES.sha256" else ""))
    for m in R.modules():
        if not R.source(m).exists(): fails["D6"].append(f"modules.toml: `{m}` has no source file")
    suffixes = set()
    for tf in sorted((R.lean / "tests").glob("*.lean")):  # case-bank groups are named in the atlas
        suffixes |= set(re.findall(r"^def ([A-Za-z_][A-Za-z0-9_']*)", tf.read_text(encoding="utf-8"), re.M))
    for n in decls:
        parts = n.split(".")
        for i in range(len(parts)): suffixes.add(".".join(parts[i:]))
    nsuffixes = set()
    for n in namespaces | set(graph):
        parts = n.split(".")
        for i in range(len(parts)): nsuffixes.add(".".join(parts[i:]))
    roots = "|".join(("Cascade", "Inquiry", "Prep", "Reduce", "Ops", "Combined", "Form", "Organization"))
    for f in R.public_files():
        rel = f.relative_to(R.root).as_posix()
        text = f.read_text(encoding="utf-8")
        body = BLOCK.sub(lambda m: m.group(1) + m.group(4), text)  # generated blocks are checked at their source
        for tok in sorted(set(re.findall(r"`([a-z][A-Za-z0-9_'₀-₉]*(?:\.[A-Za-z_][A-Za-z0-9_'₀-₉]*)*)`", body))):
            if ("_" in tok or re.search(r"[a-z][A-Z]", tok)) and tok not in suffixes:
                fails["D8"].append(f"{rel}: short name `{tok}` is the end of no declaration name")
        for tok in sorted(set(re.findall(r"`([A-Za-z][A-Za-z0-9_'₀-₉]*(?:\.[A-Za-z_][A-Za-z0-9_'₀-₉]*)+)`", body))):
            if re.search(rf"^(?:{roots})\.", tok) or re.search(r"\.(?:md|lean|py|toml|tsv|json|sh|txt|zip)$", tok): continue
            if tok.split(".")[0] in EXTERNAL: continue  # names of Lean's core library and Mathlib
            if tok not in suffixes and tok not in nsuffixes:
                fails["D8"].append(f"{rel}: dotted name `{tok}` is the end of no declaration, namespace or module name")
        code = "\n".join(re.findall(r"```[^\n]*\n(.*?)```", body, re.S))
        heads = re.findall(rf"`((?:{roots})(?:\.[^\s`.,;:()\[\]{{}}]+)+)\s[^`]*`", body)
        for tok in sorted(set(re.findall(rf"\b((?:{roots})(?:\.[A-Za-z_][A-Za-z0-9_'₀-₉]*)+)", code)) | set(heads)):
            if tok not in known and tok not in namespaces:
                fails["D8"].append(f"{rel}: `{tok}` (in code or at the head of an expression) is not in the library")
        for link in sorted(set(re.findall(r"\]\(([^)#\s]+)(?:#[^)]*)?\)", body))):
            if re.match(r"^[a-z]+:", link): continue
            if not (f.parent / link).exists(): fails["D9"].append(f"{rel}: link `{link}` does not resolve")
    if "--examples" in sys.argv:
        files = sorted((R.lean / "clients").glob("*.lean")) + [R.lean / "tests" / "DocExamples.lean"]
        for f in files:
            r = subprocess.run(["lake", "env", "lean", str(f.relative_to(R.lean))], cwd=R.lean, capture_output=True, text=True)
            errs = [l for l in (r.stdout + r.stderr).splitlines() if ": error" in l]
            if r.returncode != 0 or errs:
                fails["D7"].append(f"{f.relative_to(R.lean)}: " + ("; ".join(errs[:5]) or f"exit {r.returncode}"))
    n = sum(len(v) for v in fails.values())
    for k in sorted(fails):
        for x in fails[k]: print(f"{k} {x}")
    checks = "D1–D4, D6–D9" if "--examples" in sys.argv else "D1–D4, D6, D8–D9"
    if n:
        print(f"\nDOC CHECK FAILED: {n} problem(s)"); sys.exit(1)
    print(f"DOC CHECK PASSED ({checks}): {len(R.public_files())} public files, {len(decls)} declarations, "
          f"{len(routes)} live routes")


def collections_defaultdict():
    import collections
    return collections.defaultdict(list)


if __name__ == "__main__":
    main()
