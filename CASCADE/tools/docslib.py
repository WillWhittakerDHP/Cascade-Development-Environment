"""Shared machinery of `gen_docs.py` and `check_docs.py`.

Everything the documentation states mechanically is derived here from the compiled library:

* the declaration map `LEAN/.lake/DECLS.jsonl`, written by `LEAN/scripts/DeclMap.lean` from the
  compiled environment (name, kind, module, type);
* the module graph `LEAN/.lake/graph.tsv`, written by `LEAN/scripts/ModGraph.lean` from the compiled
  `.olean` headers;
* the live route, coverage and procedure tables, printed by `lake exe cascade-docs` from the route
  registries themselves;
* the module header documentation, read from the Lean sources;
* the module classification `LEAN/META/modules.toml`, the only hand-maintained metadata.
"""
import hashlib, json, pathlib, re, subprocess, tomllib

LIB_ROOTS = ("Cascade", "Inquiry", "Prep", "Reduce", "Ops", "Combined", "Form", "Organization", "BookI", "BookII")
TABLES = ("registries", "routes", "coverage", "gaps", "procedures", "reserved", "policy")
PUBLIC_MD = ("README.md", "BOOK/BookI.md", "BOOK/BookII.md", "BOOK/OPERATIONS.md", "BOOK/CASES.md", "BOOK/PRIOR_ART.md")
ROUTE_SETTINGS = ("polar", "which", "request", "standins", "orgs", "presentation", "joint", "relational", "leaf", "split",
                  "supplied", "tree")
AUX = re.compile(r"\.(match_\d+(_\d+)?|eq_\d+|eq_def|proof_\d+|_.*|rec|recOn|casesOn|brecOn|binductionOn|below|"
                 r"noConfusion\w*|inj|injEq|sizeOf_spec|elim|ctorIdx|ctorElim\w*|ofNat_ctorIdx|mk\.\w+)$")
BLOCK = re.compile(r"(<!-- BEGIN GENERATED: (?P<key>[^>]*?) -->\n)(?P<body>.*?)(<!-- END GENERATED: (?P=key) -->)", re.S)


class Root:
    def __init__(self, root):
        self.root = pathlib.Path(root).resolve()
        self.lean = self.root / "LEAN"

    # ---- inputs -------------------------------------------------------------------------------
    def lake(self, *args):
        return subprocess.run(["lake", *args], cwd=self.lean, check=True, capture_output=True, text=True).stdout

    def refresh(self):
        """Regenerate the compiled-library inputs (after `lake build`)."""
        (self.lean / ".lake").mkdir(exist_ok=True)
        (self.lean / ".lake" / "graph.tsv").write_text(self.lake("env", "lean", "--run", "scripts/ModGraph.lean"))
        self.lake("env", "lean", "scripts/DeclMap.lean")
        tables = {s: self.lake("exe", "cascade-docs", s) for s in TABLES}
        (self.lean / ".lake" / "tables.json").write_text(json.dumps(tables, ensure_ascii=False, indent=0))

    def decls(self):
        p = self.lean / ".lake" / "DECLS.jsonl"
        return {d["name"]: d for d in map(json.loads, p.open(encoding="utf-8"))}

    def graph(self):
        g = {}
        for line in (self.lean / ".lake" / "graph.tsv").open(encoding="utf-8"):
            m, _, i = line.rstrip("\n").partition("\t")
            g[m] = sorted({x for x in i.split(",") if x and x != "Init"})
        return g

    def tables(self):
        return json.loads((self.lean / ".lake" / "tables.json").read_text(encoding="utf-8"))

    def modules(self):
        return tomllib.load((self.lean / "META" / "modules.toml").open("rb"))

    def source(self, module):
        return self.lean / (module.replace(".", "/") + ".lean")

    def lean_sources(self):
        out = []
        for p in sorted(self.lean.rglob("*.lean")):
            rel = p.relative_to(self.lean)
            if rel.parts[0] in (".lake",) or rel.parts[0] == "lake-packages": continue
            out.append(rel)
        return out

    def source_hashes(self):
        lines = [f"{hashlib.sha256((self.lean / r).read_bytes()).hexdigest()}  LEAN/{r.as_posix()}" for r in self.lean_sources()]
        for meta in ("META/modules.toml", "lakefile.toml", "lean-toolchain", "lake-manifest.json"):
            p = self.lean / meta
            lines.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  LEAN/{meta}")
        return "\n".join(sorted(lines, key=lambda s: s[66:])) + "\n"

    # ---- module documentation -------------------------------------------------------------------
    def module_doc(self, module, demote=2):
        txt = self.source(module).read_text(encoding="utf-8")
        m = re.search(r"/-!(.*?)-/", txt, re.S)
        if not m: return f"*(`{module}` has no module documentation.)*\n"
        body = m.group(1).strip("\n")
        out = []
        fence = False
        for line in body.splitlines():
            if line.startswith("```"): fence = not fence
            if not fence and re.match(r"^#+ ", line): line = "#" * demote + line
            out.append(line)
        return "\n".join(out).strip() + "\n"

    def module_summary(self, module):
        """The module's title line and first paragraph."""
        txt = self.source(module).read_text(encoding="utf-8") if self.source(module).exists() else ""
        m = re.search(r"/-!(.*?)-/", txt, re.S)
        if not m: return ""
        paras = [p.strip() for p in re.split(r"\n\s*\n", m.group(1).strip()) if p.strip()]
        paras = [p for p in paras if not p.startswith("#")]
        return " ".join(paras[0].split()) if paras else ""

    # ---- generated blocks -----------------------------------------------------------------------
    def render(self, key, tables):
        kind, _, arg = key.partition(" ")
        if kind == "table":
            if arg not in tables: raise KeyError(f"no live table {arg!r}")
            return tables[arg].rstrip("\n") + "\n"
        if kind == "moduledoc":
            if not self.source(arg).exists(): raise KeyError(f"no module {arg!r}")
            return self.module_doc(arg)
        raise KeyError(f"unknown generated block kind {kind!r}")

    def public_files(self):
        fs = [self.root / p for p in PUBLIC_MD]
        fs += sorted((self.root / "BOOK" / "technical").glob("*.md"))
        return [f for f in fs if f.exists()]

    def regenerate_text(self, text, tables):
        errors = []
        def sub(m):
            try:
                return m.group(1) + self.render(m.group("key"), tables) + m.group(4)
            except KeyError as e:
                errors.append(str(e)); return m.group(0)
        return BLOCK.sub(sub, text), errors

    def route_ids(self, tables):
        return set(re.findall(r"^\| `([a-z]+/[a-z0-9-]+)` \|", tables["routes"], re.M))


def is_aux(name):
    return AUX.search(name) is not None or "._" in name or ".inst" in name and name.split(".")[-1].startswith("inst")


def qualified_tokens(text):
    """Backticked qualified names of the library."""
    roots = "|".join(LIB_ROOTS)
    return re.findall(rf"`((?:{roots})(?:\.[^\s`.,;:()\[\]{{}}]+)+)`", text)
