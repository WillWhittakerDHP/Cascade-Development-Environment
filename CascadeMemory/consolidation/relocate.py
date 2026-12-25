#!/usr/bin/env python3
"""Rename and relocation: carry a source tree from A to σ(A) for a
batch mapping σ over declarations, namespaces and module paths, and prove that nothing but names changed.

    relocate.py plan  (--sigma FILE | --decl OLD NEW | --namespace OLD NEW | --module OLD NEW | --module-prefix OLD NEW)...
                      [--to-layout FILE] [--out PLAN.json] [--json]
        Read-only (the default).  Expands σ over the dump to every declaration it moves (authored, private and
        generated), reads Lean's reference data (`.ilean`) for every site that names one of them, and computes each
        edit: declaration sites, references (with a written form that resolves to σ(target) in its context),
        `namespace`/`end`/`open`/`export` lines, imports, file moves, backticked docstring names.  Sites the
        reference data cannot decide are listed per site; a plan with such a site, a collision or a stranded child
        refuses before anything is edited.  The plan is bound to the sources, the build, the facts and the tools.
    relocate.py apply --plan PLAN.json ... --commission ID [--participant P]
    relocate.py apply (--batch SIGMA.json ...) --commission ID [--participant P] [--kind rename|move]
        Edits the working tree, batch by batch: edits and moves, rebuild of what changed and everything that
        imports it, a fresh dump, and `compare.verify_relocation(A, B, σ)`.  A batch is kept only when certified;
        otherwise its files are restored byte for byte and its diagnostics kept.  An unchanged retry
        does no work.
    relocate.py verify --a DUMP --b DUMP --sigma FILE           the engine's relocation check, standalone
    relocate.py final-names --corpus DUMP --foundation DUMP --plan FILE [--corpus-sigma FILE]
    relocate.py plan-check --foundation DUMP --plan FILE [--corpus DUMP]
    relocate.py residue (--sigma FILE ...) [--root DIR]         non-Lean text that still names an old name or path

σ is `{"declarations", "namespaces", "modules", "module_prefixes"}`, and `"file_namespaces": {module: {old: new}}`
for a namespace split across files: in that module's file its `namespace`/`end` lines follow the rule, its
declarations take the longest matching rule (a file rule winning a tie with a global one), and auto-named instances are predicted from it.  An `open F (a b)`
list whose names go to several namespaces becomes one line per namespace; an `open F` of a namespace σ empties opens
where its members went.  Files in compiled directories are compiled
and read with the tree but never edited.

Runs from a Lab workspace through `python_script`: standard library only, no network, no git.  The tree, the build
and the data directory come from `tree.py`'s settings.  Exit codes are `consolidate.py`'s.  `migrate.py rename` and
`migrate.py move` call this file."""
import argparse
import collections
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

PLAN_SCHEMA = "CASCADE-RELOCATION-PLAN-1"
RESULT_SCHEMA = "CASCADE-RELOCATION-RESULT-1"
FINAL_SCHEMA = "CASCADE-FINAL-NAMES-1"
EXIT = {"clean": 0, "actionable": 10, "incomplete": 11, "blocked": 12, "stopped": 13, "refused": 14,
        "usage": 2, "tool-failure": 3}                     # consolidate.py's, so the two read alike
PRIVATE = re.compile(r"^_private\.(.+?)\.0\.(.+)$")
# Lean's identifier characters (`isIdFirst`, `isIdRest`): letter-like Greek (not λ, Π, Σ), Coptic, Greek Extended,
# the Letterlike block and the mathematical script letters (`𝒜₁`), subscripts after the first character
_ID_FIRST = "A-Za-z_\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1\u03a2\u03a4-\u03a9\u03ca-\u03fb\u1f00-\u1ffe" \
            "\u2100-\u214f\U0001d49c-\U0001d59f"
_ID_REST = _ID_FIRST + "0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
_ID_COMP = f"(?:«[^»\\n]+»|[{_ID_FIRST}][{_ID_REST}]*)"
IDENT_TOKEN = re.compile(_ID_COMP + r"(?:\." + _ID_COMP + ")*")
TEXT_SUFFIXES = (".md", ".json", ".jsonl", ".py", ".toml", ".txt", ".yml", ".yaml", ".csv", ".tsv")
RESIDUE_SKIP = (".git", ".lake", ".work", "node_modules", "__pycache__")


class Halt(Exception):
    def __init__(self, verdict, reason, detail=None):
        super().__init__(reason)
        self.verdict, self.reason, self.detail = verdict, reason, detail or []


def tool_digests():
    out = {"relocate": tree.file_sha(__file__), "tree": tree.file_sha(tree.__file__)}
    for name in ("compare.py", "Dump.lean", "finder.py"):
        if (HERE / name).is_file():
            out[name.split(".")[0].lower()] = tree.file_sha(HERE / name)
    return out


def engine():
    """The comparison engine (engineer `engine`'s compare.py); relocation is certified by it and by nothing else."""
    try:
        import compare
    except ImportError as exc:
        raise Halt("tool-failure", "the comparison engine (compare.py) is not beside this tool, so nothing can be "
                   "certified", [f"  {exc}"])
    return compare


# ------------------------------------------------------------------------------------------------- names

def parts(name):
    return tree.name_parts(name)


def _letter_like(c):
    """Lean's `isLetterLike`: Greek (but λ, Π, Σ), Coptic, Greek Extended, the Letterlike block, script letters."""
    o = ord(c)
    return (0x3b1 <= o <= 0x3c9 and o != 0x3bb) or (0x391 <= o <= 0x3a9 and o not in (0x3a0, 0x3a3)) or \
        0x3ca <= o <= 0x3fb or 0x1f00 <= o <= 0x1ffe or 0x2100 <= o <= 0x214f or 0x1d49c <= o <= 0x1d59f


def _subscript(c):
    o = ord(c)
    return 0x2080 <= o <= 0x2089 or 0x2090 <= o <= 0x209c or 0x1d62 <= o <= 0x1d6a or o == 0x2c7c


def lean_ident(p, keywords=True):
    """Whether the name component `p` can be written without «»: Lean's `isIdFirst` then `isIdRest`, and (in source
    text, `keywords`) not a keyword."""
    if not p or keywords and p in KEYWORDS:
        return False
    c0 = p[0]
    if not (c0.isascii() and c0.isalpha() or c0 == "_" or _letter_like(c0)):
        return False
    return all(c.isascii() and c.isalnum() or c in "_'!?" or _letter_like(c) or _subscript(c) for c in p[1:])


def join(ps):
    """Components written in source text: «» around a component that is not an identifier or is a keyword
    (`Case.«at»`); `exists_forall₂`, `μF`, `f₁` are plain."""
    return ".".join(p if lean_ident(p) else f"«{p}»" for p in ps)


def name_join(ps):
    """Components as Lean prints a name, and as the dump and σ carry it: «» only around a component that is not an
    identifier (`Case.at`, `_private.COMMISSIONS.«B3-A11».…`)."""
    return ".".join(p if lean_ident(p, keywords=False) else f"«{p}»" for p in ps)


KEYWORDS = {"def", "theorem", "lemma", "fun", "end", "open", "in", "at", "by", "do", "then", "else", "if", "let",
            "have", "show", "from", "where", "with", "match", "namespace", "section", "import", "instance", "class",
            "structure", "inductive", "example", "abbrev", "variable", "universe", "deriving", "export", "private",
            "protected", "true", "false", "Type", "Prop", "Sort", "calc", "mut", "return", "for", "unless"}


def under(name, prefix):
    return name == prefix or name.startswith(prefix + ".")


def swap_prefix(name, old, new):
    return new + name[len(old):] if under(name, old) else None


def unmangle(name):
    """(module, base) of a private name, else (None, name)."""
    m = PRIVATE.match(name)
    return (m.group(1), m.group(2)) if m else (None, name)


def lower_first(s):
    return s[:1].lower() + s[1:]


def module_derived(name, old_mod, new_mod, kind=None, suffix=None):
    """A name Lean derives from the module it is declared in, under a module rename: macro-scope names
    (`…._@.M.<n>._hygCtx._hyg.<k>`), auxiliary macro and unexpander declarations (`_aux_M_mangled___…`, with a
    private syntax kind's `_private_M_mangled_0_…` inside), and the suffix of an auto-named instance: Lean adds the
    module root (`instFoo_cOMMISSIONS`) when nothing the instance's type names is declared under that root
    (`suffix`: what ends the name after the rename, None for the new root).  The name itself if nothing in it
    derives from the module."""
    if not old_mod or not new_mod or old_mod == new_mod:
        return name
    o, n = parts(old_mod), parts(new_mod)
    out = name
    for a, b in (("._@." + ".".join(o) + ".", "._@." + ".".join(n) + "."),
                 ("_aux_" + "_".join(o) + "___", "_aux_" + "_".join(n) + "___"),
                 ("_private_" + "_".join(o) + "_0_", "_private_" + "_".join(n) + "_0_")):
        if a in out:
            out = out.replace(a, b)
        elif out.startswith(a[1:]) and a.startswith("."):
            out = b[1:] + out[len(a) - 1:]
    if kind in ("instance", "theorem", "definition"):   # an instance of a Prop class is a theorem
        ps = parts(out)
        suf = "_" + lower_first(o[0])
        nsuf = "_" + lower_first(n[0]) if suffix is None else suffix
        if ps and ps[-1].startswith("inst") and ps[-1].endswith(suf) and suf != nsuf:
            out = name_join(ps[:-1] + [ps[-1][:-len(suf)] + nsuf])
    return out


# an auxiliary macro, elaborator or unexpander declaration: `_aux_<module>___<tag>_<name>_<n>`, where <name> is the
# syntax kind (macro_rules, elab_rules) or the constant a notation unfolds to (unexpand), flattened with `_`
AUX_NAME = re.compile(r"^(_aux_.*?___[A-Za-z]+_)(.+)_(\d+)$")


def flat(name):
    """A name flattened as Lean writes it inside an auxiliary name: its components joined with `_`."""
    return "_".join(parts(name))


def namespaces_of(names):
    out = set()
    for n in names:
        ps = parts(unmangle(n)[1])
        for i in range(1, len(ps)):
            out.add(name_join(ps[:i]))
    return out


# ------------------------------------------------------------------------------------------------- facts

def load_rows(dump, tiers=None):
    """The dumped declarations: name, module, kind, ownership, digests, tier, file.  Reads facts version 1 and 2."""
    dump = pathlib.Path(dump)
    if not (dump / "INDEX.json").is_file():
        raise SystemExit(f"no reading of the corpus at {dump}: run `relocate.py dump` first (a few minutes once `tree.py build` is done)")
    index = json.loads((dump / "INDEX.json").read_text(encoding="utf-8"))
    rows, units = [], {}
    for uid, u in sorted(index.get("units", {}).items()):
        if tiers and u.get("tier") not in tiers:
            continue
        units[uid] = u
        if u.get("state") != "ok" or not u.get("dump"):
            continue
        mod = u.get("module") or u.get("modpath", "").replace("/", ".")
        with open(dump / u["dump"], encoding="utf-8") as stream:
            for line in stream:
                rows.append(norm_row(json.loads(line), mod, u.get("tier"), uid, u.get("file")))
    return index, units, rows


def norm_row(r, module=None, tier=None, unit=None, file=None):
    """One declaration as relocation reads it, from a dumped row (facts version 1 or 2) or a row already read."""
    if "td" in r and isinstance(r.get("own"), str):
        return r
    own = r.get("own") if isinstance(r.get("own"), dict) else None
    if isinstance(r.get("own"), str):           # a row already read elsewhere (integrity passes the kind as a string)
        own = {"kind": r["own"], "parent": r.get("parent")}
    kind = (own or {}).get("kind") or ("generated" if r.get("auxiliary") or r.get("kind") in
                                       ("constructor", "recursor") else "authored")
    parent = (own or {}).get("parent") or r.get("parent") or (r.get("induct") if kind == "generated" else None)
    return {"name": r["name"], "module": r.get("module") or module, "kind": r.get("kind"), "own": kind,
            "parent": parent, "private": bool(r.get("private")) or r["name"].startswith("_private."),
            "td": (r.get("type") or {}).get("d"), "vd": (r.get("value") or {}).get("d"),
            "tc": (r.get("type") or {}).get("c") or [], "tier": tier, "unit": unit, "file": file}


def facts_digest(rows):
    return tree.digest_obj(sorted((r["module"], r["name"], r["kind"], r["td"], r["vd"], r["own"], r["parent"])
                                  for r in rows))


# ------------------------------------------------------------------------------------------------- σ

def read_spec(paths=(), decls=(), namespaces=(), modules=(), module_prefixes=()):
    spec = {"declarations": {}, "namespaces": {}, "modules": {}, "module_prefixes": {}}
    for p in paths:
        doc = json.loads(pathlib.Path(p).read_text(encoding="utf-8"))
        m = doc.get("mapping", doc)
        for key in spec:
            v = m.get(key) or {}
            if isinstance(v, list):                 # the list form
                v = {e["old"]: e["new"] for e in v}
            spec[key].update(v)
        for module, rules in (m.get("file_namespaces") or {}).items():
            spec.setdefault("file_namespaces", {}).setdefault(module, {}).update(rules)
    for key, pairs in (("declarations", decls), ("namespaces", namespaces), ("modules", modules),
                       ("module_prefixes", module_prefixes)):
        for old, new in pairs:
            spec[key][old] = new
    return spec


def spec_digest(spec, to_layout=None):
    return tree.digest_obj([spec, to_layout])


class Expansion:
    """σ expanded over the declarations of A to declaration level: explicit entries first, then the
    generated children of a mapped parent, then predicted names of auto-named instances, then namespace rules
    (the longest prefix among the row's file rules and the global rules; a file rule wins a tie), with private
    names following their module.  Deterministic: a function of the spec and the
    rows only."""

    def __init__(self, rows, spec, anonymous=()):
        self.spec = spec
        self.rows = rows
        self.ns_rules = sorted(spec["namespaces"].items(), key=lambda kv: -len(kv[0]))
        self.mod_rules = sorted(spec["module_prefixes"].items(), key=lambda kv: -len(kv[0]))
        # per-file namespace rules (a namespace split across files): module -> rules, before the global ones
        self.file_rules = {m: sorted(rs.items(), key=lambda kv: -len(kv[0]))
                           for m, rs in (spec.get("file_namespaces") or {}).items()}
        self.anonymous = set(anonymous)
        self.derived = set()            # names Lean derives from their module: never written in a source
        self.how = {}
        self.new = {}                   # name -> new name (rows of A)
        by_name = {r["name"]: r for r in rows}
        self.flat = {}                  # flattened name -> name, for the names auxiliary names embed (None: ambiguous)
        for r in rows:
            k = flat(r["name"])
            self.flat[k] = r["name"] if k not in self.flat else None
        explicit_base = {}
        for old, new in spec["declarations"].items():
            explicit_base[old] = new
        order = sorted(rows, key=lambda r: (r["own"] == "generated", len(r["name"]), r["name"]))
        for r in order:
            self.new[r["name"]], self.how[r["name"]] = self._map(r, explicit_base, by_name)

    def module(self, m):
        if m in self.spec["modules"]:
            return self.spec["modules"][m]
        for old, new in self.mod_rules:
            got = swap_prefix(m, old, new)
            if got is not None:
                return got
        return m

    def _rule(self, ns, module):
        """The rule that moves `ns`: the longest matching prefix among `module`'s file rules and the global rules,
        a file rule winning a tie.  (old, new, swapped, how) or None."""
        best = None
        for scope, rules in (("file namespace ", self.file_rules.get(module, ())), ("namespace ", self.ns_rules)):
            for old, new in rules:          # longest first
                got = swap_prefix(ns, old, new)
                if got is not None:
                    if best is None or len(old) > len(best[0]):
                        best = (old, new, got, scope + old)
                    break
        return best

    def namespace(self, ns, module=None):
        """Where the namespace `ns` goes: the longest rule, a rule of `module`'s file before a global one."""
        hit = self._rule(ns, module)
        return hit[2] if hit else ns

    def _base(self, base, r, explicit, by_name):
        if base in explicit:
            return explicit[base], "explicit"
        parent = r["parent"]
        if r["own"] == "generated" and parent:
            pm, pb = unmangle(parent)
            if parent in self.new and under(base, pb):
                pnew = self.new[parent]
                return unmangle(pnew)[1] + base[len(pb):], "with its parent " + parent
        if r["name"] in self.anonymous and r["kind"] == "instance":
            ps = parts(base)
            last, ns = ps[-1], name_join(ps[:-1])
            new_last = last
            for c in r["tc"]:
                if c in self.new and c != r["name"]:
                    o, n = parts(unmangle(c)[1])[-1], parts(unmangle(self.new[c])[1])[-1]
                    if o != n:
                        O, N = o[:1].upper() + o[1:], n[:1].upper() + n[1:]
                        k = new_last.rfind(O)
                        if k > 0:
                            new_last = new_last[:k] + N + new_last[k + len(O):]
            new_ns = self.namespace(ns, r["module"]) if ns else ns
            parent = r.get("parent")
            if r["own"] == "generated" and parent and parent in by_name and \
                    name_join(parts(unmangle(parent)[1])[:-1]) == ns:
                # a `deriving` instance: Lean declares it beside its type, in the namespace the type's declaration
                # is elaborated in (`inductive Examples.T … deriving DecidableEq` gives `Examples.instDecidableEqT`)
                if parent not in self.new:
                    self.new[parent], self.how[parent] = self._map(by_name[parent], explicit, by_name)
                new_ns = name_join(parts(unmangle(self.new[parent])[1])[:-1])
            got = name_join(parts(new_ns) + [new_last]) if new_ns else new_last
            if got != base:
                return got, "auto-named instance, predicted"
        hit = self._rule(base, r["module"])
        if hit:
            return hit[2], hit[3]
        return base, "identity"

    def _map(self, r, explicit, by_name):
        name = r["name"]
        if name in explicit:
            return explicit[name], "explicit"
        mod, base = unmangle(name)
        nb, how = self._base(base, r, explicit, by_name)
        embedded = self._embedded(nb, explicit, by_name)
        if embedded != nb:
            nb, how = embedded, (how + "; " if how != "identity" else "") + "embeds a renamed name"
            self.derived.add(name)
        suffix = None
        if r.get("module") and parts(base)[-1].startswith("inst"):
            suf, to = "_" + lower_first(parts(r["module"])[0]), parts(self.module(r["module"]))[0]
            here = lambda n: n in by_name and parts(self.module(by_name[n]["module"]))[0] == to      # noqa: E731
            if base.endswith(suf):
                stem = base[:-len(suf)]
                # no suffix once the type names something under the new root; `_1` when the bare name is taken there
                if here(stem):
                    suffix = "_1"
                elif any(here(c) for c in r.get("tc") or ()):
                    suffix = ""
        derived = module_derived(nb, r.get("module"), self.module(r["module"]) if r.get("module") else None,
                                 r.get("kind"), suffix)
        if derived != nb:
            nb, how = derived, (how + "; " if how != "identity" else "") + "module-derived name"
            self.derived.add(name)
        if mod is not None:
            nm = self.module(mod)
            return f"_private.{nm}.0.{nb}", how if nm == mod else how + "; private name follows its module"
        return nb, how

    def _embedded(self, nb, explicit, by_name):
        """An auxiliary name follows the name it embeds: `_aux_M___macroRules_Mac_termTwice!__1` becomes
        `…_macroRules_Cascade_Mac_termTwice!__1` when σ renames the kind `Mac.termTwice!_`; a private kind embeds
        its module (`_private_M_0_…`), an unexpander the constant its notation unfolds to.  The embedded name is a
        proper part of the auxiliary one, so it is mapped first (on demand when its row comes later)."""
        ps = parts(nb)
        m = AUX_NAME.match(ps[-1]) if ps else None
        e = self.flat.get(m.group(2)) if m else None
        if not e:
            return nb
        if e not in self.new:
            self.new[e], self.how[e] = self._map(by_name[e], explicit, by_name)
        if self.new[e] == e:
            return nb
        return name_join(ps[:-1] + [m.group(1) + flat(self.new[e]) + "_" + m.group(3)])

    def changed(self):
        return {n: m for n, m in self.new.items() if n != m}

    def collisions(self):
        """Two declarations of A that σ sends to one name: identical by digest (a duplicate for the merge routine)
        or a genuine conflict needing a distinguishing name.  Never resolved here."""
        image = {}
        for r in self.rows:
            image.setdefault(self.new[r["name"]], []).append(r)
        out = []
        for name, rs in sorted(image.items()):
            # one name in several modules (an equation lemma realized where it is used) is not σ's doing
            if len({r["name"] for r in rs}) > 1:
                same = len({(r["td"], r["vd"]) for r in rs}) == 1
                out.append({"name": name, "sources": [{"name": r["name"], "module": r["module"]} for r in rs],
                            "relation": "identical canonical digest: a duplicate for the merge routine" if same
                            else "different digests: a genuine name conflict needing a distinguishing name"})
        return out


# ------------------------------------------------------------------------------------------------- source scopes

COMMAND = re.compile(r"^(?:@\[|#|/-|--|def\b|theorem\b|lemma\b|instance\b|structure\b|class\b|inductive\b|abbrev\b|"
                     r"example\b|namespace\b|end\b|section\b|open\b|export\b|attribute\b|noncomputable\b|private\b|"
                     r"protected\b|variable\b|universe\b|set_option\b|macro\b|macro_rules\b|notation\b|infix|prefix|"
                     r"postfix|syntax\b|elab\b|deriving\b|mutual\b|opaque\b|axiom\b|initialize\b|unsafe\b|partial\b|"
                     r"import\b|irreducible_def\b|alias\b|local\b|scoped\b)")
MACRO_COMMAND = re.compile(r"^\s*(?:(?:local|scoped)\s+)?(?:@\[[^\]]*\]\s*)?(?:macro|macro_rules|syntax|elab|elab_rules|"
                           r"notation|infix|infixl|infixr|prefix|postfix)\b")


class Source:
    """One file: its text, comment/string-blanked text, line offsets (with Lean's UTF-16 columns), and the scope
    structure: `namespace`/`section`/`end` blocks and `open`/`export` lines (with `open … in`)."""

    def __init__(self, text):
        self.text = text
        self.code = tree.clean(text)
        self.starts = [0]
        for i, ch in enumerate(text):
            if ch == "\n":
                self.starts.append(i + 1)
        self.lines = self.code.split("\n")
        self._scan()

    def offset(self, line, col16):
        """Lean's (0-based line, UTF-16 column) as an index into the text."""
        start = self.starts[line] if line < len(self.starts) else len(self.text)
        i, units = start, 0
        while units < col16 and i < len(self.text) and self.text[i] != "\n":
            units += 2 if ord(self.text[i]) > 0xFFFF else 1
            i += 1
        return i

    def line_of(self, off):
        lo, hi = 0, len(self.starts) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if self.starts[mid] <= off:
                lo = mid
            else:
                hi = mid - 1
        return lo

    def _scan(self):
        """Events by line: the namespace stack and the opens in force from each line on."""
        self.blocks = []            # (kind, rel name tokens span, full ns, start line, end line, end span)
        self.opens = []             # dicts: line, until, ns_spans [(start, end, token)], kind, names, scoped
        self.macro_lines = set()
        stack = []                  # [kind, name, full, line, name_span]
        in_macro = False
        skip_to = -1                # the continuation lines of an open list, read with its first line
        for ln, raw in enumerate(self.lines):
            if ln <= skip_to:
                continue
            s = raw.strip()
            base = self.starts[ln]
            lead = len(raw) - len(raw.lstrip())
            if MACRO_COMMAND.match(raw):
                in_macro = True
            elif raw[:1].strip() and COMMAND.match(raw):
                in_macro = False
            if in_macro:
                self.macro_lines.add(ln)
            m = re.match(r"namespace\s+(\S+)", s)
            if m:
                full = ".".join(x for x in [stack[-1][2] if stack else "", m.group(1)] if x)
                a = base + lead + m.start(1)
                stack.append(["namespace", m.group(1), full, ln, (a, a + len(m.group(1)))])
                continue
            m = re.match(r"(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$", s)
            if m:
                full = stack[-1][2] if stack else ""
                stack.append(["section", m.group(1) or "", full, ln, None])
                continue
            m = re.match(r"end(?:\s+(\S+))?\s*$", s)
            if m and stack:
                top = stack.pop()
                span = None
                if m.group(1):
                    a = base + lead + m.start(1)
                    span = (a, a + len(m.group(1)))
                self.blocks.append({"kind": top[0], "name": top[1], "full": top[2], "line": top[3], "end": ln,
                                    "name_span": top[4], "end_span": span,
                                    "outer": stack[-1][2] if stack else ""})
                for o in self.opens:
                    if o["until"] is None and o["depth"] > len(stack):
                        o["until"] = ln
                continue
            m = re.match(r"(open|export)\s+(.*)$", s)
            if m:
                body_start = base + lead + m.start(2)
                body = m.group(2)
                inline = bool(re.search(r"\sin\s*$", body)) or body.strip() == "in"
                if inline:
                    body = re.sub(r"\s*\bin\s*$", "", body)
                entry = {"line": ln, "until": None, "depth": len(stack), "kind": m.group(1), "inline": inline,
                         "ns": stack[-1][2] if stack else "", "spans": [], "names": None, "hiding": [], "renaming": [],
                         "scoped": False}
                k = 0
                toks = list(re.finditer(r"\(|\)|→|->|[^\s()]+", body))
                mode = "ns"
                same_line = False
                for t in toks:
                    w = t.group(0)
                    if w == "in" and mode in ("ns", "after"):
                        same_line = True        # `open X in term` on one line: what follows is the term
                        break
                    if w == "scoped" and mode == "ns" and not entry["spans"]:
                        entry["scoped"] = True
                    elif w == "(":
                        mode = "names"; entry["names"] = entry["names"] or []
                    elif w == ")":
                        mode = "after"
                    elif w in ("hiding", "renaming"):
                        mode = w
                    elif w in ("→", "->"):
                        continue
                    elif mode == "ns":
                        entry["spans"].append((body_start + t.start(), body_start + t.end(), w))
                    elif mode == "names":
                        entry["names"].append(w)
                    elif mode == "hiding":
                        entry["hiding"].append(w)
                    elif mode == "renaming":
                        entry["renaming"].append(w)
                    k += 1
                last = ln
                if mode == "names":
                    # an explicit list that goes on over the following lines: `open F (a b` / `  c d)`
                    k2 = ln + 1
                    while mode == "names" and k2 < len(self.lines):
                        rest = self.lines[k2]
                        if rest[:1].strip() and COMMAND.match(rest):
                            break
                        for t in re.finditer(r"\(|\)|[^\s()]+", rest):
                            w = t.group(0)
                            if mode == "names":
                                if w == ")":
                                    mode = "after"
                                elif w != "(":
                                    entry["names"].append(w)
                            elif w == "in":
                                if rest[t.end():].strip():
                                    same_line = True
                                else:
                                    inline = True
                                break
                        last = k2
                        k2 += 1
                    if mode == "names":
                        mode, last = "unclosed", ln       # left to the token rules, which refuse what they cannot do
                    else:
                        skip_to = last
                elif mode == "ns" and not inline and not same_line and entry["spans"]:
                    # namespaces that go on over the following indented lines: `open A B` / `  C`
                    k2 = ln + 1
                    while k2 < len(self.lines):
                        rest = self.lines[k2]
                        ws = rest.split()
                        if not ws or not rest[:1].isspace():
                            break
                        tail_in = ws[-1] == "in"
                        if not all(IDENT_TOKEN.fullmatch(w) and w not in KEYWORDS for w in (ws[:-1] if tail_in else ws)):
                            break
                        for t in IDENT_TOKEN.finditer(rest):
                            if t.group(0) != "in":
                                entry["spans"].append((self.starts[k2] + t.start(), self.starts[k2] + t.end(),
                                                       t.group(0)))
                        last = skip_to = k2
                        k2 += 1
                        if tail_in:
                            inline = entry["inline"] = True
                            break
                entry["last"] = last
                if same_line:
                    entry["inline"] = True
                    entry["until"] = self._command_end(last)
                    entry["from"] = last
                elif inline:
                    nxt = last + 1
                    while nxt < len(self.lines) and not self.lines[nxt].strip():
                        nxt += 1
                    entry["until"] = self._command_end(nxt)
                    entry["from"] = nxt
                self.opens.append(entry)
        self.unclosed = [{"kind": t[0], "name": t[1], "full": t[2], "line": t[3], "name_span": t[4]} for t in stack]

    def _command_end(self, ln):
        k = ln + 1
        while k < len(self.lines):
            raw = self.lines[k]
            if raw[:1].strip() and COMMAND.match(raw):
                return k
            k += 1
        return k

    def context(self, off):
        """(namespace, opens in force) at a text offset."""
        ln = self.line_of(off)
        ns = ""
        best = -1
        for b in self.blocks + [dict(u, end=10 ** 9) for u in self.unclosed]:
            if b["kind"] == "namespace" and b["line"] < ln < b["end"] or (b["kind"] == "namespace" and b["line"] == ln
                                                                         and False):
                if b["line"] > best:
                    best, ns = b["line"], b["full"]
        opens = []
        for o in self.opens:
            if o["kind"] != "open":
                continue
            if o["inline"]:
                if o.get("from", o["line"]) <= ln < o["until"]:
                    opens.append(o)
            elif o["line"] < ln and (o["until"] is None or ln < o["until"]):
                opens.append(o)
        return ns, opens

    def in_open_list(self, off):
        """The open/export line whose explicit name list holds this offset, if any."""
        ln = self.line_of(off)
        for o in self.opens:
            if o["line"] <= ln <= o.get("last", o["line"]) and (o["names"] is not None or o["hiding"] or o["renaming"]):
                return o
        return None


# ------------------------------------------------------------------------------------------------- resolution model

class Names:
    """What a written identifier can resolve to, by Lean's rule for global names: every enclosing namespace prefix,
    the root, and the open namespaces (an explicit list or `hiding` restricts them).  Over the known constants only
    (the dumped population and its boundary): the verification, not this model, certifies the result."""

    def __init__(self, names):
        self.public = set()
        self.private = {}            # module -> {base: full}
        for n in names:
            mod, base = unmangle(n)
            if mod is None:
                self.public.add(n)
            else:
                self.private.setdefault(mod, {})[base] = n
        self.namespaces = namespaces_of(self.public) | {ns for m in self.private.values() for ns in namespaces_of(m)}

    def has(self, n, module):
        return n in self.public or n in self.private.get(module, {})

    def full(self, n, module):
        return self.private.get(module, {}).get(n, n)

    def resolve(self, written, ns, opens, module, ns_of_open):
        w = written
        if w.startswith("_root_."):
            w = w[len("_root_."):]
            return {self.full(w, module)} if self.has(w, module) else set()
        got = set()
        p = parts(ns) if ns else []
        for i in range(len(p), 0, -1):
            c = name_join(p[:i]) + "." + w
            if self.has(c, module):
                got.add(self.full(c, module))
        if self.has(w, module):
            got.add(self.full(w, module))
        for o in opens:
            for target in ns_of_open(o):
                if o["names"] is not None and w not in o["names"]:
                    continue
                if w in o["hiding"]:
                    continue
                c = target + "." + w
                if self.has(c, module):
                    got.add(self.full(c, module))
        return got

    def resolve_ns(self, token, ns, opened=()):
        """The namespaces `token` names in an `open`/`export` line: under each enclosing namespace prefix, at the
        root, and (Lean's `resolveNamespaceUsingOpenDecls`) under each namespace already open there; `_root_.X`
        at the root only."""
        if token.startswith("_root_."):
            return [token[len("_root_."):]] if token[len("_root_."):] in self.namespaces else []
        p = parts(ns) if ns else []
        out = []
        for i in range(len(p), 0, -1):
            c = name_join(p[:i]) + "." + token
            if c in self.namespaces:
                out.append(c)
        if token in self.namespaces:
            out.append(token)
        for o in opened:
            c = o + "." + token
            if c in self.namespaces and c not in out:
                out.append(c)
        return out


# ------------------------------------------------------------------------------------------------- reference data

def read_ilean(path):
    """{constant: [(kind, line0, col0, line1, col1, container, declaring module)]} and the declaration ranges of one
    `.ilean`."""
    doc = json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    sites = {}
    for key, v in doc.get("references", {}).items():
        try:
            k = json.loads(key)
        except ValueError:
            continue
        c = (k.get("c") or {}).get("n") if isinstance(k, dict) else None
        if not c:
            continue
        m = (k.get("c") or {}).get("m")            # the module declaring the constant: one name may be in two
        d = v.get("definition")
        if d:
            sites.setdefault(c, []).append(("def", d[0], d[1], d[2], d[3], d[4] if len(d) > 4 else None, m))
        for u in v.get("usages") or ():
            sites.setdefault(c, []).append(("use", u[0], u[1], u[2], u[3], u[4] if len(u) > 4 else None, m))
    return sites, doc.get("decls", {}), doc.get("module")


# ------------------------------------------------------------------------------------------------- the tree

class TreeState:
    """A tree as tree.py sees it (`root` with its layout), its build directory and its dump."""

    def __init__(self, root=None, out=None, dump=None, repo=None, settings_path=None):
        self.root = pathlib.Path(root or tree.ROOT).resolve()
        self.out = pathlib.Path(out or tree.OUT).resolve()
        self.dump = pathlib.Path(dump or (tree.DATA / "relocate" / "dump")).resolve()
        self.repo = pathlib.Path(repo or tree.REPO).resolve()
        self.settings_path = pathlib.Path(settings_path) if settings_path else HERE / "settings.json"
        self.controls_path = HERE / "negative_controls.json" if root is None else None
        self.root_prefix = (self.root.relative_to(self.repo).as_posix() + "/") if self.root.is_relative_to(self.repo) else ""
        self.layout = tree.layout(self.root)
        self.g, self.external, _ = tree.graph(self.root)
        # compiled and read with the tree, never edited, moved or renamed: outside relocation's population
        self.fixed = {rel for rel in self.g if tree.fixed(rel, self.root)}

    def module_of(self, rel):
        return tree.module_of(rel, self.root)

    def path(self, rel):
        return (self.root / rel).resolve() if not tree.outside(rel) else (self.root / rel).resolve()

    def repo_rel(self, rel):
        return self.path(rel).relative_to(self.repo).as_posix()

    def hashes(self):
        return {rel: tree.file_sha(self.path(rel)) for rel in sorted(self.g)}

    def units(self, rows):
        out = []
        for rel in sorted(self.g):
            row = rows.get(rel)
            olean = tree.olean_of(self.root, self.out, rel)
            mod = olean.relative_to(self.out).with_suffix("").as_posix()
            u = {"id": "research:" + mod, "tier": "research", "modpath": mod, "module": self.module_of(rel),
                 "olean": str(olean), "file": self.repo_rel(rel), "state": row["state"] if row else "not built"}
            if u["state"] == "ok" and not olean.is_file():
                u["state"] = "not built"
            out.append(u)
        return out

    def importers(self):
        imp = {}
        for r, ds in self.g.items():
            for d in ds:
                imp.setdefault(d, set()).add(r)
        return imp

    def closure_up(self, rels):
        imp, seen, todo = self.importers(), set(rels), list(rels)
        while todo:
            for r in imp.get(todo.pop(), ()):
                if r not in seen:
                    seen.add(r); todo.append(r)
        return seen


_FOUNDATION_DECLS = {}


def foundation_decls():
    """Every declaration the compiled foundation's own modules make (their `.ilean` files), or None without one."""
    try:
        _, paths, foundation, _ = tree.lean_env()
    except SystemExit:
        return None
    lib = pathlib.Path(paths[0])
    key = (str(lib), foundation.get("build_id"))
    if key not in _FOUNDATION_DECLS:
        names = set()
        for p in sorted(lib.rglob("*.ilean")):
            names.update(json.loads(p.read_text(encoding="utf-8")).get("decls", {}))
        _FOUNDATION_DECLS[key] = names
    return _FOUNDATION_DECLS[key]


def lean_ready():
    import finder
    env, paths, foundation, project = finder.lean_setup()
    exe, key = finder.build_tool(env, foundation)
    return env, paths, foundation, project, exe, key


def build_and_dump(state, jobs=2, only=None, quiet=True, dump=None, setup=None):
    """Build the tree (incrementally) and dump what compiled into `dump` (reusing units whose closure is unchanged).
    Returns (rows, dump index units)."""
    import finder
    env, paths, foundation, project, exe, key = setup or lean_ready()
    rows = tree.build(state.root, state.out, jobs=jobs, only=only or (), dependents=bool(only), quiet=quiet)
    rows = tree.read_json(state.out / "STATUS.json")
    us = state.units(rows)
    denv = dict(env)
    denv["LEAN_PATH"] = os.pathsep.join([str(state.out), *paths])
    meta = {"lean": foundation["lean"], "foundation": foundation["build_id"], "foundation_kind": foundation["kind"]}
    doc, _ = finder.read_units(us, denv, exe, key, meta, dump=dump or state.dump, jobs=min(jobs, 2), say=lambda m: None)
    return rows, doc


# ------------------------------------------------------------------------------------------------- planning

class Planner:
    def __init__(self, state, spec, to_layout=None, kind=None):
        self.state, self.spec, self.to_layout = state, spec, to_layout
        self.kind = kind or ("move" if spec["modules"] or spec["module_prefixes"] or to_layout else "rename")
        self.undecided, self.notes, self.refusals = [], [], []

    # -- the inputs
    def load(self):
        st = self.state
        receipt = tree.read_json(st.out / "BUILD.json")
        self.build_rows = tree.read_json(st.out / "STATUS.json")
        if receipt.get("state") != "complete":
            raise Halt("refused", f"no complete build in {st.out}: run the build first (relocate.py dump)")
        hashes = st.hashes()
        stale = [rel for rel in st.g if (self.build_rows.get(rel) or {}).get("state") == "ok"
                 and not tree.ilean_of(st.root, st.out, rel).is_file()]
        if receipt.get("sources") != tree.digest_obj(hashes):
            raise Halt("refused", "the build is not of the present sources: rebuild before planning (relocate.py dump)")
        if stale:
            raise Halt("refused", f"{len(stale)} compiled file(s) have no Lean reference data (.ilean): rebuild them "
                       "with the present tree.py", ["  " + r for r in stale[:8]])
        index, self.units, rows = load_rows(st.dump)
        mods = {st.module_of(rel): rel for rel in st.g if rel not in st.fixed}
        self.fixed_modules = {st.module_of(rel) for rel in st.fixed}
        self.rows = [r for r in rows if r["module"] in mods]
        self.known_rows = rows
        dumped = {u.get("module") for u in self.units.values() if u.get("state") == "ok"}
        missing = [rel for rel, m in sorted((r, st.module_of(r)) for r in st.g)
                   if (self.build_rows.get(rel) or {}).get("state") == "ok" and m not in dumped]
        if missing:
            raise Halt("refused", f"{len(missing)} compiled module(s) are not in the dump {st.dump}: dump again",
                       ["  " + r for r in missing[:8]])
        self.failed = sorted(rel for rel in st.g if (self.build_rows.get(rel) or {}).get("state") != "ok")
        self.hashes = hashes
        self.receipt = receipt
        self.mods = mods
        self.facts_digest = facts_digest(self.rows)
        # the reference data of every compiled file
        self.sites = {}               # rel -> {const: [site]}
        self.decl_ranges = {}
        for rel in st.g:
            il = tree.ilean_of(st.root, st.out, rel)
            if il.is_file():
                self.sites[rel], self.decl_ranges[rel], _ = read_ilean(il)
        self.texts = {}

    def source(self, rel):
        if rel not in self.texts:
            self.texts[rel] = Source(self.state.path(rel).read_text(encoding="utf-8"))
        return self.texts[rel]

    # -- the plan
    def make(self):
        st = self.state
        t0 = time.time()
        anonymous = set()
        for rel, consts in self.sites.items():
            src = None
            for c, ss in consts.items():
                for s in ss:
                    if s[0] == "def":
                        src = src or self.source(rel)
                        a, b = src.offset(s[1], s[2]), src.offset(s[3], s[4])
                        w = src.text[a:b]
                        if w in ("instance", "deriving") or not IDENT_TOKEN.fullmatch(w or "x"):
                            anonymous.add(c)
        # derived instances have no definition site at all
        defined = {c for consts in self.sites.values() for c, ss in consts.items() if any(s[0] == "def" for s in ss)}
        for r in self.rows:
            if r["kind"] == "instance" and r["name"] not in defined:
                anonymous.add(r["name"])
        ex = Expansion(self.rows, self.spec, anonymous)
        self.ex = ex
        self.changed = ex.changed()
        self.collisions = ex.collisions()
        unknown = [k for k in self.spec["declarations"] if k not in ex.new]
        if unknown:
            self.refusals.append({"kind": "σ names declarations A does not have", "names": sorted(unknown)[:50]})
        unknown_mods = [m for m in self.spec["modules"] if m not in self.mods]
        if unknown_mods:
            self.refusals.append({"kind": "σ names modules A does not have", "names": unknown_mods})
        if self.collisions:
            self.refusals.append({"kind": "σ is not injective (collisions)", "names": [c["name"] for c in self.collisions]})
        self._ownership()
        # modules and files
        self.module_map = {}
        self.file_moves = {}
        target = self.to_layout
        for rel in sorted(st.g):
            m = st.module_of(rel)
            if rel in st.fixed:
                self.module_map[m] = m          # compiled material outside the population stays as it is
                continue
            nm = ex.module(m)
            self.module_map[m] = nm
            new_rel = self._place(rel, nm)
            if new_rel is None:
                self.refusals.append({"kind": "module not placed in the target layout", "names": [m + " -> " + nm]})
            elif new_rel != st.repo_rel(rel):
                self.file_moves[rel] = new_rel
        # a compiled file (never edited) that imports a module this batch renames
        # would be left with a stale import, built or not: refused, never silently broken
        moving = {m for m, nm in self.module_map.items() if nm != m}
        stale = []
        for d, _ in (st.layout.compiled if moving else ()):
            for p in sorted(pathlib.Path(d).rglob("*.lean")):
                for _, _, name in tree.import_spans(p.read_text(encoding="utf-8")):
                    if canon(name) in moving:
                        stale.append(f"{p.relative_to(st.repo).as_posix()} imports {canon(name)}")
        if stale:
            self.refusals.append({"kind": "a compiled file (never edited) imports a module this batch renames",
                                  "names": stale})
        dup_targets = {}
        for rel, nr in self.file_moves.items():
            dup_targets.setdefault(nr, []).append(rel)
        for nr, rels in dup_targets.items():
            if len(rels) > 1 or (st.repo / nr).exists() and nr not in {st.repo_rel(r) for r in st.g}:
                self.refusals.append({"kind": "two files, or a file and an existing path, take one path", "names": [nr] + rels})
        # the resolution model over σ(A) and the rest of the dumped population
        old_known = {r["name"] for r in self.known_rows}
        for consts in self.sites.values():          # and every constant the reference data names (Init, Mathlib, ...)
            # but an `example`'s elaboration name (`…._example`): it never enters the environment, and would keep
            # an emptied namespace alive in the model
            old_known.update(c for c in consts if parts(unmangle(c)[1])[-1:] != ["_example"])
        # and every declaration of the foundation: a namespace σ moves a file into (`Cascade.Bracket.…`) can hold
        # one that captures a name written short (`forall_iff`), though nothing in the tree names it
        found = foundation_decls()
        if found is None:
            self.notes.append("the foundation build was not found: names only it declares are not in the model")
        old_known.update(n for n in found or () if parts(unmangle(n)[1])[-1:] != ["_example"])
        mine = {r["name"] for r in self.rows}
        kept = {r["name"] for r in self.known_rows if r["module"] in self.fixed_modules}   # a fixed copy keeps its name
        new_known = {n for n in old_known if n not in mine} | kept | set(ex.new.values())
        self.old_names, self.new_names = Names(old_known), Names(new_known)
        # namespaces declared outside the dumped population (Init, Mathlib, the foundation): always seen
        self.external_ns = namespaces_of(old_known - {r["name"] for r in self.known_rows})
        # names σ introduces can capture an unchanged reference written short (`open` shadowing): every site whose
        # last component a new name ends with is checked again
        self.capture = {parts(unmangle(n)[1])[-1] for n in set(self.changed.values()) - old_known}
        # where each namespace's members go: the namespaces an `open` of it must name afterwards
        self.ns_image, self.ns_image_by = {}, {}
        for r in self.rows:
            ps, nps = parts(unmangle(r["name"])[1]), parts(unmangle(ex.new[r["name"]])[1])
            for i in range(1, len(ps)):
                suffix = ps[i:]
                img = name_join(nps[:-len(suffix)]) if len(nps) > len(suffix) and nps[-len(suffix):] == suffix else None
                self.ns_image.setdefault(name_join(ps[:i]), set()).add(img)
                self.ns_image_by.setdefault(name_join(ps[:i]), {}).setdefault(img, set()).add(r["module"])
        self.mod_rel = {st.module_of(rel): rel for rel in st.g}
        self._seen_cache = {}
        self.emptied = {F for F, img in self.ns_image.items() if F not in self.new_names.namespaces and img - {F, None}}
        self.scope_words = {parts(F)[-1] for F in self.emptied} | {parts(old)[-1] for old, _ in ex.ns_rules} | \
            {parts(old)[-1] for rules in ex.file_rules.values() for old, _ in rules}
        self.handled = {}
        self.edits = {}
        self.touched = set()
        self.root_written = {}
        for rel in sorted(st.g):
            if rel not in st.fixed:
                self._file(rel)
        self._derived_beside_root_written()
        self._aliases()
        self._unread()
        self.elapsed = round(time.time() - t0, 2)

    def _derived_beside_root_written(self):
        """A type declared by its full name from the root (`inductive _root_.N.T … deriving Repr`, written so
        because its new name is outside the namespace it is declared in): Lean declares the `deriving` instances in
        the namespace of the declaration's context, not the type's.  The expansion predicted the type's; corrected
        here, with everything generated under the instance."""
        ex = self.ex
        fixed = 0
        for r in self.rows:
            par = r.get("parent")
            if r["own"] != "generated" or par not in self.root_written or r["kind"] != "instance" or \
                    not ex.how.get(r["name"], "").startswith("auto-named instance") or unmangle(r["name"])[0]:
                continue
            was = ex.new[r["name"]]
            ctx = self.root_written[par]
            now = name_join((parts(ctx) if ctx else []) + parts(was)[-1:])
            if now == was:
                continue
            for x in self.rows:
                y = ex.new[x["name"]]
                if y == was or y.startswith(was + "."):
                    ex.new[x["name"]] = now + y[len(was):]
            ex.how[r["name"]] += "; a deriving instance of a type declared from the root"
            fixed += 1
        if fixed:
            self.changed = ex.changed()

    def _unread(self):
        """Modules of A that did not compile have no facts.  The engine may leave them out of the comparison
        (`allow_missing_facts: unread_modules`, stated in the result) only when each is declared in
        negative_controls.json (a control or history) and none imports, directly or not, a module this batch
        touches; any other unread module refuses the batch before anything is edited."""
        st = self.state
        self.engine_config = {}
        if not self.failed:
            return
        declared = set()
        path = st.controls_path
        if path and path.is_file():
            doc = json.loads(path.read_text(encoding="utf-8"))
            for e in doc.get("controls", []) + doc.get("history", []):
                f = e.get("file", "")
                declared |= {f, f[len(st.root_prefix):] if f.startswith(st.root_prefix) else f}
        touched = set(self.touched) | set(self.file_moves)
        bad = []
        for rel in self.failed:
            seen, todo = set(), list(st.g.get(rel, ()))
            while todo:
                n = todo.pop()
                if n not in seen:
                    seen.add(n); todo.extend(st.g.get(n, ()))
            hit = sorted(seen & touched)
            if rel not in declared:
                bad.append(f"{rel}: did not compile and is not declared in negative_controls.json")
            elif hit or rel in touched:
                bad.append(f"{rel}: declared, but imports {', '.join(hit[:3]) or 'itself'} which this batch touches")
        if bad:
            self.refusals.append({"kind": "unread modules the comparison cannot cover", "names": bad})
        else:
            self.engine_config = {"allow_missing_facts": ["unread_modules"]}
            self.notes.append({"what": "unread modules left out of the comparison (declared, untouched)",
                               "files": self.failed})

    def _place(self, rel, new_module):
        st = self.state
        if self.to_layout:
            base = (st.repo / self.to_layout.get("module_root", "")).resolve()
            root = (st.repo / self.to_layout["tree_root"]).resolve()
        else:
            base, root = st.layout.base, st.root
            if tree.outside(rel):
                base = st.repo
        ps = parts(new_module)
        prefix = list(root.relative_to(base).parts)
        if not self.to_layout and tree.outside(rel):
            path = base.joinpath(*ps[:-1], ps[-1] + ".lean")
            return path.relative_to(st.repo).as_posix()
        if ps[:len(prefix)] != prefix or len(ps) <= len(prefix):
            return None
        path = base.joinpath(*ps[:-1], ps[-1] + ".lean")
        return path.relative_to(st.repo).as_posix()

    def _ownership(self):
        """Ownership: an authored declaration named under a parent that moves stays with
        it or is accounted for; a retained name must not stay behind its moved parent."""
        ex = self.ex
        authored_children = {}
        names = {r["name"] for r in self.rows}
        for r in self.rows:
            if r["own"] != "authored" or r["private"]:
                continue
            ps = parts(r["name"])
            for i in range(1, len(ps)):
                p = name_join(ps[:i])
                if p in names:
                    authored_children.setdefault(p, []).append(r["name"])
        stranded = []
        for p, kids in authored_children.items():
            np_ = ex.new.get(p, p)
            if np_ == p:
                continue
            for k in kids:
                nk = ex.new.get(k, k)
                if not under(nk, np_):
                    stranded.append(f"{k} (authored) would stay as {nk} while its parent {p} becomes {np_}")
        if stranded:
            self.refusals.append({"kind": "stranded authored child", "names": stranded})

    def _aliases(self):
        """Names introduced by `export` lines after the change must not coincide with σ's image (a shadowing alias)."""
        image = set(self.changed.values())
        hits = []
        for rel in self.state.g:
            if rel in self.state.fixed:
                continue
            src = self.source(rel) if rel in self.texts or self._mentions_export(rel) else None
            if src is None:
                continue
            for o in src.opens:
                if o["kind"] != "export":
                    continue
                module = self.state.module_of(rel)
                ns_new = self.ex.namespace(o["ns"], module) if o["ns"] else ""
                for a, b, tok in o["spans"]:
                    for target in self.old_names.resolve_ns(tok, o["ns"]):
                        tnew = self.ex.namespace(target, module)
                        members = [n for n in self.new_names.public if under(n, tnew) and n != tnew
                                   and len(parts(n)) == len(parts(tnew)) + 1]
                        if o["names"] is not None:
                            members = [tnew + "." + w for w in o["names"]]
                        for mname in members:
                            alias = (ns_new + "." if ns_new else "") + parts(mname)[-1]
                            if alias in image:
                                hits.append(f"{alias}: σ's image coincides with the alias `export {tok}` makes in {rel}")
        if hits:
            self.refusals.append({"kind": "shadowing alias", "names": hits})

    def _mentions_export(self, rel):
        return "export" in self.state.path(rel).read_text(encoding="utf-8")

    # -- one file
    def _file(self, rel):
        st, ex = self.state, self.ex
        consts = self.sites.get(rel, {})
        module = st.module_of(rel)
        new_module = self.module_map[module]
        relevant = [c for c in consts if c in self.changed or parts(unmangle(c)[1])[-1] in self.capture]
        text_needed = bool(relevant) or rel in self.file_moves
        imports_change = any(self._import_target(rel, name) for _, _, name in tree.import_spans(
            st.path(rel).read_text(encoding="utf-8")))
        ns_change = self._has_scope_change(rel)
        if not (text_needed or imports_change or ns_change):
            return
        src = self.source(rel)
        edits = []
        # imports
        for a, b, name in tree.import_spans(src.text):
            new = self._import_target(rel, name)
            if new:
                edits.append((a, b, new, "import"))
        # namespace/end lines and open/export namespace tokens
        scope_changed = self._scope_edits(rel, src, edits)
        # reference sites
        check_all = scope_changed or new_module != module
        for c, ss in sorted(consts.items()):
            if c in self.ex.derived:
                continue                # Lean's own name for macro or instance machinery: no source writes it
            if c not in self.changed and not check_all and parts(unmangle(c)[1])[-1] not in self.capture:
                continue
            for s in ss:
                # the same name declared in a fixed module (a fixed copy): that constant does not change
                self._site(rel, src, c, s, module, new_module, edits,
                           fixed_copy=len(s) > 6 and s[6] in self.fixed_modules and c in self.changed)
        # docstring and comment mentions
        self._comments(rel, src, edits)
        self._unresolved_tokens(rel, src, consts, edits)
        edits = self._merge(rel, edits)
        if edits or rel in self.file_moves:
            self.edits[rel] = edits
            self.touched.add(rel)

    def _import_target(self, rel, name):
        st = self.state
        canon = join(parts(name))
        dep = None
        if canon in self.mods:
            dep = self.mods[canon]
        else:
            far = tree.outside_rel(st.root, name)
            if far:
                dep = far
            else:
                dep = tree.resolve(rel, name, set(st.g), st.root)
        if not dep or dep not in st.g:
            return None
        new = self.module_map.get(st.module_of(dep))
        return new if new and new != name else None

    def _has_scope_change(self, rel):
        """Whether the file may hold a `namespace`, `end` or `open` line σ changes: it mentions the last component of a
        namespace a rule moves or that σ empties."""
        if not self.scope_words:
            return False
        text = self.state.path(rel).read_text(encoding="utf-8")
        return bool(set(IDENT_TOKEN.findall(text)) & self.scope_words or
                    {parts(t)[-1] for t in IDENT_TOKEN.findall(text) if "." in t} & self.scope_words)

    def _open_new(self, t, module):
        """The namespaces an `open` of `t` in `module`'s file names afterwards, besides `t` itself: its new name if a
        rule moves it, else, if σ empties it, every namespace its members went to (a split)."""
        nt = self.ex.namespace(t, module)
        if nt != t:
            return [nt]
        if t in self.emptied or t in self.ns_image_by and not self._ns_visible(t, module):
            # emptied, or emptied as far as this file can see (what is left of it is in modules it does not
            # import): only where the file can see a member, since Lean knows a namespace only by the
            # declarations imported
            seen = self._seen_modules(module)
            return sorted(x for x, mods in self.ns_image_by[t].items() if x and x != t and (seen is None or mods & seen))
        return []

    def _vanished(self, t, module):
        """The namespace `t` is gone after σ and nothing takes its place: no rule renames it, no declaration is left
        under it, and its members' new names do not keep their place under any namespace (all renamed)."""
        return self.ex.namespace(t, module) == t and t not in self.new_names.namespaces and \
            t in self.ns_image_by and not self._open_new(t, module)

    def _ns_visible(self, ns, module):
        """Whether `module`'s file sees the namespace `ns` after σ: some declaration under it (by its new name) is in a
        module it imports, or in its own; a namespace no dumped module declares (Init, Mathlib, …) is taken as seen."""
        if not hasattr(self, "_ns_mods"):
            self._ns_mods = {}
            for r in self.known_rows:
                n = self.ex.new.get(r["name"], r["name"])
                ps = parts(unmangle(n)[1])
                for i in range(1, len(ps)):
                    self._ns_mods.setdefault(name_join(ps[:i]), set()).add(r["module"])
        if ns in self.external_ns:
            return True
        mods = self._ns_mods.get(ns)
        seen = self._seen_modules(module)
        return mods is None or seen is None or bool(mods & seen)

    def _seen_modules(self, module):
        """The modules `module`'s file imports, directly or not, and its own (None when the file is unknown)."""
        if module in self._seen_cache:
            return self._seen_cache[module]
        rel = self.mod_rel.get(module)
        if rel is None:
            return None
        seen, todo = {rel}, [rel]
        while todo:
            for d in self.state.g.get(todo.pop(), ()):
                if d not in seen:
                    seen.add(d)
                    todo.append(d)
        out = {self.state.module_of(r) for r in seen}
        self._seen_cache[module] = out
        return out

    def _ns_of_open(self, names, src_ns, new=False, module=None):
        """The namespaces an open line opens, as the old text resolves them; after the change, those namespaces'
        new names as well (the line is rewritten to open them)."""
        def f(o):
            out = []
            for _, _, tok in o["spans"]:
                for t in self.old_names.resolve_ns(tok, o["ns"]):
                    out.append(t)
                    if new:
                        out += self._open_new(t, module)
            return out
        return f

    def _scope_edits(self, rel, src, edits):
        """Rewrite `namespace`/`end` lines for namespaces σ moves wholesale (globally or in this file), the namespace
        tokens of `open` and `export` lines, and an open list over a namespace that splits (one line per target).
        Returns whether any scope changed."""
        ex = self.ex
        module = self.state.module_of(rel)
        changed = False
        new_full, new_rel = {}, {}
        for b in sorted(src.blocks + src.unclosed, key=lambda b: b["line"]):
            if b["kind"] != "namespace":
                continue
            full, outer = b["full"], b.get("outer")
            if outer is None:
                outer = ".".join(parts(full)[:-len(parts(b["name"]))])
            nf = ex.namespace(full, module)
            no = new_full.get(outer, ex.namespace(outer, module) if outer else "")
            new_full[full] = nf
            new_rel[(b["line"])] = b["name"]
            if nf == full and no == outer:
                continue
            if no and not under(nf, no) or nf == no:
                why = self._reopen(rel, src, b, nf, module, new_rel, edits)
                if why is None:
                    new_rel[b["line"]] = nf
                    new_rel.setdefault("reopened", set()).add(b["line"])
                    changed = True
                else:
                    self._undecided(rel, src, b["name_span"][0], b["name_span"][1], full,
                                    f"namespace {full} becomes {nf}, outside its enclosing namespace {no or '(root)'}"
                                    f" ({why})", blocking=True)
                continue
            rel_name = nf[len(no) + 1:] if no else nf
            new_rel[b["line"]] = rel_name
            if rel_name != b["name"]:
                edits.append((b["name_span"][0], b["name_span"][1], rel_name, "namespace"))
                if b.get("end_span"):
                    edits.append((b["end_span"][0], b["end_span"][1], rel_name, "end"))
                changed = True
        for o in src.opens:
            if o["names"] is not None:
                got = self._open_list(rel, src, o, module, edits)
                if got:
                    changed = True
                    continue
            if o["kind"] == "open" and o["names"] is None and not o["hiding"] and not o["renaming"]:
                gone = [(a, b) for a, b, tok in o["spans"]
                        if (lambda ts: ts and all(self._vanished(t, module) for t in ts))(
                            self.old_names.resolve_ns(tok, o["ns"], self._opened(src, o)))]
                if gone:
                    changed = True
                    if len(gone) == len(o["spans"]) and o["inline"] and o.get("from") == o.get("last", o["line"]):
                        self._undecided(rel, src, gone[0][0], gone[-1][1], "", "`open … in` a term on one line, "
                                        "whose namespaces are all gone", blocking=True)
                        continue
                    if len(gone) == len(o["spans"]):
                        # every namespace the line opens is gone (its members renamed, none left): the line goes
                        a0 = src.starts[o["line"]]
                        last = o.get("last", o["line"])
                        b0 = src.starts[last + 1] if last + 1 < len(src.starts) else len(src.text)
                        edits.append((a0, b0, "", "open (its namespaces are gone)"))
                        self.handled.setdefault(rel, []).append((a0, b0))
                        continue
                    for a, b in gone:
                        a1 = a
                        while a1 > 0 and src.text[a1 - 1] in " \t":
                            a1 -= 1
                        edits.append((a1, b, "", "open (its namespace is gone)"))
            for a, b, tok in o["spans"]:
                targets = self.old_names.resolve_ns(tok, o["ns"], self._opened(src, o))
                if targets and all(self._vanished(t, module) for t in targets) and o["kind"] == "open" and \
                        o["names"] is None and not o["hiding"] and not o["renaming"]:
                    continue
                new_for = {t: self._open_new(t, module) for t in targets}
                if not any(new_for.values()):
                    if o["ns"] and ex.namespace(o["ns"], module) != o["ns"]:
                        changed = True          # its context moved: the references below are rechecked
                    if self._open_recheck(rel, src, o, a, b, tok, module, edits):
                        changed = True
                    continue
                changed = True
                nctx = ex.namespace(o["ns"], module) if o["ns"] else ""
                opened_new = self._opened_new(src, o, module)
                forms = [self._ns_form(nt, nctx, opened_new, o["names"] is not None)
                         for nt in sorted({x for v in new_for.values() for x in v})]
                if any(t in self.new_names.namespaces and self._ns_visible(t, module) for t in targets) and \
                        o["names"] is None:
                    forms = [tok] + forms     # the old namespace still has members (outside σ): keep it open
                if o["names"] is not None and len(forms) > 1:
                    self._undecided(rel, src, a, b, tok, "an explicit open list over a namespace that splits",
                                    blocking=True)
                    continue
                edits.append((a, b, " ".join(forms), "open"))
        return changed

    @staticmethod
    def _open_effect(names, tok, ctx, opened):
        """What `open tok` opens in `ctx`: Lean takes the innermost scope match and every match under an open
        namespace."""
        got = names.resolve_ns(tok, ctx)
        out = got[:1]
        for o in opened:
            c = o + "." + tok
            if c in names.namespaces and c not in out:
                out.append(c)
        return set(out)

    def _open_recheck(self, rel, src, o, a, b, tok, module, edits):
        """An open token whose own targets σ leaves alone, in a namespace σ moves: in the new context the token
        may name another namespace (`open Form` inside `Cascade.Form.…` finds `Cascade.Form` first).  Write it so
        that it opens what it opened before."""
        if tok.startswith("_root_."):
            return False
        was = self._open_effect(self.old_names, tok, o["ns"], self._opened(src, o))
        if not was or was & self.emptied or any(not self._ns_visible(t, module) for t in was):
            return False
        nctx = self.ex.namespace(o["ns"], module) if o["ns"] else ""
        opened_new = self._opened_new(src, o, module)
        if self._open_effect(self.new_names, tok, nctx, opened_new) == was:
            return False
        forms = []
        for nt in sorted(was):
            f = self._ns_form(nt, nctx, opened_new, o["names"] is not None)
            if self._open_effect(self.new_names, f, nctx, opened_new) != {nt}:
                f = "_root_." + nt
            forms.append(f)
        if o["names"] is not None and len(forms) > 1:
            self._undecided(rel, src, a, b, tok, "an explicit open list whose namespace now resolves otherwise",
                            blocking=True)
            return False
        edits.append((a, b, " ".join(forms), "open"))
        return True

    SCOPE_REPLAY = re.compile(r"^(?:universe|set_option)\b")
    SCOPE_OTHER = re.compile(r"^(?:include|omit|export|local|scoped|attribute|notation|infix|infixl|infixr|"
                             r"prefix|postfix|macro|syntax)\b")

    def _reopen(self, rel, src, b, nf, module, new_rel, edits):
        """A namespace σ sends outside the namespace that encloses it in the file: close the enclosing namespaces
        and sections before it and reopen them after it, `namespace NF` … `end NF` between.  The lines in force at
        each enclosing level are repeated, inside NF and where the levels are reopened: `open` by the full new
        names of what it opened (an explicit list grouped by where its names went), `variable` with each name
        written as it resolves in the context it is repeated in, `universe` and `set_option` as written; a
        section is reopened as it was opened (`noncomputable section`).  None when done, else why not."""
        if not b.get("end_span") or b.get("end") is None:
            return "it is not closed"
        allb = src.blocks + [dict(u, end=None) for u in src.unclosed]
        enc = sorted((e for e in allb if e["line"] < b["line"] and (e.get("end") is None or e["end"] > b["end"])),
                     key=lambda e: e["line"])
        if not enc:
            return "nothing encloses it"
        if any(e["line"] in new_rel.get("reopened", ()) for e in enc):
            return "an enclosing namespace is itself reopened"
        if any(e["kind"] == "section" and e.get("end") is None for e in enc):
            return "an unclosed section encloses it"
        new_module = self.module_map.get(module, module)
        closed = [c for c in allb if c["line"] > enc[0]["line"] and c.get("end") is not None and c["end"] < b["line"]]
        opens_at = {o["line"]: o for o in src.opens}
        skip = set()
        for o in src.opens:
            skip.update(range(o["line"] + 1, o.get("last", o["line"]) + 1))
        items = []                  # (level, kind, payload)
        ln = enc[0]["line"] + 1
        while ln < b["line"]:
            level = max(i for i, e in enumerate(enc) if e["line"] < ln)
            if ln in skip or any(c["line"] <= ln <= c["end"] for c in closed) or any(e["line"] == ln for e in enc):
                ln += 1
                continue
            raw = src.lines[ln]
            t = raw.strip()
            if not t or raw[:1].isspace():
                ln += 1
                continue
            if ln in opens_at:
                o = opens_at[ln]
                if not o["inline"]:
                    if o["kind"] != "open" or o["hiding"] or o["renaming"]:
                        return "an export, or an open with hiding or renaming, in force"
                    if self._open_replay(src, o, module) is None:
                        return f"an open line the model cannot repeat in force (line {ln + 1})"
                    items.append((level, "open", o))
            elif t.startswith("variable") and re.match(r"variable\b", t):
                stop = ln + 1                   # its continuation lines: indented code, up to a blank or a command
                while stop < len(src.lines) and src.lines[stop].strip() and src.lines[stop][:1].isspace():
                    stop += 1
                items.append((level, "variable", (src.starts[ln], src.starts[stop] if stop < len(src.starts)
                                                  else len(src.text), src.context(src.starts[ln])[1])))
                ln = stop
                continue
            elif self.SCOPE_REPLAY.match(t):
                if not re.search(r"\sin(\s|$)", t):
                    items.append((level, "text", t))
            elif self.SCOPE_OTHER.match(t):
                return f"`{t.split()[0]}` in force at the enclosing level"
            ln += 1

        def render(level_ctx):
            out = {}
            for level, kind, payload in items:
                if kind == "text":
                    out.setdefault(level, []).append(payload)
                    continue
                if kind == "open":
                    out.setdefault(level, []).extend(self._open_replay(src, payload, module, level_ctx(level)))
                    continue
                txt = self._variable_text(rel, src, payload, level_ctx(level), module, new_module)
                if txt is None:
                    return None
                out.setdefault(level, []).append(txt)
            return out

        nfw = join(parts(nf))
        inside = render(lambda level: nf)
        outside = render(lambda level: self.ex.namespace(enc[level]["full"], module) if enc[level]["full"] else "")
        if inside is None or outside is None:
            return "a `variable` line whose names the model cannot write in the new context"
        heads = [("namespace " + new_rel.get(e["line"], e["name"])) if e["kind"] == "namespace"
                 else src.lines[e["line"]].strip() for e in enc]
        ends = [("end " + new_rel.get(e["line"], e["name"])) if e["kind"] == "namespace"
                else ("end " + e["name"] if e["name"] else "end") for e in enc]
        sections = [i for i, e in enumerate(enc) if e["kind"] == "section"]
        open_nf = [f"namespace {nfw}"]
        for i in range(len(enc)):
            if i in sections:
                open_nf.append(heads[i])
            open_nf += inside.get(i, [])
        close_nf = [ends[i] for i in reversed(sections)] + [f"end {nfw}"]
        reopen = []
        for i in range(len(enc)):
            reopen.append(heads[i])
            reopen += outside.get(i, [])
        ns_line, end_line = src.line_of(b["name_span"][0]), b["end"]
        ns_kw = src.starts[ns_line] + (len(src.lines[ns_line]) - len(src.lines[ns_line].lstrip()))
        end_kw = src.starts[end_line] + (len(src.lines[end_line]) - len(src.lines[end_line].lstrip()))
        if not src.text[ns_kw:].startswith("namespace") or not src.text[end_kw:].startswith("end"):
            return "its namespace or end line is not plain"
        edits.append((ns_kw, b["name_span"][1], "\n".join(list(reversed(ends)) + open_nf),
                      "namespace (reopened outside)"))
        edits.append((end_kw, b["end_span"][1], "\n".join(close_nf + reopen), "end (reopened outside)"))
        return None

    def _open_replay(self, src, o, module, ctx=None):
        """An `open` line in force, as lines that open the same things by their full new names, or None.  In `ctx`,
        a full name a namespace prefix would capture (`Form` inside `Cascade.Form.…`) is written from the root."""
        def absn(x):
            got = self.new_names.resolve_ns(x, ctx) if ctx is not None else [x]
            return join(parts(x)) if not got or got[0] == x else "_root_." + join(parts(x))
        targets = []
        for _, _, tok in o["spans"]:
            got = self.old_names.resolve_ns(tok, o["ns"], self._opened(src, o))
            if not got:
                return None
            for t0 in got:
                if self._vanished(t0, module):
                    continue
                nt = self._open_new(t0, module) or [t0]
                if t0 in self.new_names.namespaces and t0 not in nt and self._ns_visible(t0, module):
                    nt = [t0] + nt
                targets += [x for x in nt if x not in targets]
        kw = "open scoped " if o["scoped"] else "open "
        if o["names"] is None:
            return [kw + " ".join(absn(x) for x in targets)] if targets else []
        if len(o["spans"]) != 1:
            return None
        t = (self.old_names.resolve_ns(o["spans"][0][2], o["ns"], self._opened(src, o)) or [None])[0]
        groups, order = {}, []
        for w in o["names"]:
            c = name_join(parts(t) + parts(w))
            if c in self.changed and not unmangle(c)[0]:
                n = parts(self.changed[c])
                ns_new, last = name_join(n[:-len(parts(w))]), join(n[-len(parts(w)):])
            elif c in self.old_names.public:
                ns_new, last = self.ex.namespace(t, module), w
            else:
                return None
            if ns_new not in groups:
                order.append(ns_new)
            groups.setdefault(ns_new, []).append(last)
        return [f"{kw}{absn(ns)} ({' '.join(groups[ns])})" for ns in order]

    def _variable_text(self, rel, src, span, ctx, module, new_module):
        """A `variable` command's text with each name it writes as that name resolves in the context `ctx` (σ's
        image of the constant it named), or None when a name cannot be placed."""
        a0, b0, opens = span
        text = src.text[a0:b0].rstrip()
        reps = []
        for c, ss in self.sites.get(rel, {}).items():
            for s in ss:
                a, b = src.offset(s[1], s[2]), src.offset(s[3], s[4])
                if not (a0 <= a < a0 + len(text)) or s[0] != "use":
                    continue
                w = src.text[a:b]
                if w[:1] == "@":
                    a, w = a + 1, w[1:]
                if not IDENT_TOKEN.fullmatch(w):
                    continue
                target = self.ex.new.get(c, c)
                got = self.new_names.resolve(w, ctx, opens, new_module,
                                             self._ns_of_open(self.new_names, ctx, True, module))
                if got == {target}:
                    continue
                reps.append((a - a0, b - a0 if b - a0 <= len(text) else len(text),
                             self._form(target, ctx, opens, new_module, set(), w, module)))
        for a, b, nw in sorted(reps, reverse=True):
            text = text[:a] + nw + text[b:]
        return text

    def _open_list(self, rel, src, o, module, edits):
        """`open F (a b c)` (or `export`) where σ sends the listed names to more than one namespace, or renames one:
        one line per namespace they go to, each naming its members, from the names the list resolves to.  Returns
        whether the line was rewritten; None leaves it to the token rules (which refuse what they cannot do)."""
        if len(o["spans"]) != 1 or o["hiding"] or o["renaming"] or o["scoped"]:
            return None
        a0, b0, tok = o["spans"][0]
        targets = self.old_names.resolve_ns(tok, o["ns"], self._opened(src, o))
        if len(targets) != 1:
            return None
        t = targets[0]
        groups, order = {}, []
        for w in o["names"]:
            c = name_join(parts(t) + parts(w))
            if c in self.changed and not unmangle(c)[0]:
                n = parts(self.changed[c])
                ns_new, last = name_join(n[:-len(parts(w))]), join(n[-len(parts(w)):])
            elif c in self.old_names.public:
                if self.ex.namespace(t, module) != t:
                    return None             # a member σ leaves while its namespace moves: the token rules decide
                ns_new, last = t, w
            else:
                return None
            if ns_new not in groups:
                order.append(ns_new)
            groups.setdefault(ns_new, []).append(last)
        if order == [t] and groups[t] == list(o["names"]):
            return None
        line = src.lines[o["line"]]
        start = src.starts[o["line"]] + (len(line) - len(line.lstrip()))
        last = o.get("last", o["line"])
        close = src.code.find(")", b0, src.starts[last + 1] if last + 1 < len(src.starts) else len(src.code))
        if not src.text[start:].startswith(o["kind"]) or close < 0:
            self._undecided(rel, src, a0, b0, tok, "an open list over a namespace σ splits, not on one line",
                            blocking=True)
            return True
        nctx = self.ex.namespace(o["ns"], module) if o["ns"] else ""
        indent = line[:len(line) - len(line.lstrip())]
        sep = (" in\n" if o["inline"] else "\n") + indent
        opened_new = self._opened_new(src, o, module)
        text = sep.join(f"{o['kind']} {tok if ns == t else self._ns_form(ns, nctx, opened_new, True)} "
                        f"({' '.join(groups[ns])})"
                        for ns in order)
        edits.append((start, close + 1, text, "open list"))
        self.handled.setdefault(rel, []).append((start, close + 1))
        return True

    def _opened(self, src, o):
        """The namespaces open where the open/export line `o` stands (by the lines before it), as the old text
        resolves them."""
        out = []
        for p in src.context(src.starts[o["line"]])[1]:
            # only a plain `open X` opens X for namespace resolution (Lean's `OpenDecl.simple ns []`); not
            # `open X (a)`, `open X hiding a`, `open X renaming …`, nor `export`
            if p is not o and p["line"] < o["line"] and p["kind"] == "open" and p["names"] is None \
                    and not p["renaming"] and not p["hiding"]:
                for _, _, tok in p["spans"]:
                    out += self.old_names.resolve_ns(tok, p["ns"])
        return out

    def _ns_form(self, nt, ctx, opened=(), explicit=False):
        """The shortest way to write the namespace `nt` in an open line in `ctx`, with `opened` (new names) already
        open there.  Lean takes the innermost scope match and every open namespace's match: with an explicit
        list, two of these (even the same namespace twice) make the names ambiguous."""
        ps = parts(nt)
        for i in range(len(ps) - 1, -1, -1):
            cand = join(ps[i:])
            got = self.new_names.resolve_ns(cand, ctx)
            via = [o + "." + cand for o in opened if o + "." + cand in self.new_names.namespaces]
            hits = got[:1] + via
            if got[:1] == [nt] and len(set(got)) == 1 and set(hits) == {nt} and (not explicit or len(hits) == 1):
                return cand
            if not got and via and set(via) == {nt} and (not explicit or len(via) == 1):
                return cand
        return nt

    def _opened_new(self, src, o, module):
        """The namespaces open where `o` stands, by their new names."""
        out = []
        for t in self._opened(src, o):
            for x in (self._open_new(t, module) or [t]):
                if x not in out:
                    out.append(x)
        return out

    def _undecided(self, rel, src, a, b, const, why, blocking=True):
        ln = src.line_of(a)
        self.undecided.append({"file": self.state.repo_rel(rel), "line": ln + 1, "text": src.text[a:b],
                               "constant": const, "why": why, "blocking": blocking})

    def _site(self, rel, src, c, s, module, new_module, edits, fixed_copy=False):
        kind, l0, c0, l1, c1, container = s[:6]
        a, b = src.offset(l0, c0), src.offset(l1, c1)
        w = src.text[a:b]
        changed = c in self.changed and not fixed_copy
        target = c if fixed_copy else self.ex.new.get(c, c)
        if any(x <= a < y for x, y in self.handled.get(rel, ())):
            return                      # inside an open/export line rewritten whole
        if not w or src.code[a:b] != w:
            if changed:
                self._undecided(rel, src, a, b, c, "the site is not plain source text", blocking=True)
            return
        if w[:1] in ".@" and IDENT_TOKEN.fullmatch(w[1:]) and kind == "use":
            a, w = a + 1, w[1:]               # `.ask`, `@foo`: the range includes the dot or the `@`
        if not IDENT_TOKEN.fullmatch(w) and kind == "use":
            # a range wider than a name: an argument of a macro (`(@foo)`), or notation, or an instance found by
            # synthesis (`inferInstanceAs (DecidableEq V)`).  The name is edited where it is written, and only there;
            # where no token of the range writes it, nothing here names it.
            tail = parts(unmangle(c)[1])
            hits = [m for m in IDENT_TOKEN.finditer(w)
                    if (m.start() == 0 or w[m.start() - 1] != ".") and len(parts(m.group(0))) <= len(tail)
                    and parts(m.group(0)) == tail[len(tail) - len(parts(m.group(0))):]]
            if not hits:
                return
            if len(hits) > 1:
                if changed:
                    self._undecided(rel, src, a, b, c, "the site is notation or syntax that writes the name more "
                                    "than once", blocking=True)
                return
            a, b, w = a + hits[0].start(), a + hits[0].end(), hits[0].group(0)
        if not IDENT_TOKEN.fullmatch(w):
            return
        new_ns, opens = self._new_context(src, a, module)
        if kind == "def":
            self._def_site(rel, src, a, b, w, c, target, container, new_ns, edits)
            return
        # an `open X (f)` / `export X (f)` list, `hiding`, `renaming`: relative to the line's namespace
        o = src.in_open_list(a)
        if o is not None:
            tgt_ns = [self.ex.namespace(t, module) for _, _, tok in o["spans"] for t in self.old_names.resolve_ns(tok, o["ns"], self._opened(src, o))]
            for t in tgt_ns:
                if under(target, t) and len(parts(target)) == len(parts(t)) + len(parts(w)):
                    nw = join(parts(target)[len(parts(t)):])          # `Run.cons` in `open H (Run Run.cons)`
                    if nw != w:
                        edits.append((a, b, nw, "open list"))
                    return
            if changed or tgt_ns:
                self._undecided(rel, src, a, b, c, f"named in an open/export list, but {target} is not in the "
                                "namespace that line opens", blocking=True)
            return
        ps_c = parts(unmangle(c)[1])
        prev = src.code[:a].rstrip().rstrip("@").rstrip()[-1:]          # `| @exc n …`: an alternative too
        if prev == "|" and re.search(r"\{[^{}|]*\|\s*@?\s*$", src.code[max(0, a - 300):a]):
            prev = ""                   # `{d | Reach …}`: set-builder notation, not an alternative
        local_field = container and unmangle(container)[1] == name_join(ps_c[:-1])
        line_end = src.code.find("\n", b)
        rest = src.code[b:line_end if line_end >= 0 else len(src.code)]
        nxt = src.code[line_end + 1:line_end + 200].lstrip()[:1] if line_end >= 0 else ""
        lead0 = src.code[src.starts[src.line_of(a)]:a]
        # a field of a structure instance written in a `where` block: first on its line, after a line that does not
        # end in an operator, followed by binders and `:=`, or by alternatives on the next lines (`read\n  | …`)
        where_field = not lead0.strip() and src.code[:a].rstrip()[-1:] not in tuple("=∧∨+-*/→↔<>≤≥(:|&∘•×⊆⊂∈∪∩") \
            and (re.match(r"[^:=()]*:=", rest) is not None or not rest.strip() and nxt == "|")
        if len(parts(w)) == 1 and w == ps_c[-1] and (prev == "|" or local_field or where_field):
            # an alternative name (`induction … with | stop`, a match arm) or a field named inside its own
            # structure: written by its last component, whatever the namespace
            nt = parts(unmangle(target)[1])
            if nt[-1] != w:
                if prev == "|" and name_join(nt[:-1]) == unmangle(self.ex.new.get(name_join(ps_c[:-1]), name_join(ps_c[:-1])))[1]:
                    edits.append((a, b, join(nt[-1:]), "alternative"))
                else:
                    self._undecided(rel, src, a, b, c, "an alternative or local field name whose last component "
                                    "changes", blocking=True)
            return
        before = src.text[a - 1] if a > 0 else ""
        after = src.code[b:b + 4].lstrip()
        lead = src.code[src.starts[src.line_of(a)]:a]
        # a structure-instance field: `{ f := …`, `, f := …`, `{ s with f := …`, or first on its line (`where`); not
        # a name in a type or a term before the `:=` of a definition (`def f : Flags := …`, `Set C := …`)
        field_position = re.search(r"(?:[{,]|\bwith)\s*$", lead) is not None or \
            not lead.strip() and src.code[:a].rstrip()[-1:] not in tuple("=∧∨+-*/→↔<>≤≥(:|&∘•×⊆⊂∈∪∩")
        if before == "." or after.startswith(":=") and len(parts(w)) == 1 and field_position:
            # generalized field notation, a leading dot, or a structure-instance field (one component; a dotted
            # name before `:=` ends a declaration's type): resolved by the type
            ps, ws = parts(c), parts(w)
            tp = name_join(ps[:-len(ws)]) if len(ps) > len(ws) else ""
            new_tp = self.ex.new.get(tp, self.ex.namespace(tp, module) if tp else tp)
            if tp and under(target, new_tp) and len(parts(target)) - len(parts(new_tp)) == len(ws):
                nw = join(parts(target)[len(parts(new_tp)):])
                if nw != w:
                    edits.append((a, b, nw, "field"))
                return
            if changed or new_tp != tp:
                self._undecided(rel, src, a, b, c, f"dot notation or a field name: {target} is no longer in the "
                                f"namespace of its type ({new_tp or tp})", blocking=True)
            return
        locals_ = self._locals(rel, src, container)
        old_ns = src.context(a)[0]
        got = self.new_names.resolve(w, new_ns, opens, new_module, self._ns_of_open(self.new_names, new_ns, True, module))
        if got == {target} and parts(w)[0] not in locals_:
            return
        was = self.old_names.resolve(w, old_ns, opens, module, self._ns_of_open(self.old_names, old_ns))
        if not was and c not in self.changed and not got:
            return              # the model cannot see how this resolves (an alias, a local, notation): unchanged
        if was and c not in self.changed and {self.ex.new.get(x, x) for x in was} == got:
            return              # the model resolves it as before (ambiguous, a field in `where`, a binder): unchanged
        form = self._form(target, new_ns, opens, new_module, locals_, w, module)
        edits.append((a, b, form, "reference"))

    def _form(self, target, ns, opens, module, locals_, written, old_module=None):
        base = unmangle(target)[1]
        ps = parts(base)
        least = 1 if len(parts(written)) == 1 else min(len(parts(written)), len(ps))
        for i in range(len(ps) - least, -1, -1):
            cand = join(ps[i:])
            if parts(cand)[0] in locals_ or parts(cand)[0] in KEYWORDS:
                continue
            got = self.new_names.resolve(cand, ns, opens, module,
                                         self._ns_of_open(self.new_names, ns, True, old_module))
            if got == {target}:
                return cand
        return "_root_." + join(ps)

    def _def_site(self, rel, src, a, b, w, c, target, container, new_ns, edits):
        if w in KEYWORDS:
            return                      # an anonymous declaration (`instance : …`): its name is Lean's, predicted
        if c not in self.changed and not new_ns != self._old_ns(src, a):
            return
        if container and container != c:
            # a field or constructor, declared inside its parent: relative to the parent's new name
            pnew = self.ex.new.get(container, container)
            pb, tb = unmangle(pnew)[1], unmangle(target)[1]
            if under(tb, pb) and len(parts(tb)) - len(parts(pb)) == len(parts(w)):
                nw = join(parts(tb)[len(parts(pb)):])
                if nw != w:
                    edits.append((a, b, nw, "declaration"))
                return
            self._undecided(rel, src, a, b, c, f"a field or constructor of {container} would leave it ({target})",
                            blocking=True)
            return
        tb = unmangle(target)[1]
        if w.startswith("_root_."):
            nw = "_root_." + tb
        elif new_ns and under(tb, new_ns) and tb != new_ns:
            nw = tb[len(new_ns) + 1:]
        elif not new_ns:
            nw = tb
        else:
            nw = "_root_." + tb
        if nw.startswith("_root_."):
            self.root_written[c] = new_ns      # Lean declares its `deriving` instances in `new_ns` itself
        if nw != w:
            edits.append((a, b, nw, "declaration"))

    def _old_ns(self, src, off):
        return src.context(off)[0]

    def _new_context(self, src, off, module=None):
        ns, opens = src.context(off)
        return (self.ex.namespace(ns, module) if ns else ""), opens

    def _locals(self, rel, src, container):
        """Identifiers in the enclosing declaration that are not global references: possible local names."""
        rng = self.decl_ranges.get(rel, {}).get(container) if container else None
        if not rng:
            return set()
        a, b = src.offset(rng[0], rng[1]), src.offset(rng[2], rng[3])
        covered = set()
        for c, ss in self.sites.get(rel, {}).items():
            for s in ss:
                covered.add(src.offset(s[1], s[2]))
        out = set()
        for m in IDENT_TOKEN.finditer(src.code, a, b):
            if m.start() not in covered and (m.start() == 0 or src.code[m.start() - 1] != "."):
                out.add(parts(m.group(0))[0])
        return out

    def _comments(self, rel, src, edits):
        """Backticked names in comments and docstrings: rewritten where they name a changed constant in full;
        other mentions of an old full name are reported."""
        for m in re.finditer(r"`([^`\n]+)`", src.text):
            a = m.start(1)
            if src.code[a:m.end(1)] == m.group(1):
                continue                                    # code, not a comment
            nm = m.group(1).strip()
            if nm in self.changed and not unmangle(nm)[0]:
                edits.append((a, m.end(1), self.changed[nm], "docstring"))
        if getattr(self, "_mentionable", None) is None:
            self._mentionable = {old for old in self.changed if not unmangle(old)[0] and len(parts(old)) >= 2}
        for m in IDENT_TOKEN.finditer(src.text):
            tok = m.group(0)
            if "." not in tok:
                continue
            for k in [0] + [i + 1 for i, ch in enumerate(tok) if ch == "."]:
                old = tok[k:]
                if "." not in old or old not in self._mentionable:
                    continue
                a = m.start() + k
                if src.code[a:m.end()] != old and src.text[a - 1:a] != "`":
                    self.notes.append({"file": self.state.repo_rel(rel), "line": src.line_of(a) + 1,
                                       "mention": old, "what": "comment or string mention, left as written"})

    def _unresolved_tokens(self, rel, src, consts, edits):
        """Code tokens that may name a changed constant but have no reference data: name literals, quotations,
        macro bodies, arguments of commands that read a name.  Resolved by the model where they stand (a macro body
        is resolved where it is defined): a token that names no changed constant there is not one; a changed
        constant's full name is rewritten to its new full name (a name literal must name σ of what it named); any
        other is listed, and stops the batch."""
        covered = set()
        for c, ss in consts.items():
            for s in ss:
                covered.add(src.offset(s[1], s[2]))
        suffixes = {}
        for old in self.changed:
            if old in self.ex.derived or unmangle(old)[1] == unmangle(self.ex.new.get(old, old))[1]:
                continue                # a private name whose module alone moves: written by its base, unchanged
            ps = parts(unmangle(old)[1])
            for i in range(len(ps)):
                suffixes.setdefault(join(ps[i:]), set()).add(old)
                suffixes.setdefault(name_join(ps[i:]), set()).add(old)
        module = self.state.module_of(rel)

        def named(tok, off):
            """The changed constants `tok` names at `off`, and whether it is one's full public name."""
            if tok in self.changed and unmangle(tok)[0] is None and tok in suffixes.get(tok, ()):
                return [tok], True
            ns, opens = src.context(off)
            was = self.old_names.resolve(tok, ns, opens, module, self._ns_of_open(self.old_names, ns))
            return sorted(x for x in was if x in suffixes[tok]), False

        new_module = self.module_map.get(module, module)

        def decide(m0, m1, tok, why, quoted=False):
            hits, full = named(tok, m0)
            if not hits:
                return
            ns, opens = src.context(m0)
            nns = self.ex.namespace(ns, module) if ns else ""
            got = self.new_names.resolve(tok, nns, opens, new_module, self._ns_of_open(self.new_names, nns, True, module))
            if len(hits) == 1 and got == {self.ex.new.get(hits[0], hits[0])}:
                return                  # written as before, it names σ of what it named where it stands
            if full and not quoted:
                edits.append((m0, m1, join(parts(self.changed[tok])), "unreferenced full name"))
                return
            if quoted:
                why += " (rewriting it would change the quotation's text)"
            self._undecided(rel, src, m0, m1, hits[0], why, blocking=True)

        for m in re.finditer(r"``?(" + IDENT_TOKEN.pattern + ")", src.code):
            tok = m.group(1)
            if tok in suffixes:
                double = src.code[m.start():m.start() + 2] == "``"
                if double and m.start(1) in covered:
                    continue
                if not double:
                    # a single-quoted name literal is not resolved: it names a constant only when written in full
                    if tok in self.changed and unmangle(tok)[0] is None and tok in suffixes[tok]:
                        edits.append((m.start(1), m.end(1), join(parts(self.changed[tok])), "name literal"))
                    continue
                decide(m.start(1), m.end(1), tok, "a name literal (resolved by no reference data)")
        for m in IDENT_TOKEN.finditer(src.code):
            tok = m.group(0)
            if m.start() in covered or tok not in suffixes:
                continue
            if src.code[m.start() - 1:m.start()] in ("`", "."):
                continue                # a name literal (above), or a field after a term
            ln = src.line_of(m.start())
            if ln in src.macro_lines:
                decide(m.start(), m.end(), tok, "inside a macro, notation or syntax command without reference data",
                       quoted=True)
            elif len(parts(tok)) >= 2:
                if any(src.offset(s[1], s[2]) <= m.start() < src.offset(s[3], s[4]) for ss in consts.values() for s in ss):
                    continue
                if any(o["line"] <= ln <= o.get("last", o["line"]) for o in src.opens) or \
                        any(b["line"] == ln or b["end"] == ln for b in src.blocks):
                    continue
                decide(m.start(), m.end(), tok, "a qualified name with no reference data at this position")

    def _merge(self, rel, edits):
        edits = sorted(set(edits))
        out = []
        for e in edits:
            if out and e[0] < out[-1][1]:
                if (e[0], e[1]) == (out[-1][0], out[-1][1]) and e[2] == out[-1][2]:
                    continue
                self.undecided.append({"file": self.state.repo_rel(rel), "line": self.source(rel).line_of(e[0]) + 1,
                                       "text": self.source(rel).text[e[0]:e[1]], "constant": None,
                                       "why": f"two edits overlap ({out[-1][3]} and {e[3]})", "blocking": True})
                continue
            out.append(e)
        return out

    # -- the document
    def document(self):
        st = self.state
        blocking = [u for u in self.undecided if u["blocking"]]
        sigma = self.sigma_entry()
        doc = {"schema": PLAN_SCHEMA, "kind": self.kind, "spec": self.spec, "to_layout": self.to_layout,
               "spec_digest": spec_digest(self.spec, self.to_layout),
               "bound_to": {"sources": tree.digest_obj(self.hashes), "build": self.receipt.get("rows"),
                            "facts_digest": self.facts_digest, "tools": tool_digests(),
                            "layout": st.layout.describe()},
               "grants_authority": False,
               "authority_note": "A plan records an intention. Applying it needs the authority of the commission "
                                 "that owns the sources (relocate.py apply --commission); this document confers none.",
               "expansion": {"declarations": len(self.rows), "changed": len(self.changed),
                             "by_rule": _count(self.ex.how[n].split(";")[0].split(" ")[0] for n in self.changed),
                             "generated": sum(1 for r in self.rows if r["name"] in self.changed and r["own"] == "generated"),
                             "private": sum(1 for r in self.rows if r["name"] in self.changed and r["private"]),
                             "predicted": sorted(n for n in self.changed if "predicted" in self.ex.how[n])},
               "sigma": sigma, "collisions": self.collisions, "refusals": self.refusals,
               "undecided": self.undecided, "notes": self.notes[:200], "notes_total": len(self.notes),
               "files": {st.repo_rel(rel): {"edits": [{"at": [self.source(rel).line_of(e[0]) + 1],
                                                       "old": self.source(rel).text[e[0]:e[1]], "new": e[2], "what": e[3]}
                                                      for e in self.edits.get(rel, [])],
                                             "move_to": self.file_moves.get(rel)}
                         for rel in sorted(self.touched)},
               "unbuilt": self.failed, "elapsed": self.elapsed}
        doc["verdict"] = "refused" if (self.refusals or blocking) else ("clean" if not self.touched else "actionable")
        doc["reasons"] = ([f"{r['kind']}: " + ", ".join(map(str, r["names"][:4])) for r in self.refusals] +
                          ([f"{len(blocking)} site(s) the reference data cannot decide"] if blocking else []) or
                          ([f"{len(self.changed)} declaration(s) renamed, {len(self.touched)} file(s) edited, "
                            f"{len(self.file_moves)} moved"] if self.touched else ["σ changes nothing here"]))
        doc["id"] = tree.digest_obj({k: v for k, v in doc.items() if k not in ("elapsed",)})[:16]
        return doc

    def sigma_entry(self):
        """σ at declaration level, as the engine reads it: every changed declaration with its old and new module,
        and the module map."""
        decls = []
        for r in self.rows:
            new = self.ex.new[r["name"]]
            nm = self.module_map.get(r["module"], r["module"]) if hasattr(self, "module_map") else r["module"]
            if new != r["name"] or nm != r["module"]:
                # the engine maps a private name by its base, in its module, and mangles it with the new module
                decls.append({"old": unmangle(r["name"])[1], "new": unmangle(new)[1], "old_module": r["module"],
                              "new_module": nm})
        mods = {m: n for m, n in getattr(self, "module_map", {}).items() if m != n}
        return {"declarations": decls, "modules": mods}


def _count(items):
    out = {}
    for x in items:
        out[x] = out.get(x, 0) + 1
    return out


def plan(state, spec, to_layout=None, kind=None):
    p = Planner(state, spec, to_layout, kind)
    p.load()
    p.make()
    return p, p.document()


# ------------------------------------------------------------------------------------------------- applying

def write_edits(state, planner):
    """Apply the plan's edits and file moves.  Returns the snapshot needed to restore every byte."""
    snap = {}
    for rel in sorted(state.g):                 # every tree file, so the restoration is exact whatever changed
        path = state.path(rel)
        snap[str(path)] = path.read_bytes()
    created = []
    texts = {}
    for rel in planner.touched:
        src = planner.source(rel)
        t = src.text
        for a, b, new, _ in sorted(planner.edits.get(rel, []), reverse=True):
            t = t[:a] + new + t[b:]
        texts[rel] = t
    for rel in planner.touched:
        path = state.path(rel)
        dest = state.repo / planner.file_moves[rel] if rel in planner.file_moves else path
        if rel in planner.file_moves:
            path.unlink()
    for rel in planner.touched:
        path = state.path(rel)
        dest = state.repo / planner.file_moves[rel] if rel in planner.file_moves else path
        if str(dest) not in snap and dest.exists():
            snap[str(dest)] = dest.read_bytes()
        elif not dest.exists():
            created.append(str(dest))
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(texts[rel], encoding="utf-8")
    return {"files": snap, "created": created}


def beyond(state, planner, snap):
    """Tree files that changed although the plan does not edit them (by hand, another process, a renderer bug)."""
    planned = {str(state.path(r)) for r in planner.touched}
    return sorted(p for p, data in snap["files"].items() if p not in planned
                  and (not os.path.exists(p) or pathlib.Path(p).read_bytes() != data))


def restore(snap, dirs_before=None):
    for p in snap["created"]:
        if p not in snap["files"] and os.path.exists(p):
            os.unlink(p)
    for p, data in snap["files"].items():
        pathlib.Path(p).parent.mkdir(parents=True, exist_ok=True)
        pathlib.Path(p).write_bytes(data)
    for p in snap["created"]:
        d = pathlib.Path(p).parent
        while d.is_dir() and not any(d.iterdir()):
            d.rmdir()
            d = d.parent


def link_copy(src, dest):
    if dest.exists():
        shutil.rmtree(dest)
    if src.is_dir():
        shutil.copytree(src, dest, copy_function=os.link)
    else:
        dest.mkdir(parents=True)


class Store:
    """What relocation keeps in the data directory: attempts, by plan id."""

    def __init__(self, data=None):
        self.data = pathlib.Path(data or (tree.DATA / "relocate")).resolve()
        self.attempts = self.data / "attempts.json"

    def attempt(self, pid):
        return tree.read_json(self.attempts).get(pid)

    def record(self, pid, doc):
        allr = tree.read_json(self.attempts)
        allr[pid] = doc
        tree.write_json(self.attempts, allr)


def snap_file(snap, path):
    """Keep a file's bytes (or its absence) in a batch's snapshot before the batch changes it."""
    path = pathlib.Path(path)
    if str(path) in snap["files"] or str(path) in snap["created"]:
        return
    if path.exists():
        snap["files"][str(path)] = path.read_bytes()
    else:
        snap["created"].append(str(path))


def follow_controls(state, moves, snap):
    """`negative_controls.json` follows files the batch moves (repository paths), naming each by its new path."""
    path = state.controls_path
    if not moves or not path or not path.is_file():
        return []
    doc = json.loads(path.read_text(encoding="utf-8"))
    hit = []
    for key in ("controls", "history"):
        for e in doc.get(key, []):
            f = e.get("file", "")
            for full in (f, os.path.normpath(state.root_prefix + f).replace(os.sep, "/")):   # repository or tree path
                if full in moves:
                    hit.append({"from": f, "to": moves[full]})
                    e["file"] = moves[full]
                    break
    if hit:
        snap_file(snap, path)
        path.write_text(json.dumps(doc, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return hit


def already_so(planner):
    """Whether the tree already stands as σ asks: nothing has an old name and every new one is there."""
    spec, names, mods = planner.spec, {unmangle(r["name"])[1] for r in planner.rows}, set(planner.mods)
    if planner.to_layout or spec.get("file_namespaces"):
        return False
    rules = [(old, new, names, exact) for key, exact in (("declarations", True), ("namespaces", False))
             for old, new in spec[key].items()]
    rules += [(old, new, mods, exact) for key, exact in (("modules", True), ("module_prefixes", False))
              for old, new in spec[key].items()]

    def there(name, among, exact):
        return name in among if exact else any(under(x, name) for x in among)
    return bool(rules) and all(there(new, among, exact) and not there(old, among, exact) for old, new, among, exact in rules)


def apply_batch(state, spec, authority, store, to_layout=None, kind=None, jobs=2, setup=None, inject=None,
                say=print):
    """One batch, all or nothing.  Returns the batch result."""
    t0 = time.time()
    planner, doc = plan(state, spec, to_layout, kind)
    key = tree.digest_obj([doc["spec_digest"], doc["bound_to"]])
    res = {"spec_digest": doc["spec_digest"], "plan": doc["id"], "kind": planner.kind, "edits": 0, "builds": 0,
           "files": len(planner.touched), "moves": len(planner.file_moves)}
    if already_so(planner):
        res.update(status="already so", verdict="clean", reasons=["the tree already has the names σ gives; nothing to do"])
        return res
    if not planner.touched and not planner.refusals:
        res.update(status="nothing to do", verdict="clean", reasons=doc["reasons"])
        return res
    prior = store.attempt(key)
    if prior and prior.get("status") == "rolled back":
        res.update(status="blocked", verdict="blocked",
                   reasons=["the same σ on the same sources, build, facts and tools failed before: not tried again "
                            f"({prior['reasons'][0] if prior.get('reasons') else ''})"],
                   diagnostics=prior.get("diagnostics_path"))
        return res
    if doc["verdict"] == "refused":
        res.update(status="refused", verdict="refused", reasons=doc["reasons"], undecided=doc["undecided"][:50],
                   refusals=doc["refusals"])
        return res
    # the trial: a build directory sharing the unchanged artifacts, the edits, the rebuild, the dump, the check
    trial = store.data / "trials" / doc["id"]
    if trial.exists():
        shutil.rmtree(trial)
    trial.mkdir(parents=True)
    tree.write_json(trial / "plan.json", doc)
    old_scope_rels = state.closure_up(planner.touched)
    old_modules = {state.module_of(r) for r in old_scope_rels}
    settings_before = state.settings_path.read_bytes() if state.settings_path.is_file() else None
    snap = write_edits(state, planner)
    res["edits"] = sum(len(v) for v in planner.edits.values())
    res["controls"] = follow_controls(state, {state.repo_rel(r): n for r, n in planner.file_moves.items()}, snap)
    if inject:
        inject(state, planner)
    new_root = state.root
    if to_layout:
        new_root = (state.repo / to_layout["tree_root"]).resolve()
        compiled = {state.repo / d: state.repo / b for d, b in to_layout["compiled"].items()} \
            if "compiled" in to_layout else {d: b for d, b in state.layout.compiled}
        tree.set_layout(new_root, (state.repo / to_layout.get("module_root", "")).resolve(), to_layout.get("exclude", ()),
                        compiled)
        settings = json.loads(settings_before) if settings_before else {}
        settings.update({k: v for k, v in to_layout.items() if k in ("tree_root", "module_root", "exclude", "compiled")})
        state.settings_path.parent.mkdir(parents=True, exist_ok=True)
        state.settings_path.write_text(json.dumps(settings, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    b_out, b_dump = trial / "build", trial / "dump"
    link_copy(state.out, b_out)
    link_copy(state.dump, b_dump)
    b_state = TreeState(new_root, b_out, b_dump, state.repo, state.settings_path)
    new_modules = {planner.module_map.get(m, m) for m in old_modules}
    b_rels = [r for r in b_state.g if b_state.module_of(r) in new_modules]
    if to_layout:       # every path relative to the tree root changes: the whole new graph is built and dumped
        b_rels += sorted(r for r in b_state.g if r not in b_rels)
    failure = None
    try:
        rows, _ = build_and_dump(b_state, jobs=jobs, only=b_rels or None, setup=setup, quiet=True)
        res["builds"] = sum(1 for r in b_rels if rows.get(r, {}).get("key"))
        bad = {r: rows.get(r) for r in b_rels if (rows.get(r) or {}).get("state") != "ok"}
        if bad:
            failure = ("build", [f"{r}: {(row or {}).get('state', 'not built')}" for r, row in sorted(bad.items())])
        # the whole population on both sides: B must be exactly σ(A), and the external boundary is the dump's
        a_facts = engine().load_facts(state.dump)
        b_facts = engine().load_facts(b_dump)
        if to_layout:
            # files the new layout's population holds and the old one did not (a corpus file nothing imported, a
            # compiled file it imports): they join verbatim, so they are no σ image and are compared by their bytes
            image = {planner.module_map.get(d["module"], d["module"]) for d in a_facts.decls} | \
                {planner.module_map.get(m, m) for m in a_facts.failures}
            mod_rel = {b_state.module_of(r): r for r in b_state.g}
            joined = sorted({d["module"] for d in b_facts.decls} - image)
            res["joined"] = [{"module": m, "file": b_state.repo_rel(mod_rel[m]) if m in mod_rel else None,
                              "sha256": tree.file_sha(b_state.path(mod_rel[m])) if m in mod_rel else None,
                              "fixed": mod_rel.get(m) in b_state.fixed,
                              "declarations": sum(1 for d in b_facts.decls if d["module"] == m)} for m in joined]
            edited = [j["file"] for j in res["joined"] if j["file"] is None or
                      state.repo / j["file"] in {state.path(r) for r in planner.edits}]
            if edited and failure is None:
                failure = ("joined", [f"{f}: joins the population but the batch edits it (or it has no file)"
                                      for f in edited])
            if joined:
                b_facts = restrict_facts(b_facts, set(joined))
        mapping = planner.sigma_entry()
        result = engine().verify_relocation(a_facts, b_facts, [{"kind": planner.kind, "mapping": mapping}], config=planner.engine_config or None)
        res["engine_config"] = planner.engine_config
        res["verification"] = {k: result.get(k) for k in ("certified", "refusals", "check", "execution")}
        extra = beyond(state, planner, snap)
        if not result.get("certified") and failure is None:
            failure = ("verification", [f"{k}: {', '.join(map(str, v['names'][:6]))}"
                                        for k, v in (result.get("refusals") or {}).items()]
                       or [str(result.get("execution"))])
        if extra and failure is None:
            failure = ("scope", [f"{p}: changed although the plan does not edit it" for p in extra])
    except Halt:
        raise
    except SystemExit as exc:
        failure = ("tool", [str(exc)])
    diagnostics = {rel: row.get("messages", []) for rel, row in tree.read_json(b_out / "STATUS.json").items()
                   if rel in b_rels and row.get("messages")} if (b_out / "STATUS.json").is_file() else {}
    tree.write_json(trial / "diagnostics.json", diagnostics)
    if failure:
        restore(snap)
        if to_layout:
            tree.LAYOUTS.pop(new_root, None)
            if settings_before is None:
                state.settings_path.unlink(missing_ok=True)
            else:
                state.settings_path.write_bytes(settings_before)
        shutil.rmtree(b_out, ignore_errors=True)
        shutil.rmtree(b_dump, ignore_errors=True)
        res.update(status="rolled back", verdict="refused",
                   reasons=[f"{failure[0]} failed; the batch's files were restored byte for byte"] + failure[1][:12],
                   diagnostics_path=str(trial / "diagnostics.json"),
                   warnings=sum(1 for ms in diagnostics.values() for m in ms if m.get("severity") == "warning"))
        store.record(key, {k: res[k] for k in ("status", "reasons", "diagnostics_path", "plan")})
        return res
    # keep it: the trial build and dump become the tree's
    with tree.build_lock(state.out):
        old = state.out.with_name(state.out.name + ".old")
        shutil.rmtree(old, ignore_errors=True)
        if state.out.exists():
            state.out.rename(old)
        b_out.rename(state.out)
        shutil.rmtree(old, ignore_errors=True)
    old = state.dump.with_name(state.dump.name + ".old")
    shutil.rmtree(old, ignore_errors=True)
    if state.dump.exists():
        state.dump.rename(old)
    b_dump.rename(state.dump)
    shutil.rmtree(old, ignore_errors=True)
    old_names = sorted({unmangle(n)[1] for n in planner.changed if not unmangle(n)[0]} |
                       {m for m, n in planner.module_map.items() if m != n})
    left = residue(state.repo, old_names, sorted(planner.file_moves and
                                                 [state.repo_rel(r) for r in planner.file_moves] or []))
    shutil.rmtree(trial, ignore_errors=True)
    res["residue"] = {"count": len(left), "first": left[:20]}
    res.update(status="kept", verdict="clean", mapping=mapping, secs=round(time.time() - t0, 1),
               reasons=[f"certified: B is exactly σ(A) over {len(old_modules)} module(s); "
                        f"{res['edits']} edit(s), {len(planner.file_moves)} move(s)"])
    controls = state.controls_path
    state.__init__(new_root, state.out, state.dump, state.repo, state.settings_path)
    state.controls_path = controls
    return res


def batches_of_plans(state, docs):
    """Plans written earlier, as batches, after checking that each was made on the present inputs.  Only the
    first plan can be checked against the present tree; later ones are checked when their batch is planned again
    (a batch is always planned afresh on the state the previous batch left)."""
    out = []
    for k, pd in enumerate(docs):
        if k == 0:
            _, fresh = plan(state, pd["spec"], pd.get("to_layout"), pd.get("kind"))
            if fresh["bound_to"] != pd["bound_to"]:
                raise Halt("refused", f"plan {pd.get('id')} was made on other inputs (stale): make it again",
                           [f"  {key}: differs" for key in pd["bound_to"]
                            if pd["bound_to"][key] != fresh["bound_to"].get(key)])
        out.append({"spec": pd["spec"], "to_layout": pd.get("to_layout"), "kind": pd.get("kind")})
    return out


def apply(state, batches, authority, store=None, jobs=2, setup=None, say=print, inject=None):
    """Batches in order; each is all or nothing, and a failed batch leaves the kept ones in place."""
    if not (authority or {}).get("commission"):
        raise Halt("refused", "apply changes Lean sources: name the commission that authorizes it",
                   ["  relocate.py apply ... --commission <ID>",
                    "  The tool confers no authority; whoever runs it holds the authority to change these sources",
                    "  under that commission."])
    store = store or Store()
    out = []
    for i, b in enumerate(batches):
        r = apply_batch(state, b["spec"], authority, store, b.get("to_layout"), b.get("kind"), jobs, setup,
                        inject=(inject or {}).get(i), say=say)
        r["batch"] = i
        out.append(r)
    verdicts = [r["verdict"] for r in out]
    verdict = "clean" if all(v == "clean" for v in verdicts) else \
        "blocked" if any(v == "clean" for v in verdicts) or "blocked" in verdicts else "refused"
    return {"schema": RESULT_SCHEMA, "action": "apply", "verdict": verdict, "batches": out,
            "edits": sum(r["edits"] for r in out), "builds": sum(r["builds"] for r in out),
            "reasons": [f"batch {r['batch']}: {r['status']}: {r['reasons'][0]}" for r in out]}


def canon(name):
    return ".".join(p if tree.IDENT.match(p) else f"«{p}»" for p in tree.name_parts(name))


def restrict_facts(facts, drop):
    """The facts without the declarations, failures and imports of the modules `drop`."""
    compare = engine()
    rows = []
    for d in facts.decls:
        if d["module"] not in drop:
            r = dict(d)
            r.pop("i", None)
            rows.append(r)
    ext = list(facts.externals.values()) if facts.externals is not None else None
    obs = [{"name": n, "expr": e, "value": v} for n, es in facts.observations.items() for e, v in es.items()] \
        if facts.observed else None
    fails = [dict(v, module=m) for m, v in facts.failures.items() if m not in drop]
    imports = {m: [x for x in ds if x not in drop] for m, ds in facts.imports.items() if m not in drop}
    ident = {k: v for k, v in facts.identity.items() if k != "facts_digest"}
    return compare.Facts(rows, ext, obs, fails, imports, ident, slimmed=True)


# ------------------------------------------------------------------------------------------------- residue

def residue(repo, names, paths=(), skip=RESIDUE_SKIP):
    """Non-Lean text in the repository that still names an old declaration, module or path.  Reported, never
    rewritten here."""
    repo = pathlib.Path(repo)
    names = set(names)
    paths = [p for p in paths if p]
    hits = []
    for directory, dirs, files in os.walk(repo):
        dirs[:] = [d for d in dirs if d not in skip and not d.startswith(".")]
        for f in files:
            if not f.endswith(TEXT_SUFFIXES):
                continue
            p = pathlib.Path(directory) / f
            rel = p.relative_to(repo).as_posix()
            try:
                text = p.read_text(encoding="utf-8")
            except (UnicodeDecodeError, OSError):
                continue
            found = set()
            for m in IDENT_TOKEN.finditer(text):
                if m.group(0) in names:
                    found.add(m.group(0))
            for q in paths:
                if q in text:
                    found.add(q)
            hits += [{"file": rel, "mention": n} for n in sorted(found)]
    return hits


# ------------------------------------------------------------------------------------------------- final names

def plan_map(plan_doc):
    """A σ plan file as (declaration map, namespace rules, module map, module prefix rules)."""
    m = plan_doc.get("mapping", plan_doc.get("spec", plan_doc))
    decls = m.get("declarations") or {}
    if isinstance(decls, list):
        decls = {e["old"]: e["new"] for e in decls}
    return {"declarations": dict(decls), "namespaces": dict(m.get("namespaces") or {}),
            "modules": dict(m.get("modules") or {}), "module_prefixes": dict(m.get("module_prefixes") or {}),
            "file_namespaces": {k: dict(v) for k, v in (m.get("file_namespaces") or {}).items()},
            "merges": [tuple(x) for x in plan_doc.get("merges", [])]}


def _rows_of(x, tiers=None):
    """Rows from a dump directory, or a list of rows (dumped rows, or rows `load_rows` read)."""
    if isinstance(x, (str, pathlib.Path)):
        _, units, rows = load_rows(x)
        have = {u.get("tier") for u in units.values()}
        if tiers and have & set(tiers):        # a dump of several tiers: the side asked for
            rows = [r for r in rows if r["tier"] in tiers]
        return rows
    return [norm_row(r) for r in x]


def final_name_check(corpus_facts, foundation_facts, plan, corpus_sigma=None):
    """Map each corpus module and declaration to its final name (module root `CascadeMemory` →
    `Cascade`; declarations under corpus σ, which should already be final) and each foundation module and
    declaration to its planned final name (the plan), and refuse any collision: module vs module, declaration vs
    declaration (generated children included), and two names σ sends to one where no merge is declared."""
    corpus = _rows_of(corpus_facts, ("research", "maintained"))
    found = _rows_of(foundation_facts, ("foundation",))
    fplan = plan_map(plan) if isinstance(plan, dict) else plan_map(json.loads(pathlib.Path(plan).read_text()))
    cspec = plan_map(corpus_sigma) if corpus_sigma else {"declarations": {}, "namespaces": {}, "modules": {},
                                                         "module_prefixes": {}, "merges": []}
    fx, cx = Expansion(found, fplan), Expansion(corpus, cspec)
    merges = {frozenset(m) for m in fplan["merges"] + cspec["merges"]}
    problems = []
    decls, mods = {}, {}
    for side, ex, rows in (("foundation", fx, found), ("corpus", cx, corpus)):
        for r in rows:
            decls.setdefault(ex.new[r["name"]], []).append((side, r["name"], r["module"], r["own"], r["parent"]))
        for m in sorted({r["module"] for r in rows}):
            final = ex.module(m)
            if side == "corpus":           # the corpus's temporary root: its final path takes `Cascade`
                final = swap_prefix(final, "CascadeMemory", "Cascade") or final
            mods.setdefault(final, []).append((side, m))
    for final, srcs in sorted(mods.items()):
        if len({s for s, _ in srcs}) > 1:
            problems.append({"kind": "module vs module", "final": final, "sources": srcs})
    duplicates = []
    found_final = {fx.new[r["name"]] for r in found}
    for final, srcs in sorted(decls.items()):
        if len(srcs) < 2:
            continue
        if len({(s[0], s[1]) for s in srcs}) == 1:
            # one name already declared in several modules of one side (an inherited copy, a realized equation
            # lemma): not σ's doing and not a foundation collision; integrity's duplicate-home check owns it
            duplicates.append({"final": final, "side": srcs[0][0], "modules": [s[2] for s in srcs]})
            continue
        sides = {s[0] for s in srcs}
        if frozenset(s[1] for s in srcs) in merges:
            continue
        if len(sides) > 1:
            # an auxiliary of a foundation declaration (equation lemma, congr_simp, sparse cases) realized on
            # demand in a corpus module that uses it is the foundation's constant, not a corpus declaration
            fparents = {fx.new.get(s[4], s[4]) for s in srcs if s[0] == "foundation"} | \
                {fx.new.get(s[1], s[1]) for s in srcs if s[0] == "foundation"}
            realized = [s for s in srcs if s[0] == "corpus" and s[3] == "generated" and s[4] and
                        (cx.new.get(s[4], s[4]) in fparents or fx.new.get(s[4], s[4]) in found_final)]
            if realized and len(realized) == sum(1 for s in srcs if s[0] == "corpus"):
                continue
            gen = [s for s in srcs if s[0] == "foundation" and s[3] == "generated"]
            kind = "corpus declaration vs a generated child of a foundation declaration" if gen else \
                "declaration vs declaration"
            problems.append({"kind": kind, "final": final, "sources": [list(s[:3]) for s in srcs]})
        else:
            problems.append({"kind": "two declarations σ sends to one final name (not a declared merge)",
                             "final": final, "sources": [list(s[:3]) for s in srcs]})
    doc = {"schema": FINAL_SCHEMA, "check": "final-name disjointness", "corpus": len(corpus), "foundation": len(found),
           "modules": len(mods), "problems": problems, "duplicates": duplicates,
           "verdict": "refused" if problems else "clean",
           "reasons": [f"{len(problems)} collision(s) among planned final names: " +
                       "; ".join(f"{p['kind']}: {p['final']}" for p in problems[:4])] if problems
           else ["no corpus module or declaration collides with a foundation one under the planned final names"]}
    return doc


def plan_check(foundation_facts, plan, corpus_facts=None):
    """Whether a prospective σ plan is a well-formed M1 relocation of what it covers, checked against the facts
    without editing anything: total over the declarations it claims (each explicit entry names a declaration that
    exists; each namespace rule covers declarations), injective, generated children following their parents,
    private names following their modules, no collision among planned final names or with the corpus's."""
    found = _rows_of(foundation_facts, ("foundation",))
    pdoc = plan if isinstance(plan, dict) else json.loads(pathlib.Path(plan).read_text(encoding="utf-8"))
    spec = plan_map(pdoc)
    ex = Expansion(found, spec)
    names = {r["name"] for r in found}
    mods = {r["module"] for r in found}
    problems = []
    missing = sorted(k for k in spec["declarations"] if k not in names)
    if missing:
        problems.append({"kind": "names a declaration the facts do not have", "names": missing[:50]})
    empty = sorted(k for k in spec["namespaces"] if not any(under(unmangle(n)[1], k) for n in names))
    if empty:
        problems.append({"kind": "a namespace rule that covers nothing", "names": empty})
    nomod = sorted(k for k in spec["modules"] if k not in mods)
    if nomod:
        problems.append({"kind": "names a module the facts do not have", "names": nomod})
    coll = [c for c in ex.collisions() if frozenset(s["name"] for s in c["sources"]) not in
            {frozenset(m) for m in spec["merges"]}]
    if coll:
        problems.append({"kind": "not injective", "names": [c["name"] for c in coll], "detail": coll[:20]})
    strays = []
    for r in found:
        if r["own"] == "generated" and r["parent"] in ex.new:
            p, pn = r["parent"], ex.new[r["parent"]]
            pb, nb = unmangle(p)[1], unmangle(pn)[1]
            cb, cn = unmangle(r["name"])[1], unmangle(ex.new[r["name"]])[1]
            # a child's own suffix may hold its module (a hygienic name), which moves with it
            if under(cb, pb) and not (under(cn, nb) and cn[len(nb):] == module_derived(
                    cb[len(pb):], r["module"], ex.module(r["module"]))):
                strays.append(f"{r['name']} -> {ex.new[r['name']]} (parent {p} -> {pn})")
        if r["private"]:
            mod = unmangle(r["name"])[0]
            if mod and unmangle(ex.new[r["name"]])[0] != ex.module(mod):
                strays.append(f"{r['name']}: private name does not follow its module")
    if strays:
        problems.append({"kind": "generated or private names that do not follow", "names": strays[:50]})
    total = {"declarations": len(found), "covered": sum(1 for n, m in ex.new.items() if n != m),
             "uncovered": sum(1 for n, m in ex.new.items() if n == m)}
    fn = final_name_check(corpus_facts, found, pdoc) if corpus_facts is not None else None
    if fn and fn["problems"]:
        problems.append({"kind": "collision with the corpus's final names", "names": [p["final"] for p in fn["problems"]]})
    doc = {"schema": "CASCADE-RELOCATION-PLAN-CHECK-1", "check": "σ plan is a well-formed M1 relocation",
           "edits": 0, "coverage": total, "problems": problems, "final_names": fn,
           "verdict": "refused" if problems else "clean",
           "reasons": [f"{p['kind']}: {', '.join(map(str, p['names'][:4]))}" for p in problems] or
           [f"well formed: {total['covered']} of {total['declarations']} declarations relocated, injective, "
            "children and private names follow"]}
    return doc


# ------------------------------------------------------------------------------------------------- CLI

def report(doc, as_json):
    doc.setdefault("exit", EXIT[doc["verdict"]])
    if as_json:
        print(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False, default=str))
        return doc["exit"]
    L = []
    if doc.get("schema") == PLAN_SCHEMA:
        e = doc["expansion"]
        L.append(f"plan {doc['id']} ({doc['kind']}): {e['changed']} of {e['declarations']} declarations change "
                 f"({e['generated']} generated, {e['private']} private); {len(doc['files'])} file(s), "
                 f"{sum(1 for f in doc['files'].values() if f['move_to'])} move(s); {doc['elapsed']}s")
        for r in doc["refusals"]:
            L.append(f"  refused: {r['kind']}: " + ", ".join(map(str, r["names"][:6])))
        for u in doc["undecided"][:20]:
            L.append(f"  undecided: {u['file']}:{u['line']} `{u['text']}` ({u['constant']}): {u['why']}")
        if doc.get("notes_total"):
            L.append(f"  {doc['notes_total']} comment or string mention(s) left as written")
    for b in doc.get("batches", []):
        L.append(f"batch {b['batch']}: {b['status']}; {b['edits']} edit(s), {b['builds']} build(s)")
        for r in b.get("reasons", [])[1:6]:
            L.append("  " + r)
    for p in doc.get("problems", [])[:10]:
        L.append(f"  {p['kind']}: {p.get('final') or ', '.join(map(str, p.get('names', [])[:4]))}")
    L.append(f"VERDICT {doc['verdict']} (exit {doc['exit']}): " + "; ".join(doc.get("reasons") or []))
    print("\n".join(L))
    return doc["exit"]


def _spec_args(p):
    p.add_argument("--sigma", action="append", default=[], help="σ as JSON: declarations, namespaces, modules, module_prefixes")
    p.add_argument("--decl", nargs=2, action="append", default=[], metavar=("OLD", "NEW"))
    p.add_argument("--namespace", nargs=2, action="append", default=[], metavar=("OLD", "NEW"))
    p.add_argument("--module", nargs=2, action="append", default=[], metavar=("OLD", "NEW"))
    p.add_argument("--module-prefix", nargs=2, action="append", default=[], metavar=("OLD", "NEW"),
                   help="every module equal to or under OLD (a directory prefix)")
    p.add_argument("--to-layout", help="JSON: tree_root, module_root, exclude of the destination layout")


def _spec(a):
    return read_spec(a.sigma, a.decl, a.namespace, a.module, a.module_prefix)


def main(argv=None, kind=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    pp = sub.add_parser("plan"); _spec_args(pp)
    pp.add_argument("--out", help="write the plan here"); pp.add_argument("--json", action="store_true")
    ap_ = sub.add_parser("apply"); _spec_args(ap_)
    ap_.add_argument("--plan", action="append", default=[], help="a plan written by `plan --out` (checked for staleness)")
    ap_.add_argument("--batch", action="append", default=[], help="one batch's σ as JSON (repeatable: batches in order)")
    ap_.add_argument("--commission"); ap_.add_argument("--participant")
    ap_.add_argument("--kind", choices=("rename", "move")); ap_.add_argument("-j", type=int, default=2)
    ap_.add_argument("--json", action="store_true")
    dp = sub.add_parser("dump", help="build the tree (with reference data) and dump it for planning")
    dp.add_argument("-j", type=int, default=2); dp.add_argument("--json", action="store_true")
    vp = sub.add_parser("verify"); vp.add_argument("--a", required=True); vp.add_argument("--b", required=True)
    vp.add_argument("--sigma", required=True); vp.add_argument("--json", action="store_true")
    fp = sub.add_parser("final-names"); fp.add_argument("--corpus", required=True); fp.add_argument("--foundation", required=True)
    fp.add_argument("--plan", required=True); fp.add_argument("--corpus-sigma"); fp.add_argument("--json", action="store_true")
    cp = sub.add_parser("plan-check"); cp.add_argument("--foundation", required=True); cp.add_argument("--plan", required=True)
    cp.add_argument("--corpus"); cp.add_argument("--json", action="store_true")
    rp = sub.add_parser("residue"); _spec_args(rp); rp.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    try:
        if a.cmd == "plan":
            p, doc = plan(TreeState(), _spec(a), json.loads(pathlib.Path(a.to_layout).read_text()) if a.to_layout
                          else None, kind)
            if a.out:
                tree.write_json(pathlib.Path(a.out), doc)
            return report(doc, a.json)
        if a.cmd == "apply":
            batches = []
            if a.plan:
                batches += batches_of_plans(TreeState(), [json.loads(pathlib.Path(pf).read_text(encoding="utf-8"))
                                                          for pf in a.plan])
            for bf in a.batch:
                bd = json.loads(pathlib.Path(bf).read_text(encoding="utf-8"))
                batches.append({"spec": read_spec([bf]), "to_layout": bd.get("to_layout"), "kind": a.kind or kind})
            if not batches:
                batches.append({"spec": _spec(a), "to_layout": json.loads(pathlib.Path(a.to_layout).read_text())
                                if a.to_layout else None, "kind": a.kind or kind})
            doc = apply(TreeState(), batches, {"commission": a.commission, "participant": a.participant,
                                               "routine": "relocate.py apply"}, jobs=a.j)
            return report(doc, a.json)
        if a.cmd == "dump":
            st = TreeState()
            rows, units = build_and_dump(st, jobs=a.j, quiet=False)
            ok = sum(1 for r in rows.values() if r.get("state") == "ok")
            return report({"verdict": "clean" if ok == len(st.g) else "incomplete",
                           "reasons": [f"{ok} of {len(st.g)} module(s) built and dumped into {st.dump}"]}, a.json)
        if a.cmd == "verify":
            compare = engine()
            sigma = json.loads(pathlib.Path(a.sigma).read_text(encoding="utf-8"))
            entries = sigma if isinstance(sigma, list) else [sigma if "mapping" in sigma else {"mapping": sigma}]
            res = compare.verify_relocation(a.a, a.b, entries)
            doc = {"verdict": "clean" if res.get("certified") else "refused",
                   "reasons": ["certified: B is exactly σ(A)"] if res.get("certified") else
                   [f"{k} ({v['count']}): {', '.join(v['names'][:4])}" for k, v in (res.get("refusals") or {}).items()]
                   or [str(res.get("execution"))], "result": {k: v for k, v in res.items() if not k.startswith("_")}}
            return report(doc, a.json)
        if a.cmd == "final-names":
            cs = json.loads(pathlib.Path(a.corpus_sigma).read_text()) if a.corpus_sigma else None
            return report(final_name_check(a.corpus, a.foundation, json.loads(pathlib.Path(a.plan).read_text()), cs), a.json)
        if a.cmd == "plan-check":
            return report(plan_check(a.foundation, a.plan, a.corpus), a.json)
        if a.cmd == "residue":
            spec = _spec(a)
            st = TreeState()
            _, _, rows = load_rows(st.dump)
            ex = Expansion([r for r in rows if r["tier"] == "research"], spec)
            old = [n for n, m in ex.changed().items() if not unmangle(n)[0]]
            res = residue(st.repo, old + list(spec["modules"]), [])
            return report({"verdict": "actionable" if res else "clean", "mentions": res,
                           "reasons": [f"{len(res)} mention(s)"]}, a.json)
    except Halt as h:
        return report({"verdict": h.verdict, "reasons": [h.reason], "detail": h.detail}, getattr(a, "json", False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
