#!/usr/bin/env python3
"""The comparison engine: what is the relationship between two revisions of the mathematics?

    compare.py run --a FACTS --b FACTS [--evidence FILE ...] [--config FILE] [--out DIR] [--json]
    compare.py verify-relocation --a FACTS --b FACTS --sigma FILE [--out DIR] [--json]
    compare.py synchronize --pin FACTS --workspace FACTS --target FACTS [--evidence FILE ...] [--json]
    compare.py recover --requests FILE [--out FILE]              checked directional recovery (Lean; Recover.lean)
    compare.py selftest                                          a few seconds, no Lean: the engine on a tiny pair

One function, `compare(a, b, evidence, config)`: the facts of revision A, the facts of revision B and whatever the
change itself says of its renames give a class (M0 identical, M1 verified migration, M2 checked restatement or strengthening,
M3 changed or removed) or an unresolved status with its reason for every declaration of A, the declarations
added, the composed migration map σ, migration completeness and a coverage statement.  `verify_relocation` is the
same function restricted to M0 and M1.  No model is called.  The function is pure: facts in, result out; reading
dumps, writing reports and running Lean (`recover`, `observe`) are at the edges.

FACTS is a dump directory (`finder.py dump`: INDEX.json, one JSON line per declaration, `externals.jsonl`,
optionally `observations.jsonl` and `IDENTITY.json`) or a `.json`/`.jsonl` file of rows.  Sameness is decided by
name under σ, never by digest alone: the skeleton digests of the two sides must be equal and the ordered constant
list of B's declaration must be σ applied to A's, position by position.

Results have the shape `CASCADE-COMPARISON-1`: `execution` (did it run), `inputs`, `coverage`,
`finding` (what it established), `records` (one per declaration of A), `action` (what is warranted, under whose
authority).  A renaming that the evidence does not say is computed from the two structures (`_Engine.leads`).  See README.md, "The comparison engine".
"""
import argparse
import gzip
import hashlib
import json
import os
import pathlib
import re
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent

SCHEMA = "CASCADE-COMPARISON-1"
ENTRY_SCHEMA = "CASCADE-MIGRATION-ENTRY-1"
PLAN_SCHEMA = "CASCADE-MIGRATION-PLAN-1"
WITNESS_SCHEMA = "CASCADE-RECOVERY-WITNESS-1"
SYNC_SCHEMA = "CASCADE-SYNCHRONIZATION-PLAN-1"
CHECK_SCHEMA = "CASCADE-CHECK-1"
ENTRY_KINDS = ("rename", "move", "merge", "split", "restate", "remove", "reintroduce")

# Why a declaration is unresolved.  The kind is the actual obstruction; `question` says whose
# expertise a requirement of authorized work would need, and confers nothing.
REASONS = {
    "extraction_failed": ("The facts of this declaration could not be read.", "Migration Assistant"),
    "build_failed": ("The module that should hold this declaration does not build.", "Migration Assistant"),
    "migration_evidence_missing": ("Nothing says what became of this declaration, and structure alone "
                                   "does not decide it.", "Lexicographer"),
    "sigma_ambiguous": ("The migration map gives this declaration more than one possible successor.", "Lexicographer"),
    "dependency_unavailable": ("Something this declaration is stated with could not be compared.", "Migration Assistant"),
    "recovery_chain_broken": ("A recorded recovery does not connect these endpoints.", "Formalizer"),
    "observation_withheld": ("A required observation of behaviour is missing.", "Migration Assistant"),
}
STANDARD_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
LEVELS = ("patch", "minor", "major")
DEF_KINDS = ("definition", "abbrev", "instance", "opaque")
PRIVATE = re.compile(r"^_private\.(.+?)\.0\.(.+)$")


def _plain(module):
    """A module name as Lean writes it inside a macro-scoped name: components unescaped (`A.«RR-04».B` is
    `A.RR-04.B` there, since Lean prints a name with macro scopes without escaping)."""
    return re.sub(r"«([^»]*)»", r"\1", module)


def macro_module(name):
    """(start, end) of the module in the macro scopes of a name (`x._@.<Module>.<hash>._hygCtx._hyg.<k>` or
    `x._@.<Module>._hyg.<k>`), else None."""
    k = name.find("._@.")
    if k < 0:
        return None
    comps = name[k + 4:].split(".")
    for n, c in enumerate(comps):
        if c in ("_hyg", "_hygCtx"):
            end = n - 1 if c == "_hygCtx" else n
            break
    else:
        return None
    if end <= 0:
        return None
    return k + 4, k + 4 + len(".".join(comps[:end]))
# Ownership evidence (Dump.lean `own.by`) for components produced whenever the source is unchanged.  The rest
# (matchers, equation lemmas and other reserved names, `_proof_n`) are produced on demand, come and go with
# proofs, and are accounted with their parent.
ON_DEMAND = ("matcher", "reserved_name", "internal_name")
ADAPTERS = ("instantiation", "defeq", "pairing", "projection", "application", "abstraction", "drop_premise",
            "conclusion_projection", "iff_direction", "instance_from_scope", "instance_global", "definitional",
            "pointwise_eq", "pointwise_iff", "identity_under_sigma", "discharged_outright")
DEFAULT_CONFIG = {
    # "verify": a unique structural match for an unrecorded disappearance is verified like a rename and counts;
    # "report": it is reported and the declaration stays unresolved; "off": no proposals.
    "proposals": "verify",
    # dependents of a change that carries a both-ways witness: "unresolved" (recovery at the dependent's own scope
    # is required evidence: a dependency's class is never propagated blindly) or "M2" (accept the
    # upstream witness for its dependents; each such record says `own_scope_checked: false`).
    "interchangeable_upstream": "unresolved",
    # an external definition whose body changed under the same name and type: "require_evidence" leaves affected
    # declarations unresolved unless a checked preservation or an equal observation is recorded; "report" only reports.
    "external_implementation_changes": "require_evidence",
    # facts that may be absent without failing the comparison; each is then an exclusion in the coverage statement.
    "allow_missing_facts": [],
    "external_owners": {"Mathlib": "mathlib", "Init": "lean", "Lean": "lean", "Std": "lean", "Lake": "lean"},
    "name_cap": 40,                 # names listed in the finding; records and --out carry everything
    "affected_budget": 2000000,     # declarations visited when listing what each upstream change affects
    "records": "all",               # "all" | "changed" (everything but plain M0) | "none"
}


class Refusal(Exception):
    """The operation was not performed, and says why (a stale plan, unusable inputs)."""

    def __init__(self, reason, detail=None):
        super().__init__(reason)
        self.reason, self.detail = reason, detail


def digest_obj(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, ensure_ascii=False).encode("utf-8")).hexdigest()


def file_sha(path):
    sha = hashlib.sha256()
    with open(path, "rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            sha.update(chunk)
    return sha.hexdigest()


def tool_digests():
    out = {"compare": file_sha(__file__)}
    rec = HERE / "Recover.lean"
    if rec.is_file():
        out["recover"] = file_sha(rec)
    return out


# ---------------------------------------------------------------------------------------------------- facts

def _own(row):
    own = row.get("own")
    if isinstance(own, dict):
        return own.get("kind") or "authored", own.get("parent"), tuple(own.get("by") or ())
    if row.get("auxiliary"):                       # a dump from before facts version 2
        by = ("constructor",) if row.get("kind") == "constructor" else ("recursor",) if row.get("kind") == "recursor" \
            else ("projection",) if row.get("projection") else ("legacy_auxiliary",)
        return "generated", row.get("parent"), by
    if row.get("kind") in ("constructor", "recursor"):
        return "generated", row.get("parent") or row.get("induct"), (row["kind"],)
    return "authored", None, ()


LITERALS = (("nl", "n"), ("sl", "s"), ("ns", "ns"))     # a skeleton's literal lists and their slim suffixes


def slim(row, intern=sys.intern):
    """The fields of a dumped row that the comparison reads, with names interned."""
    name = intern(row["name"])
    d = {"name": name, "module": intern(row.get("module") or ""), "kind": row.get("kind") or "?"}
    if row.get("failed"):
        d["failed"] = row["failed"]
        d["own"], d["parent"], d["by"] = "authored", None, ()
        return d
    t = row.get("type") or {}
    d["td"], d["tc"] = t.get("d"), tuple(intern(c) for c in t.get("c", ()))
    # literals that are references (Dump.lean): name literals naming constants (`nl`), strings printing a
    # constant's full name (`sl`, a derived `Repr`), name literals naming namespaces (`ns`)
    for key, short in LITERALS:
        if t.get(key):
            d["t" + short] = tuple(intern(c) for c in t[key])
    v = row.get("value")
    if v:
        d["vd"], d["vc"] = v.get("d"), tuple(intern(c) for c in v.get("c", ()))
        for key, short in LITERALS:
            if v.get(key):
                d["v" + short] = tuple(intern(c) for c in v[key])
    kind, parent, by = _own(row)
    d["own"], d["parent"], d["by"] = kind, intern(parent) if parent else None, by
    if row.get("closure"):
        d["closure"] = row["closure"]              # what a citation is followed by (`pack`)
    d["private"] = bool(row.get("private")) or name.startswith("_private.")
    attrs = row.get("attrs")
    if attrs is None and "reducibility" in row:    # a dump from before facts version 2: what it does record
        attrs = {"reducibility": row["reducibility"], "instance": row.get("kind") == "instance", "_partial": True}
    d["attrs"] = attrs
    d["axioms"] = tuple(row["axioms"]) if row.get("axioms") is not None else None
    d["comp"] = row.get("comp")
    if row.get("bind") is not None:
        d["bind"] = row["bind"]
    d["shape"] = (row.get("levels"), bool(row.get("unsafe")), bool(row.get("partial")))
    k = d["kind"]
    if k in ("structure", "inductive"):
        d["ind"] = (row.get("params"), row.get("indices"), bool(row.get("recursive")), bool(row.get("class")))
        d["all"] = tuple(intern(x) for x in (row.get("all") or (name,)))
        d["ctors"] = tuple((intern(c.get("name", "")), c.get("d"), tuple(intern(x) for x in c.get("c", ())),
                            c.get("fields")) for c in row.get("ctors", ()))
        d["fields"] = tuple(row.get("struct_fields") or ())
    elif k == "constructor":
        d["ctor"] = (intern(row.get("induct") or ""), row.get("cidx"), row.get("fields"))
    return d


class Facts:
    """The facts of one revision: declarations by (module, name), the external boundary, observations, what could
    not be read, and the revision's identity.  Built from rows; `load_facts` reads a dump directory."""

    def __init__(self, rows=(), externals=None, observations=None, failures=None, imports=None, identity=None,
                 facts_digest=None, slimmed=False):
        self.decls = []
        self.by_name = {}
        for row in rows:
            d = row if slimmed else slim(row)
            d["i"] = len(self.decls)
            self.decls.append(d)
            self.by_name.setdefault(d["name"], []).append(d["i"])
        self.unique = all(len(v) == 1 for v in self.by_name.values())
        self.externals = None if externals is None else {r["name"]: r for r in externals}
        self.observations = {}
        for r in observations or ():
            self.observations.setdefault(r["name"], {})[r.get("expr", "")] = r.get("value")
        self.observed = observations is not None
        self.failures = {}                          # module -> {"reason", "diagnostic"}
        for f in failures or ():
            self.failures[f["module"]] = {"reason": f.get("reason", "build_failed"), "diagnostic": f.get("diagnostic")}
        self.imports = imports or {}                # module -> modules it imports directly
        self._closure = {}
        self.adopted = set()                        # modules of the adopted release, where the source says which
        self.identity = dict(identity or {})
        self.facts_digest = facts_digest or self._digest()
        self.identity.setdefault("facts_digest", self.facts_digest)

    def _digest(self):
        sha = hashlib.sha256()
        for d in sorted(self.decls, key=lambda d: (d["module"], d["name"])):
            sha.update(json.dumps([d.get(k) for k in ("module", "name", "kind", "td", "tc", "tn", "ts", "tns", "vd", "vc", "vn", "vs", "vns", "attrs", "axioms",
                                                      "comp", "own", "parent", "ctors", "fields", "ctor", "shape", "failed")],
                                  sort_keys=True, default=list).encode("utf-8"))
        sha.update(json.dumps([sorted((self.externals or {}).items()), sorted(self.observations.items()),
                               sorted(self.failures.items())], sort_keys=True).encode("utf-8"))
        return sha.hexdigest()

    def closure(self, module):
        got = self._closure.get(module)
        if got is None:
            got, todo = {module}, [module]
            while todo:
                for m in self.imports.get(todo.pop(), ()):
                    if m not in got:
                        got.add(m)
                        todo.append(m)
            self._closure[module] = got
        return got

    def resolve(self, name, i):
        """The declaration `name` denotes from inside declaration `i`: its index, None when the name is outside
        the population, -1 when several modules declare it and the imports do not decide."""
        cands = self.by_name.get(name)
        if not cands:
            return None
        if len(cands) == 1:
            return cands[0]
        home = self.decls[i]["module"]
        for j in cands:
            if self.decls[j]["module"] == home:
                return j
        seen = self.closure(home)
        hits = [j for j in cands if self.decls[j]["module"] in seen]
        return hits[0] if len(hits) == 1 else -1


def load_facts(path, identity=None):
    """Facts from a dump directory (INDEX.json and what it lists), or from a JSON/JSONL file of rows."""
    path = pathlib.Path(path)
    if path.is_file():
        text = gzip.open(path, "rt", encoding="utf-8").read() if path.suffix == ".gz" else path.read_text(encoding="utf-8")
        if path.suffix == ".jsonl":
            doc = {"rows": [json.loads(line) for line in text.splitlines() if line.strip()]}
        else:
            doc = json.loads(text)
            if isinstance(doc, list):
                doc = {"rows": doc}
        ident = dict(doc.get("identity") or {})
        ident.update(identity or {})
        got = Facts(doc.get("rows", ()), doc.get("externals"), doc.get("observations"), doc.get("failures"),
                    doc.get("imports"), ident, facts_digest=doc.get("facts_digest"))
        got.adopted = set(doc.get("adopted") or ())
        return got
    index_path = path / "INDEX.json"
    if not index_path.is_file():
        raise Refusal("no_facts", f"{path} holds no INDEX.json: not a dump directory")
    index = json.loads(index_path.read_text(encoding="utf-8"))
    units = index.get("units", {})
    module_of = {uid: u.get("module") or u.get("modpath", "").replace("/", ".") for uid, u in units.items()}
    rows, failures, imports, keys = [], [], {}, []
    for uid in sorted(units):
        u = units[uid]
        mod = module_of[uid]
        keys.append((uid, u.get("key"), u.get("state")))
        imports[mod] = [module_of[d] for d in u.get("imports", ()) if d in module_of]
        if u.get("state") == "ok" and u.get("dump"):
            with open(path / u["dump"], encoding="utf-8") as stream:
                for line in stream:
                    row = slim(json.loads(line))
                    if not row["module"]:
                        row["module"] = mod
                    rows.append(row)
        else:
            state = u.get("state")
            reason = "extraction_failed" if state == "read failed" else \
                "dependency_unavailable" if state == "blocked" else "build_failed"
            diag = u.get("read_error") or (u.get("first_error") or {}).get("text") or \
                (f"blocked by {u.get('blocked_by')}" if u.get("blocked_by") else state)
            failures.append({"module": mod, "reason": reason, "diagnostic": diag})

    def lines(name):
        p = path / name
        if not p.is_file():
            return None
        return [json.loads(line) for line in p.read_text(encoding="utf-8").splitlines() if line.strip()]
    ident = {k: index.get(k) for k in ("lean", "foundation", "foundation_kind", "build", "tool", "schema") if k in index}
    extra = path / "IDENTITY.json"
    if extra.is_file():
        ident.update(json.loads(extra.read_text(encoding="utf-8")))
    ident.update(identity or {})
    shas = [file_sha(path / n) if (path / n).is_file() else None for n in ("externals.jsonl", "observations.jsonl")]
    got = Facts(rows, lines("externals.jsonl"), lines("observations.jsonl"), failures, imports, ident,
                facts_digest=digest_obj([index.get("schema"), index.get("tool"), keys, shas]), slimmed=True)
    got.adopted = {module_of[u] for u in units if units[u].get("tier") == "foundation"}
    return got


# what `slim` reads of a dumped row; the rest of a dump (printed text, positions, hypotheses) is not compared
COMPARED = ("name", "module", "kind", "failed", "own", "auxiliary", "parent", "projection", "private", "attrs", "reducibility",
            "axioms", "comp", "bind", "levels", "unsafe", "partial", "params", "indices", "recursive", "class", "all", "ctors",
            "struct_fields", "induct", "cidx", "fields")


def closures(directory):
    """(unit, name) -> the closure digest of each written declaration of a dump, as the facts give it (facts.py)."""
    import families
    an = families.Analysis(directory)
    return {(an.pop.unit_ids[d["unit"]], d["name"]): an.B.dig[d["i"]] for d in an.pop.decls if an.top(d)}


def pack(directory, out, identity=None):
    """A dump as one compressed file holding only what is compared, with the dump's own facts digest: a comparison
    with it is the comparison with the dump.  Each declaration carries its closure digest, by which assess.py follows
    what cites it."""
    directory, got = pathlib.Path(directory), load_facts(directory, identity)
    index = json.loads((directory / "INDEX.json").read_text(encoding="utf-8"))
    rows, closure = [], closures(directory)
    for uid, u in sorted(index["units"].items()):
        if u.get("state") != "ok" or not u.get("dump"):
            continue
        with open(directory / u["dump"], encoding="utf-8") as stream:
            for line in stream:
                r = json.loads(line)
                row = {k: r[k] for k in COMPARED if r.get(k) is not None}
                row["module"] = row.get("module") or u.get("module") or u.get("modpath", "").replace("/", ".")
                for part in ("type", "value"):
                    if r.get(part):
                        row[part] = {k: r[part][k] for k in ("d", "c", "nl", "sl", "ns") if r[part].get(k)}
                if (uid, r["name"]) in closure:
                    row["closure"] = closure[uid, r["name"]]
                rows.append(row)
    doc = {"schema": "CASCADE-COMPARISON-FACTS-1", "facts_digest": got.facts_digest, "identity": got.identity,
           "adopted": sorted(got.adopted), "externals": None if got.externals is None else list(got.externals.values()),
           "observations": [{"name": n, "expr": e, "value": v} for n, x in got.observations.items() for e, v in x.items()]
           if got.observed else None,
           "failures": [{"module": m, **f} for m, f in got.failures.items()], "imports": got.imports, "rows": rows}
    tmp = pathlib.Path(str(out) + ".tmp")
    with gzip.GzipFile(tmp, "wb", compresslevel=5, mtime=0) as f:
        f.write(json.dumps(doc, ensure_ascii=False, separators=(",", ":")).encode("utf-8"))
    tmp.replace(out)
    return doc["facts_digest"]


def as_facts(x):
    return x if isinstance(x, Facts) else load_facts(x)


# ---------------------------------------------------------------------------------------- σ and its evidence

def _pairs(decls):
    """`declarations` as (old, new, old_module, new_module): a dict old -> new, or a list of objects."""
    if not decls:
        return
    if isinstance(decls, dict):
        for old, new in decls.items():
            yield old, new, None, None
    else:
        for e in decls:
            yield e["old"], e.get("new"), e.get("old_module"), e.get("new_module")


class Step:
    """One entry's mapping: declarations, namespaces, modules, externals, removals, names introduced."""

    def __init__(self, entry, index=0):
        self.entry = entry
        self.id = entry.get("id") or f"entry-{index}"
        self.kind = entry.get("kind")
        m = entry.get("mapping") or {}
        self.decls, self.qual = {}, {}
        for old, new, om, nm in _pairs(m.get("declarations")):
            (self.qual if om else self.decls)[(om, old) if om else old] = (new, nm)
        self.namespaces = sorted((m.get("namespaces") or {}).items(), key=lambda kv: -len(kv[0]))
        self.modules = {k: ([v] if isinstance(v, str) else list(v)) for k, v in (m.get("modules") or {}).items()}
        self.externals = dict(m.get("externals") or {})
        # a declaration replaced by an expression of the head (`descB` ↦ `flip connects`): no successor name, so
        # references to it can be decided only by a checked recovery
        self.replaced = dict(m.get("replacements") or {})
        self.proposed = bool(entry.get("proposed"))
        self.removed, self.removed_qual = {}, {}
        for r in entry.get("removals") or ():
            r = {"name": r} if isinstance(r, str) else r
            reason = r.get("reason") or "recorded removal"
            if r.get("module"):
                self.removed_qual[(r["module"], r["name"])] = reason
            else:
                self.removed[r["name"]] = reason
        self.introduced = set(entry.get("reintroduced") or ()) | set(entry.get("added") or ())

    def apply(self, name, mods):
        """(new name or None, new modules, how, removal reason) for a current name in the current modules."""
        hit = None
        for m in mods:
            if (m, name) in self.removed_qual:
                return None, mods, "removed", self.removed_qual[(m, name)]
            if (m, name) in self.qual:
                hit = self.qual[(m, name)]
                break
        if hit is None and name in self.removed:
            return None, mods, "removed", self.removed[name]
        if hit is None and name in self.replaced:
            return None, mods, "replaced", self.replaced[name]
        if hit is None:
            hit = self.decls.get(name)
        moved = []
        for m in mods:
            moved += self.modules.get(m, [m])
        if hit is not None:
            new, new_module = hit
            if new is None:
                return None, mods, "removed", "recorded removal"
            return new, ([new_module] if new_module else moved), "explicit", new_module is not None
        for old_ns, new_ns in self.namespaces:
            if name == old_ns or name.startswith(old_ns + "."):
                return new_ns + name[len(old_ns):], moved, "namespace", None
        return name, moved, "identity" if moved == list(mods) else "module", None


class Sigma:
    """The migration map: the steps of the entries between two revisions, applied in order.
    They supply σ and recovery witnesses only; the endpoints decide every class."""

    def __init__(self, entries=()):
        self.entries = [normalize_entry(e) for e in entries]
        self.steps = [Step(e, k) for k, e in enumerate(self.entries)]
        self.witnesses, self.exceptions, self.preservations = [], [], []
        self.required_observations = set()
        # Reuse: a name vacated by an earlier entry and later occupied by a declaration of another origin.  Each
        # name's occupant carries the set of base names it descends from; renaming back (A → B → A) or merging
        # into a vacated name refills it with a related origin and is not reuse.  Whether endpoint declarations
        # under one name are one mathematics is decided at the endpoints, never here.
        origin, vacated, self.reused = {}, {}, {}
        for s in self.steps:
            e = s.entry
            self.witnesses += [dict(w, _entry=s.id) for w in e.get("witnesses") or ()]
            self.exceptions += [dict(x, _entry=s.id) for x in e.get("owner_exceptions") or ()]
            self.preservations += [dict(p, _entry=s.id) for p in e.get("preservations") or ()]
            self.required_observations |= set(e.get("required_observations") or ())
            moves = [(k if isinstance(k, str) else k[1], v[0]) for k, v in list(s.decls.items()) + list(s.qual.items())]
            gone = set(s.removed) | set(s.replaced) | {k[1] for k in s.removed_qual} | {o for o, n in moves if n is None}
            fill = {}
            for o, n in moves:
                if n is not None:
                    fill.setdefault(n, set()).update(origin.get(o, {o}))
            for n in s.introduced:
                fill.setdefault(n, set())
            moved_from = {o for o, _ in moves} | gone
            new_origin = {}
            for n, org in fill.items():
                if n in vacated:
                    if not (org & vacated.pop(n)):
                        self.reused[n] = s.id
                    new_origin[n] = org
                elif n in moved_from:
                    new_origin[n] = org
                else:                                # the present occupant stays and absorbs what merges into it
                    new_origin[n] = org | origin.get(n, {n})
            for o in moved_from:
                if o not in fill:
                    vacated[o] = origin.pop(o, {o})
            origin.update(new_origin)
        self._memo = {}

    def __bool__(self):
        return bool(self.steps)

    def map(self, name, module):
        """Where a name of the base revision is at the head: {"name" (None when removed), "modules", "how",
        "reason", "explicit_module", "via": entry ids that moved it}."""
        key = (name, module)
        got = self._memo.get(key)
        if got is not None:
            return got
        cur, mods, how, via, explicit_module = name, [module], "identity", [], False
        out = None
        for s in self.steps:
            new, mods2, h, extra = s.apply(cur, mods)
            if h in ("removed", "replaced"):
                out = {"name": None, "modules": mods, "how": h, "reason": extra, "via": via + [s.id],
                       "last": cur, "explicit_module": False}
                if h == "replaced":
                    out["replacement"] = extra
                break
            if h != "identity":
                via.append(s.id)
                if h == "explicit" or how == "identity" or (how == "module" and h != "module"):
                    how = h
                if h == "explicit":
                    explicit_module = bool(extra)
                    if s.proposed:
                        how = "proposed"
            cur, mods = new, mods2
        if out is None:
            out = {"name": cur, "modules": mods, "how": how, "reason": None, "via": via,
                   "explicit_module": explicit_module}
        self._memo[key] = out
        return out

    def map_module(self, module):
        mods = [module]
        for s in self.steps:
            mods = [n for m in mods for n in s.modules.get(m, [m])]
        return mods

    def map_macro(self, name, module):
        """The names Lean gives `name` once σ's module moves apply to the module in its macro scopes: Lean writes
        the main module into every hygienic name, so a matcher or auxiliary built under hygiene in a moved
        module changes name with it.  The embedded module is matched against the declaring module, then against
        every moved module.  [name] when the name has no macro scopes or its module does not move."""
        span = macro_module(name)
        if span is None:
            return [name]
        emb = name[span[0]:span[1]]
        for m in [module] + [k for s in self.steps for k in s.modules]:
            if m and _plain(m) == emb:
                return list(dict.fromkeys(name[:span[0]] + _plain(n) + name[span[1]:] for n in self.map_module(m)))
        return [name]

    def map_external(self, name):
        cur, via = name, []
        for s in self.steps:
            if cur in s.externals:
                cur = s.externals[cur]
                via.append(s.id)
        return cur, via

    def summary(self):
        return {"entries": len(self.steps), "kinds": _count(s.kind or "mapping" for s in self.steps),
                "declarations": sum(len(s.decls) + len(s.qual) for s in self.steps),
                "namespaces": sum(len(s.namespaces) for s in self.steps),
                "modules": sum(len(s.modules) for s in self.steps),
                "externals": sum(len(s.externals) for s in self.steps),
                "removals": sum(len(s.removed) + len(s.removed_qual) for s in self.steps),
                "witnesses": len(self.witnesses), "reused": sorted(self.reused)}

    def digest(self):
        return digest_obj([{k: v for k, v in e.items() if not k.startswith("_")} for e in self.entries])


def _count(items):
    out = {}
    for x in items:
        out[x] = out.get(x, 0) + 1
    return dict(sorted(out.items()))


def normalize_entry(e):
    """An entry of evidence.  A bare mapping (`declarations`, `modules`, …) is accepted as an entry with that mapping."""
    if "mapping" in e or "removals" in e or "witnesses" in e or "kind" in e:
        return e
    keys = ("declarations", "namespaces", "modules", "externals")
    if any(k in e for k in keys):
        out = {k: v for k, v in e.items() if k not in keys}
        out["mapping"] = {k: e[k] for k in keys if k in e}
        return out
    return e


def entries_of(evidence):
    """Entries of evidence, in order, from whatever was handed in: a Sigma, a document of `entries`, one entry, a bare
    mapping, a plan, a path to any of these, or a list of them."""
    if evidence is None:
        return []
    if isinstance(evidence, Sigma):
        return list(evidence.entries)
    if isinstance(evidence, (str, pathlib.Path)):
        return entries_of(json.loads(pathlib.Path(evidence).read_text(encoding="utf-8")))
    if isinstance(evidence, (list, tuple)):
        out = []
        for x in evidence:
            out += entries_of(x)
        return out
    if isinstance(evidence, dict):
        if "entries" in evidence and isinstance(evidence["entries"], list):
            return [normalize_entry(e) for e in evidence["entries"]]
        return [normalize_entry(evidence)]
    raise Refusal("unusable_evidence", f"cannot read migration evidence of type {type(evidence).__name__}")


def entry(kind, base, head, mapping=None, removals=(), witnesses=(), authority=None, evidence=None,
                 tools=None, **more):
    """One change as evidence for a comparison.  `base` and `head` identify the revisions
    (repository, commit, tree digest, build; a Facts identity will do)."""
    if kind not in ENTRY_KINDS:
        raise ValueError(f"kind must be one of {ENTRY_KINDS}")
    e = {"schema": ENTRY_SCHEMA, "kind": kind, "base": base, "head": head, "mapping": mapping or {},
         "removals": list(removals), "witnesses": list(witnesses), "evidence": evidence or {},
         "authority": authority or {}, "tools": tools or tool_digests()}
    e.update(more)
    e["id"] = digest_obj(e)[:16]
    return e


def make_plan(a, mapping, kind="rename", b=None, removals=(), authority_note=None):
    """A plan bound to the inputs it was made on.  It records what would be done and grants no authority."""
    plan = {"schema": PLAN_SCHEMA, "kind": kind, "mapping": mapping, "removals": list(removals),
            "bound_to": {"a": dict(a.identity), "tools": tool_digests()},
            "grants_authority": False,
            "authority_note": authority_note or "A plan records an intention. Applying it needs the authority of the "
                                                "commission that owns the sources; this document confers none."}
    if b is not None:
        plan["bound_to"]["b"] = dict(b.identity)
    plan["id"] = digest_obj(plan)[:16]
    return plan


def check_bound(doc, a, b=None):
    """Refuse a plan made on other inputs than the ones it is being applied to or verified against."""
    bound = doc.get("bound_to") if isinstance(doc, dict) else None
    if not bound:
        return
    stale = []
    want = (bound.get("a") or {}).get("facts_digest")
    if want and want != a.facts_digest:
        stale.append({"input": "a", "bound": want, "given": a.facts_digest})
    want = (bound.get("b") or {}).get("facts_digest")
    if want and b is not None and want != b.facts_digest:
        stale.append({"input": "b", "bound": want, "given": b.facts_digest})
    mine = tool_digests()
    for tool, sha in (bound.get("tools") or {}).items():
        if tool in mine and mine[tool] != sha:
            stale.append({"input": f"tool:{tool}", "bound": sha, "given": mine[tool]})
    if stale:
        raise Refusal("stale_plan", {"plan": doc.get("id"), "differs": stale,
                                    "remedy": "make the plan again on the present inputs"})


# ------------------------------------------------------------------------------------------------ the engine

UNSET, GONE, REMOVED, AMBIG, FAILED, REPLACED = None, -1, -2, -3, -4, -5
SAME, DIFF, UNKNOWN, NONINJ, REPL = 0, 1, 2, 3, 4


def kind_class(kind):
    return "def" if kind in ("definition", "abbrev", "instance") else kind


def is_artifact(d):
    """Generated on demand (a matcher, an equation lemma, `_proof_n`): accounted with its parent."""
    if d["own"] != "generated" or d["kind"] in ("constructor", "recursor"):
        return False
    by = d["by"]
    return any(t in ON_DEMAND for t in by) and not any(
        t in ("constructor", "recursor", "aux_recursor", "no_confusion", "projection", "parent_projection", "ctor_idx")
        or t.startswith("lean_scheme:") for t in by)


def sccs(n, edges):
    """Tarjan, iterative; components in dependency order (a component after everything it refers to)."""
    index, low, on, seen = [0] * n, [0] * n, [False] * n, [False] * n
    stack, out, counter = [], [], 1
    for root in range(n):
        if seen[root]:
            continue
        work = [(root, 0)]
        while work:
            v, pi = work[-1]
            if pi == 0:
                seen[v] = True
                index[v] = low[v] = counter
                counter += 1
                stack.append(v)
                on[v] = True
            es = edges[v]
            advanced = False
            while pi < len(es):
                w = es[pi]
                pi += 1
                if not seen[w]:
                    work[-1] = (v, pi)
                    work.append((w, 0))
                    advanced = True
                    break
                if on[w] and index[w] < low[v]:
                    low[v] = index[w]
            if advanced:
                continue
            work.pop()
            if work:
                p = work[-1][0]
                if low[v] < low[p]:
                    low[p] = low[v]
            if low[v] == index[v]:
                comp = []
                while True:
                    w = stack.pop()
                    on[w] = False
                    comp.append(w)
                    if w == v:
                        break
                out.append(comp)
    return out


class _Engine:
    def __init__(self, a, b, sigma, cfg):
        self.A, self.B, self.sigma, self.cfg = a, b, sigma, cfg
        n = len(a.decls)
        self.tgt = [UNSET] * n
        self.info = [None] * n
        self.cmap = {}
        self.journal = None
        self.fast = a.unique and b.unique
        self.ext_state = {}
        self.ext_map = {}
        self.notes = []
        self.cmap_by_name = {}                     # constant name -> its keys in cmap (forgotten after a proposal)
        self.ns_index, self.ns_cache = None, {}    # namespaces of A: their declarations; where σ sends them
        self.children = {}                         # name -> generated declarations of A named below it
        for d in a.decls:
            if d["own"] == "generated" and d["parent"] and d["name"].startswith(d["parent"] + "."):
                self.children.setdefault(d["parent"], []).append(d["i"])

    # -- where each declaration of A is in B

    def target(self, i):
        t = self.tgt[i]
        if t is not UNSET:
            return t
        self.tgt[i] = GONE                         # a cycle of parents resolves to nothing
        t, info = self._target(i)
        self.tgt[i], self.info[i] = t, info
        if self.journal is not None:
            self.journal.append(("t", i))
        return t

    def _locate(self, names, modules, loose, i):
        B = self.B
        hits = [j for nm in names for j in B.by_name.get(nm, ()) if B.decls[j]["module"] in modules]
        if len(hits) == 1:
            return hits[0], None
        if len(hits) > 1:
            return AMBIG, {"candidates": [self._where(B.decls[j]) for j in hits[:8]]}
        for m in modules:
            if m in B.failures:
                return FAILED, dict(B.failures[m], module=m)
        anywhere = [j for nm in names for j in B.by_name.get(nm, ())]
        if len(anywhere) == 1 and loose:
            return anywhere[0], {"module_unlisted": True}
        if len(anywhere) > 1 and loose == "explicit":
            return AMBIG, {"candidates": [self._where(B.decls[j]) for j in anywhere[:8]]}
        return GONE, None

    @staticmethod
    def _where(d):
        return {"name": d["name"], "module": d["module"]}

    def _target(self, i):
        A, B = self.A, self.B
        d = A.decls[i]
        name, module = d["name"], d["module"]
        if d.get("failed"):
            return FAILED, dict(d["failed"], module=module, side="a")
        if d["own"] == "generated" and d["parent"]:
            pi = A.resolve(d["parent"], i)
            if pi is not None and pi >= 0 and pi != i:
                pname = A.decls[pi]["name"]
                if name.startswith(pname + "."):
                    pj = self.target(pi)
                    # an entry of σ for the child itself (relocate writes them for names Lean derives from the
                    # module) is checked against the derivation from the parent and must agree with it
                    own = self.sigma.map(name, module)
                    own = own if own["how"] in ("explicit", "proposed", "removed", "replaced") else None
                    if pj >= 0:
                        # the parent's new name, then the child's own suffix, whose macro scopes name the module
                        cands = [B.decls[pj]["name"] + sfx for sfx in self.sigma.map_macro(name[len(pname):], module)]
                        # a child realized on demand lives in the module that realized it, not always its parent's
                        mods = self.sigma.map_module(module)
                        if B.decls[pj]["module"] not in mods and A.decls[pi]["module"] == module:
                            mods = mods + [B.decls[pj]["module"]]
                        if own is not None and own["name"] not in cands:
                            jd, _ = self._locate(cands, mods, True, i)
                            if own["name"] is not None or jd >= 0:
                                return AMBIG, {"how": "parent", "parent": pname, "candidates": [
                                    {"name": c, "by": "derived from the parent"} for c in cands] + [
                                    {"name": own["name"], "by": "σ entry " + ", ".join(own["via"]),
                                     **({"removal": own.get("reason")} if own["name"] is None else {})}],
                                    "conflict": "σ names the generated child differently from the name Lean "
                                                "derives from its parent's successor"}
                            return REMOVED, {"how": "removed", "reason": own["reason"], "via": own["via"]}
                        j, extra = self._locate(cands, mods, True, i)
                        info = {"how": "parent", "parent": pname}
                        if cands != [B.decls[pj]["name"] + name[len(pname):]]:
                            info["macro_scope_module"] = True
                        if own is not None:
                            info["via"] = own["via"]
                        if extra:
                            info.update(extra)
                        return j, info
                    if own is not None and own["name"] is not None:
                        j, extra = self._locate([own["name"]], own["modules"], "explicit", i)
                        if j >= 0:
                            return j, {"how": own["how"], "via": own["via"], "parent": pname, **(extra or {})}
                    return pj, {"how": "parent", "parent": pname, **{k: v for k, v in (self.info[pi] or {}).items()
                                                                     if k in ("reason", "diagnostic", "candidates", "module")}}
        m = PRIVATE.match(name)
        if m:
            got = self.sigma.map(m.group(2), module)
            if got["name"] is None:
                return REMOVED, {"how": "removed", "reason": got["reason"], "via": got["via"]}
            mods = got["modules"] if got["explicit_module"] else self.sigma.map_module(module)
            # the module a private name embeds is the module that declares it
            owners = self.sigma.map_module(m.group(1)) if m.group(1) != module else mods
            base = self.sigma.map_macro(got["name"], module) if got["how"] not in ("explicit", "proposed") \
                else [got["name"]]
            names = [f"_private.{o}.0.{b}" for o in owners for b in base]
            how = got["how"] if got["how"] != "identity" or names != [name] else "identity"
            j, extra = self._locate(names, mods, how == "explicit" and "explicit", i)
            info = {"how": "private" if how in ("identity", "module") and names != [name] else how, "via": got["via"]}
            if extra:
                info.update(extra)
            return j, info
        got = self.sigma.map(name, module)
        if got["name"] is None:
            if got["how"] == "replaced":
                return REPLACED, {"how": "replaced", "replacement": got["replacement"], "via": got["via"]}
            return REMOVED, {"how": "removed", "reason": got["reason"], "via": got["via"]}
        how = got["how"]
        loose = "explicit" if how in ("explicit", "proposed") and not got["explicit_module"] else \
            (how == "identity" and len(A.by_name[name]) == 1)
        names = [got["name"]] if how in ("explicit", "proposed") else self.sigma.map_macro(got["name"], module)
        j, extra = self._locate(names, got["modules"], loose, i)
        info = {"how": how, "via": got["via"]}
        if names != [got["name"]]:
            info["macro_scope_module"] = True
        if extra:
            info.update(extra)
        return j, info

    # -- constants under σ

    def map_const(self, x, i):
        """What a constant named by declaration `i` of A must be in B: (state, B index or external name)."""
        key = x if self.fast else (x, self.A.decls[i]["module"])
        got = self.cmap.get(key)
        if got is not None:
            return got
        k = self.A.resolve(x, i)
        if k is None:
            got = (SAME, self.external(x))
        elif k < 0:
            got = (UNKNOWN, None)
        else:
            t = self.target(k)
            got = (SAME, t) if t >= 0 else (UNKNOWN, None) if t in (AMBIG, FAILED) else \
                (REPL, None) if t == REPLACED else (DIFF, None)
        self.cmap[key] = got
        self.cmap_by_name.setdefault(x, []).append(key)
        if self.journal is not None:
            self.journal.append(("c", key))
        return got

    def external(self, x):
        """An external constant's name in B: its upstream rename when one is recorded and verifies."""
        got = self.ext_map.get(x)
        if got is None:
            y, via = self.sigma.map_external(x)
            if y != x:
                ea, eb = (self.A.externals or {}).get(x), (self.B.externals or {}).get(y)
                ok = bool(ea and eb and ea.get("kind") == eb.get("kind")
                          and (ea.get("type") or {}).get("d") == (eb.get("type") or {}).get("d")
                          and [self.sigma.map_external(c)[0] for c in (ea.get("type") or {}).get("c", ())]
                          == list((eb.get("type") or {}).get("c", ())))
                self.notes.append({"external": x, "mapped_to": y, "verified": ok, "via": via,
                                   "why": None if ok else "the recorded upstream rename does not verify: "
                                   + ("the external boundary lacks one side" if not (ea and eb)
                                      else "kind or type differs under the mapping")})
                if not ok:
                    y = x                        # a proposed rename alone proves nothing
            got = self.ext_map[x] = y
        return got

    def same_consts(self, i, ca, j, cb):
        """Is B's ordered constant list σ applied to A's?  SAME, DIFF (with the position), UNKNOWN, NONINJ."""
        B = self.B
        if len(ca) != len(cb):
            if len(cb) < len(ca):                  # σ may identify two constants of one expression
                seen, mapped = set(), []
                for x in ca:
                    st, t = self.map_const(x, i)
                    if st != SAME:
                        return (UNKNOWN if st == UNKNOWN else DIFF), x
                    y = t if isinstance(t, str) else B.decls[t]["name"]
                    if y not in seen:
                        seen.add(y)
                        mapped.append(y)
                if mapped == list(cb):
                    return NONINJ, None
            return DIFF, None
        for x, y in zip(ca, cb):
            st, t = self.map_const(x, i)
            if st != SAME:
                return st, x
            if isinstance(t, str):
                if t != y or (B.by_name.get(y) and B.resolve(y, j) is not None):
                    return DIFF, x
            elif self.fast:
                if B.decls[t]["name"] != y:
                    return DIFF, x
            elif B.resolve(y, j) != t:
                return DIFF, x
        return SAME, None

    def skel(self, i, da, j, db, d_key, c_key, what, diffs):
        st = self._skel(i, da, j, db, d_key, c_key, what, diffs)
        side = {"tc": "t", "vc": "v"}.get(c_key)
        if side is None:
            return st
        s_key, ns_key = side + "s", side + "ns"
        if st == DIFF and da.get(s_key):
            # a string printing a constant's name that the source did not rewrite: relocation edits identifiers,
            # not strings, so B's text still names the old constant (or nothing).  Fails closed, with its reason.
            for x in da[s_key]:
                st2, t = self.map_const(x, i)
                y = None if st2 != SAME else t if isinstance(t, str) else self.B.decls[t]["name"]
                if y is not None and y != x and y not in db.get(s_key, ()):
                    diffs.append({"part": what, "at": x, "why": f"a string naming {x} was not renamed to {y}"})
                    break
        if st == SAME and (da.get(s_key) or db.get(s_key)):
            st = self._literals(i, da.get(s_key, ()), j, db.get(s_key, ()), what, diffs, "string")
        if st == SAME and (da.get(ns_key) or db.get(ns_key)):
            st = self._namespaces(i, da.get(ns_key, ()), db.get(ns_key, ()), what, diffs)
        n_key = side + "n"
        if st == SAME and (da.get(n_key) or db.get(n_key)):
            # the name literals that name constants (a syntax kind in its parser, macro and unexpander), under σ
            st, x = self.same_consts(i, da.get(n_key, ()), j, db.get(n_key, ()))
            if st == DIFF:
                diffs.append({"part": what, "why": "a name literal does not name its counterpart under σ", "at": x})
            elif st == UNKNOWN:
                diffs.append({"part": what, "state": "unknown", "why": "a name literal's declaration is unresolved",
                              "at": x})
            elif st == REPL:
                diffs.append({"part": what, "state": "replaced", "at": x,
                              "why": f"{x} was replaced by an expression; a name literal cannot follow it"})
            elif st == NONINJ:
                diffs.append({"part": what, "state": "not_comparable",
                              "why": "σ identifies two names written as literals; digests cannot decide"})
        return st

    def _literals(self, i, la, j, lb, what, diffs, label):
        """B's strings that print a constant's name must be σ of A's, position by position.  A string σ leaves in
        place is accepted only when σ maps its constant to itself (else the text was not rewritten)."""
        st, x = self.same_consts(i, la, j, lb)
        if st == DIFF:
            k = list(la).index(x) if x in la else None
            st2, t = self.map_const(x, i) if x is not None else (None, None)
            y = None if st2 != SAME else t if isinstance(t, str) else self.B.decls[t]["name"]
            if x is not None and y is not None and y != x and k is not None and k < len(lb) and lb[k] == x:
                why = f"a {label} naming {x} was not renamed to {y}"
            else:
                why = f"a {label} naming a constant does not name its counterpart under σ"
            diffs.append({"part": what, "why": why, "at": x})
        elif st == UNKNOWN:
            diffs.append({"part": what, "state": "unknown", "why": f"a {label} names an unresolved declaration",
                          "at": x})
        elif st == REPL:
            diffs.append({"part": what, "state": "replaced", "at": x,
                          "why": f"{x} was replaced by an expression; a {label} cannot follow it"})
        elif st == NONINJ:
            diffs.append({"part": what, "state": "not_comparable",
                          "why": f"σ identifies two constants a {label} names; digests cannot decide"})
        return st

    def _namespaces(self, i, la, lb, what, diffs):
        """B's name literals that name a namespace (a quotation's current and opened namespaces) must be A's
        under σ, position by position."""
        if len(la) != len(lb):
            diffs.append({"part": what, "why": "the namespaces a quotation names differ in number"})
            return DIFF
        for x, y in zip(la, lb):
            st, img = self.map_namespace(x, i)
            if st == UNKNOWN:
                diffs.append({"part": what, "state": "unknown", "at": x,
                              "why": f"the namespace {x} has no single image under σ: its declarations go to "
                                     + ", ".join(img)})
                return UNKNOWN
            if img != y:
                diffs.append({"part": what, "at": x,
                              "why": f"a quotation names the namespace {y} where σ sends {x} to {img}"})
                return DIFF
        return SAME

    def map_namespace(self, ns, i):
        """Where σ sends a namespace of A: the one prefix its declarations keep their names under ((SAME, name)),
        σ's own namespace entry when none of A's declarations is in it, or (UNKNOWN, prefixes) when its
        declarations go to more than one.  A declaration σ renames within the namespace says nothing."""
        got = self.ns_cache.get(ns)
        if got is not None:
            return got
        if self.ns_index is None:
            idx = {}
            for k, d in enumerate(self.A.decls):
                parts = d["name"].split(".")
                for m in range(1, len(parts)):
                    idx.setdefault(".".join(parts[:m]), []).append(k)
            self.ns_index = idx
        images = set()
        for k in self.ns_index.get(ns, ()):
            t = self.target(k)
            if t is None or t < 0:
                continue
            x, y = self.A.decls[k]["name"], self.B.decls[t]["name"]
            suffix = x[len(ns):]
            if y.endswith(suffix) and len(y) > len(suffix):
                images.add(y[:-len(suffix)])
        explicit = self.sigma.map(ns, self.A.decls[i]["module"])
        if explicit["how"] == "namespace" and explicit["name"]:
            images.add(explicit["name"])
        got = (SAME, images.pop()) if len(images) == 1 else (SAME, ns) if not images else (UNKNOWN, sorted(images))
        self.ns_cache[ns] = got
        return got

    def _skel(self, i, da, j, db, d_key, c_key, what, diffs):
        if da.get(d_key) is None and db.get(d_key) is None:
            return SAME
        if da.get(d_key) != db.get(d_key):
            st, x = self.same_consts(i, da.get(c_key, ()), j, db.get(c_key, ()))
            repl = [c for c in da.get(c_key, ()) if self.map_const(c, i)[0] == REPL]
            if repl:
                diffs.append({"part": what, "state": "replaced", "at": repl[0],
                              "why": f"{repl[0]} was replaced by an expression; structure cannot decide, only a "
                                     "checked recovery"})
                return REPL
            if st == NONINJ:
                diffs.append({"part": what, "state": "not_comparable",
                              "why": "σ identifies two constants of this expression; digests cannot decide"})
                return NONINJ
            diffs.append({"part": what, "why": "structure differs"})
            return DIFF
        st, x = self.same_consts(i, da.get(c_key, ()), j, db.get(c_key, ()))
        if st == DIFF:
            diffs.append({"part": what, "why": "a reference does not reach its counterpart under σ", "at": x})
        elif st == UNKNOWN:
            diffs.append({"part": what, "state": "unknown", "why": "a referenced declaration is unresolved", "at": x})
        elif st == REPL:
            diffs.append({"part": what, "state": "replaced", "at": x,
                          "why": f"{x} was replaced by an expression; structure cannot decide, only a checked recovery"})
        elif st == NONINJ:
            diffs.append({"part": what, "state": "not_comparable",
                          "why": "σ identifies two constants of this expression; digests cannot decide"})
        return st

    def local(self, i, j):
        """The local structure of A's `i` against B's `j` under σ: (state, differences)."""
        A, B = self.A, self.B
        da, db = A.decls[i], B.decls[j]
        if db.get("failed"):
            return UNKNOWN, [{"part": "facts", "state": "unknown", "why": "B's facts for this declaration failed"}]
        diffs, worst = [], SAME
        ka, kb = kind_class(da["kind"]), kind_class(db["kind"])
        if ka != kb:
            diffs.append({"part": "kind", "why": f"{da['kind']} became {db['kind']}"})
            worst = DIFF
        if da["shape"] != db["shape"]:
            diffs.append({"part": "shape", "why": "universe parameters, unsafe or partial differ"})
            worst = DIFF
        parts = [("td", "tc", "statement")]
        if ka == "def" or ka == "opaque":
            parts.append(("vd", "vc", "definition"))
        for dk, ck, what in parts:
            st = self.skel(i, da, j, db, dk, ck, what, diffs)
            worst = self._worse(worst, st)
        if ka in ("structure", "inductive") and kb == ka:
            if da.get("ind") != db.get("ind") or len(da.get("ctors", ())) != len(db.get("ctors", ())):
                diffs.append({"part": "inductive", "why": "parameters, indices or constructor count differ"})
                worst = DIFF
            else:
                for (na, dda, ca, fa), (nb, ddb, cb, fb) in zip(da["ctors"], db["ctors"]):
                    st0, t = self.map_const(na, i)
                    if st0 != SAME or isinstance(t, str) or B.decls[t]["name"] != nb or dda != ddb or fa != fb:
                        diffs.append({"part": "constructor", "why": "a constructor differs under σ", "at": na})
                        worst = self._worse(worst, DIFF if st0 != UNKNOWN else UNKNOWN)
                        continue
                    st, x = self.same_consts(i, ca, j, cb)
                    if st != SAME:
                        diffs.append({"part": "constructor", "why": "a constructor's type differs under σ", "at": x or na,
                                      **({"state": "unknown"} if st == UNKNOWN else {})})
                        worst = self._worse(worst, st)
                fa, fb = da.get("fields", ()), db.get("fields", ())
                if len(fa) != len(fb):
                    diffs.append({"part": "fields", "why": "the structure's fields differ"})
                    worst = DIFF
                else:
                    for x, y in zip(fa, fb):
                        if x != y:
                            st0, t = self.map_const(da["name"] + "." + x, i)
                            if st0 != SAME or isinstance(t, str) or B.decls[t]["name"] != db["name"] + "." + y:
                                diffs.append({"part": "fields", "why": "a field is renamed without a mapping", "at": x})
                                worst = DIFF
                st, x = self.same_consts(i, da.get("all", ()), j, db.get("all", ()))
                if st != SAME:
                    diffs.append({"part": "inductive", "why": "the mutual block differs under σ", "at": x})
                    worst = self._worse(worst, st)
        if ka == "constructor" and kb == ka:
            (ia, ca, fa), (ib, cb, fb) = da["ctor"], db["ctor"]
            st0, t = self.map_const(ia, i)
            if st0 != SAME or isinstance(t, str) or B.decls[t]["name"] != ib or ca != cb or fa != fb:
                diffs.append({"part": "constructor", "why": "the constructor's type, index or fields differ under σ"})
                worst = self._worse(worst, DIFF if st0 != UNKNOWN else UNKNOWN)
        return worst, diffs

    @staticmethod
    def _worse(a, b):
        order = {SAME: 0, NONINJ: 1, REPL: 2, UNKNOWN: 3, DIFF: 4}
        return a if order[a] >= order[b] else b

    # -- a matching digest is a lead

    def coarse(self, d):
        return (kind_class(d["kind"]), d.get("td"), d.get("vd") if d["kind"] != "theorem" else None,
                tuple(c[1] for c in d.get("ctors", ())), len(d.get("tc", ())))

    def leads(self, order):
        """Declarations of A whose name is gone and of which the evidence says nothing, against the declarations of B
        with the same structure: the unmatched ones first (a rename), then those that stand already (a merge).  One
        candidate that verifies under σ, or the only one of several that keeps the last part of the name, proposes a
        mapping."""
        A, B = self.A, self.B
        taken = set(t for t in self.tgt if t is not UNSET and t >= 0)
        pool = {}
        for j, d in enumerate(B.decls):
            if d["own"] != "generated" and not d.get("failed"):
                pool.setdefault(self.coarse(d), []).append(j)
        proposals, ambiguous = {}, {}
        for i in order:
            if self.tgt[i] != GONE or A.decls[i]["own"] == "generated" or A.decls[i].get("failed"):
                continue
            here = pool.get(self.coarse(A.decls[i]), ())
            for basis, cands in (("no other new declaration of B has this structure", [j for j in here if j not in taken]),
                                 ("this declaration of B says the same", [j for j in here if j in taken])):
                ok = [j for j in cands[:50] if self._fits(i, j)]
                last = A.decls[i]["name"].rsplit(".", 1)[-1]
                alike = [j for j in ok if B.decls[j]["name"].rsplit(".", 1)[-1] == last]
                if len(ok) > 1 and len(alike) == 1:
                    ok, basis = alike, "of the declarations of B with this structure, the only one with its last name"
                if ok:
                    break
            if len(ok) == 1:
                j = ok[0]
                taken.add(j)
                proposals[i] = j
                self.tgt[i] = j
                self.info[i] = {"how": "proposed", "basis": basis}
                self._forget(i)
            elif ok:
                ambiguous[i] = ok
        return proposals, ambiguous

    def _fits(self, i, j):
        """Is B's `j` A's `i` under σ, if σ sent the one to the other?  Nothing concluded on the way is kept."""
        self.journal, saved = [], (self.tgt[i], self.info[i])
        self.tgt[i], self.info[i] = j, {"how": "proposed"}
        st, _ = self.local(i, j)
        self.ns_cache.clear()
        for kind, key in self.journal:
            if kind == "t":
                self.tgt[key], self.info[key] = UNSET, None
            else:
                self.cmap.pop(key, None)
        self.journal = None
        self.tgt[i], self.info[i] = saved
        return st == SAME

    def _forget(self, i):
        """Drop what was concluded about references to `i` and its children before its target was set."""
        name = self.A.decls[i]["name"]
        kids = self.children.get(name, ())
        self.ns_cache.clear()
        for x in [name] + [self.A.decls[k]["name"] for k in kids]:
            for key in self.cmap_by_name.pop(x, ()):
                self.cmap.pop(key, None)
        for k in kids:
            if self.tgt[k] == GONE:
                self.tgt[k], self.info[k] = UNSET, None


def _context_refs(d):
    """The constants a declaration's meaning is stated with: its type, and its body or constructors."""
    k = d["kind"]
    out = list(d.get("tc", ())) + list(d.get("tn", ())) + list(d.get("ts", ()))
    if k in DEF_KINDS:
        out += d.get("vc", ())
        out += d.get("vn", ())
        out += d.get("vs", ())
    elif k in ("structure", "inductive"):
        for c in d.get("ctors", ()):
            out += c[2]
    elif k == "constructor":
        out.append(d["ctor"][0])
    return out


def compare(a, b, evidence=None, config=None, operation="compare"):
    """The comparison of revision `a` with revision `b` under the migration evidence between them.  `a` and `b`
    are `Facts` (or paths `load_facts` reads); `evidence` is anything `entries_of` reads.  Returns the result
    document; never raises for a negative finding, and reports what stopped it otherwise."""
    started = time.time()
    cfg = dict(DEFAULT_CONFIG)
    cfg.update(config or {})
    result = {"schema": SCHEMA, "operation": operation,
              "execution": {"status": "completed", "reason": None},
              "inputs": {"tools": tool_digests(), "config": cfg}}
    try:
        a, b = as_facts(a), as_facts(b)
        result["inputs"].update(a=a.identity, b=b.identity)
        docs = []
        for doc in (evidence if isinstance(evidence, (list, tuple)) else [evidence]):
            if isinstance(doc, (str, pathlib.Path)):
                doc = json.loads(pathlib.Path(doc).read_text(encoding="utf-8"))
            if isinstance(doc, dict):
                check_bound(doc, a, b)
            docs.append(doc)
        sigma = evidence if isinstance(evidence, Sigma) else Sigma(entries_of(docs))
        result["inputs"]["evidence"] = {"entries": [{"id": s.id, "kind": s.kind, "base": s.entry.get("base"),
                                                     "head": s.entry.get("head")} for s in sigma.steps][:200],
                                        "entry_count": len(sigma.steps), "digest": sigma.digest()}
        result["inputs"]["key"] = digest_obj([a.facts_digest, b.facts_digest, sigma.digest(),
                                              result["inputs"]["tools"], cfg])
        _run(a, b, sigma, cfg, result)
    except Refusal as r:
        result["execution"] = {"status": "refused", "reason": r.reason, "detail": r.detail, "retryable": False}
        result["action"] = {"warranted": ["Nothing was compared. " + _refusal_remedy(r)],
                            "authority": "none granted by this result"}
    except KeyboardInterrupt:
        result["execution"] = {"status": "interrupted", "reason": "interrupted before completion", "retryable": True}
        result["action"] = {"warranted": ["Run the comparison again; any earlier record for these inputs is stale."],
                            "authority": "none granted by this result"}
    except Exception as exc:                                    # a tool error is not a finding
        result["execution"] = {"status": "error", "reason": f"{type(exc).__name__}: {exc}", "retryable": False}
        result["action"] = {"warranted": ["Report this error to engineering with the inputs above; nothing was "
                                          "established about the mathematics."],
                            "authority": "none granted by this result"}
        if os.environ.get("CASCADE_COMPARE_DEBUG"):
            raise
    result["execution"]["seconds"] = round(time.time() - started, 2)
    return result


def _refusal_remedy(r):
    if r.reason == "stale_plan":
        return "The plan was made on other inputs; make it again on the present ones."
    return f"Reason: {r.reason}."


def _run(A, B, sigma, cfg, result):
    eng = _Engine(A, B, sigma, cfg)
    nA, nB = len(A.decls), len(B.decls)
    DA, DB = A.decls, B.decls
    allow = set(cfg["allow_missing_facts"])
    cap = cfg["name_cap"]

    # 1. context edges and dependency order of A
    ctx_edges, ext_refs, dangling = [], [], []
    for i, d in enumerate(DA):
        es, xs, bad = set(), set(), False
        if not d.get("failed"):
            for c in _context_refs(d):
                k = A.resolve(c, i)
                if k is None:
                    xs.add(c)
                elif k < 0:
                    bad = True
                elif k != i:
                    es.add(k)
        ctx_edges.append(sorted(es))
        ext_refs.append(xs)
        dangling.append(bad)
    order_comps = sccs(nA, ctx_edges)
    order = [i for comp in order_comps for i in comp]

    # 2. targets: authored declarations, then leads, then generated children
    for i in order:
        if DA[i]["own"] != "generated":
            eng.target(i)
    proposals, ambiguous = ({}, {}) if cfg["proposals"] == "off" else eng.leads(order)
    for i in order:
        eng.target(i)
    tgt, info = eng.tgt, eng.info
    sources = [[] for _ in range(nB)]
    for i, t in enumerate(tgt):
        if t >= 0:
            sources[t].append(i)

    # 3. local structure, attributes, axioms, computability, proofs
    local = [None] * nA
    for i in range(nA):
        if tgt[i] >= 0:
            local[i] = eng.local(i, tgt[i])

    # 4. the external boundary
    ext_changed, ext_impl, ext_proof, ext_unobserved = {}, {}, {}, set()
    preserved = {p.get("external") or p.get("name"): p for p in sigma.preservations if p.get("checked", True)}
    all_ext = set().union(*ext_refs) if ext_refs else set()
    no_boundary = A.externals is None or B.externals is None
    for x in sorted(all_ext):
        y = eng.external(x)
        if no_boundary:
            continue
        ea, eb = A.externals.get(x), B.externals.get(y)
        if ea is None or eb is None:
            ext_unobserved.add(x)
            continue
        ta, tb = ea.get("type") or {}, eb.get("type") or {}
        if ea.get("kind") != eb.get("kind") or ta.get("d") != tb.get("d") or \
                [eng.external(c) for c in ta.get("c", ())] != list(tb.get("c", ())):
            ext_changed[x] = y
        elif ea.get("value_d") != eb.get("value_d"):
            (ext_proof if ea.get("kind") == "theorem" else ext_impl)[x] = y

    # 5. observations: what A's facts observe must be observed again
    obs_state = {}
    required = set(sigma.required_observations) | set(cfg.get("required_observations") or ())
    for i, d in enumerate(DA):
        oa = A.observations.get(d["name"])
        if oa is None and d["name"] not in required:
            continue
        t = tgt[i]
        if t < 0:
            continue
        ob = B.observations.get(DB[t]["name"])
        if oa is None or ob is None or any(k not in ob for k in oa):
            missing = "a" if oa is None else "b"
            obs_state[i] = ("withheld", {"missing_in": missing, "expressions": sorted(oa or ob or {})[:5]})
        else:
            changed = sorted(k for k in oa if oa[k] != ob[k])
            obs_state[i] = ("changed", {"expressions": [{"expr": k, "a": oa[k], "b": ob[k]} for k in changed[:5]]}) \
                if changed else ("same", {"expressions": len(oa)})

    # 6. witnesses
    wit = _Witnesses(sigma, A, B, eng)

    # 7. defining context: demonstrated change, interchangeable change, unverified, undischarged external change
    own_chg, own_ichg, own_unv, own_ext = [False] * nA, [False] * nA, [False] * nA, [False] * nA
    witness_of = {}
    for i in range(nA):
        t = tgt[i]
        if t in (AMBIG, FAILED) or dangling[i] or \
                (cfg["proposals"] != "verify" and (info[i] or {}).get("how") == "proposed"):
            own_unv[i] = True                        # a match only reported settles nothing stated with it either
        elif t < 0:
            own_chg[i] = True
        else:
            st = local[i][0]
            if st == DIFF:
                w = wit.find(i, t)
                witness_of[i] = w
                if w and w.get("accepted") and w["direction"] == "both_ways" and not w.get("conditional"):
                    own_ichg[i] = True
                else:
                    own_chg[i] = True
            elif st == REPL:
                w = wit.find(i, t)
                witness_of[i] = w
                if w and w.get("accepted"):
                    if w["direction"] == "both_ways" and not w.get("conditional"):
                        own_ichg[i] = True
                    else:
                        own_chg[i] = True
                else:
                    own_unv[i] = True
            elif st in (UNKNOWN, NONINJ):
                w = wit.find(i, t) if st == NONINJ else None
                if w and w.get("accepted") and w.get("kind") == "identity":
                    witness_of[i] = w
                    local[i] = (SAME, [{"part": "statement", "state": "checked_in_lean", "witness": w["id"]}])
                else:
                    own_unv[i] = True
        for x in ext_refs[i]:
            if x in ext_changed:
                own_chg[i] = True
            elif x in ext_unobserved and "externals" not in allow:
                own_unv[i] = True
            elif x in ext_impl and x not in preserved and cfg["external_implementation_changes"] == "require_evidence":
                own_ext[i] = True
    dep_chg, dep_ichg, dep_unv, dep_ext = [False] * nA, [False] * nA, [False] * nA, [False] * nA
    out_chg, out_ichg, out_unv, out_ext = [False] * nA, [False] * nA, [False] * nA, [False] * nA
    for comp in order_comps:
        cset = set(comp) if len(comp) > 1 else None
        c = i_ = u = e = False
        for i in comp:
            for k in ctx_edges[i]:
                if cset is None or k not in cset:
                    c |= out_chg[k]
                    i_ |= out_ichg[k]
                    u |= out_unv[k]
                    e |= out_ext[k]
        if cset is not None:                         # a mutual block shares its members' own states
            c |= any(own_chg[i] for i in comp)
            i_ |= any(own_ichg[i] for i in comp)
            u |= any(own_unv[i] for i in comp)
            e |= any(own_ext[i] for i in comp)
        for i in comp:
            dep_chg[i], dep_ichg[i], dep_unv[i], dep_ext[i] = c, i_, u, e
            ext_here = any(x in ext_changed for x in ext_refs[i])
            if cset is None:
                dep_chg[i] = c or ext_here
            out_chg[i] = c or own_chg[i]
            out_ichg[i] = i_ or own_ichg[i]
            out_unv[i] = u or own_unv[i]
            # an equal observation of this declaration discharges an unchecked external body beneath it
            out_ext[i] = (e or own_ext[i]) and obs_state.get(i, ("",))[0] != "same"

    # 8. grounding: the proof and everything it rests on
    proof_same = [True] * nA
    all_edges = []
    for i, d in enumerate(DA):
        es = set(ctx_edges[i])
        if d["kind"] == "theorem" and not d.get("failed"):
            for c in d.get("vc", ()):
                k = A.resolve(c, i)
                if k is not None and k >= 0 and k != i:
                    es.add(k)
            t = tgt[i]
            if t >= 0 and not DB[t].get("failed"):
                if d.get("vd") != DB[t].get("vd"):
                    proof_same[i] = False
                else:
                    proof_same[i] = eng.same_consts(i, d.get("vc", ()), t, DB[t].get("vc", ()))[0] == SAME
        all_edges.append(sorted(es))
    g_chg = [False] * nA
    for comp in sccs(nA, all_edges):
        cset = set(comp)
        g = any(g_chg[k] for i in comp for k in all_edges[i] if k not in cset) or \
            any(out_chg[i] or out_ichg[i] or out_unv[i] or not proof_same[i] or tgt[i] < 0 for i in comp)
        for i in comp:
            g_chg[i] = g

    # 9. classes
    exceptions = {}
    for x in sigma.exceptions:
        exceptions.setdefault(x.get("declaration"), []).append(x)
    records = [None] * nA
    classes = {"M0": 0, "M1": 0, "M2": 0, "M3": 0}
    unresolved = {}
    counts = {"authored": 0, "generated": 0, "ambiguous_ownership": 0, "private": 0, "artifacts": 0,
              "artifacts_not_regenerated": 0}
    attr_changes, new_axioms, comp_changes, gaps, unlisted_moves, eval_changes = [], [], [], [], [], []
    missing_facts = {}
    presented = []
    reused_names = {}

    def miss(what):
        missing_facts[what] = missing_facts.get(what, 0) + 1

    def unresolve(rec, kind, detail=None):
        rec["status"] = "unresolved"
        rec.pop("class", None)
        rec["reason"] = {"kind": kind, "meaning": REASONS[kind][0], "question_for": REASONS[kind][1]}
        if detail:
            rec["reason"]["detail"] = detail

    for i in order:
        d = DA[i]
        t = tgt[i]
        inf = info[i] or {}
        rec = {"name": d["name"], "module": d["module"], "kind": d["kind"], "status": "classified"}
        records[i] = rec
        if d["own"] != "authored":
            rec["own"] = d["own"]
        if d.get("private"):
            rec["private"] = True
            counts["private"] += 1
        counts["authored" if d["own"] == "authored" else "generated" if d["own"] == "generated"
               else "ambiguous_ownership"] += 1
        art = is_artifact(d)
        if art:
            rec["artifact"] = True
            counts["artifacts"] += 1
        if t >= 0:
            db = DB[t]
            rec["target"] = {"name": db["name"], "module": db["module"]}
            rec["sigma"] = inf.get("how", "identity")
            if inf.get("module_unlisted") and db["module"] != d["module"]:
                rec["module_unlisted"] = True
                unlisted_moves.append(i)
        # -- no successor
        if t == REMOVED:
            rec.update({"class": "M3", "accounting": "intended_removal", "removal": inf.get("reason")})
        elif t == REPLACED:
            rec.update({"class": "M3", "accounting": "replaced_by_expression", "replacement": inf.get("replacement"),
                        "why": "no successor name; the expression that replaced it carries no promise by itself"})
            checks = [w["id"] for w in sigma.witnesses for b in w.get("bridges") or ()
                      if b.get("replaces") == d["name"] and b.get("definitional")]
            if checks:
                rec["replacement_checked_by"] = sorted(set(checks))[:5]
        elif t == FAILED:
            unresolve(rec, inf.get("reason") if inf.get("reason") in REASONS else "build_failed",
                      {"module": inf.get("module"), "diagnostic": inf.get("diagnostic"), "side": inf.get("side", "b")})
            rec["accounting"] = "unresolved"
        elif t == AMBIG:
            unresolve(rec, "sigma_ambiguous", {"candidates": inf.get("candidates"),
                                               **({"conflict": inf["conflict"]} if inf.get("conflict") else {})})
            rec["accounting"] = "unresolved"
        elif t == GONE:
            if i in ambiguous:
                unresolve(rec, "migration_evidence_missing",
                          {"candidates": [eng._where(DB[j]) for j in ambiguous[i][:8]],
                           "why": "several declarations have this structure and nothing chooses between them"})
                rec["accounting"] = "unresolved"
            elif art:
                rec.update({"accounting": "artifact_not_regenerated"})
                counts["artifacts_not_regenerated"] += 1
            else:
                rec.update({"class": "M3", "accounting": "gap",
                            "why": "no declaration of B is its successor under σ, and no removal is recorded"})
                gaps.append(i)
        else:
            st, diffs = local[i]
            if diffs:
                rec["local_diff"] = diffs[:6]
            rec["local"] = {SAME: "same", DIFF: "different", UNKNOWN: "unknown", NONINJ: "not_comparable",
                          REPL: "replaced_reference"}[st]
            closure = "unverified" if dep_unv[i] else "changed" if dep_chg[i] else \
                "interchangeable_change" if dep_ichg[i] else "same"
            if closure != "same":
                rec["closure"] = closure
                via = [DA[k]["name"] for k in ctx_edges[i] if out_chg[k] or out_ichg[k] or out_unv[k]]
                via += [x for x in ext_refs[i] if x in ext_changed or x in ext_unobserved]
                rec["upstream_via"] = via[:5]
            if d["kind"] == "theorem":
                rec["grounding"] = "changed" if g_chg[i] else "same"
                if not proof_same[i]:
                    rec["proof"] = "changed"
            elif g_chg[i]:
                rec["grounding"] = "changed"
            # attributes, axioms, computability
            adiff = _attr_diff(d, db, miss)
            xa, xb = d.get("axioms"), db.get("axioms")
            added = removed_ax = ()
            if xa is None or xb is None:
                miss("axioms")
            else:
                added = tuple(x for x in xb if x not in xa)
                removed_ax = tuple(x for x in xa if x not in xb)
                if added or removed_ax:
                    rec["axioms"] = {"added": list(added), "removed": list(removed_ax)}
            comp_lost = False
            if d.get("comp") is None or db.get("comp") is None:
                miss("comp")
            elif d["comp"] != db["comp"]:
                rec["computability"] = {"a": d["comp"], "b": db["comp"]}
                comp_lost = d["comp"] == "computable" and db["comp"] == "noncomputable"
            ob = obs_state.get(i)
            if ob:
                rec["observation"] = {"state": ob[0], **ob[1]}
            w = witness_of.get(i)
            moved = db["name"] != d["name"] or db["module"] != d["module"]
            # the class
            if st == DIFF:
                rec["accounting"] = "changed"
                if w and w.get("accepted"):
                    rec.update({"class": "M2", "witness": w["id"], "direction": w["direction"],
                                "transformation": w.get("transformation")})
                elif w and w.get("broken"):
                    unresolve(rec, "recovery_chain_broken", w["broken"])
                else:
                    rec["class"] = "M3"
            elif st == REPL:
                rec["accounting"] = "changed"
                if w and w.get("accepted"):
                    rec.update({"class": "M2", "witness": w["id"], "direction": w["direction"],
                                "transformation": w.get("transformation")})
                elif w and w.get("broken"):
                    unresolve(rec, "recovery_chain_broken", w["broken"])
                else:
                    unresolve(rec, "migration_evidence_missing",
                              {"why": "it is stated with a declaration that was replaced by an expression; whether "
                                      "the statement survives is decided only by a checked recovery",
                               "replaced": [x.get("at") for x in diffs if x.get("state") == "replaced"][:3]})
            elif st in (UNKNOWN, NONINJ) or dangling[i]:
                rec["accounting"] = "unresolved"
                if st == NONINJ:
                    unresolve(rec, "migration_evidence_missing",
                              {"why": "σ identifies two constants inside this declaration; its digests cannot show "
                                      "that the statement is the old one under σ",
                               "remedy": "compare.py recover with kind identity checks it in Lean"})
                else:
                    unresolve(rec, "dependency_unavailable", {"at": [x.get("at") for x in diffs if x.get("at")][:3]})
            elif dep_unv[i]:
                rec["accounting"] = "unresolved"
                root = _first_root(i, ctx_edges, own_unv, out_unv, records, DA)
                unresolve(rec, (root or {}).get("kind", "dependency_unavailable"),
                          {"why": "its defining context contains an unresolved declaration",
                           "via": rec.get("upstream_via")})
            elif dep_chg[i]:
                rec["accounting"] = "changed"
                wd = wit.find(i, t)
                if wd and wd.get("accepted"):
                    rec.update({"class": "M2", "witness": wd["id"], "direction": wd["direction"],
                                "transformation": wd.get("transformation")})
                else:
                    rec.update({"class": "M3", "why": "locally identical, upstream changed: its defining context "
                                                      "changed and no recovery at its own scope is recorded"})
            elif dep_ichg[i]:
                rec["accounting"] = "survivor"
                wd = wit.find(i, t)
                if wd and wd.get("accepted"):
                    rec.update({"class": "M2", "witness": wd["id"], "direction": wd["direction"]})
                elif cfg["interchangeable_upstream"] == "M2":
                    rec.update({"class": "M2", "direction": "both_ways", "basis": "interchangeable_upstream",
                                "own_scope_checked": False,
                                "why": "locally identical; every change in its defining context carries a recovery "
                                       "checked in both directions at that declaration's scope"})
                else:
                    unresolve(rec, "migration_evidence_missing",
                              {"why": "its defining context changed with both-ways recovery upstream; recovery at "
                                      "this declaration's own scope is not recorded"})
            else:
                rec["accounting"] = "survivor"
                literal = _literal_same(d, db)
                if not literal:
                    rec["references_renamed"] = True
                rec["class"] = "M1" if moved or adiff or not literal else "M0"
            # behaviour: applies whatever the structure says, to this declaration only
            if rec["status"] == "classified" and not art:
                if comp_lost:
                    rec.update({"class": "M3", "why": "computability lost: a consumer that evaluates it breaks",
                                "structural_class": rec.get("class")})
                    comp_changes.append(i)
                elif ob and ob[0] == "changed":
                    rec.update({"class": "M3", "why": "its evaluation changed", "structural_class": rec.get("class")})
                    eval_changes.append(i)
                elif ob and ob[0] == "withheld":
                    unresolve(rec, "observation_withheld", ob[1])
                elif dep_ext[i] or own_ext[i]:
                    if not (ob and ob[0] == "same"):
                        unresolve(rec, "observation_withheld",
                                  {"why": "an external definition beneath it changed its body under the same name and "
                                          "type; no checked preservation and no observation of this declaration is recorded",
                                   "externals": sorted(x for x in ext_refs[i] if x in ext_impl)[:5]})
            for x in exceptions.get(d["name"], ()):
                p = {"declaration": d["name"], "presented": {k: v for k, v in x.items() if not k.startswith("_")},
                     "granted_by_this_tool": False, "failure_preserved": rec.get("class") or rec["status"]}
                rec["owner_exception_presented"] = p["presented"]
                presented.append(p)
            if rec["status"] == "classified" and not art:
                if adiff:
                    rec["attributes"] = adiff
                    attr_changes.append(i)
                if added:
                    new_axioms.append(i)
            if inf.get("how") == "proposed":
                rec["proposed"] = True
                if cfg["proposals"] != "verify" or rec.get("class") not in ("M0", "M1"):
                    rec["proposal"] = rec.get("target")
                    unresolve(rec, "migration_evidence_missing",
                              {"why": "a mapping is proposed from structure alone"
                               + ("" if cfg["proposals"] != "verify" else " and did not verify as a rename"),
                               "proposed": rec.get("target")})
                    rec["accounting"] = "unresolved"
        # artifacts take their parent's standing, except where σ and the derivation disagree about the artifact
        if art and not inf.get("conflict"):
            pk = A.resolve(d["parent"], i) if d["parent"] else None
            prec = records[pk] if pk is not None and pk >= 0 else None
            own_class = rec.pop("class", None)
            rec["via_parent"] = d["parent"]
            if prec is None:
                if rec["status"] == "classified":
                    rec["class"] = own_class or "M3"
            elif prec["status"] == "unresolved":
                rec["status"] = "unresolved"
                rec["reason"] = dict(prec["reason"], via_parent=True)
            else:
                rec["status"] = "classified"
                rec.pop("reason", None)
                rec["class"] = prec.get("class")
            rec["accounting"] = rec.get("accounting") if rec.get("accounting") == "artifact_not_regenerated" \
                else "artifact_of_parent"
        if rec["status"] == "unresolved":
            k = rec["reason"]["kind"]
            unresolved[k] = unresolved.get(k, 0) + 1
        else:
            classes[rec["class"]] += 1

    # artifacts whose parent comes later in the order (a parent never depends on its artifact's record) are done
    # above because a parent precedes what refers to it only when referred to; settle the rest here
    for i in order:
        rec = records[i]
        if rec.get("artifact") and rec.get("via_parent"):
            pk = A.resolve(DA[i]["parent"], i)
            prec = records[pk] if pk is not None and pk >= 0 else None
            if prec is not None:
                want_status = prec["status"]
                want_class = prec.get("class")
                if rec["status"] != want_status or rec.get("class") != want_class:
                    if rec["status"] == "unresolved":
                        unresolved[rec["reason"]["kind"]] -= 1
                    else:
                        classes[rec["class"]] -= 1
                    rec["status"] = want_status
                    if want_status == "unresolved":
                        rec.pop("class", None)
                        rec["reason"] = dict(prec["reason"], via_parent=True)
                        unresolved[rec["reason"]["kind"]] = unresolved.get(rec["reason"]["kind"], 0) + 1
                    else:
                        rec.pop("reason", None)
                        rec["class"] = want_class
                        classes[want_class] += 1
    unresolved = {k: v for k, v in sorted(unresolved.items()) if v}

    # 10. the destination: additions, reuse
    a_names = A.by_name
    additions, new_artifacts, merges = [], 0, []
    for j, d in enumerate(DB):
        src = sources[j]
        if len(src) > 1:
            merges.append(j)
        if src:
            if d["name"] in a_names and not any(DA[i]["name"] == d["name"] for i in src):
                reused_names[d["name"]] = {"name": d["name"], "module": d["module"],
                                           "now_the_successor_of": [DA[i]["name"] for i in src[:3]]}
            continue
        if is_artifact(d):
            new_artifacts += 1
            continue
        additions.append(j)
        if d["name"] in a_names:
            reused_names[d["name"]] = {"name": d["name"], "module": d["module"], "now_the_successor_of": []}
    for n, entry_id in sigma.reused.items():
        if n in reused_names:
            reused_names[n]["recorded_by"] = entry_id
    for n, r in reused_names.items():
        for i in a_names.get(n, ()):
            records[i]["reused"] = True
            r["was"] = records[i].get("class") or records[i]["status"]

    # 11. upstream changes, each once
    upstream = _upstream(A, DA, ctx_edges, ext_refs, own_chg, own_ichg, records, witness_of, ext_changed, ext_impl,
                         ext_proof, preserved, cfg, tgt, DB, eng)

    # 12. coverage, finding, version, action
    n_unres = sum(unresolved.values())
    exclusions = []
    for what, n in sorted(missing_facts.items()):
        exclusions.append({"what": f"{what} not compared", "declarations": n,
                           "why": "the facts of at least one side do not record them",
                           "allowed": what in allow})
    if no_boundary and all_ext:
        exclusions.append({"what": "external boundary not compared", "constants": len(all_ext),
                           "why": "a side has no externals.jsonl: the defining context is verified inside Cascade only",
                           "allowed": "externals" in allow})
    if A.failures:
        exclusions.append({"what": "modules of A that could not be read", "modules": sorted(A.failures)[:cap],
                           "count": len(A.failures), "why": "their declarations are not in the domain",
                           "allowed": "unread_modules" in allow})
    if not B.observed and A.observed:
        exclusions.append({"what": "observations", "why": "B records no observations", "allowed": False})
    blocking = [e for e in exclusions if not e.get("allowed")]
    domain_complete = not A.failures
    coverage = {"declarations_a": nA, "declarations_b": nB,
                "classified": nA - n_unres, "unresolved": n_unres, "unresolved_by_reason": unresolved,
                "authored": counts["authored"], "generated": counts["generated"], "private": counts["private"],
                "ambiguous_ownership": counts["ambiguous_ownership"],
                "artifacts_accounted_with_parent": counts["artifacts"],
                "artifacts_not_regenerated": counts["artifacts_not_regenerated"], "artifacts_new_in_b": new_artifacts,
                "domain_complete": domain_complete, "exclusions": exclusions,
                "observations": {"a": len(A.observations), "b": len(B.observations),
                                 "compared": sum(1 for v in obs_state.values() if v[0] != "withheld"),
                                 "withheld": sum(1 for v in obs_state.values() if v[0] == "withheld")},
                "external_constants": len(all_ext), "external_unobserved": len(ext_unobserved)}

    def names(idx, D=DA):
        return {"count": len(idx), "names": [D[i]["name"] for i in idx[:cap]], "truncated": len(idx) > cap}
    level, why = 0, []
    if additions:
        level, why = max(level, 1), why + [f"{len(additions)} additions"]
    if classes["M1"]:
        level, why = max(level, 1), why + [f"{classes['M1']} verified migrations (M1)"]
    if new_axioms:
        level, why = max(level, 1), why + [f"{len(new_axioms)} declarations newly require a permitted axiom"]
    if attr_changes:
        level, why = max(level, 1), why + [f"{len(attr_changes)} attribute changes"]
    if classes["M2"] or classes["M3"]:
        level, why = 2, why + [f"{classes['M2']} M2 and {classes['M3']} M3 among A's declarations"]
    final = n_unres == 0 and (domain_complete or "unread_modules" in allow) and not any(
        e for e in blocking if e["what"] != "modules of A that could not be read")
    version = {"status": "proposed" if final else "lower_bound", "level": LEVELS[level], "because": why}
    if not final:
        version["no_number_because"] = ([f"{n_unres} declarations are unresolved"] if n_unres else []) + \
            [e["what"] for e in blocking]
    nonstandard = sorted({x for i in new_axioms for x in records[i]["axioms"]["added"] if x not in STANDARD_AXIOMS})
    complete = not gaps and n_unres == 0
    finding = {"classes": classes, "additions": names(additions, DB), "merged_into": names(merges, DB),
               "reused": sorted(reused_names.values(), key=lambda r: r["name"])[:cap], "reused_count": len(reused_names),
               "sigma": dict(sigma.summary(), digest=sigma.digest()),
               "complete": complete,
               "gaps": names(gaps), "unlisted_moves": names(unlisted_moves),
               "proposed_mappings": [{"old": eng._where(DA[i]), "new": eng._where(DB[j]),
                                      "counts": records[i]["status"] == "classified"}
                                     for i, j in sorted(proposals.items())][:cap],
               "proposed_count": len(proposals), "ambiguous_matches": len(ambiguous),
               "upstream_changes": upstream[:cap], "upstream_change_count": len(upstream),
               "attribute_changes": names(attr_changes), "new_axioms": names(new_axioms),
               "nonstandard_axioms": nonstandard,
               "computability_lost": names(comp_changes), "evaluation_changed": names(eval_changes),
               "grounding_changed": sum(1 for i in range(nA) if g_chg[i]),
               "proofs_changed": sum(1 for i in range(nA) if not proof_same[i]),
               "external_mappings": eng.notes[:cap],
               "owner_exceptions_presented": presented,
               "version": version}
    result["coverage"] = coverage
    result["finding"] = finding
    result["action"] = _action(finding, coverage, unresolved)
    mode = cfg["records"]
    if mode == "all":
        result["records"] = records
    elif mode == "changed":
        result["records"] = [r for r in records if r.get("class") != "M0" or len(r) > 6]
    else:
        result["records"] = []
    result["_internal"] = {"tgt": tgt, "sources": sources, "local": local}


def _literal_same(d, db):
    """Equal without σ: the same constants by name, not only under the mapping (else the source must migrate)."""
    return all(d.get(k) == db.get(k) for k in ("tc", "tn", "ts", "tns", "vc", "vn", "vs", "vns", "ctors", "fields",
                                               "ctor", "all")
               if not (k in ("vc", "vn", "vs", "vns") and d["kind"] == "theorem"))


def _attr_diff(d, db, miss):
    aa, ab = d.get("attrs"), db.get("attrs")
    if aa is None or ab is None:
        miss("attrs")
        return None
    keys = ("simp", "instance", "inst_prio", "reducibility", "ext", "scoped")
    if aa.get("_partial") or ab.get("_partial"):
        miss("attrs (simp, ext, priority)")
        keys = ("instance", "reducibility")
    diff = {k: {"a": aa.get(k), "b": ab.get(k)} for k in keys if aa.get(k) != ab.get(k)}
    return diff or None


def _first_root(i, ctx_edges, own_unv, out_unv, records, DA):
    """The reason of an unresolved declaration in `i`'s defining context."""
    seen, todo = {i}, [i]
    while todo:
        k = todo.pop()
        for m in ctx_edges[k]:
            if m in seen or not out_unv[m]:
                continue
            if own_unv[m] and records[m] is not None and records[m].get("reason"):
                return records[m]["reason"]
            seen.add(m)
            todo.append(m)
    return None


def _upstream(A, DA, ctx_edges, ext_refs, own_chg, own_ichg, records, witness_of, ext_changed, ext_impl, ext_proof,
              preserved, cfg, tgt, DB, eng):
    """Each underlying change once, with the declarations whose defining context it reaches."""
    n = len(DA)
    rev = [[] for _ in range(n)]
    for i, es in enumerate(ctx_edges):
        for k in es:
            rev[k].append(i)
    budget = [cfg["affected_budget"]]

    def reach(starts):
        seen, todo, complete = set(starts), list(starts), True
        while todo:
            if budget[0] <= 0:
                complete = False
                break
            k = todo.pop()
            budget[0] -= 1
            for m in rev[k]:
                if m not in seen:
                    seen.add(m)
                    todo.append(m)
        return seen, complete

    def entry(kind, name, starts, exclude, **more):
        seen, complete = reach(starts)
        aff = sorted(DA[i]["name"] for i in seen if i not in exclude and not is_artifact(DA[i]))
        return dict(kind=kind, name=name, affected_count=len(aff), affected=aff[:cfg["name_cap"]],
                    affected_listing="complete" if complete else "stopped at the budget: a lower bound", **more)
    out = []
    for i in range(n):
        if (own_chg[i] or own_ichg[i]) and tgt[i] >= 0 and not is_artifact(DA[i]) and \
                not any(x in ext_changed for x in ext_refs[i]):
            rec = records[i]
            w = witness_of.get(i)
            out.append(entry("definition_changed" if DA[i]["kind"] != "theorem" else "statement_changed",
                             DA[i]["name"], [i], {i}, module=DA[i]["module"], **{"class": rec.get("class")},
                             recovery=(w or {}).get("direction") if w and w.get("accepted") else None))
    users = {}
    for i, xs in enumerate(ext_refs):
        for x in xs:
            if x in ext_changed or x in ext_impl or x in ext_proof:
                users.setdefault(x, []).append(i)
    owners = cfg["external_owners"]
    for x in sorted(users):
        kind = "external_type_changed" if x in ext_changed else \
            "external_implementation_changed" if x in ext_impl else "external_proof_changed"
        e = entry(kind, x, users[x], set(), owner=owners.get(x.split(".")[0], "other"),
                  now=eng.external(x), root=((A.externals or {}).get(x) or {}).get("root"))
        if kind == "external_implementation_changed":
            e["preservation"] = "checked" if x in preserved else "not recorded"
        if kind == "external_proof_changed":
            e["note"] = "proof-only churn: a toolchain observation, no Cascade class depends on it"
        out.append(e)
    out.sort(key=lambda e: (-e["affected_count"], e["name"]))
    return out


def _action(finding, coverage, unresolved):
    out = []
    if unresolved:
        by = {}
        for kind, n in unresolved.items():
            by.setdefault(REASONS[kind][1], []).append(f"{n} {kind}")
        out.append("Unresolved declarations are residual questions for work that is authorized to need them: "
                   + "; ".join(f"{who}: {', '.join(v)}" for who, v in sorted(by.items()))
                   + ". Nothing is settled because nobody looked.")
    if finding["gaps"]["count"]:
        out.append(f"{finding['gaps']['count']} declarations of A have no successor and no removal given: give "
                   "the removal with its reason, or the mapping, in an entry (--evidence).")
    if finding["classes"]["M2"] or finding["classes"]["M3"]:
        out.append("M2 and M3 changes to adopted mathematics outside a candidate are refused at integration until "
                   "the edition arrangements are activated; adoption is the Owner's alone.")
    if finding["nonstandard_axioms"]:
        out.append("An axiom outside propext, Classical.choice and Quot.sound is refused by the corpus check.")
    if finding["owner_exceptions_presented"]:
        out.append("An Owner exception was presented. This tool records it and does not grant it: the failure stands "
                   "until the Owner's ruling is confirmed at its source.")
    if finding["version"]["status"] == "lower_bound":
        out.append("No version number: only a lower bound, until nothing is unresolved and nothing is excluded.")
    if not out:
        out.append("None: every declaration is accounted for mechanically.")
    return {"warranted": out, "authority": "This result grants no authority. Integration follows ENGINEERING.md §5 "
            "and the commission that owns the sources; adoption and exceptions are the Owner's."}


# ------------------------------------------------------------------------------------- recovery witnesses

class _Witnesses:
    """Recorded recovery witnesses, looked up by the old declaration, checked against the endpoint facts and
    composed along a chain in the recovery direction only."""

    def __init__(self, sigma, A, B, eng):
        self.A, self.B, self.eng = A, B, eng
        self.by_old = {}
        for w in sigma.witnesses:
            self.by_old.setdefault((w.get("old") or {}).get("name"), []).append(w)
        self.memo = {}

    @staticmethod
    def sound(w):
        """A witness counts only when it is whole: checked, directional, pinned, made by an identified tool, with
        its scope, and its transformations among the recognized ones."""
        if w.get("schema") != WITNESS_SCHEMA or not w.get("checked"):
            return "not a checked witness"
        if w.get("direction") not in ("one_way", "both_ways"):
            return "no direction"
        if not (w.get("pinned") or {}).get("revision") and not (w.get("pinned") or {}).get("facts_digest"):
            return "not pinned at a revision"
        if not (w.get("tools") or {}).get("recover"):
            return "no tool digest"
        if any(t not in ADAPTERS for t in w.get("transformation") or ["?"]):
            return "a transformation outside the recognized set"
        if "binders" not in (w.get("old") or {}) or "binders" not in (w.get("new") or {}):
            return "the scope (complete binders) is not recorded"
        body = {k: v for k, v in w.items() if k not in ("id", "_entry")}
        if w.get("id") != digest_obj(body)[:16]:
            return "the record does not match its own digest"
        return None

    def _matches(self, end, d, side):
        """Does a witness endpoint describe this declaration's facts (same structure, same constants under σ)?"""
        t = end.get("type") or {}
        if t.get("d") != d.get("td"):
            return False
        if tuple(t.get("c", ())) != tuple(d.get("tc") or ()) or any(tuple(t.get(key, ())) != tuple(d.get("t" + short) or ())
                                                                  for key, short in LITERALS):
            return False                         # a witness is pinned: its endpoint names are the endpoint's own
        if "value_d" in end and end["value_d"] is not None and d.get("vd") is not None and end["value_d"] != d["vd"]:
            return False
        return True

    def find(self, i, t):
        key = (i, t)
        if key in self.memo:
            return self.memo[key]
        got = self.memo[key] = self._find(i, t)
        return got

    def _find(self, i, t):
        da, db = self.A.decls[i], self.B.decls[t]
        first = self.by_old.get(da["name"])
        if not first:
            return None
        broken = None
        for w in first:
            chain, cur, why = [w], w, None
            for _ in range(16):
                bad = self.sound(cur)
                if bad:
                    why = {"at": cur.get("id"), "why": bad}
                    break
                new = cur.get("new") or {}
                if new.get("name") == db["name"] and self._matches(new, db, "b"):
                    break
                nxt = [x for x in self.by_old.get(new.get("name"), ()) if x is not cur and x not in chain]
                # the join: the next witness must start from exactly what this one ends at (M0/M1 alignment)
                nxt = [x for x in nxt if (x.get("old") or {}).get("type") == new.get("type")
                       and (x.get("old") or {}).get("binders") == new.get("binders")]
                if not nxt:
                    why = {"at": cur.get("id"), "why": "the witness ends at " + str(new.get("name"))
                           + ", which is not this declaration's successor as B has it, and no recorded witness "
                             "continues from exactly that statement"}
                    break
                cur = nxt[0]
                chain.append(cur)
            else:
                why = {"why": "the chain does not end"}
            if why is None and not self._matches(chain[0].get("old") or {}, da, "a"):
                why = {"at": chain[0].get("id"), "why": "the witness was checked against another statement of "
                       + da["name"] + " than A has"}
            if why is None:
                direction = "both_ways" if all(x["direction"] == "both_ways" for x in chain) else "one_way"
                conditional = any(x.get("constraints") for x in chain)
                trans = [tr for x in chain for tr in x.get("transformation", ())]
                return {"accepted": True, "id": chain[0]["id"] if len(chain) == 1 else
                        "chain:" + "+".join(x["id"] for x in chain), "direction": direction, "transformation": trans,
                        "kind": chain[0].get("kind"), "chain": [x["id"] for x in chain],
                        "conditional": conditional, "constraints": [c for x in chain for c in x.get("constraints") or ()],
                        "scope": (chain[0].get("old") or {}).get("binders")}
            broken = broken or why
        return {"accepted": False, "broken": broken}


# ------------------------------------------------------------------------------- checked recovery (Lean)

RECOVER_RE = re.compile(r"CASCADE-RECOVER (\{.*\})\s*$", re.S)


def _lean_str(text):
    return json.dumps(text, ensure_ascii=False)


def recover_source(requests, imports):
    """The Lean file that checks a batch of recovery requests in the head revision, and each request's line span.

    A request is a dict:
      {"kind": "theorem", "old": {"name": OLD, "statement": TEXT}, "new": NEW, "adapter": TEXT|None,
       "converse": TEXT|None, "levels": [..]}
      {"kind": "definition", "old": {"name": OLD, "source": "(n : Nat) : Nat := n + 1"}, "new": NEW,
       "statement": "∀ n, OLD n = NEW n" (the token OLD stands for the rebuilt old definition),
       "adapter": TEXT, "constraints": [binder texts declared as the scope], "levels": [..]}
    Statements and sources are written with the head's names (σ applied); the driver checks the printed digests
    against the facts of both revisions.  Optional, for a declaration the head replaced by an expression:
      "defs": {TOKEN: {"name": OLD DECL, "source": "(w : World) : Fin 3 → Bool := fun s => (w s).conn"}}
        rebuilds it (its digests are checked against A's row); TOKEN stands for it in every text of the request;
      "bridges": [{"replaces": OLD DECL, "statement": "∀ w, TOKEN w = flip connects w", "proof": "fun _ => rfl"}]
        proved by definitional unfolding alone;
      "open": [namespaces] opened for the request's texts."""
    dump = (HERE / "Dump.lean").read_text(encoding="utf-8")
    digests = dump[dump.index("/-! ## digests -/"):dump.index("/-! ## reading a module -/")]
    body = (HERE / "Recover.lean").read_text(encoding="utf-8")
    body = "\n".join(line for line in body.splitlines() if not line.startswith("import ")).replace("--@DIGESTS@", digests)
    out = "".join(f"import {m}\n" for m in imports) + "import Lean\n" + body + "\n"
    spans = []
    for k, r in enumerate(requests):
        start = out.count("\n") + 1
        tn = f"cascade_recover_{k}"
        lv = r.get("levels") or []
        out += "section\n" + (f"universe {' '.join(lv)}\n" if lv else "")
        if r.get("open"):
            out += f"open {' '.join(r['open'])}\n"
        toks = {t: f"cascade_recover_{k}_{t}" for t in (r.get("defs") or {})}

        def sub(text, toks=toks):
            for t, n in toks.items():
                text = re.sub(r"(?<![\w.'])" + re.escape(t) + r"(?![\w.'])", n, text)
            return text
        r = dict(r, old=dict(r["old"]))
        for key in ("adapter", "converse", "statement"):
            if r.get(key):
                r[key] = sub(r[key])
        if r["old"].get("statement"):
            r["old"]["statement"] = sub(r["old"]["statement"])
        for t, dd in (r.get("defs") or {}).items():
            out += f"def {toks[t]} {sub(dd['source'])}\n#cascade_recover_aux {_lean_str(toks[t])}\n"
        for j, br in enumerate(r.get("bridges") or ()):
            bn = f"cascade_recover_{k}_bridge{j}"
            out += f"theorem {bn} : {sub(br['statement'])} :=\n  {sub(br['proof'])}\n"
            out += f"#cascade_recover_bridge {_lean_str(bn)}\n"
        if r.get("kind", "theorem") == "theorem":
            adapter = r.get("adapter") or f"by intros; apply {r['new']} <;> assumption"
            out += f"theorem {tn} : {r['old']['statement']} :=\n  {adapter}\n"
            out += (f"#cascade_recover_theorem {_lean_str(tn)} {_lean_str(r['new'])} {_lean_str(r['old']['name'])} "
                    f"{_lean_str(r.get('converse') or '')}\n")
        else:
            od = f"cascade_recover_old_{k}"
            stmt = re.sub(r"\bOLD\b", od, r["statement"])
            out += f"def {od} {r['old']['source']}\n"
            out += f"theorem {tn} : {stmt} :=\n  {r.get('adapter') or 'by intros; rfl'}\n"
            out += f"#cascade_recover_def {_lean_str(tn)} {_lean_str(od)} {_lean_str(r['new'])}\n"
        out += "end\n"
        spans.append((start, out.count("\n")))
    return out, spans


def run_recover(requests, imports, env=None, lean="lean", workdir=None, timeout=900):
    """Run the checks in Lean: one raw outcome per request ({"printed": {...}} and/or {"errors": [...]}), or an
    execution failure for the whole batch (Release rule 1: a check that could not run is failed, never skipped)."""
    import subprocess
    import tempfile
    text, spans = recover_source(requests, imports)
    with tempfile.TemporaryDirectory(prefix="recover-", dir=workdir) as tmp:
        path = pathlib.Path(tmp) / "Recover_batch.lean"
        path.write_text(text, encoding="utf-8")
        try:
            p = subprocess.run([lean, "--json", str(path)], env=env, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return {"execution": {"status": "timeout", "reason": f"Lean did not finish in {timeout}s"}}
        except OSError as exc:
            return {"execution": {"status": "could_not_run", "reason": str(exc)}}
    msgs = []
    for line in p.stdout.splitlines():
        try:
            msgs.append(json.loads(line))
        except ValueError:
            continue
    body_end = spans[0][0] if spans else 10 ** 9
    early = [m for m in msgs if m.get("severity") == "error" and (m.get("pos") or {}).get("line", 0) < body_end]
    if early or (p.returncode and not msgs):
        return {"execution": {"status": "could_not_run", "reason": "the checker did not elaborate",
                              "diagnostic": ([m.get("data") for m in early] or [p.stderr[-2000:]])[:5]}}
    outcomes = []
    for (a, b) in spans:
        mine = [m for m in msgs if a <= (m.get("pos") or {}).get("line", 0) <= b]
        o = {"errors": [str(m.get("data"))[:600] for m in mine if m.get("severity") == "error"]}
        for m in mine:
            got = RECOVER_RE.search(str(m.get("data", "")))
            if got:
                doc = json.loads(got.group(1))
                if "aux" in doc:
                    o.setdefault("aux", {})[doc["aux"]] = doc
                elif "bridge" in doc:
                    o.setdefault("bridges", []).append(doc)
                else:
                    o["printed"] = doc
        outcomes.append(o)
    return {"execution": {"status": "completed", "reason": None}, "outcomes": outcomes}


AUX_PROOF = re.compile(r"\._proof_\d+$")


def _proofs_as_one(names):
    """Abstracted auxiliary proofs (`X._proof_1`) are named after whichever declaration first needed that
    proposition, so a rebuilt declaration's are named differently; by proof irrelevance only their position,
    fixed by the equal skeleton, matters."""
    return [("<auxiliary proof>" if n and AUX_PROOF.search(n) else n) for n in names]


def _end(printed_side, facts_row, mapped_consts, value=False, mapped_lits=None):
    """Does a printed endpoint (σ-applied names) describe this row of the facts?"""
    key_d, key_c = ("vd", "vc") if value else ("td", "tc")
    side = printed_side.get("value") if value else printed_side
    if side is None or facts_row is None:
        return False
    if mapped_lits is not None and list(side.get("nl", ())) != list(mapped_lits):
        return False
    return side.get("d") == facts_row.get(key_d) and \
        _proofs_as_one(side.get("c", ())) == _proofs_as_one(mapped_consts)


def recover(requests, a, b, evidence=None, imports=(), env=None, lean="lean", workdir=None, raw=None):
    """Checked directional recovery: each request becomes a pinned witness (`CASCADE-RECOVER-WITNESS-1`) or a
    rejection with its reasons.  `a`, `b` are the facts of the two revisions (the old statement must be A's
    statement under σ, the new one B's).  A rejection establishes nothing about inequivalence."""
    A, B = as_facts(a), as_facts(b)
    sigma = evidence if isinstance(evidence, Sigma) else Sigma(entries_of(evidence))
    eng = _Engine(A, B, sigma, dict(DEFAULT_CONFIG))
    ran = raw or run_recover(requests, imports, env=env, lean=lean, workdir=workdir)
    out = {"schema": "CASCADE-RECOVERY-1", "execution": ran["execution"], "witnesses": [], "rejected": [],
           "tools": tool_digests(), "pinned": {"a": A.identity, "b": B.identity}}
    if ran["execution"]["status"] != "completed":
        out["check"] = check_record("checked recovery", execution=ran["execution"])
        return out

    def mapped(row, key, aux=None):
        i = row["i"]
        got = []
        for x in row.get(key, ()):
            if aux and x in aux:
                got.append(aux[x])
                continue
            st, t = eng.map_const(x, i)
            got.append(None if st != SAME else t if isinstance(t, str) else B.decls[t]["name"])
        return got

    def row_of(F, name):
        ix = F.by_name.get(name) or ()
        return F.decls[ix[0]] if len(ix) == 1 else None
    for k, (r, o) in enumerate(zip(requests, ran["outcomes"])):
        kind = r.get("kind", "theorem")
        why = list(o.get("errors") or ())
        pr = o.get("printed")
        old_name = r["old"]["name"]
        ra, rb = row_of(A, old_name), row_of(B, r["new"])
        # declarations replaced by an expression, rebuilt: each must be A's own declaration, under σ
        aux, replacements = {}, []
        for t, dd in (r.get("defs") or {}).items():
            n = f"cascade_recover_{k}_{t}"
            aux[dd["name"]] = n
        for t, dd in (r.get("defs") or {}).items():
            n, row_ = aux[dd["name"]], row_of(A, dd["name"])
            got = (o.get("aux") or {}).get(n)
            if row_ is None:
                why.append(f"{dd['name']} is not (uniquely) a declaration of A")
            elif got is None:
                why.append(f"the rebuilt {dd['name']} did not elaborate")
            elif not (_end(got["type"], row_, mapped(row_, "tc", aux), mapped_lits=mapped(row_, "tn", aux))
                      and _end(got, row_, [x if x is not None or not AUX_PROOF.search(c) else c
                                           for c, x in zip(row_.get("vc", ()), mapped(row_, "vc", aux))],
                               value=True, mapped_lits=mapped(row_, "vn", aux))):
                why.append(f"the rebuilt {dd['name']} is not A's declaration under σ")
            else:
                replacements.append({"name": dd["name"], "source": dd["source"],
                                     "type": {"d": row_["td"], "c": list(row_["tc"])}, "value_d": row_.get("vd")})
        bridges = []
        for br, got in zip(r.get("bridges") or (), o.get("bridges") or ()):
            if not got.get("definitional"):
                why.append(f"the bridge {br['statement']} is not definitional: it uses {got.get('other_constants')}")
            bridges.append({"replaces": br.get("replaces"), "statement": br["statement"], "proof": br["proof"],
                            "definitional": bool(got.get("definitional")), "digest": got["statement"].get("d")})
        if len(bridges) != len(r.get("bridges") or ()):
            why.append("a bridge did not check")
        if pr is None:
            why.append("the check did not complete for this request")
        else:
            why += pr.get("bad") or []
            if ra is None:
                why.append(f"{old_name} is not (uniquely) a declaration of A")
            elif not _end(pr["old"], ra, mapped(ra, "tc", aux), mapped_lits=mapped(ra, "tn", aux)):
                why.append("the checked old statement is not A's statement under σ")
            elif kind == "definition" and not _end(pr["old"], ra, mapped(ra, "vc"), value=True,
                                                   mapped_lits=mapped(ra, "vn")):
                why.append("the rebuilt old definition's body is not A's under σ")
            if rb is None:
                why.append(f"{r['new']} is not (uniquely) a declaration of B")
            elif not _end(pr["new"], rb, rb.get("tc", ()), mapped_lits=rb.get("tn", ())):
                why.append("the new result printed is not B's")
            if kind == "definition":
                declared = [c.strip() for c in r.get("constraints") or ()]
                checked = [c.get("text", "").strip() for c in pr.get("constraints") or ()]
                if len(declared) != len(checked) or any(c not in d and d not in c for c, d in zip(checked, declared)):
                    why.append("the checked scope's constraints are not the declared ones: "
                               f"checked {checked}, declared {declared} (a constraint dropped silently is no "
                               "equivalence at the old scope)")
            if kind == "theorem" and r.get("converse") and "converse_tags" not in pr:
                why.append("the converse did not check")
        if why:
            out["rejected"].append({"request": r, "why": why,
                                    "establishes": "nothing: a failed or refused check is no proof of inequivalence"})
            continue
        if kind == "theorem":
            direction = "both_ways" if r.get("converse") else "one_way"
            trans = sorted(set(pr.get("tags") or ()) | set(pr.get("converse_tags") or ()))
            cons = []
        else:
            direction = "both_ways"
            trans = ["pointwise_eq" if pr.get("mode") == "eq" else "pointwise_iff"]
            cons = pr.get("constraints") or []
        trans = [t for t in trans if t in ADAPTERS] or ["identity_under_sigma"]
        if replacements:
            trans = sorted(set(trans) | {"definitional"})
        w = {"schema": WITNESS_SCHEMA, "kind": kind, "checked": True, "direction": direction,
             "transformation": trans, "constraints": cons,
             "old": {"name": old_name, "module": ra["module"], "type": {"d": ra["td"], "c": list(ra["tc"])},
                     "value_d": ra.get("vd") if kind == "definition" else None, "binders": pr["old"].get("binders")},
             "new": {"name": rb["name"], "module": rb["module"], "type": {"d": rb["td"], "c": list(rb["tc"])},
                     "value_d": rb.get("vd") if kind == "definition" else None, "binders": pr["new"].get("binders")},
             "pinned": {"revision": {"a": A.identity, "b": B.identity},
                        "facts_digest": {"a": A.facts_digest, "b": B.facts_digest}},
             "axioms": pr.get("axioms"),
             "replacements": replacements, "bridges": bridges,
             "discharged_outright": pr.get("discharged_outright") or [],
             "tools": dict(tool_digests(), dump=file_sha(HERE / "Dump.lean")),
             "source": {k: r.get(k) for k in ("adapter", "converse", "statement") if r.get(k)} |
                       {"old": r["old"]} | {k2: r[k2] for k2 in ("defs", "bridges", "open") if r.get(k2)}}
        w["id"] = digest_obj(w)[:16]
        out["witnesses"].append(w)
    out["check"] = check_record("checked recovery", execution={"status": "completed"},
                                finding={"established": not out["rejected"],
                                         "observed": {"witnesses": len(out["witnesses"]),
                                                      "rejected": len(out["rejected"])}})
    return out


# ------------------------------------------------------------------------------------ applications

def verify_relocation(a, b, sigma, config=None):
    """The engine restricted to M0 and M1 (preservation under the intended renaming).  Certified only
    when B's declarations are exactly σ of A's (authored, private and generated alike), every type, value,
    constructor and field is equal under σ by name, attributes are equal under σ and axioms are unchanged.
    Anything else is a refusal naming the declarations.  `sigma` is a mapping, a plan or entries; no
    mapping is proposed from structure here."""
    cfg = dict(config or {})
    cfg["proposals"], cfg["records"] = "off", "all"
    a, b = as_facts(a), as_facts(b)
    res = compare(a, b, sigma, cfg, operation="verify_relocation")
    if res["execution"]["status"] != "completed":
        res["certified"] = False
        res["check"] = check_record("relocation preserved under σ", execution=res["execution"])
        return res
    A, B = a, b
    internal = res["_internal"]
    refusals = {}

    def refuse(kind, name):
        refusals.setdefault(kind, []).append(name)
    for rec in res["records"] if res["inputs"]["config"]["records"] == "all" else ():
        if rec["status"] == "unresolved":
            refuse("unresolved:" + rec["reason"]["kind"], rec["name"])
        elif rec.get("accounting") == "artifact_not_regenerated":
            refuse("generated declaration without its counterpart", rec["name"])
        elif rec["class"] in ("M2", "M3"):
            refuse({"gap": "disappeared", "intended_removal": "removed"}.get(rec.get("accounting"), "changed")
                   + f" ({rec['class']})", rec["name"])
        else:
            if rec.get("attributes"):
                refuse("attributes differ under σ", rec["name"])
            if rec.get("axioms"):
                refuse("axioms changed", rec["name"])
            if rec.get("module_unlisted"):
                refuse("moved to a module σ does not name", rec["name"])
            if rec.get("proposed"):
                refuse("mapping not in σ", rec["name"])
            if rec.get("local") not in (None, "same"):
                refuse("structure differs under σ", rec["name"])
            if rec.get("computability"):
                refuse("computability changed", rec["name"])
    for j, src in enumerate(internal["sources"]):
        if not src:
            refuse("generated in B without a counterpart in A" if is_artifact(B.decls[j])
                   else "added in B (not σ of any declaration of A)", B.decls[j]["name"])
        elif len(src) > 1:
            refuse("two declarations of A map to one of B", B.decls[j]["name"])
    excl = [e["what"] for e in res["coverage"]["exclusions"] if not e.get("allowed")]
    for what in excl:
        refuse("not compared: " + what, "(coverage)")
    certified = not refusals
    res["certified"] = certified
    res["refusals"] = {k: {"count": len(v), "names": v[:res["inputs"]["config"]["name_cap"]]}
                       for k, v in sorted(refusals.items())}
    res["check"] = check_record("relocation preserved under σ", execution={"status": "completed"},
                                finding={"established": certified,
                                         "expected": "B is exactly σ of A, structure, attributes and axioms equal under σ",
                                         "observed": "as expected" if certified else sorted(refusals)})
    res["action"] = {"warranted": ["None: the relocation is certified."] if certified else
                     ["The relocation is not certified. Correct the mapping or the sources and verify again; a "
                      "repeat of the same inputs will find the same."],
                     "authority": res["action"]["authority"]}
    return res


def synchronization_plan(pin, workspace, target, evidence=None, config=None):
    """What bringing a workspace pinned at `pin` up to `target` would do: σ composed
    from the pin, what it rewrites in the workspace's own declarations, and what it cannot: references to names
    removed, changed or reused since, the workspace's new names that main has since taken, and declarations both
    sides changed.  The plan is bound to its three inputs, changes nothing and grants no authority."""
    pin, workspace, target = as_facts(pin), as_facts(workspace), as_facts(target)
    cfg = dict(config or {})
    main = compare(pin, target, evidence, cfg, operation="synchronization:main")
    mine = compare(pin, workspace, None, dict(cfg, proposals="off"), operation="synchronization:workspace")
    plan = {"schema": SYNC_SCHEMA, "execution": {"status": "completed", "reason": None},
            "bound_to": {"pin": pin.identity, "workspace": workspace.identity, "target": target.identity,
                         "tools": tool_digests()},
            "grants_authority": False}
    for part in (main, mine):
        if part["execution"]["status"] != "completed":
            plan["execution"] = part["execution"]
            return plan
    mrec = {(r["module"], r["name"]): r for r in main["records"]}
    wrec = {(r["module"], r["name"]): r for r in mine["records"]}
    by_name = {}
    for r in main["records"]:
        by_name.setdefault(r["name"], []).append(r)
    reused = {r["name"] for r in main["finding"]["reused"]}
    main_added = {target.decls[j]["name"] for j, s in enumerate(main["_internal"]["sources"]) if not s}
    own_new = [workspace.decls[j] for j, s in enumerate(mine["_internal"]["sources"]) if not s]
    own_changed = [(k, r) for k, r in wrec.items() if r.get("class") not in ("M0",) or r["status"] == "unresolved"]
    rewrites, cannot, conflicts, name_conflicts = {}, [], [], []
    for k, r in own_changed:
        m = mrec.get(k)
        if m is not None and (m["status"] == "unresolved" or m.get("class") != "M0"):
            conflicts.append({"name": r["name"], "module": r["module"],
                              "workspace": r.get("class") or r["status"], "main": m.get("class") or m["status"]})
    mine_touched = own_new + [workspace.decls[workspace.by_name[r["target"]["name"]][0]]
                              for _, r in own_changed if r.get("target")
                              and r["target"]["name"] in workspace.by_name]
    for d in mine_touched:
        if d.get("failed"):
            continue
        refs = set(d.get("tc", ())) | set(d.get("vc", ()))
        for c in sorted(refs):
            for m in by_name.get(c, ()):
                if c in reused:
                    cannot.append({"in": d["name"], "reference": c, "why": "the name was reused with another meaning; "
                                   "never migrated automatically"})
                elif m["status"] == "unresolved":
                    cannot.append({"in": d["name"], "reference": c, "why": "unresolved in main: " + m["reason"]["kind"]})
                elif m["class"] == "M1" and m["target"]["name"] != c:
                    rewrites.setdefault(c, {"to": m["target"]["name"], "in": []})["in"].append(d["name"])
                elif m["class"] == "M1" and m["target"]["module"] != m["module"]:
                    rewrites.setdefault(c, {"to": c, "module": m["target"]["module"], "in": []})["in"].append(d["name"])
                elif m["class"] in ("M2", "M3"):
                    cannot.append({"in": d["name"], "reference": c, "successor": (m.get("target") or {}).get("name"),
                                   "why": f"{m['class']}: " + ("restated or strengthened; the proof may need repair"
                                                              if m["class"] == "M2" else "changed or removed in main")})
    for d in own_new:
        if d["name"] in main_added:
            name_conflicts.append({"name": d["name"], "why": "main introduced this name since the pin"})
    plan.update({"sigma": main["finding"]["sigma"], "rewrites": rewrites, "cannot_rewrite": cannot,
                 "conflicting_edits": conflicts, "name_conflicts": name_conflicts,
                 "main": {"classes": main["finding"]["classes"], "unresolved": main["coverage"]["unresolved"]},
                 "workspace": {"own_new": len(own_new), "own_changed": len(own_changed)},
                 "clean": not (cannot or conflicts or name_conflicts),
                 "action": {"warranted": ["Present this plan to the workspace's investigator. Applying it is a "
                                          "verified operation by the same engine; conflicting edits are reported, "
                                          "never merged automatically."],
                            "authority": "none granted by this plan"}})
    plan["id"] = digest_obj({k: v for k, v in plan.items() if k != "id"})[:16]
    return plan


def check_sync_bound(plan, pin, workspace, target):
    """Refuse a synchronization plan made on other inputs."""
    b = plan.get("bound_to") or {}
    for key, facts in (("pin", pin), ("workspace", workspace), ("target", target)):
        if (b.get(key) or {}).get("facts_digest") != as_facts(facts).facts_digest:
            raise Refusal("stale_plan", {"plan": plan.get("id"), "differs": key})


# ------------------------------------------------------------------- Release rule 1

UNAVAILABLE = ("could_not_run", "timeout", "resources_exhausted", "unavailable", "error", "interrupted", "not_run")


def check_record(name, required=True, applicability=None, execution=None, finding=None, owner_exception=None):
    """One check under Release rule 1, with the three questions kept apart.

    pass   the check ran and established the expected result;
    skip   the applicability assessment gives independent, documented grounds for excluding the check (an
           unavailable test cannot justify its own exclusion);
    fail   the expected result was not established: the check ran and found otherwise (a successful detection:
           `detected`), or a required check could not run, timed out or exhausted resources (`could_not_run`,
           the execution reason preserved).
    An Owner exception is recorded beside a failure and never changes it; this tool records that one was
    presented and on whose authority, and grants nothing."""
    ex = dict(execution or {"status": "not_run", "reason": "the check was not run"})
    rec = {"schema": CHECK_SCHEMA, "check": name, "required": bool(required), "execution": ex}
    ap = applicability
    ran = ex.get("status") == "completed"
    independent = bool(ap) and ap.get("applies") is False and bool(ap.get("grounds")) and bool(ap.get("source")) \
        and ap.get("basis") not in UNAVAILABLE and not ap.get("derived_from_unavailability")
    if ap is not None:
        rec["applicability"] = ap
    if independent and not ran:
        rec.update(outcome="skip", why="excluded on independent, documented grounds: " + ap["grounds"])
    elif ran:
        est = bool((finding or {}).get("established"))
        rec["finding"] = finding or {"established": False, "observed": "no finding recorded"}
        if est:
            rec.update(outcome="pass", why="the check established the expected result")
        else:
            rec.update(outcome="fail", failure="detected",
                       why="the check ran and established that the expected result does not hold: a successful "
                           "detection, not a failure to run")
    else:
        if ap is not None and not independent:
            why = "the stated grounds do not exclude the check: " + \
                  ("an unavailable test cannot justify its own exclusion" if (ap.get("basis") in UNAVAILABLE
                                                                              or ap.get("derived_from_unavailability"))
                   else "they are not independent and documented (grounds and source are both required)")
        else:
            why = "the check could not run"
        if required:
            rec.update(outcome="fail", failure="could_not_run", why=why,
                       execution_reason=ex.get("reason") or ex.get("status"))
        else:
            rec.update(outcome="not_run", why=why + "; the check is not required")
    if owner_exception is not None:
        by = owner_exception.get("authority")
        rec["owner_exception"] = {"presented": owner_exception, "recorded_separately": True,
                                  "granted_by_this_tool": False,
                                  "authority_as_presented": by,
                                  "valid_form": by == "Owner" and bool(owner_exception.get("reference")),
                                  "note": "Only the Owner may authorize adoption despite an outstanding failure. "
                                          "The failure above stands; confirm the ruling at its reference."}
    return rec


def release_rule_1(checks):
    """The rule over a set of checks: every required check passes or is excluded on independent grounds."""
    failed = [c for c in checks if c["outcome"] == "fail"]
    out = {"schema": CHECK_SCHEMA, "rule": "Release rule 1",
           "execution": {"status": "completed", "reason": None},
           "finding": {"satisfied": not failed,
                       "passed": [c["check"] for c in checks if c["outcome"] == "pass"],
                       "skipped": [{"check": c["check"], "why": c["why"]} for c in checks if c["outcome"] == "skip"],
                       "failed": [{"check": c["check"], "failure": c.get("failure"), "why": c["why"],
                                   "execution_reason": c.get("execution_reason")} for c in failed],
                       "detections": [c["check"] for c in failed if c.get("failure") == "detected"],
                       "could_not_run": [c["check"] for c in failed if c.get("failure") == "could_not_run"]},
           "owner_exceptions": [dict(c["owner_exception"], check=c["check"], failure_preserved=c["outcome"])
                                for c in checks if c.get("owner_exception")]}
    if not failed:
        warranted = ["None: the rule is satisfied."]
    else:
        warranted = ["The rule is not satisfied. A check that could not run is retried only if its execution "
                     "failure is recoverable; a detection is acted on through its finding, never by repeating it."]
        if out["owner_exceptions"]:
            warranted.append("An Owner exception was presented for " +
                             ", ".join(x["check"] for x in out["owner_exceptions"]) +
                             ". It is recorded here beside the failure; only the Owner grants it.")
    out["action"] = {"warranted": warranted, "authority": "Adoption despite a failure is the Owner's alone."}
    return out


def as_check(result, name, expected):
    """A comparison result as a check: `expected(result)` says whether the finding is the expected one.  A result
    that did not complete is a check that could not run, never a skip."""
    ex = result["execution"]
    if ex["status"] != "completed":
        return check_record(name, execution={"status": {"refused": "could_not_run"}.get(ex["status"], ex["status"]),
                                             "reason": ex.get("reason")})
    ok = bool(expected(result))
    return check_record(name, execution={"status": "completed"},
                        finding={"established": ok, "observed": {"classes": result["finding"]["classes"],
                                                                 "unresolved": result["coverage"]["unresolved"],
                                                                 "version": result["finding"]["version"]}})


# ------------------------------------------------------------------------------------- observations (Lean)

def observe(requests, imports, env=None, lean="lean", workdir=None, timeout=900):
    """Observe evaluation behaviour: `requests` are {"name": DECL, "expr": LEAN TERM}; each is `#eval`-ed in a file
    importing `imports`.  Returns rows for `observations.jsonl` and the execution; a term that does not evaluate is
    recorded with `"value": null` and its error, never dropped (a withheld observation stays visible)."""
    import subprocess
    import tempfile
    text = "".join(f"import {m}\n" for m in imports)
    lines = []
    for r in requests:
        lines.append(text.count("\n") + 1)
        text += f"#eval ({r['expr']})\n"
    with tempfile.TemporaryDirectory(prefix="observe-", dir=workdir) as tmp:
        path = pathlib.Path(tmp) / "Observe.lean"
        path.write_text(text, encoding="utf-8")
        try:
            p = subprocess.run([lean, "--json", str(path)], env=env, capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return {"execution": {"status": "timeout", "reason": f"Lean did not finish in {timeout}s"}, "rows": []}
        except OSError as exc:
            return {"execution": {"status": "could_not_run", "reason": str(exc)}, "rows": []}
    by_line = {}
    for line in p.stdout.splitlines():
        try:
            m = json.loads(line)
        except ValueError:
            continue
        by_line.setdefault((m.get("pos") or {}).get("line"), []).append(m)
    rows = []
    for r, ln in zip(requests, lines):
        ms = by_line.get(ln, [])
        err = [str(m.get("data")) for m in ms if m.get("severity") == "error"]
        val = [str(m.get("data")).strip() for m in ms if m.get("severity") == "information"]
        rows.append({"name": r["name"], "expr": r["expr"], "value": None if err or not val else val[0],
                     **({"error": err[0][:400]} if err else {})})
    return {"execution": {"status": "completed", "reason": None}, "rows": rows}


# --------------------------------------------------------------------------------------------- the CLI

def _public(result):
    return {k: v for k, v in result.items() if not k.startswith("_")}


def write_out(result, out):
    out = pathlib.Path(out)
    out.mkdir(parents=True, exist_ok=True)
    pub = _public(result)
    records = pub.pop("records", [])
    (out / "result.json").write_text(json.dumps(pub, indent=1, ensure_ascii=False, sort_keys=True) + "\n",
                                     encoding="utf-8")
    with open(out / "records.jsonl", "w", encoding="utf-8") as f:
        for r in records:
            f.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")


def report(result):
    """A short report, the verdict last (the Lab returns the tail of a script's output)."""
    ex = result["execution"]
    lines = [f"{result.get('operation', 'compare')}: execution {ex['status']}"
             + (f" ({ex.get('reason')})" if ex.get("reason") else "") + f" in {ex.get('seconds', '?')}s"]
    if ex["status"] != "completed":
        lines += ["  " + a for a in (result.get("action") or {}).get("warranted", [])]
        lines.append("VERDICT: nothing established (the comparison did not complete)")
        return "\n".join(lines)
    cov, fin = result["coverage"], result["finding"]
    lines.append(f"coverage: {cov['declarations_a']} declarations of A, {cov['classified']} classified, "
                 f"{cov['unresolved']} unresolved {cov['unresolved_by_reason'] or ''}".rstrip())
    for e in cov["exclusions"]:
        lines.append(f"  excluded: {e['what']} ({'allowed' if e.get('allowed') else 'blocks a number'})")
    lines.append("classes: " + ", ".join(f"{k} {v}" for k, v in fin["classes"].items())
                 + f"; additions {fin['additions']['count']}; gaps {fin['gaps']['count']}; reused {fin['reused_count']}")
    if fin["upstream_change_count"]:
        lines.append(f"upstream changes: {fin['upstream_change_count']} (first: "
                     + "; ".join(f"{u['name']} → {u['affected_count']}" for u in fin["upstream_changes"][:3]) + ")")
    for key in ("attribute_changes", "new_axioms", "computability_lost", "evaluation_changed"):
        if fin[key]["count"]:
            lines.append(f"{key.replace('_', ' ')}: {fin[key]['count']} ({', '.join(fin[key]['names'][:5])})")
    for a in result["action"]["warranted"]:
        lines.append("action: " + a)
    if "certified" in result:
        for k, v in result["refusals"].items():
            lines.append(f"refused: {k}: {v['count']} ({', '.join(v['names'][:5])})")
        lines.append("VERDICT: " + ("certified: B is exactly σ of A" if result["certified"] else "not certified"))
    else:
        v = fin["version"]
        lines.append(f"VERDICT: {'complete' if fin['complete'] else 'incomplete'}; version {v['status']} {v['level']}"
                     + (f" — no number: {'; '.join(v['no_number_because'])}" if v.get("no_number_because") else ""))
    return "\n".join(lines)


def _evidence(paths):
    return [json.loads(pathlib.Path(p).read_text(encoding="utf-8")) for p in paths or ()]


def selftest():
    """A tiny pair through the engine, no Lean: a verified rename, a gap and an upstream change."""
    def r(name, t, v, kind="definition"):
        return {"name": name, "module": "M", "kind": kind, "type": {"d": t, "c": ["Nat"]},
                "value": {"d": v[0], "c": v[1]}, "attrs": {"simp": False, "instance": False, "inst_prio": None,
                                                         "reducibility": "regular", "ext": False},
                "axioms": [], "comp": "computable" if kind != "theorem" else "na"}
    ext = [{"name": "Nat", "root": "Init", "kind": "inductive", "type": {"d": "x", "c": []}, "value_d": None}]
    a = Facts([r("f", "T", ("V", [])), r("g", "T", ("W", ["f"])), r("h", "T", ("H", []))], ext)
    b = Facts([r("f2", "T", ("V", [])), r("g", "T", ("W", ["f2"])), r("h", "T", ("H2", []))], ext)
    res = compare(a, b, {"kind": "rename", "mapping": {"declarations": {"f": "f2"}}})
    got = {x["name"]: x.get("class") for x in res["records"]}
    ok = res["execution"]["status"] == "completed" and got == {"f": "M1", "g": "M1", "h": "M3"} and \
        res["finding"]["version"]["level"] == "major"
    rel = verify_relocation(a, Facts([r("f2", "T", ("V", [])), r("g", "T", ("W", ["f2"])), r("h", "T", ("H", []))],
                                     ext), {"declarations": {"f": "f2"}})
    ok = ok and rel["certified"]
    print(report(rel))
    print("selftest:", "ok" if ok else f"FAILED {got}")
    return 0 if ok else 1


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("run", help="compare two revisions")
    p.add_argument("--a", required=True)
    p.add_argument("--b", required=True)
    p.add_argument("--evidence", action="append", default=[])
    p.add_argument("--config")
    p.add_argument("--out")
    p.add_argument("--json", action="store_true")
    p = sub.add_parser("verify-relocation", help="the engine restricted to M0 and M1")
    p.add_argument("--a", required=True)
    p.add_argument("--b", required=True)
    p.add_argument("--sigma", required=True)
    p.add_argument("--out")
    p.add_argument("--json", action="store_true")
    p = sub.add_parser("synchronize", help="a synchronization plan for a workspace")
    p.add_argument("--pin", required=True)
    p.add_argument("--workspace", required=True)
    p.add_argument("--target", required=True)
    p.add_argument("--evidence", action="append", default=[])
    p.add_argument("--json", action="store_true")
    p = sub.add_parser("recover", help="checked directional recovery (Lean)")
    p.add_argument("--a", required=True)
    p.add_argument("--b", required=True)
    p.add_argument("--requests", required=True)
    p.add_argument("--imports", nargs="+", required=True, help="modules of B the requests need")
    p.add_argument("--evidence", action="append", default=[])
    p.add_argument("--lean-path", action="append", default=[], help="extra directories of .olean files for B")
    p.add_argument("--out")
    p.add_argument("--json", action="store_true")
    p = sub.add_parser("observe", help="evaluate terms for observations.jsonl (Lean)")
    p.add_argument("--requests", required=True)
    p.add_argument("--imports", nargs="+", required=True)
    p.add_argument("--lean-path", action="append", default=[])
    p.add_argument("--out", required=True)
    p = sub.add_parser("pack", help="one dump as one compressed file of what is compared")
    p.add_argument("--dump", required=True)
    p.add_argument("--out", required=True)
    sub.add_parser("selftest")
    args = ap.parse_args(argv)
    if args.cmd == "selftest":
        return selftest()
    if args.cmd == "pack":
        print(pack(args.dump, args.out))
        return 0
    if args.cmd in ("recover", "observe"):
        import finder
        env = finder.lean_setup(args.lean_path)[0]
        reqs = json.loads(pathlib.Path(args.requests).read_text(encoding="utf-8"))
        if args.cmd == "observe":
            got = observe(reqs, args.imports, env=env)
            with open(args.out, "w", encoding="utf-8") as f:
                for r in got["rows"]:
                    f.write(json.dumps(r, ensure_ascii=False) + "\n")
            print(f"observe: execution {got['execution']['status']}; {len(got['rows'])} rows, "
                  f"{sum(1 for r in got['rows'] if r['value'] is None)} without a value")
            return 0 if got["execution"]["status"] == "completed" else 2
        got = recover(reqs, args.a, args.b, _evidence(args.evidence), args.imports, env=env)
        if args.out:
            pathlib.Path(args.out).write_text(json.dumps(got, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
        if args.json:
            print(json.dumps(got, indent=1, ensure_ascii=False))
        for r in got["rejected"]:
            print(f"rejected {r['request']['old']['name']} → {r['request']['new']}: {'; '.join(r['why'])[:300]}")
        print(f"VERDICT: execution {got['execution']['status']}; {len(got['witnesses'])} witnesses, "
              f"{len(got['rejected'])} rejected")
        return 0 if got["execution"]["status"] == "completed" else 2
    if args.cmd == "synchronize":
        plan = synchronization_plan(args.pin, args.workspace, args.target, _evidence(args.evidence))
        if args.json:
            print(json.dumps(plan, indent=1, ensure_ascii=False))
        else:
            print(f"rewrites {len(plan.get('rewrites', {}))}; cannot rewrite {len(plan.get('cannot_rewrite', []))}; "
                  f"conflicting edits {len(plan.get('conflicting_edits', []))}; name conflicts "
                  f"{len(plan.get('name_conflicts', []))}")
            print("VERDICT: " + ("clean" if plan.get("clean") else "needs attention") + " (the plan grants no authority)")
        return 0 if plan["execution"]["status"] == "completed" else 2
    if args.cmd == "verify-relocation":
        res = verify_relocation(args.a, args.b, json.loads(pathlib.Path(args.sigma).read_text(encoding="utf-8")))
    else:
        cfg = json.loads(pathlib.Path(args.config).read_text(encoding="utf-8")) if args.config else None
        res = compare(args.a, args.b, _evidence(args.evidence), cfg)
    if args.out:
        write_out(res, args.out)
    if args.json:
        print(json.dumps(_public(res), indent=1, ensure_ascii=False, sort_keys=True))
    else:
        print(report(res))
    if res["execution"]["status"] != "completed":
        return 2
    return (0 if res["certified"] else 1) if "certified" in res else 0


if __name__ == "__main__":
    sys.exit(main())
