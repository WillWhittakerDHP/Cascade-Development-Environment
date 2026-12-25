"""Mathematical inspection: declarations, sources and versions of Cascade releases (read-only).

Lean answers questions about declarations, in a sandboxed system workspace pinned to the requested build
(`inspect-<digest>`), from a probe the gateway generates; the declaration name is validated and quoted, never
interpolated as code. Sources come from the exact pinned archives registered in VERSIONS.json (historical
identities kept), read without executing anything.
"""
from __future__ import annotations

import asyncio, difflib, hashlib, importlib.util, json, re, subprocess, time, zipfile
from pathlib import Path

from . import checks, core as C, edition as ED, population as PO, shapes as SH, structure as ST, sweep as SW

NAME_RE = re.compile(r"^[^\s`«»\x00-\x1f]{1,300}$")
PACKAGE_DIRS = {"mathlib": "mathlib", "batteries": "batteries", "aesop": "aesop", "Qq": "Qq",
                "proofwidgets": "proofwidgets", "plausible": "plausible", "ImportGraph": "importGraph",
                "LeanSearchClient": "LeanSearchClient"}
GITHUB_CASCADE = "https://github.com/WillWhittakerDHP/Cascade/blob"


# ------------------------------------------------------------------------------------------- builds

def resolve_build(build: str | None = None, release: str | None = None):
    if (build or "").startswith("exp:"):
        raise C.GatewayError("use inspect_experimental(workspace, source, path, name) for a pinned source; build selects a foundation")
    name = build or C.ordinary_build_name(release)
    ident = C.foundation_identity(name)
    if ident["status"] != "verified-build":
        raise C.GatewayError(f"build {name} did not verify on this server ({ident['status']})")
    return name, ident


def ensure_inspect_ws(ident):
    """A system workspace per build for inspection probes (no checkout; created once)."""
    ws = "inspect-" + hashlib.sha256(ident["build_id"].encode()).hexdigest()[:10]
    if C.ws_meta_path(ws).exists():
        return ws
    import subprocess
    r = subprocess.run(C.job_cmd("ws-create", ws, ident["build_id"]), capture_output=True, text=True, timeout=120)
    if r.returncode and "exists" not in (r.stderr + r.stdout):
        raise C.GatewayError(f"inspection workspace refused: {r.stderr[-300:]}")
    (C.STATE / "workspaces").mkdir(exist_ok=True)
    C.atomic_json(C.ws_meta_path(ws), {"ws": ws, "system": True, "purpose": "inspection probes",
                                        "release": ident.get("release"), "foundation": ident["name"],
                                        "build_id": ident["build_id"], "branch": None, "created_by": "system",
                                        "created_at": C.now(), "last_used_at": C.now()})
    return ws


# ------------------------------------------------------------------------------------- declaration index

def index_row(name: str, build_id: str):
    idx = C.DIRECTORY / build_id / "declarations.jsonl"
    if not idx.exists():
        raise C.NotFound(f"no declaration index for {build_id}")
    key = f'"name": {json.dumps(name, ensure_ascii=False)},'
    with open(idx, encoding="utf-8") as f:
        for line in f:
            if key in line:
                d = json.loads(line)
                if d["name"] == name:
                    return d
    return None


def index_rows(names: set[str], build_id: str):
    out, want = {}, set(names)
    if not want:
        return out
    with open(C.DIRECTORY / build_id / "declarations.jsonl", encoding="utf-8") as f:
        for line in f:
            d = json.loads(line)
            if d["name"] in want:
                out[d["name"]] = d
                if len(out) == len(want):
                    break
    return out


def quote_name(name: str):
    if not NAME_RE.match(name or ""):
        raise C.GatewayError("not a Lean declaration name")
    return "`" + ".".join(f"«{p}»" for p in name.split("."))


def source_file(ident, row):
    """The declaration's module source inside the build (read-only lower layer)."""
    project = C.FOUNDATIONS / ident["build_id"] / "project"
    rel = Path(*row["module"].split(".")).with_suffix(".lean")
    pkg = row.get("package", "")
    if pkg.startswith("cascade-"):
        return project / rel
    if pkg in PACKAGE_DIRS:
        return project / ".lake" / "packages" / PACKAGE_DIRS[pkg] / rel
    return None


def excerpt(path, start, end, pad=0, cap=200):
    if not path or not path.exists() or not start:
        return None
    lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
    a, b = max(1, start - pad), min(len(lines), (end or start) + pad, start + cap)
    return {"from_line": a, "to_line": b, "text": "\n".join(lines[a - 1:b])}


# ------------------------------------------------------------------------- compiled-reference probes
#
# One extractor serves inspect_definition, inspect_experimental and trace_dependencies.  It reads values by
# matching the ConstantInfo constructor (theorem proof, definition body, opaque value), never through
# `ConstantInfo.value?`, whose default `allowOpaque := false` returns nothing for theorems: until December 2026
# that made every proof-level reference invisible here (Audit.lean and CascadeLab's DeclTrace were unaffected).
# References are expanded through the auxiliaries Lean generates (matchers, `_proof_n`, `_f`, `_unary`, ...):
# a lemma used inside a structurally recursive proof appears only in `T._f`, not in `T` itself.
# Placeholders are @@NAME@@ (substituted by `_fill`), so the Lean text keeps its own braces.

LEAN_HELPERS = r"""
namespace CascadeInspect
open Lean

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quot"

def valueOf? : ConstantInfo → Option (String × Expr)
  | .thmInfo t => some ("proof term", t.value)
  | .defnInfo d => some ("definition body", d.value)
  | .opaqueInfo o => some ("opaque value", o.value)
  | _ => none

/-- A generated component: `_…`, `match_<digit>…`, `proof_<digit>…`, `eq_<digit>…`, or a number. -/
def auxComponent : Name → Bool
  | .str .anonymous s => s.startsWith "_" || ["match_", "proof_", "eq_"].any fun p =>
      s.startsWith p && ((s.toList.drop p.length).head?.any Char.isDigit)
  | .num .anonymous _ => true
  | _ => false

/-- Generated auxiliary: some component after the first is generated (the served index's `is_aux` rule, so that
`f.match_3.splitter` counts, which `Name.isInternalDetail` misses: it tests `match_` on the last component only). -/
def isAux (n : Name) : Bool :=
  (((privateToUserName? n).getD n).components.drop 1).any auxComponent

def typeRefs (ci : ConstantInfo) : Array Name := ci.type.getUsedConstants
def valueRefs (ci : ConstantInfo) : Array Name := ((valueOf? ci).map (·.2.getUsedConstants)).getD #[]

/-- `start` expanded through auxiliaries: each constant reached, with the auxiliaries it was reached through
(empty when direct).  The flag is `false` if the expansion ran out of fuel. -/
def expand (env : Environment) (self : Name) (start : Array Name) (fuel : Nat := 200000) :
    Std.HashMap Name (Array Name) × Bool := Id.run do
  let mut out : Std.HashMap Name (Array Name) := {}
  let mut seen : NameSet := {}
  let mut work : Array (Name × Array Name) := start.reverse.map (·, #[])
  let mut fuel := fuel
  while work.size > 0 && fuel > 0 do
    fuel := fuel - 1
    let (c, via) := work.back!
    work := work.pop
    if c == self then continue
    match (if isAux c then env.find? c else none) with
    | some ci =>
      if seen.contains c then continue
      seen := seen.insert c
      for u in (typeRefs ci ++ valueRefs ci).reverse do work := work.push (u, via.push c)
    | none =>
      match out.get? c with
      | some v => if via.size < v.size then out := out.insert c via
      | none => out := out.insert c via
  return (out, work.isEmpty)

def moduleOf? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

def sortNames (xs : Array Name) : Array Name := xs.qsort (·.toString < ·.toString)
def namesJ (xs : Array Name) : Json := toJson (xs.toList.map Name.toString)

end CascadeInspect
"""

PROBE = """import Lean
import @@MODULE@@
open Lean Elab Command Meta
""" + LEAN_HELPERS + r"""
open CascadeInspect in
run_cmd do
  let n : Name := @@QNAME@@
  let env ← getEnv
  match env.find? n with
  | none => logInfo m!"CASCADE_INSPECT:{(Json.mkObj [("found", toJson false)]).compress}"
  | some ci => do
    let ty ← liftTermElabM (do let f ← ppExpr ci.type; pure (toString f))
    let doc ← findDocString? env n
    let rng ← findDeclarationRanges? n
    let (tr, tok) := expand env n (typeRefs ci)
    let (vr, vok) := expand env n (valueRefs ci)
    let axs ← liftCoreM (collectAxioms n)
    let names := sortNames ((tr.toArray.map (·.1)) ++ (vr.toArray.filter (fun p => !tr.contains p.1)).map (·.1))
    let refs := names.toList.map fun r =>
      let via := ((vr.get? r).getD ((tr.get? r).getD #[]))
      Json.mkObj [("name", toJson r.toString), ("in_type", toJson (tr.contains r)),
                  ("in_value", toJson (vr.contains r)), ("via", namesJ via)]
    let j := Json.mkObj [("found", toJson true), ("name", toJson n.toString), ("kind", toJson (kindOf ci)),
      ("module", toJson (((moduleOf? env n).map Name.toString).getD "")), ("type", toJson ty), ("doc", toJson doc),
      ("line", toJson (rng.map (·.range.pos.line))), ("end_line", toJson (rng.map (·.range.endPos.line))),
      ("value", toJson ((valueOf? ci).map (·.1))),
      ("type_refs", namesJ (sortNames (tr.toArray.map (·.1)))),
      ("value_refs", namesJ (sortNames (vr.toArray.map (·.1)))),
      ("references", toJson refs),
      ("references_complete", toJson (tok && vok)),
      ("axioms", toJson (axs.toList.map Name.toString))]
    logInfo m!"CASCADE_INSPECT:{j.compress}"
"""

USED_BY = """import Lean
@@IMPORTS@@
open Lean Elab Command
""" + LEAN_HELPERS + r"""
open CascadeInspect in
run_cmd do
  let n : Name := @@QNAME@@
  let transitive : Bool := @@TRANSITIVE@@
  let env ← getEnv
  let own : NameSet := (@@OWN@@ : List Name).foldl (·.insert ·) {}
  -- reverse edges among this library's own constants (auxiliaries included); the flag: in the value
  let mut rev : Std.HashMap Name (Array (Name × Bool)) := {}
  let mut ownCount := 0
  for (d, ci) in env.constants.toList do
    if let some m := moduleOf? env d then
      if own.contains m then
        ownCount := ownCount + 1
        for u in typeRefs ci do rev := rev.insert u ((rev.getD u #[]).push (d, false))
        for u in valueRefs ci do rev := rev.insert u ((rev.getD u #[]).push (d, true))
  -- breadth-first over reverse edges; auxiliaries are passed through at no distance
  let mut hits : Std.HashMap Name (Bool × Bool × Nat × Name) := {}
  let mut seen : NameSet := NameSet.empty.insert n
  let mut layer : Array (Name × Name) := #[(n, n)]
  let mut dist := 0
  while layer.size > 0 do
    dist := dist + 1
    let mut next : Array (Name × Name) := #[]
    let mut work := layer
    while work.size > 0 do
      let (u, thr) := work.back!
      work := work.pop
      for (c, inVal) in rev.getD u #[] do
        if c == n then continue
        if isAux c then
          if !seen.contains c then
            seen := seen.insert c
            work := work.push (c, thr)
        else
          match hits.get? c with
          | some (t, v, dd, th) =>
            if dd == dist then hits := hits.insert c (t || !inVal, v || inVal, dd, th)
          | none =>
            hits := hits.insert c (!inVal, inVal, dist, thr)
            if transitive && !seen.contains c then
              seen := seen.insert c
              next := next.push (c, c)
    layer := next
    if !transitive then break
  let rows := hits.toList.map fun (c, (t, v, dd, th)) =>
    Json.mkObj [("name", toJson c.toString), ("module", toJson (((moduleOf? env c).map Name.toString).getD "")),
                ("in_type", toJson t), ("in_value", toJson v), ("distance", toJson dd),
                ("through", toJson (if th == n then (none : Option String) else some th.toString))]
  logInfo m!"CASCADE_INSPECT:{(Json.mkObj [("used_by", toJson rows), ("own_constants", toJson ownCount)]).compress}"
"""

USES_TRANSITIVE = """import Lean
import @@MODULE@@
open Lean Elab Command
""" + LEAN_HELPERS + r"""
open CascadeInspect in
run_cmd do
  let n : Name := @@QNAME@@
  let env ← getEnv
  let own : NameSet := (@@OWN@@ : List Name).foldl (·.insert ·) {}
  let isOwn (c : Name) : Bool := ((moduleOf? env c).map own.contains).getD false
  let mut reached : Std.HashMap Name (Nat × Name) := {}
  let mut external : NameSet := {}
  let mut complete := true
  let mut layer : Array Name := #[n]
  let mut dist := 0
  while layer.size > 0 do
    dist := dist + 1
    let mut next : Array Name := #[]
    for u in layer do
      match env.find? u with
      | none => complete := false
      | some ci =>
        let (refs, ok) := expand env u (typeRefs ci ++ valueRefs ci)
        if !ok then complete := false
        for (r, _) in refs.toList do
          if r == n then continue
          if isOwn r then
            if !reached.contains r then
              reached := reached.insert r (dist, u)
              next := next.push r
          else external := external.insert r
    layer := next
  let rows := reached.toList.map fun (c, (dd, th)) =>
    Json.mkObj [("name", toJson c.toString), ("module", toJson (((moduleOf? env c).map Name.toString).getD "")),
                ("kind", toJson (((env.find? c).map kindOf).getD "")), ("distance", toJson dd),
                ("through", toJson (if th == n then (none : Option String) else some th.toString))]
  let ext := sortNames external.toList.toArray
  logInfo m!"CASCADE_INSPECT:{(Json.mkObj [("reached", toJson rows), ("external", namesJ (ext.extract 0 400)), ("external_count", toJson ext.size), ("complete", toJson complete)]).compress}"
"""


def _fill(template: str, **subs) -> str:
    out = template
    for k, v in subs.items():
        out = out.replace("@@" + k.upper() + "@@", v)
    if "@@" in out:
        raise C.GatewayError("internal: unfilled probe placeholder")
    return out


def probe_code(module_q: str, qname: str) -> str:
    """The declaration probe; module_q is an import path already quoted («A».«B»)."""
    return _fill(PROBE, module=module_q, qname=qname)


async def _probe(ident, code, timeout=900):
    ws = ensure_inspect_ws(ident)
    rec, out, err = await C.run_job(ws, "elab", ["inspect"], stdin=code, timeout=timeout)
    rep = C.parse_json_tail(out) or {}
    if not rep.get("payloads"):
        raise C.GatewayError("Lean probe produced no result: " + json.dumps(rep.get("diagnostics", rep.get("error", "")))[:1500])
    return rep["payloads"][0], rep.get("secs"), rec


async def inspect_definition(name: str, build: str | None = None, release: str | None = None):
    bname, ident = resolve_build(build, release)
    row = index_row(name, ident["build_id"])
    if row is None:
        raise C.NotFound(f"{name} is not a declaration of {bname} (try search_theorems)")
    info, secs, rec = await _probe(ident, probe_code(quote_name(row["module"])[1:], quote_name(name)))
    _check_coverage(info, row)
    info.pop("references", None)      # the annotated list is trace_dependencies'; keep this reply compact
    info["package"] = row.get("package")
    info["source"] = excerpt(source_file(ident, row), info.get("line"), info.get("end_line"))
    info["url"] = decl_url(row, ident)
    info["build"] = bname
    info["release"] = ident.get("release")
    info["verification"] = "read from the compiled build by Lean; not a fresh proof check"
    info["probe_secs"] = secs
    return info


LIBRARY_ROOTS = {"Cascade", "Inquiry", "Prep", "Reduce", "Ops", "Combined", "Form", "Organization", "BookI",
                 "BookII", "Audit"}
PRIVATE_RE = re.compile(r"^_private\.(.+?)\.0\.(.+)$")

# ------------------------------------------------------------------- served reference index (decision sheet D1)
#
# Deploy step 55 runs CascadeLab's DeclTrace once per verified build and writes DIRECTORY/<build_id>/refs/ (see
# deploy/ref_index.py). Whole-library questions (used_by, transitive closure, statement and docstring search) are
# answered from it; a single declaration's direct references come from the probe above, which also names the
# auxiliaries it looked through. Every answer says which it used, and why the index was not used when it wasn't.

REF_SCHEMA = "CASCADE-REF-INDEX-1"
AUX_COMPONENT = re.compile(r"^(_|match_\d|proof_\d|eq_\d)")      # Lean's internal-detail patterns, on every component
# (not only the last, as Name.isInternalDetail does for match_/proof_/eq_); the probe's CascadeInspect.isAux is the same rule
_REF_CACHE: dict = {}


def is_aux(name: str) -> bool:
    m = PRIVATE_RE.match(name)
    parts = (m.group(2) if m else name).split(".")
    return any(AUX_COMPONENT.match(p) or p.isdigit() for p in parts[1:])


class RefIndex:
    """One build's served reference index, read once per process (keyed by the file's identity)."""

    def __init__(self, path: Path, meta: dict):
        self.meta, self.decls, private = meta, {}, {}
        with open(path / "references.jsonl", encoding="utf-8") as f:
            for line in f:
                d = json.loads(line)
                self.decls[d["name"]] = d
                m = PRIVATE_RE.match(d["name"])
                if m:
                    private[m.group(2)] = d["name"]
        # DeclTrace writes a private reference as "private:<user name>"; use the constant's own name, as Lean does
        norm = lambda xs: [private.get(x[8:], x[8:]) if x.startswith("private:") else x for x in (xs or [])]
        for d in self.decls.values():
            d["type_refs"], d["value_refs"] = norm(d.get("type_refs")), norm(d.get("value_refs"))
        self.modules = json.loads((path / "modules.json").read_text())
        self.path = path
        self._rev = None
        self._shapes = None
        self._struct = None

    @property
    def struct(self):
        """This build's own statements as a structure.StructIndex (CASCADE-STRUCT-1), keyed ("adopted:<build>",
        name); None when the index carries no structure.jsonl (an index built before CASCADE-STREE-1). Built on first
        use, after checking the file against its recorded digest."""
        if self._struct is None:
            sm = self.meta.get("structure") or {}
            f = self.path / "structure.jsonl"
            if not sm.get("records") or not f.is_file():
                self._struct = False
            else:
                raw = f.read_bytes()
                if hashlib.sha256(raw).hexdigest() != sm.get("sha256"):
                    raise C.GatewayError("structure.jsonl does not match its recorded digest; the reference index "
                                         "must be rebuilt (deploy step 55)")
                corpus = "adopted:" + self.meta.get("build_id", "")
                recs, unused = [], {}
                for line in raw.decode("utf-8").splitlines():
                    r = json.loads(line)
                    d = self.decls.get(r["name"])
                    if not d or d.get("aux") or not SW.own(r["name"]) or \
                            d.get("kind") not in ("theorem", "def", "opaque", "axiom"):
                        continue
                    recs.append(((corpus, r["name"]), r["stree"], {"unused": r.get("unused") or []}))
                t0 = time.time()
                self._struct_recs = recs
                self._struct = ST.StructIndex(recs)
                self._struct.secs = round(time.time() - t0, 2)
        return self._struct or None

    @property
    def shapes(self):
        """Statement shapes (shapes.py) of this build's own theorems and definitions, generated lemmas
        excluded: {"of": name -> (shape, tokens), "by": shape -> [names], "secs": build time}. Built on first use and
        kept with the index."""
        if self._shapes is None:
            t0 = time.time()
            of, by = {}, {}
            ctors = {n for n, d in self.decls.items() if d.get("kind") == "constructor"}
            for n, d in self.decls.items():
                if d.get("kind") not in ("theorem", "def") or SH.is_generated(d, ctors) or not d.get("type"):
                    continue
                sh = SH.shape(d["type"])
                of[n] = sh
                by.setdefault(sh[0], []).append(n)
            self._shapes = {"of": of, "by": by, "secs": round(time.time() - t0, 2)}
        return self._shapes

    def refs(self, name):
        d = self.decls.get(name) or {}
        return d.get("type_refs") or [], d.get("value_refs") or []

    def expanded(self, name):
        """Direct references of `name`, with the auxiliaries the index keeps (matchers, equation lemmas) looked
        through, as the probe does."""
        out, seen = set(), set()
        work = [r for side in self.refs(name) for r in side]
        while work:
            r = work.pop()
            if r == name:
                continue
            if is_aux(r) and r in self.decls:
                if r not in seen:
                    seen.add(r)
                    work.extend(x for side in self.refs(r) for x in side)
            else:
                out.add(r)
        return out

    @property
    def rev(self):
        if self._rev is None:
            rev: dict = {}
            for n, d in self.decls.items():
                for r in d.get("type_refs") or []:
                    rev.setdefault(r, []).append((n, False))
                for r in d.get("value_refs") or []:
                    rev.setdefault(r, []).append((n, True))
            self._rev = rev
        return self._rev

    def used_by(self, name, transitive):
        hits, seen, layer, dist = {}, {name}, [(name, name)], 0
        while layer:
            dist += 1
            nxt, work = [], list(layer)
            while work:
                u, thr = work.pop()
                for c, in_val in self.rev.get(u, []):
                    if c == name:
                        continue
                    if is_aux(c):
                        if c not in seen:
                            seen.add(c)
                            work.append((c, thr))
                    elif c in hits:
                        t, v, dd, th = hits[c]
                        if dd == dist:
                            hits[c] = (t or not in_val, v or in_val, dd, th)
                    else:
                        hits[c] = (not in_val, in_val, dist, thr)
                        if transitive and c not in seen:
                            seen.add(c)
                            nxt.append((c, c))
            layer = nxt
            if not transitive:
                break
        return [{"name": c, "module": self.decls[c]["module"], "in_type": t, "in_value": v, "distance": dd,
                 "through": None if th == name else th} for c, (t, v, dd, th) in hits.items()]

    def reach(self, name):
        reached, external, layer, dist = {}, set(), [name], 0
        while layer:
            dist += 1
            nxt = []
            for u in layer:
                for r in self.expanded(u):
                    if r == name:
                        continue
                    if r in self.decls:
                        if r not in reached:
                            reached[r] = (dist, u)
                            nxt.append(r)
                    else:
                        external.add(r)
            layer = nxt
        return ([{"name": c, "module": self.decls[c]["module"], "kind": self.decls[c]["kind"], "distance": dd,
                  "through": None if th == name else th} for c, (dd, th) in reached.items()], sorted(external))


def ref_index(ident):
    """(index or None, state). A missing, stale or unreadable index is reported, never treated as an answer."""
    d = C.DIRECTORY / ident["build_id"] / "refs"
    if not (d / "META.json").is_file():
        return None, {"state": "unavailable", "why": f"no served reference index for {ident['build_id']} "
                                                     "(deploy step 55 builds it)"}
    try:
        meta = json.loads((d / "META.json").read_text())
        st = (d / "references.jsonl").stat()
    except (OSError, ValueError) as e:
        return None, {"state": "unavailable", "why": f"index unreadable: {e}"}
    prov = {"schema": meta.get("schema"), "build_id": meta.get("build_id"), "release": meta.get("release"),
            "source": meta.get("source"), "lean": meta.get("lean"), "extractor": meta.get("extractor"),
            "generated_at": meta.get("generated_at")}
    problems = []
    if meta.get("schema") != REF_SCHEMA:
        problems.append(f"schema {meta.get('schema')} is not {REF_SCHEMA}")
    if meta.get("build_id") != ident["build_id"]:
        problems.append(f"built for {meta.get('build_id')}, not {ident['build_id']}")
    tree = (ident.get("lean_files") or {}).get("tree_sha256")
    if tree and meta.get("lean_tree_sha256") and meta["lean_tree_sha256"] != tree:
        problems.append("the build's Lean source tree differs from the one indexed")
    key = (str(d), st.st_mtime_ns, st.st_size)
    if not problems and key not in _REF_CACHE:
        if hashlib.sha256((d / "references.jsonl").read_bytes()).hexdigest() != meta.get("references_sha256"):
            problems.append("references.jsonl does not match its recorded digest")
        else:
            _REF_CACHE.clear()
            _REF_CACHE[key] = RefIndex(d, meta)
    if problems:
        return None, {"state": "stale", "why": "; ".join(problems), **prov}
    return _REF_CACHE[key], {"state": "served", **prov}


def _choose(method, ident):
    if method not in ("auto", "index", "probe"):
        raise C.GatewayError('method is "auto", "index" or "probe"')
    if method == "probe":
        return None, {"state": "not consulted", "why": "method=probe"}
    idx, state = ref_index(ident)
    if idx is None and method == "index":
        raise C.GatewayError(f"reference index {state['state']}: {state['why']}")
    return idx, state


COVERAGE = ("compiled references of the statement (type) and of the value: theorem proof terms, definition bodies and "
            "opaque values; references inside Lean's generated auxiliaries (matchers, `_proof_n`, `_f`, ...) are "
            "attributed to the declaration, with `via` naming the auxiliary. A reference means the compiled term "
            "mentions the constant; it is not a theorem relating them, and an import is not a dependency.")


def _check_coverage(info, row):
    """Mark a probe result incomplete instead of letting a missing value read as 'no dependencies'."""
    problems = []
    if info.get("found") and info.get("kind") in ("theorem", "def", "opaque") and not info.get("value"):
        problems.append(f"no value was readable for this {info['kind']}: proof-level references are unknown")
    if row and row.get("kind") and info.get("kind") and row["kind"] != info["kind"]:
        problems.append(f"the build index records a {row['kind']} but Lean presented a {info['kind']}; "
                        "its value may be hidden from importing modules")
    if info.get("found") and not info.get("references_complete", False):
        problems.append("expansion through auxiliaries did not finish")
    info["complete"] = not problems
    if problems:
        info["incomplete"] = problems
    return info


def _display(name):
    m = PRIVATE_RE.match(name)
    return {"private": True, "user_name": m.group(2), "private_to": m.group(1)} if m else {}


def _own_modules(ident):
    return sorted({json.loads(l)["module"] for l in open(C.DIRECTORY / ident["build_id"] / "declarations.jsonl",
                                                        encoding="utf-8") if '"package": "cascade-' in l})


def _annotate(items, ident):
    meta = index_rows({x["name"] for x in items}, ident["build_id"])
    for x in items:
        x.update(_display(x["name"]))
        m = meta.get(x["name"])
        if m:
            x.update({k: m.get(k) for k in ("module", "kind", "package") if m.get(k)})
        elif x.get("private"):
            x.setdefault("module", x["private_to"])
            x.setdefault("package", "cascade (private)" if x["private_to"].split(".")[0] in LIBRARY_ROOTS
                         else "private")
        else:
            x.setdefault("package", "internal or core")
    return items


def _own_first(x):
    return (not str(x.get("package", "")).startswith("cascade"), x.get("distance", 0), x["name"])


async def trace_dependencies(name: str, direction: str = "uses", build: str | None = None,
                             release: str | None = None, limit: int = 200, transitive: bool = False,
                             method: str = "auto"):
    bname, ident = resolve_build(build, release)
    row = index_row(name, ident["build_id"])
    if row is None:
        raise C.NotFound(f"{name} is not a declaration of {bname}")
    limit = max(1, min(int(limit), 5000))
    base = {"name": name, "build": bname, "release": ident.get("release"), "direction": direction,
            "transitive": bool(transitive)}
    if direction not in ("uses", "used_by"):
        raise C.GatewayError('direction is "uses" or "used_by"')
    whole_library = direction == "used_by" or transitive
    idx, istate = _choose(method, ident) if whole_library else (None, {"state": "not consulted", "why":
        "a single declaration's direct references come from the probe, which also names the auxiliaries it read"})
    if idx is not None and not (direction == "uses" and name not in idx.decls):
        base.update({"answered_from": "index", "index": istate})
        if direction == "used_by":
            hits = sorted(_annotate(idx.used_by(name, transitive), ident), key=lambda x: (x["distance"], x["name"]))
            if not transitive:
                for h in hits:
                    h.pop("through", None)
            return {**base, "complete": True, "used_by": hits[:limit], "count": len(hits),
                    "truncated": len(hits) > limit, "own_constants_searched": len(idx.decls),
                    "note": COVERAGE + f" Searched: every declaration of {bname}'s own modules, from the served "
                            "reference index; not Mathlib or workspaces." +
                            (" Transitive: `distance` counts declarations along the shortest chain and `through` "
                             "names the declaration it used on that chain." if transitive else "")}
        reached, external = idx.reach(name)
        items = sorted(_annotate(reached, ident), key=_own_first)
        return {**base, "complete": True, "reached": items[:limit], "count": len(items),
                "truncated": len(items) > limit, "external_count": len(external), "external_sample": external[:50],
                "note": COVERAGE + f" Transitive within {bname}'s own modules, from the served reference index: "
                        "every declaration of this library reachable through types and values, with its distance "
                        "and the declaration it was reached `through`; Mathlib and core constants are leaves."}
    if whole_library and idx is not None:
        istate = {"state": "not consulted", "why": f"{name} is not a declaration of this library's own modules"}
    base.update({"answered_from": "probe", "index": istate})
    if direction == "uses" and not transitive:
        info, secs, _ = await _probe(ident, probe_code(quote_name(row["module"])[1:], quote_name(name)))
        _check_coverage(info, row)
        items = [{"name": r["name"], "in_type": r["in_type"], "in_value": r["in_value"],
                  **({"via": r["via"]} if r.get("via") else {})} for r in info.get("references", [])]
        items = sorted(_annotate(items, ident), key=_own_first)
        return {**base, "kind": info.get("kind"), "value": info.get("value"), "complete": info["complete"],
                **({"incomplete": info["incomplete"]} if "incomplete" in info else {}),
                "direct_references": items[:limit], "count": len(items), "truncated": len(items) > limit,
                "probe_secs": secs, "note": COVERAGE + " Direct only; pass transitive=true for the closure."}
    own = _own_modules(ident)
    own_q = "[" + ", ".join(quote_name(m) for m in own) + "]"
    if direction == "uses":
        code = _fill(USES_TRANSITIVE, module=quote_name(row["module"])[1:], qname=quote_name(name), own=own_q)
        info, secs, _ = await _probe(ident, code, timeout=1800)
        items = sorted(_annotate(info.get("reached", []), ident), key=_own_first)
        return {**base, "complete": bool(info.get("complete")),
                **({} if info.get("complete") else {"incomplete": ["the traversal did not finish"]}),
                "reached": items[:limit], "count": len(items), "truncated": len(items) > limit,
                "external_count": info.get("external_count"), "external_sample": info.get("external", [])[:50],
                "probe_secs": secs,
                "note": COVERAGE + f" Transitive within {bname}'s own modules: every declaration of this library "
                        "reachable through types and values, with its distance and the declaration it was "
                        "reached `through`; Mathlib and core constants are leaves (external_count), not followed."}
    if direction == "used_by":
        code = _fill(USED_BY, imports="\n".join(f"import {m}" for m in own), qname=quote_name(name),
                     own=own_q, transitive="true" if transitive else "false")
        info, secs, _ = await _probe(ident, code, timeout=1800)
        hits = sorted(_annotate(info.get("used_by", []), ident), key=lambda x: (x.get("distance", 0), x["name"]))
        if not transitive:
            for h in hits:
                h.pop("through", None)
        return {**base, "complete": True, "used_by": hits[:limit], "count": len(hits), "truncated": len(hits) > limit,
                "own_constants_searched": info.get("own_constants"), "probe_secs": secs,
                "note": COVERAGE + f" Searched: every constant of {bname}'s own modules ({len(own)} modules); not "
                        "Mathlib or workspaces." +
                        (" Transitive: `distance` counts declarations along the shortest chain and `through` names "
                         "the declaration it used on that chain." if transitive else "")}


def search_theorems(query, build=None, release=None, limit=20, package=None, match="name", population=None):
    bname, ident = resolve_build(build, release)
    explicit = bool(build or release)
    if match in ("pattern", "related"):
        return search_structure(query, bname, ident, limit, match, population=population, explicit_build=explicit)
    if match not in ("name", "statement", "docstring", "shape"):
        raise C.GatewayError('match is "name", "statement", "docstring", "shape", "pattern", "loogle" or "related"')
    pop, label = (None, None) if package else choose_population(population, bname, ident, explicit)
    if match in ("statement", "docstring"):
        res = search_statements(query, bname, ident, limit, match, pop)
    elif match == "shape":
        res = search_shapes(query, bname, ident, limit, pop)
    else:
        rows = C.directory_lookup(query, ident["build_id"], 2000 if package else limit)["results"]
        if package:
            rows = [r for r in rows if r.get("package") == package]
        if pop is not None:
            rows = _merge_named(query, rows, pop, limit)
        res = {"build": bname, "release": ident.get("release"), "results": rows[:limit]}
    if label:
        res["population"] = label
    return res


def choose_population(population, bname, ident, explicit_build=False):
    """(Population | None, label) for a search: the current population when it is served and no build was named, else
    the adopted build, with the reason. population="current" refuses instead of falling back."""
    try:
        PO.check_name(population)
    except ValueError as e:
        raise C.GatewayError(str(e))
    adopted = {"name": "adopted", "describes": f"the adopted build {bname}", "foundation": ident["build_id"],
               "current": False}
    if population == "adopted":
        return None, adopted
    if explicit_build and population is None:
        return None, {**adopted, "why": "a build was named, so its own index was searched"}
    pop, label = _population(population, ident)
    if pop is None:
        if population is not None:
            raise C.GatewayError(f"population {population}: {label['why']}")
        return None, {**adopted, "current_population": label}
    label["coverage"] = {k: v for k, v in label["coverage"].items() if k != "left_out"}
    return pop, label


def _merge_named(query, rows, pop, limit):
    """The build's own name matches and the research corpus's in one ranking (exact, prefix or suffix, substring)."""
    q = query.lower()

    def rank(name):
        low = name.lower()
        return 0 if low == q else 1 if low.startswith(q) or low.endswith("." + q) else 2
    mine = [(i, 0, PO.row((pop.rows()[n]["corpus"], n), pop.rows()[n])) for i, n in pop.named(query, limit)]
    have = {r["name"] for _, _, r in mine}
    theirs = [(rank(r["name"]), 1, r) for r in rows if r["name"] not in have]
    return [r for _, _, r in sorted(mine + theirs, key=lambda x: x[:2])]


def search_statements(query, bname, ident, limit, match, pop=None):
    """Every word of the query in a declaration's statement (as Lean prints it, fully qualified) or its docstring's
    first line, over this library's own declarations in the served reference index and, given the current population,
    the research corpus's."""
    words = (query or "").split()
    if not words or len(query) > 200:
        raise C.GatewayError("query: 1-200 characters")
    idx, state = ref_index(ident)
    if idx is None:
        raise C.GatewayError(f"statement and docstring search need the served reference index, which is "
                             f"{state['state']} for {bname}: {state['why']}")
    field = "type" if match == "statement" else "doc"
    pats = [re.compile(r"(?<![A-Za-z0-9])" + re.escape(w), re.I) for w in words]   # each word starts a token
    match_all = lambda d: all(p.search(d.get(field) or "") for p in pats)
    hits = [d for d in idx.decls.values() if not d.get("aux") and match_all(d)]
    if pop is not None:
        hits += [d for n, d in pop.rows().items() if n not in idx.decls and match_all(d)]
    hits.sort(key=lambda d: (len(d.get(field) or ""), d["name"]))
    rows = [{**(PO.row((d["corpus"], d["name"]), d) if d.get("corpus") else
                {"name": d["name"], "kind": d["kind"], "module": d["module"], "book": d.get("book"),
                 "statement": (d.get("type") or "")[:400]}), "doc": d.get("doc") or None} for d in hits[:limit]]
    return {"build": bname, "release": ident.get("release"), "match": match, "results": rows, "count": len(hits),
            "index": state, "note": f"every query word begins a word or name component of the "
            f"{'statement' if field == 'type' else 'docstring'} (case-insensitive; `Icc` matches `Set.Icc` and "
            f"`Icc_add`, not `acyclic`); {'the adopted foundation and the research corpus' if pop else 'this library'}'s "
            "own declarations only, not Mathlib (use find_related_mathlib_results "
            "or a Lean search tactic). A string match is a lead to open; no match is not evidence that a result is "
            "absent."}


SHAPE_NOTE = ("Same shape: the statements, as Lean prints them, are identical once every bound-variable name and every "
              "constant name is replaced by a numbered placeholder (repeated occurrences, binders, notation, numerals "
              "and connectives kept). This compares printed text. It suggests statements to read together and "
              "establishes no equivalence, synonymy or relationship. For definitions the statement is the signature, "
              "not the body. `same_type` (declaration queries only) says the index's hashes of the two elaborated "
              "types agree: a hash, not a check that the statements are identical, and for definitions it says "
              "nothing about bodies. Covered: this build's own theorems and definitions, compiler- and "
              "attribute-generated lemmas excluded; not Mathlib or workspaces. An empty result "
              "says only that nothing in that coverage has this shape.")
SHAPE_NEXT = ("Optional next step: when a pair's statements hide their content behind differently named definitions, "
              "compare_unfolded(a, b) compares their types after bounded unfolding (a Lean probe; repeat the call "
              "while it is running).")


def shape_group(idx, name):
    """The declarations sharing `name`'s statement shape, with the Tier 1 group filters (shapes.py) evaluated."""
    of = idx.shapes["of"]
    if name not in of:
        return None
    s, n = of[name]
    mates = idx.shapes["by"].get(s, [])
    mods = {idx.decls[m]["module"] for m in mates}
    qualifies = n >= SH.MIN_TOKENS and len(mods) >= SH.MIN_MODULES and 2 <= len(mates) <= SH.MAX_MEMBERS
    return {"shape": s, "tokens": n, "members": mates, "modules": len(mods), "qualifies": qualifies}




def search_shapes(query, bname, ident, limit, pop=None):
    """query: a declaration of this build (its statement's shape is used), or a Lean statement as Lean would print it
    (fully qualified names; any names: they are abstracted the same way)."""
    q = (query or "").strip()
    if not q or len(q) > 4000:
        raise C.GatewayError("query: a declaration name or a statement, 1-4000 characters")
    idx, state = ref_index(ident)
    if idx is None:
        raise C.GatewayError(f"shape search needs the served reference index, which is {state['state']} for "
                             f"{bname}: {state['why']}")
    t0 = time.time()
    of, decls, by = idx.shapes["of"], idx.decls, idx.shapes["by"]
    if pop is not None:                              # the research corpus beside the build, one row per name
        mine = {n: sh for n, sh in pop.shapes().items() if n not in decls}
        of, decls = {**of, **mine}, {**pop.rows(), **decls}
    me = None
    if q in decls:
        if q not in of:
            raise C.GatewayError(f"{q} is a {decls[q].get('kind')} or a generated declaration: shapes cover "
                                 "theorems and definitions")
        me = decls[q]
        s, n = of[q]
    else:
        s, n = SH.shape(q)
    mates = [m for m in by.get(s, []) if m != q] + \
        ([n for n, sh in mine.items() if sh[0] == s and n != q] if pop is not None else [])
    th = (me or {}).get("typeHash")

    def shown(m):
        d = decls[m]
        base = PO.row((d["corpus"], m), d) if d.get("corpus") else \
            {"name": m, "kind": d["kind"], "module": d["module"], "book": d.get("book"),
             "statement": (d.get("type") or "")[:400]}
        return {**base, **({"same_type": d.get("typeHash") == th} if th and d.get("typeHash") else {})}
    rows = sorted((shown(m) for m in mates),
                  key=lambda r: (r["module"], r["name"]))
    mods = {r["module"] for r in rows} | ({me["module"]} if me else set())
    return {"build": bname, "release": ident.get("release"), "match": "shape", "query_kind": "declaration" if me
            else "statement", "shape": s, "tokens": n, "results": rows[:limit], "count": len(rows),
            "group": {"members": len(rows) + (1 if me else 0), "modules": len(mods),
                      "qualifies": bool(me) and n >= SH.MIN_TOKENS and len(mods) >= SH.MIN_MODULES
                      and 2 <= len(rows) + 1 <= SH.MAX_MEMBERS,
                      "filters": {"min_tokens": SH.MIN_TOKENS, "min_modules": SH.MIN_MODULES,
                                  "max_members": SH.MAX_MEMBERS}},
            "index": state, "comparison": "text-level (pretty-printed statements)",
            "secs": round(time.time() - t0, 3), "shape_index_build_secs": idx.shapes["secs"], "note": SHAPE_NOTE,
            **({"next": SHAPE_NEXT} if rows else
               {"next": "Shape compares whole printed statements, so a query with placeholders matches nothing: use "
                        'match="pattern" or match="loogle".'} if me is None and re.search(r"(^|[\s(,])(_|\?\w+)(?=$|[\s),])", q) else {})}


STRUCT_NOTE = ("Structural matching (CASCADE-STRUCT-1) on the elaborated statements of this build's own declarations "
               "(theorems and definitions; generated lemmas excluded), compared modulo binder names and instance "
               "arguments, first-order and syntactic: nothing is unfolded, so a statement that says the same thing "
               "through a different definition is not found. A match is a lead to read the two statements together, "
               "never a finding that they are related as stated; no match says only that nothing in this index "
               "matched. Not Mathlib (find_related_mathlib_results).")
RELATED_NOTE = ("`generalizations`: statements from which this one follows by instantiating their variables and "
                "hypotheses (each of their hypotheses is among this one's, after instantiation). `specializations`: "
                "statements that follow from this one that way; `extra` lists the binders (often hypotheses) the "
                "specialization carries and the general statement does without. `equivalent`: each follows from the "
                "other (the same statement up to naming and order of binders). `same_statement`: identical trees. "
                "A specialization whose proof already cites the general statement is marked `cites`.")


def _row(idx, key, si=None, **extra):
    corpus, name = key
    m = (si.meta.get(key) if si is not None else None) or {}
    d = idx.decls.get(name) or {}
    return {"name": name, "kind": d.get("kind"), "module": d.get("module"), "book": d.get("book"),
            "statement": (d.get("type") or "")[:400], "corpus": corpus, **extra}


def _refs_of(idx, si, key):
    m = si.meta.get(key) or {}
    if m.get("experimental"):
        return set(m.get("value_refs") or [])
    return set((idx.decls.get(key[1]) or {}).get("value_refs") or [])


def _resolver(si):
    """A constant written in a pattern: its full name, or a unique dotted suffix (population.resolver)."""
    return PO.resolver(si)


def warm_population():
    """Load the served population and build its structural index, so that the first search does not wait for them."""
    _, ident = resolve_build(None, None)
    idx, _ = ref_index(ident)
    pop, _ = PO.state(population_dir(), ident["build_id"])
    if pop is not None and idx is not None:
        pop.index(() if pop.has_foundation() else idx._struct_recs or ())


def _population(population, ident):
    """The current population's (Population | None, label), or a named one's, which named.py has made ready."""
    if population in (None, "current"):
        return PO.state(population_dir(), ident["build_id"], ED.stamp(ident["build_id"]))
    from . import named as NP
    name, d, stamp = NP.AT.get() or (None, None, None)
    if name != population:
        return None, {"why": "not ready; search_theorems makes it"}
    return PO.state(d, ident["build_id"], stamp)


def population_dir():
    return PO.default_dir(ED.served()[0])


def search_structure(query, bname, ident, limit, match, population=None, explicit_build=False):
    q = (query or "").strip()
    if not q or len(q) > 2000:
        raise C.GatewayError("query: a pattern or a declaration name, 1-2000 characters")
    try:
        PO.check_name(population)
    except ValueError as e:
        raise C.GatewayError(str(e))
    idx, state = ref_index(ident)
    if idx is None:
        raise C.GatewayError(f"structural search needs the served reference index, which is {state['state']} for "
                             f"{bname}: {state['why']}")
    if population != "adopted":
        if explicit_build and population is None:
            label = {"name": "adopted", "why": "a build was named, so its own index was searched"}
        else:
            pop, label = _population(population, ident)
            if pop is not None:
                return search_population(q, pop, idx, state, bname, ident, limit, match, label)
            if population is not None:
                raise C.GatewayError(f"population {population}: {label['why']}")
            label = {"name": "adopted", "current_population": label}
        res = search_structure(q, bname, ident, limit, match, "adopted")
        res["population"] = {**label, **res["population"]}
        return res
    si = idx.struct
    if si is None:
        raise C.GatewayError(f"the reference index of {bname} predates structural trees (CASCADE-STREE-1); it is "
                             "rebuilt by deploy step 55")
    t0 = time.time()
    corpus = "adopted:" + ident["build_id"]
    base = {"build": bname, "release": ident.get("release"), "match": match, "index": state,
            "comparison": "structural (elaborated statements, modulo binder names and instances)",
            "population": {"name": "adopted", "describes": f"the adopted build {bname}",
                           "current": False}}
    if match == "pattern":
        try:
            shown, hits = PO.pattern(si, q, limit)
        except ValueError as e:
            raise C.GatewayError(f"pattern: {e}. Syntax: ?x for a variable, _ for anything, constants by full name "
                                 "or unique suffix, application by juxtaposition (implicit arguments omitted), "
                                 "= ≠ ↔ → ∧ ∨ ¬ ≤ < ∈ ∉ ⊆ + - * / ++ ∘ and numerals; e.g. "
                                 "\"Relation.ReflTransGen ?E ?a ?b → ?P ?a\".")
        rows = [_row(idx, k, si, where=w) for k, w in hits[:limit]]
        return {**base, "pattern": shown, "results": rows, "count": len(rows),
                "truncated": len(hits) > limit, "secs": round(time.time() - t0, 3), "note": STRUCT_NOTE}
    key = (corpus, q)
    if key not in si.stmts:
        if q in idx.decls:
            raise C.GatewayError(f"{q} is a {idx.decls[q].get('kind')} or a generated declaration: structural "
                                 "relations cover this build's own theorems and definitions")
        raise C.GatewayError(f"{q} is not a declaration of {bname} (fully qualified name)")
    st = si.stmts[key]
    me = _row(idx, key, si)
    vr = _refs_of(idx, si, key)
    gens = si.generalizations(st, limit=200)
    specs = si.specializations(st, limit=200)
    spec_names = {k for k, _ in specs}
    equivalent = sorted(k for k, _ in gens if k in spec_names)
    eqs = set(equivalent)
    same = sorted(k for k in si.by_key.get(st.key, []) if k != key)
    rows_g = [_row(idx, k, si, binding=r["binding"], cites=k[1] in vr) for k, r in gens if k not in eqs and k not in same]
    rows_s = [_row(idx, k, si, extra=r["extra"], cites=q in _refs_of(idx, si, k))
              for k, r in specs if k not in eqs and k not in same]
    return {**base, "declaration": q, "corpus": key[0], "statement": me["statement"],
            "unused_binders": (si.meta.get(key) or {}).get("unused") or [],
            "same_statement": [_row(idx, k, si) for k in same][:limit],
            "equivalent": [_row(idx, k, si) for k in equivalent][:limit],
            "generalizations": rows_g[:limit], "specializations": rows_s[:limit],
            "counts": {"same_statement": len(same), "equivalent": len(equivalent), "generalizations": len(rows_g),
                       "specializations": len(rows_s)},
            "secs": round(time.time() - t0, 3), "struct_index_build_secs": getattr(si, "secs", None),
            "note": STRUCT_NOTE + " " + RELATED_NOTE}


POPULATION_NOTE = ("Searched the one current population (`population`): the adopted foundation and the research tree "
                   "at the revision named, one declaration at its home. Rows give `corpus` <tier>:<revision> "
                   "(foundation, research, maintained), `file` and `line`.")


def search_population(q, pop, idx, state, bname, ident, limit, match, label):
    """search_structure over the current population (population.py): pattern or related, labelled."""
    extra = ()
    if not pop.has_foundation():
        if idx.struct is None:
            raise C.GatewayError(f"the reference index of {bname} predates structural trees; it is rebuilt by deploy "
                                 "step 55")
        extra = idx._struct_recs
    si = pop.index(extra)
    t0 = time.time()

    def rw(key, **kw):
        m = si.meta.get(key) or {}
        return PO.row(key, m, **kw) if m.get("population") else _row(idx, key, si, **kw)

    base = {"build": bname, "release": ident.get("release"), "match": match, "index": state,
            "comparison": "structural (elaborated statements, modulo binder names and instances)",
            "population": label}
    if match == "pattern":
        try:
            shown, hits = PO.pattern(si, q, limit)
        except ValueError as e:
            raise C.GatewayError(f"pattern: {e}. Syntax: ?x for a variable, _ for anything, constants by full name "
                                 "or unique suffix, application by juxtaposition (implicit arguments omitted), "
                                 "= ≠ ↔ → ∧ ∨ ¬ ≤ < ∈ ∉ ⊆ + - * / ++ ∘ and numerals; e.g. "
                                 "\"Relation.ReflTransGen ?E ?a ?b → ?P ?a\".")
        rows = [rw(k, where=w) for k, w in hits[:limit]]
        return {**base, "pattern": shown, "results": rows, "count": len(rows), "truncated": len(hits) > limit,
                "secs": round(time.time() - t0, 3), "struct_index_build_secs": getattr(si, "secs", None),
                "note": STRUCT_NOTE + " " + POPULATION_NOTE}
    key = PO.find(si, q)
    if key is None:
        if q in idx.decls:
            raise C.GatewayError(f"{q} is a {idx.decls[q].get('kind')} or a generated declaration: structural "
                                 "relations cover theorems and definitions")
        raise C.GatewayError(f"{q} is not a theorem or definition of the current population (fully qualified name)")
    r = PO.related(si, key)
    me = rw(key)
    m = si.meta.get(key) or {}
    vr = set(m.get("value_refs") or []) if m.get("population") else _refs_of(idx, si, key)

    def refs(k):
        mk = si.meta.get(k) or {}
        return set(mk.get("value_refs") or []) if mk.get("population") else _refs_of(idx, si, k)
    rows_g = [rw(k, binding=x["binding"], cites=k[1] in vr) for k, x in r["generalizations"]]
    rows_s = [rw(k, extra=x["extra"], cites=q in refs(k)) for k, x in r["specializations"]]
    return {**base, "declaration": q, "corpus": key[0], "statement": me["statement"],
            **({k: me[k] for k in ("file", "line") if me.get(k)}),
            "unused_binders": m.get("unused") or [],
            "same_statement": [rw(k) for k in r["same"]][:limit],
            "equivalent": [rw(k) for k in r["equivalent"]][:limit],
            "generalizations": rows_g[:limit], "specializations": rows_s[:limit],
            "counts": {"same_statement": len(r["same"]), "equivalent": len(r["equivalent"]),
                       "generalizations": len(rows_g), "specializations": len(rows_s)},
            "secs": round(time.time() - t0, 3), "struct_index_build_secs": getattr(si, "secs", None),
            "note": STRUCT_NOTE + " " + RELATED_NOTE + " " + POPULATION_NOTE}


def decl_url(row, ident):
    rel = "/".join(row["module"].split(".")) + ".lean"
    pkg = row.get("package", "")
    if pkg.startswith("cascade-"):
        return f"{GITHUB_CASCADE}/v{ident['release']}/NATIVE/LEAN/{rel}"
    if pkg == "mathlib":
        return f"https://github.com/leanprover-community/mathlib4/blob/{ident['packages'].get('mathlib')}/{rel}"
    return None


# ----------------------------------------------------------------------------------- sources & versions

def sources_registry():
    """Every registered source identity with its pinned archive (historical names kept)."""
    v = C.versions()
    if "foundations" in v:      # VERSIONS.json schema 2: each foundation registered once
        regs = {fid: {"id": fid, **f} for fid, f in v["foundations"].items()}
    else:                       # schema 1 (a snapshot from before the registry)
        regs = {v["source"]["id"]: v["source"]}
        for pin in v.get("commission_sources", {}).values():
            regs[pin["id"]] = pin
    rel = {r["source"]: ver for ver, r in v["cascade"]["releases"].items()}
    return regs, rel


def _archive(source_id):
    regs, _ = sources_registry()
    if source_id not in regs:
        raise C.NotFound(f"unknown source {source_id}; registered: {sorted(regs)}")
    pin = regs[source_id]
    p = C.REPO_SNAPSHOT / pin["archive"]
    h = hashlib.sha256(p.read_bytes()).hexdigest()
    if h != pin["archive_sha256"]:
        raise C.GatewayError(f"archive for {source_id} does not match its pin")
    return zipfile.ZipFile(p)


def _source_for(release=None, source=None):
    if source:
        return source
    v = C.versions()["cascade"]
    return v["releases"][release or v["active_release"]]["source"]


def served_path(rel):
    """Of the foundation an investigator reads its Lean project. Its exposition and measurements are engineering's."""
    return C.ENGINEERING.get() or rel.startswith("LEAN/") and not rel.endswith(".md")


def _clean(path):
    path = (path or "").strip().lstrip("/")
    if ".." in Path(path).parts:
        raise C.GatewayError("invalid path")
    return path


def source_list(path="", release=None, source=None, limit=500):
    if source and source.startswith("exp:"):
        return experimental_source_list(path, source, limit)
    sid = _source_for(release, source)
    with _archive(sid) as z:
        pre = "NATIVE/" + _clean(path)
        names = sorted(n for n in z.namelist() if n.startswith(pre) and not n.endswith("/") and served_path(n[len("NATIVE/"):]))
    return {"source": sid, "release": sources_registry()[1].get(sid), "files": [n[len("NATIVE/"):] for n in names][:limit],
            "count": len(names)}


# Research Lean lives in several places on lab/*, research/* and recoveries/* commits (issue #261): commission and
# recovery trees, the formalizers' and critics' module roots, and modules at a workspace's root.
# Module roots named after a commission (Lean names can't hold a hyphen: B1-B91 → B1B91; B001) are experimental too.
EXP_ROOT_DIRS = re.compile(r"^(?:COMMISSIONS|RECOVERIES|Research|(?:Critic|Formal|Lab)[A-Za-z0-9_]*|B\d{1,2}[AB]\d{2,3}|[ABC]\d{3}|(?:RR|CE|CT)\d{2,3})$")
COMMISSION_DIR = re.compile(r"^(?:B\d{1,2}-[AB]-?\d{2,3}|(?:RR|CE|CT)-\d{2,3}|B\d{1,2}-[AB]\d{2,3}[A-Za-z0-9_-]*|[ABC]\d{3})$")


def allowed_experimental_file(rel):
    """Lean and evidence of a revision: what it says in Lean, and what was run or drawn for it."""
    parts = rel.split("/")
    if parts[0] == "CascadeMemory":
        return rel.endswith(".lean") and "sweeps" not in parts and "recovery" not in parts
    if parts[0] == "RECEIPTS":
        return rel.endswith(".json") and ".." not in parts
    if len(parts) == 1:
        where = parts[0].endswith(".lean")                        # a workspace-root research module
    elif parts[0] in ("COMMISSIONS", "RECOVERIES"):
        where = len(parts) >= 3 and bool(COMMISSION_DIR.fullmatch(parts[1]))
    else:
        where = bool(EXP_ROOT_DIRS.fullmatch(parts[0]))
    # SQL experiments: a published experiment's JSON (spec, situations, results) and SQL are readable
    sql_experiment = len(parts) >= 4 and parts[0] == "Research" and parts[1] == "SQL" and rel.endswith((".json", ".sql"))
    return (where and
            all(p and not p.startswith(".") and p.upper() not in {"INPUTS", "CASE_BANK", "CASEBANK", "LEDGER"} for p in parts) and
            (rel.endswith((".lean", ".py")) or sql_experiment or parts[-1] == "SOURCE_BOUND_VERIFICATION.json"))


def stands_on(commit, git, main):
    """The latest commit of main in the history of a commit of a branch, or None."""
    return next((c for c in git("rev-list", commit).decode().split() if c in main), None)


def own_files(commit, git, main=None):
    """What a commit of a commission's branch changed since the commit of main it stands on; nothing for one of main."""
    main = C.on_main() if main is None else main
    base = stands_on(commit, git, main) if commit not in main else None
    if base is None:
        return frozenset()
    return frozenset(p.decode(errors="replace") for p in git("diff", "--name-only", "--no-renames", "--diff-filter=d", "-z", base, commit).split(b"\0"))


def readable(commit, git):
    """Which files of a revision this call reads: the corpus, and what the commission's own branch wrote. The rest of an
    earlier tree is not read. A connection with engineering to do compiles any Lean of it."""
    if C.ENGINEERING.get():
        return allowed_experimental_file
    own = own_files(commit, git)
    return lambda rel: allowed_experimental_file(rel) and (rel.startswith("CascadeMemory/") or rel in own)


def on_branch(commit, head, main):
    """Whether a commit (its start, at least 7 characters) is one of those a published branch adds to a served commit of main."""
    try:
        full, _, git = pinned_git("exp:" + head, "")
        hits = [c for c in git("rev-list", full).decode().split() if c.startswith(commit)]
        return len(hits) == 1 and hits[0] not in main and C.served(stands_on(hits[0], git, main))
    except C.GatewayError:
        return False


def experimental_path(path):
    rel = _clean(path)
    if not allowed_experimental_file(rel):
        raise C.GatewayError("of a revision, its Lean and its evidence are read: .lean and .py files, RECEIPTS/ and "
                             "SQL experiments (Research/SQL/<name>/…, .json and .sql)")
    return rel


def experimental_source_list(path, source, limit):
    rel = _clean(path).rstrip("/")
    if rel and rel.split("/")[0] not in ("CascadeMemory", "RECEIPTS") and not EXP_ROOT_DIRS.fullmatch(rel.split("/")[0]):
        raise C.GatewayError("no Lean or evidence is kept there; give no path for everything readable at the revision")
    commit, _, git = pinned_git(source, rel, link_kind="tree")
    entries = git("ls-tree", "-rz", commit, *(["--", rel] if rel else []))
    names, may = [], readable(commit, git)
    for entry in entries.split(b"\0"):
        if entry.startswith((b"100644 blob ", b"100755 blob ")):
            try:
                name = entry.split(b"\t", 1)[1].decode("utf-8")
            except UnicodeDecodeError:
                continue
            if may(name):
                names.append(name)
    names.sort()
    return {"source": source, "release": None, "files": names[:limit], "count": len(names)}


def source_git_stores(commit):
    yield C.MIRROR
    yield C.REPO_SNAPSHOT / ".git"
    marker = C.STATE / "published" / (commit + ".json")
    if marker.is_file():
        ws = json.loads(marker.read_text())["workspace"]
        C.check_ws_id(ws)
        yield C.ws_gitdir(ws)
    # A workspace can fetch an original return that arrived after deployment.
    # Its starting commit came from the development repository; its private
    # Git database survives retirement. Unpublished workspace edits are excluded.
    for entry in (C.STATE / "workspaces").glob("*.json"):
        meta = json.loads(entry.read_text())
        if meta.get("kind", "research") == "research" and meta.get("head_at_creation") == commit:
            C.check_ws_id(entry.stem)
            yield C.ws_gitdir(entry.stem)


def pinned_git(source, rel, link_kind="blob"):
    commit = source.removeprefix("exp:")
    if source != "exp:" + commit or not re.fullmatch(r"[0-9a-f]{7,40}", commit):
        raise C.GatewayError("experimental source requires exp:<commit>, as 7 to 40 hexadecimal characters")
    env = {"PATH": "/usr/bin:/bin", "HOME": str(C.STATE), "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1"}
    if len(commit) < 40:
        # An abbreviated commit, as earlier-register origins write them: resolved only when it names exactly one
        # commit in the development mirror or the deployment checkout (an ambiguous prefix is refused).
        short = commit
        for db in (C.MIRROR, C.REPO_SNAPSHOT / ".git"):
            r = subprocess.run(["git", f"--git-dir={db}", "rev-parse", "--verify", "-q", short + "^{commit}"],
                               env=env, capture_output=True, timeout=15)
            if r.returncode == 0 and re.fullmatch(rb"[0-9a-f]{40}\n?", r.stdout):
                commit = r.stdout.decode().strip()
                break
        else:
            raise C.NotFound(f"no single commit {short} in the local mirror or deployment checkout; use "
                             f"https://github.com/WillWhittakerDHP/Cascade-Development-Environment/{link_kind}/{short}/{rel}")
    url = f"https://github.com/WillWhittakerDHP/Cascade-Development-Environment/{link_kind}/{commit}/{rel}"
    for db in source_git_stores(commit):
        argv = ["git", f"--git-dir={db}", "-c", "core.hooksPath=/dev/null", "--literal-pathspecs"]
        result = subprocess.run([*argv, "cat-file", "-t", commit], env=env, capture_output=True, timeout=15)
        if result.returncode == 0 and result.stdout.strip() == b"commit":
            break
    else:
        raise C.NotFound(f"pinned source not available in the local mirror or deployment checkout; use {url}")

    def git(*args):
        result = subprocess.run([*argv, *args], env=env, capture_output=True, timeout=15)
        if result.returncode:
            raise C.NotFound(f"pinned Git object unavailable; use {url}")
        return result.stdout
    return commit, url, git


def pinned_blob(git, commit, rel, url):
    # Resolve a literal tree entry first, refusing symlinks, submodules and nonregular files.
    entries = git("ls-tree", "-z", commit, "--", rel).split(b"\0")
    rows = [e for e in entries if e]
    if len(rows) != 1:
        raise C.NotFound(f"no pinned file: {url}")
    meta, name = rows[0].split(b"\t", 1)
    mode, kind, oid = meta.split()
    if mode not in (b"100644", b"100755") or kind != b"blob" or name.decode() != rel:
        raise C.NotFound(f"not a regular pinned file: {url}")
    if int(git("cat-file", "-s", oid.decode())) > 2_000_000:
        raise C.GatewayError("pinned source exceeds the 2 MB read limit")
    return git("cat-file", "blob", oid.decode())


def experimental_source_read(path, source, declaration=None, start_line=None, end_line=None):
    rel = experimental_path(path)
    commit, url, git = pinned_git(source, rel)
    if not readable(commit, git)(rel):
        raise C.NotFound("of a revision, the corpus is read, and what your commission's own branch changed")
    raw = pinned_blob(git, commit, rel, url)
    return historical_excerpt(raw, rel, source, url, declaration, start_line, end_line)


def historical_excerpt(raw, rel, source, url, declaration, start_line, end_line):
    lines = raw.decode("utf-8", errors="replace").splitlines()
    result = {"source": source, "release": None, "path": rel, "sha256": hashlib.sha256(raw).hexdigest(),
              "url": url, "line_count": len(lines), "verification": "source only; not a compiled declaration or a new Lean check"}
    if declaration is not None:
        if not NAME_RE.fullmatch(declaration):
            raise C.GatewayError("not a Lean declaration name")
        leaf = declaration.rsplit(".", 1)[-1]
        rx = re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma|def|abbrev|instance|opaque|axiom|structure|inductive|class)\s+(?:" + re.escape(declaration) + "|" + re.escape(leaf) + r")(?![\w'.])")
        hits = [i for i, line in enumerate(lines, 1) if rx.match(line)]
        result["declaration"] = declaration
        result["candidate_count"] = len(hits)
        result["candidates"] = [{"from_line": max(1, i-4), "declaration_line": i, "to_line": min(len(lines), i+30),
                                 "text": "\n".join(lines[max(0, i-5):i+30]), "url": f"{url}#L{i}" if url else None}
                                for i in hits[:10]]
        result["note"] = "Textual declaration candidates; inspect namespaces and hypotheses. Zero matches does not establish absence."
        return result
    a = start_line if start_line is not None else 1
    b = end_line if end_line is not None else min(len(lines), a + 199)
    if not isinstance(a, int) or not isinstance(b, int) or a < 1 or b < a or b-a >= 500:
        raise C.GatewayError("line window must be 1-based and at most 500 lines")
    result.update(from_line=a, to_line=min(b, len(lines)), text="\n".join(lines[a-1:b])[:100_000])
    return result


def pinned_lean_inputs(rel, source):
    commit, url, git = pinned_git(source, rel)
    tree, may = git("ls-tree", "-rz", "--name-only", commit), readable(commit, git)
    paths = {p.decode() for p in tree.split(b"\0") if p.endswith(b".lean") and may(p.decode())}
    if rel not in paths:
        raise C.NotFound("of a revision, the corpus is read, and what your commission's own branch changed")

    def read(path):
        experimental_path(path)
        return pinned_blob(git, commit, path, url.removesuffix(rel) + path)
    return url, import_closure(rel, paths, read)


def import_closure(rel, paths, read):
    """A file and what it imports among `paths`, as {path: text}: the compiler's own parser and nearest-directory rule."""
    spec = importlib.util.spec_from_file_location("research_lean", C.REPO_SNAPSHOT / "scripts/research-lean.py")
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    sources, pending, size = {}, [rel], 0
    while pending:
        path = pending.pop()
        if path in sources:
            continue
        raw = read(path)
        size += len(raw)
        if len(sources) >= 80 or size > 8_000_000:
            raise C.GatewayError("experimental import closure exceeds 80 files or 8 MB")
        sources[path] = raw.decode("utf-8")
        for name in runner.import_names(sources[path]):
            dep = runner.local_import(None, path, name, paths)
            if dep:
                pending.append(dep)
    return sources


# The MCP transport can time out before a historical import closure finishes compiling.
# Keep work in the gateway's event loop and return a receipt quickly. The same principal
# and inputs retrieve the result; a gateway restart simply requires a fresh check.
_INSPECTIONS = {}


def _long_poll_entry(key, make):
    """The retained task for `key` (started by make() when absent): repeated calls with the same inputs share one job."""
    now = time.monotonic()
    for old_key, entry in list(_INSPECTIONS.items()):
        if entry["task"].done() and now - entry["last_used"] > 900:
            del _INSPECTIONS[old_key]
    if key not in _INSPECTIONS:
        # Never refused for load: the job waits for an admission slot in core.run_job.
        done = [k for k, v in _INSPECTIONS.items() if v["task"].done()]
        if len(_INSPECTIONS) >= 64 and done:
            del _INSPECTIONS[min(done, key=lambda k: _INSPECTIONS[k]["last_used"])]
        task = asyncio.create_task(make())
        task.add_done_callback(lambda t: None if t.cancelled() else t.exception())
        _INSPECTIONS[key] = {"task": task, "started_at": C.now(), "last_used": now}
    entry = _INSPECTIONS[key]
    entry["last_used"] = now
    return entry


async def _long_poll(key, make, running, once=False):
    """`once`: the result is given to one call and forgotten, for work on files that the next call may find changed."""
    entry = _long_poll_entry(key, make)
    task = entry["task"]
    await asyncio.wait([task], timeout=checks.LONG_POLL)
    if not task.done():
        return {"state": "running", "started_at": entry["started_at"], **running, "poll_after_seconds": 1,
                "note": "accepted; repeat this call with the same inputs to retrieve the result (each call waits up "
                        "to 40 s; repeating never starts a second job)"}
    if task.cancelled() or task.exception() is not None:
        if _INSPECTIONS.get(key) is entry:
            del _INSPECTIONS[key]
        if task.cancelled():
            raise C.GatewayError("interrupted; repeat this call to restart it")
    if once:
        result = task.result()
        if _INSPECTIONS.get(key) is entry:
            del _INSPECTIONS[key]
        return result
    return {**task.result(), "state": "complete", "started_at": entry["started_at"]}


async def poll_workspace(principal, workspace, make, **asked):
    """A plan, a change or an assessment of a workspace's mathematics, which can take longer than a client waits."""
    key = ("workspace", principal, workspace, json.dumps(asked, sort_keys=True))
    return await _long_poll(key, make, {"workspace": workspace, **{k: v for k, v in asked.items() if v and k != "stamp"}}, once=True)


async def poll_experimental(principal, workspace, path, source, name):
    return await _long_poll(("inspect", principal, workspace, path, source, name),
                            lambda: inspect_experimental(workspace, path, source, name),
                            {"workspace": workspace, "source": source, "path": path, "name": name})


async def inspect_experimental(workspace, path, source, name):
    rel = experimental_path(path)
    if not rel.endswith(".lean"):
        raise C.GatewayError("compiled inspection requires a commission Lean file")
    qname = quote_name(name)
    module = Path(rel).stem
    meta = C.get_ws(workspace)
    if meta.get("system") or meta.get("kind") == "release":
        raise C.GatewayError("use a research workspace pinned to the desired foundation")
    url, sources = await asyncio.to_thread(pinned_lean_inputs, rel, source)
    probe = probe_code(quote_name(module)[1:], qname)
    payload = json.dumps({"target": rel, "sources": sources, "probe": probe}, ensure_ascii=False)
    job, out, err = await C.run_job(workspace, "elab", ["inspect-pinned"], stdin=payload, timeout=1800)
    report = C.parse_json_tail(out) or {}
    if job["exit"] or not report.get("ok"):
        raise C.GatewayError("experimental Lean inspection failed: " + str(report.get("error") or err)[-1800:])
    info = report["declaration"]
    info.pop("references", None)
    if not info.get("found") or info.get("name") != name or info.get("module") != module:
        raise C.NotFound(f"{name} is not a compiled declaration of {rel} at {source}")
    receipt = {"decl": name, "source": source, "path": rel, "build": meta["build_id"],
               "sha256": hashlib.sha256(sources[rel].encode()).hexdigest(), "verified_at": C.now(),
               "module": module, "type": info["type"], "axioms": info["axioms"], "inputs": report["modules"]}
    return {**info, "source": source, "path": rel, **({} if C.ENGINEERING.get() else {"url": url}), "build_id": meta["build_id"],
            "workspace": workspace, "modules": report["modules"],
            "lean_citation": {"decl": name, "source": source, "path": rel, "build": meta["build_id"], "receipt": receipt},
            "verification": "fresh compilation of the pinned commission module and its local imports in the named "
                            "workspace; declaration read from its compiled module against the workspace foundation"}



# ------------------------------------------------------------------------- pairwise unfolding

# Bounded unfolding: each round delta-expands, once, every
# application headed by an owned definition that is not recursive, an instance, a projection or irreducible; rounds
# stop at `depth` or when nothing changes. Mathlib and core constants are never unfolded.
UNFOLD_HELPERS = r"""
namespace CascadeUnfold

structure Cfg where
  roots : List String
  mods : List Name

def owned (cfg : Cfg) (env : Environment) (n : Name) : Bool :=
  cfg.roots.contains n.getRoot.toString ||
    match env.getModuleIdxFor? n with
    | some i => cfg.mods.contains env.header.moduleNames[i.toNat]!
    | none => false

def unfoldable (cfg : Cfg) (c : Name) : MetaM Bool := do
  let env ← getEnv
  if !owned cfg env c || c.isInternal then return false
  let some (.defnInfo info) := env.find? c | return false
  if isInstanceCore env c then return false
  if (← isProjectionFn c) then return false
  if (← getReducibilityStatus c) == .irreducible then return false
  if info.value.find? (fun e => match e with
      | .const n _ => n == c || n == ``WellFounded.fix
          || (n.toString.endsWith ".brecOn") || n.toString.endsWith "._unary"
      | _ => false) |>.isSome then return false
  return true

def round (cfg : Cfg) (used : IO.Ref (Array Name)) (e : Expr) : MetaM (Expr × Nat) := do
  let cnt ← IO.mkRef 0
  let e' ← Meta.transform e (pre := fun x => do
    match x.getAppFn with
    | .const c us =>
      if ← unfoldable cfg c then
        let some info := (← getEnv).find? c | return .continue
        let some v := info.value? | return .continue
        cnt.modify (· + 1)
        used.modify fun a => if a.contains c then a else a.push c
        return .done ((v.instantiateLevelParams info.levelParams us).beta x.getAppArgs).headBeta
      else return .continue
    | _ => return .continue)
  return (e', ← cnt.get)

def unfoldN (cfg : Cfg) (used : IO.Ref (Array Name)) (e : Expr) (depth : Nat) : MetaM (Expr × Nat × Nat) := do
  let mut e := e; let mut total := 0; let mut rounds := 0
  for _ in [0:depth] do
    let (e', n) ← round cfg used e
    if n == 0 then break
    e := e'; total := total + n; rounds := rounds + 1
  return (e, total, rounds)

def pp (e : Expr) : MetaM String := do
  let f ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.deepTerms true) (ppExpr e)
  return (toString f).replace "\n" " "

def budget {α} (x : MetaM α) : MetaM α :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 400000 * 1000 }) (withCurrHeartbeats x)

def side (cfg : Cfg) (n : Name) (depth : Nat) : MetaM (Json × Option (Expr × Expr)) := do
  let env ← getEnv
  let some ci := env.find? n | return (Json.mkObj [("name", toJson n.toString), ("found", toJson false)], none)
  let mod := ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.toString).getD ""
  let kind := match ci with
    | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .axiomInfo _ => "axiom"
    | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
    | _ => "other"
  let base := [("name", toJson n.toString), ("found", toJson true), ("module", toJson mod), ("kind", toJson kind)]
  let r : Except String (List (String × Json) × Expr) ← tryCatchRuntimeEx (do
      let used ← IO.mkRef #[]
      let (e, k, rounds) ← budget (unfoldN cfg used ci.type depth)
      let names := (← used.get).toList.map Name.toString
      pure (.ok ([("statement", toJson (← pp ci.type)), ("unfolded", toJson (← pp e)), ("unfolds", toJson k),
                  ("rounds", toJson rounds), ("unfolded_constants", toJson names)], e)))
    (fun ex => do pure (.error (← ex.toMessageData.toString)))
  match r with
  | .ok (fields, e) => return (Json.mkObj (base ++ fields), some (ci.type, e))
  | .error msg => return (Json.mkObj (base ++ [("error", toJson msg)]), none)

/-- Constant correspondences seen so far, kept one-to-one in both directions. -/
abbrev Bij := List (Name × Name)

def bij (p : Bij) (x y : Name) : Option Bij :=
  match p.find? (·.1 == x), p.find? (·.2 == y) with
  | some (_, y'), some (x', _) => if y' == y && x' == x then some p else none
  | none, none => some ((x, y) :: p)
  | _, _ => none

/-- The same term up to a one-to-one renaming of constants: bound variables compared by de Bruijn index (binding
scope, not name), binder names and universe levels ignored, binder kinds, literals and projection indices kept. -/
partial def same (p : Bij) : Expr → Expr → Option Bij
  | .mdata _ e, f => same p e f
  | e, .mdata _ f => same p e f
  | .bvar i, .bvar j => if i == j then some p else none
  | .fvar i, .fvar j => if i == j then some p else none
  | .mvar i, .mvar j => if i == j then some p else none
  | .sort _, .sort _ => some p
  | .const x _, .const y _ => bij p x y
  | .app f a, .app g b => (same p f g).bind (same · a b)
  | .lam _ t b i, .lam _ u c j => if i != j then none else (same p t u).bind (same · b c)
  | .forallE _ t b i, .forallE _ u c j => if i != j then none else (same p t u).bind (same · b c)
  | .letE _ t v b _, .letE _ u w c _ => ((same p t u).bind (same · v w)).bind (same · b c)
  | .lit l, .lit m => if l == m then some p else none
  | .proj s i e, .proj t j f => if i != j then none else (bij p s t).bind (same · e f)
  | _, _ => none

def structureJ : Option (Expr × Expr) → Option (Expr × Expr) → (Expr × Expr → Expr) → Json
  | some x, some y, pick => match same [] (pick x) (pick y) with
    | some p => Json.mkObj [("same", toJson true), ("constants", toJson p.length),
        ("renamed", toJson ((p.reverse.filter fun q => q.1 != q.2).map fun q => [q.1.toString, q.2.toString]))]
    | none => Json.mkObj [("same", toJson false)]
  | _, _, _ => Json.null

/-- Meta-level `isDefEq` of the two statements at default transparency, universe parameters made fresh; none when
the budget runs out or either declaration is missing. -/
def defeq (a b : Name) : MetaM (Option Bool) := do
  let env ← getEnv
  let (some ca, some cb) := (env.find? a, env.find? b) | return none
  let r : Except String Bool ← tryCatchRuntimeEx (do
      let la ← ca.levelParams.mapM fun _ => mkFreshLevelMVar
      let lb ← cb.levelParams.mapM fun _ => mkFreshLevelMVar
      let ok ← budget <| withTransparency .default <|
        isDefEq (ca.type.instantiateLevelParams ca.levelParams la) (cb.type.instantiateLevelParams cb.levelParams lb)
      pure (.ok ok))
    (fun ex => do pure (.error (← ex.toMessageData.toString)))
  return match r with | .ok v => some v | .error _ => none

end CascadeUnfold
"""

COMPARE = """import Lean
@@IMPORTS@@
open Lean Elab Command Meta
""" + UNFOLD_HELPERS + r"""
open CascadeUnfold in
run_cmd liftTermElabM do
  let cfg : Cfg := { roots := @@ROOTS@@, mods := @@MODS@@ }
  let a : Name := @@A@@
  let b : Name := @@B@@
  let (ja, ea) ← side cfg a @@DEPTH@@
  let (jb, eb) ← side cfg b @@DEPTH@@
  let d ← defeq a b
  logInfo m!"CASCADE_INSPECT:{(Json.mkObj [("a", ja), ("b", jb), ("defeq", toJson d),
    ("structure_original", structureJ ea eb (·.1)), ("structure_unfolded", structureJ ea eb (·.2))]).compress}"
"""

UNFOLD_ROOTS = sorted(LIBRARY_ROOTS | {"CascadeResearch"})
MAX_DEPTH = 4
COMPARE_NOTE = (
    "Bounded unfolding: each round delta-expands, once, every application of a Cascade-owned definition "
    "(roots listed in `owned`, plus the pinned experimental modules) that is not recursive, an instance, a projection "
    "or irreducible; Mathlib and core constants are kept. `same_shape_unfolded` compares the unfolded statements as "
    "Lean prints them, with bound-variable and constant names abstracted (search_theorems match=\"shape\" rules; "
    "bound names are matched by name, not scope). `same_structure_unfolded` compares the unfolded terms themselves: "
    "the same term once constants are renamed one-to-one (`renamed` lists the pairs), bound variables matched by "
    "binding position, implicit and instance arguments included, binder names and universe levels ignored. Either "
    "agreement means the statements have the same form after unfolding and establishes nothing about the renamed "
    "constants; disagreement can be argument order, a missing round or notation. `definitionally_equal` is Lean's Meta-level isDefEq of the two statements at "
    "default transparency (null when undecided within the budget). True means either theorem's proof proves the "
    "other's statement as written; to rely on it, check `example : <a's statement> := <b>` with lean_check. False "
    "says only that the statements as written (argument order included) are not definitionally equal.")


def _first_difference(sa, sb):
    ta, tb = sa.split(" "), sb.split(" ")
    for i, (x, y) in enumerate(zip(ta, tb)):
        if x != y:
            return {"token": i, "a": " ".join(ta[max(0, i - 6):i + 6]), "b": " ".join(tb[max(0, i - 6):i + 6])}
    if len(ta) != len(tb):
        i = min(len(ta), len(tb))
        return {"token": i, "a": " ".join(ta[max(0, i - 6):i + 6]), "b": " ".join(tb[max(0, i - 6):i + 6])}
    return None


def compare_code(imports, a, b, depth, mods=()):
    """The pairwise probe. imports: module names (validated, quoted here); a, b: declaration names; mods: modules
    whose declarations count as owned whatever their namespace (pinned experimental files)."""
    if not isinstance(depth, int) or isinstance(depth, bool) or not 0 <= depth <= MAX_DEPTH:
        raise C.GatewayError(f"depth: an integer from 0 to {MAX_DEPTH}")
    lean_list = lambda xs: "[" + ", ".join(xs) + "]"
    return _fill(COMPARE, imports="\n".join("import " + quote_name(m)[1:] for m in sorted(set(imports))),
                 roots=lean_list(json.dumps(r) for r in UNFOLD_ROOTS), mods=lean_list(quote_name(m) for m in mods),
                 a=quote_name(a), b=quote_name(b), depth=str(depth))


def compare_result(payload, a, b, depth):
    sides = []
    for key, name in (("a", a), ("b", b)):
        s = dict(payload.get(key) or {})
        if not s.get("found") or s.get("name") != name:
            raise C.NotFound(f"{name} was not found by the compiled probe")
        if s.get("error"):
            raise C.GatewayError(f"unfolding {name} failed within its budget: {s['error'][:800]}")
        s["shape"], s["tokens"] = SH.shape(s["statement"])
        s["unfolded_shape"], s["unfolded_tokens"] = SH.shape(s["unfolded"])
        sides.append(s)
    sa, sb = sides
    same_u = sa["unfolded_shape"] == sb["unfolded_shape"]
    out = {"a": sa, "b": sb, "depth": depth,
           "same_shape_original": sa["shape"] == sb["shape"], "same_shape_unfolded": same_u,
           "same_structure_original": payload.get("structure_original"),
           "same_structure_unfolded": payload.get("structure_unfolded"),
           "definitionally_equal": payload.get("defeq"),
           "first_difference_unfolded": None if same_u else _first_difference(sa["unfolded_shape"], sb["unfolded_shape"]),
           "owned": UNFOLD_ROOTS, "note": COMPARE_NOTE}
    for s in sides:
        for k in ("shape", "unfolded_shape", "statement", "unfolded"):
            if len(s[k]) > 6000:
                s[k] = s[k][:6000] + " …"
    return out


async def compare_unfolded(a, b, depth=2, build=None, release=None):
    """Two declarations of a verified build, compared after bounded unfolding (read from the compiled build)."""
    bname, ident = resolve_build(build, release)
    rows = index_rows({a, b}, ident["build_id"])
    for n in (a, b):
        if n not in rows:
            raise C.NotFound(f"{n} is not a declaration of {bname} (try search_theorems; for a workspace or "
                             "experimental declaration pass workspace, source and path)")
    code = compare_code([rows[a]["module"], rows[b]["module"]], a, b, depth)
    payload, secs, rec = await _probe(ident, code, timeout=900)
    return {**compare_result(payload, a, b, depth), "build": bname, "release": ident.get("release"),
            "probe_secs": secs, "verification": "read from the compiled build by Lean; not a fresh proof check"}


async def compare_unfolded_experimental(workspace, source, path, a, b, depth=2):
    """At least one declaration in a pinned experimental file (exp:<commit> or archive member), compiled fresh in a
    research workspace; a name that is a declaration of the workspace's build is imported from the build instead."""
    rel = experimental_path(path)
    if not rel.endswith(".lean"):
        raise C.GatewayError("pairwise comparison of an experimental declaration requires a commission Lean file")
    meta = C.get_ws(workspace)
    if meta.get("system") or meta.get("kind") == "release":
        raise C.GatewayError("use a research workspace pinned to the desired foundation")
    for n in (a, b):
        quote_name(n)
    try:
        rows = index_rows({a, b}, meta["build_id"])
    except FileNotFoundError:
        rows = {}
    module = Path(rel).stem
    url, sources = await asyncio.to_thread(pinned_lean_inputs, rel, source)
    pinned_mods = sorted({Path(p).stem for p in sources})
    code = compare_code([module] + [r["module"] for r in rows.values()], a, b, depth, mods=pinned_mods)
    payload = json.dumps({"target": rel, "sources": sources, "probe": code}, ensure_ascii=False)
    job, out, err = await C.run_job(workspace, "elab", ["inspect-pinned"], stdin=payload, timeout=1800)
    report = C.parse_json_tail(out) or {}
    if job["exit"] or not report.get("ok"):
        raise C.GatewayError("experimental Lean comparison failed: " + str(report.get("error") or err)[-1800:])
    res = compare_result(report["declaration"], a, b, depth)
    for s in (res["a"], res["b"]):
        s["from"] = "build" if s["name"] in rows else "pinned"
    return {**res, "source": source, "path": rel, "url": url, "workspace": workspace, "build_id": meta["build_id"],
            "modules": report["modules"],
            "verification": "fresh compilation of the pinned module and its local imports in the named workspace; "
                            "build declarations read from the workspace foundation"}


async def poll_compare(principal, a, b, depth=2, build=None, release=None, workspace=None, source=None, path=None):
    if (workspace, source, path) != (None, None, None):
        if not (workspace and source and path):
            raise C.GatewayError("an experimental side needs workspace, source and path together")
        key = ("compare", principal, workspace, source, path, a, b, depth)
        return await _long_poll(key, lambda: compare_unfolded_experimental(workspace, source, path, a, b, depth),
                                {"workspace": workspace, "source": source, "path": path, "a": a, "b": b})
    key = ("compare", principal, build, release, a, b, depth)
    return await _long_poll(key, lambda: compare_unfolded(a, b, depth, build, release),
                            {"build": build, "release": release, "a": a, "b": b})



# ------------------------------------------------------------------------------------------------ Loogle
# Pattern search over Mathlib with Loogle (https://github.com/nomeata/loogle): unification-style queries such as
# `(?a + ?b = ?b + ?a)`, `Real.sqrt, Real.pi` or `|- _ < _ → _`. Deploy step 46 stages the pinned binary; step 47
# builds the Mathlib index only when requested in config/loogle.json. Until both exist and config enables pattern
# search, every query answers `unavailable` with the reason; it never answers an empty match it did not compute.

LOOGLE_DIR = C.ROOT / "shared/loogle"
LOOGLE_SHELVES = C.ROOT / "shared/mathlib"           # deploy step 52's Mathlib shelves, keyed like the index
LOOGLE_NOTE = ("Loogle unifies the pattern against the statements of Mathlib and its dependencies (Lean core, "
               "Batteries, Aesop, Qq, Plausible, ...) as imported by `Mathlib` at the pinned revision. It does not "
               "cover Cascade, workspaces or experimental sources. A hit is a lead to read and check; no hit says only "
               "that nothing in that corpus matched this pattern, not that the result is absent from mathematics or "
               "from Mathlib under another formulation.")


def loogle_config():
    try:
        return json.loads((C.REPO_SNAPSHOT / "CascadeServer/config/loogle.json").read_text())
    except (OSError, ValueError):
        return None


def loogle_key(ident):
    """The Mathlib shelf key of a build (deploy step 52's naming): lean<version>--<mathlib rev>."""
    rev = (ident.get("packages") or {}).get("mathlib")
    sel = (ident.get("toolchain") or {}).get("elan", "")
    if not rev or ":v" not in sel:
        return None
    return f"lean{sel.split(':v', 1)[1]}--{rev}"


def loogle_state(ident, bname, need_index=True):
    """Whether pattern search can run for this build, and the labels every answer carries. Never runs anything.
    need_index=False stops after the binary checks (the Cascade index has its own, loogle_corpus_state)."""
    cfg = loogle_config()
    out = {"build": bname, "corpus": "Mathlib (with its dependencies) as pinned by " + bname, "kind": "Loogle pattern",
           "covers_cascade": False, "covers_workspaces": False}
    def unavailable(why):
        return {**out, "state": "unavailable", "reason": why}
    if not cfg:
        return unavailable("Loogle is not configured on this server (config/loogle.json missing)")
    try:
        cur = json.loads((LOOGLE_DIR / "current.json").read_text())
    except (OSError, ValueError):
        cur = None
    if cur:
        out["loogle"] = {"commit": cur.get("commit"), "toolchain": cur.get("toolchain"),
                         "upstream": cfg.get("upstream"), "adaptation": cfg.get("adaptation")}
    if not cfg.get("pattern_search"):
        return unavailable("pattern search is disabled on this server by configuration (config/loogle.json "
                           "pattern_search is false). Name lookup still works: pass query instead of pattern")
    if not cur or not cur.get("probe", {}).get("ok"):
        return unavailable("no working Loogle binary is staged (deploy step 46)")
    if cur.get("commit") != cfg.get("commit"):
        return unavailable(f"the staged Loogle ({str(cur.get('commit'))[:12]}) is not the pinned one "
                           f"({str(cfg.get('commit'))[:12]}); re-run deploy step 46")
    tc = (ident.get("toolchain") or {}).get("elan")
    if cur.get("toolchain") != tc:
        return unavailable(f"Loogle was built with {cur.get('toolchain')}; {bname} uses {tc}")
    if not need_index:
        return {**out, "state": "available"}
    key = loogle_key(ident)
    if not key:
        return unavailable(f"{bname} records no Mathlib revision")
    index_key = f"{key}--loogle-{cur['commit'][:12]}"
    try:
        meta = json.loads((LOOGLE_DIR / "index" / index_key / "index.json").read_text())
    except (OSError, ValueError):
        return unavailable(f"no Mathlib index for {key} built by this Loogle (deploy step 47 is held until "
                           "requested in config/loogle.json)")
    if meta.get("key") != key or meta.get("loogle_commit") != cur.get("commit"):
        return unavailable("the Mathlib index does not match this build's pins; it must be rebuilt (step 47)")
    if not (LOOGLE_DIR / "index" / index_key / "Mathlib.loogle-index").is_file():
        return unavailable("the Mathlib index's record exists but its index file is missing; it must be rebuilt "
                           "(step 47)")
    # Stale: the shelf's Mathlib was rebuilt after the index (a repaired or re-unpacked shelf keeps its key). Loogle
    # itself refuses such an index, but only inside the job, as a failure; this says so before anything runs.
    built_for = meta.get("mathlib_dep_hash")
    try:
        now_hash = json.loads((LOOGLE_SHELVES / key / "packages/mathlib/.lake/build/lib/lean/Mathlib.trace")
                              .read_text()).get("depHash")
    except (OSError, ValueError, AttributeError):
        now_hash = None
    if built_for is None or now_hash is None:
        return unavailable("the Mathlib index cannot be confirmed current: "
                           + ("its record has no Mathlib depHash" if built_for is None
                              else f"the shelf {key} has no readable Mathlib trace")
                           + "; it must be rebuilt (step 47) or the shelf restored (step 52)")
    if str(built_for) != str(now_hash):
        return unavailable(f"the Mathlib index is stale: built for Mathlib depHash {built_for}, but the shelf's "
                           f"trace now records {now_hash}; it must be rebuilt (step 47)")
    out["mathlib_rev"] = meta.get("mathlib_rev")
    out["index"] = {k: meta.get(k) for k in ("key", "built_at", "build_secs", "memory_peak", "bytes", "mathlib_dep_hash")}
    return {**out, "state": "available", "index_key": index_key}


LOOGLE_CORPUS = LOOGLE_DIR / "corpus"                # the corpus refresh's Loogle index of Cascade itself
LOOGLE_CORPUS_NOTE = ("Loogle unifies the pattern against every statement of the adopted Cascade foundation and the "
                      "whole compiling research corpus (CascadeMemory) at the indexed commit, together with what they "
                      "import of Mathlib and its dependencies; each declaration once, at its home module. Workspaces "
                      "and experimental sources are not covered. Loogle refuses patterns with no constant (write one, "
                      "or use match=\"pattern\") and can exhaust its heartbeats on very general ones; "
                      "match=\"pattern\" answers those over the same corpus. A hit is a lead to read and check; no "
                      "hit says only that nothing in this index matched this pattern.")


def loogle_corpus_state(ident, bname):
    """Whether Loogle over Cascade can run on this build, and its labels. Never runs anything."""
    base = loogle_state(ident, bname, need_index=False)
    out = {**{k: v for k, v in base.items() if k not in ("state", "reason", "index_key", "index", "mathlib_rev")},
           "corpus": "Cascade: the adopted foundation and the research corpus (CascadeMemory), with what they "
                     "import of Mathlib", "covers_cascade": True, "covers_workspaces": False}
    def unavailable(why):
        return {**out, "state": "unavailable", "reason": why}
    if base["state"] != "available":
        return unavailable(base["reason"])
    if not (loogle_config() or {}).get("corpus_index"):
        return unavailable("Loogle over Cascade is off on this server (config/loogle.json corpus_index); "
                           "match=\"pattern\" searches the same corpus")
    def read(name):
        try:
            return json.loads((LOOGLE_CORPUS / name).read_text())
        except (OSError, ValueError):
            return None
    cur, wanted, failed = read("current.json"), read("wanted.json"), read("last-failure.json")
    if not cur or not isinstance(cur.get("key"), str) or "/" in cur["key"]:
        why = "Cascade has not been indexed yet (the corpus refresh builds it)"
        if failed:
            why += f"; the last build ({failed.get('at')}) failed"
        return unavailable(why + "; match=\"pattern\" searches the same corpus meanwhile")
    meta = read(cur["key"] + "/index.json")
    if not meta or not (LOOGLE_CORPUS / cur["key"] / "CascadeLoogle.loogle-index").is_file():
        return unavailable("the Cascade index's files are missing; the corpus refresh rebuilds it")
    if meta.get("foundation_build") != ident.get("build_id"):
        return unavailable(f"the Cascade index was built against {meta.get('foundation_build')}, not {bname}")
    current = bool(wanted) and wanted.get("key") == cur["key"]
    out["index"] = {"key": cur["key"], "source_revision": meta.get("source_revision"), "built_at": meta.get("built_at"),
                    "modules_indexed": meta.get("modules_indexed"), "left_out": meta.get("left_out"),
                    "bytes": (meta.get("bytes") or {}).get("index"), "memory_peak": meta.get("memory_peak"),
                    "current": current}
    if not current:
        out["index"]["newer_commit"] = (wanted or {}).get("source_revision")
        out["index"]["why"] = "the corpus or the tools that index it changed since; " + ED.refresh_state()
    return {**out, "state": "available", "index_key": cur["key"]}


LOOGLE_PATTERN_RE = re.compile(r"^[^\x00-\x1f\x7f]{1,500}$")


def parse_loogle(out: str):
    """The JSON answer Loogle prints after 'Loogle is ready.' in --interactive mode, or None."""
    for line in out.splitlines():
        line = line.strip()
        if line.startswith("{"):
            try:
                d = json.loads(line)
            except ValueError:
                return None
            return d if isinstance(d, dict) else None
    return None


def loogle_result(d, state, limit, note=LOOGLE_NOTE):
    """A parsed Loogle answer as the tool's reply. Raises on anything that is not a well-formed answer."""
    if d is None:
        raise C.GatewayError("Loogle's output could not be read; nothing is concluded from this query")
    labels = {k: v for k, v in state.items() if k not in ("state", "index_key")}
    if "error" in d:
        gave_up = "heartbeats" in str(d["error"])
        return {**labels, "outcome": "gave_up" if gave_up else "query_error", "error": str(d["error"])[:600],
                "suggestions": [str(x)[:200] for x in (d.get("suggestions") or [])[:10]],
                "note": ("Loogle ran out of heartbeats before finishing, so this says nothing about what matches; "
                         "match=\"pattern\" answers patterns this general. " if gave_up else
                         "Loogle could not read this pattern (the query was not run). ") + note}
    hits = d.get("hits")
    if not isinstance(hits, list) or not isinstance(d.get("count"), int):
        raise C.GatewayError("Loogle's answer is malformed; nothing is concluded from this query")
    rows = [{"name": h.get("name"), "module": h.get("module"), "statement": (h.get("type") or "").strip()[:600],
             "doc": (h.get("doc") or "").split("\n")[0][:300] or None}
            for h in hits[:limit] if isinstance(h, dict) and h.get("name")]
    return {**labels, "outcome": "matches" if d["count"] else "no_match", "count": d["count"],
            "shown": len(rows), "results": rows, "header": str(d.get("header") or "").strip()[:600],
            "heartbeats": d.get("heartbeats"),
            "note": note + " `count` is Loogle's total; at most `limit` are shown."}


def _loogle_state_for(corpus, ident, bname):
    if corpus == "cascade":
        return loogle_corpus_state(ident, bname)
    return loogle_state(ident, bname)


async def loogle_search(pattern, limit=20, build=None, release=None, corpus="mathlib"):
    bname, ident = resolve_build(build, release)
    state = _loogle_state_for(corpus, ident, bname)
    if state["state"] != "available":
        return state
    cfg = loogle_config() or {}
    n = max(1, min(int(limit), int(cfg.get("max_results_cap", 50))))
    ws = ensure_inspect_ws(ident)
    # One admission ticket (core.run_job), like every compute job; the query goes on stdin, never into argv or logs.
    rec, out, err = await C.run_job(ws, "loogle", [state["index_key"], str(n)], stdin=pattern + "\n\n",
                                    timeout=float(cfg.get("query_timeout_secs", 120)))
    if rec.get("exit"):
        raise C.GatewayError(f"the Loogle job failed (exit {rec.get('exit')}): " + (err or out)[-600:])
    note = LOOGLE_CORPUS_NOTE if corpus == "cascade" else LOOGLE_NOTE
    return {**loogle_result(parse_loogle(out), state, n, note), "limit": n, "secs": rec.get("secs"),
            "queue_secs": rec.get("queue_secs")}


async def poll_loogle(principal, pattern, limit=20, build=None, release=None, corpus="mathlib"):
    if corpus not in ("mathlib", "cascade"):
        raise C.GatewayError("corpus: mathlib or cascade")
    if not isinstance(pattern, str) or not LOOGLE_PATTERN_RE.match(pattern) or not pattern.strip():
        raise C.GatewayError("pattern: one line of 1-500 characters")
    bname, ident = resolve_build(build, release)
    state = _loogle_state_for(corpus, ident, bname)
    if state["state"] != "available":
        return state                                   # answered at once; nothing is queued or run
    key = ("loogle", corpus, state.get("index_key"), principal, bname, pattern, limit)
    return await _long_poll(key, lambda: loogle_search(pattern, limit, build, release, corpus), {"build": bname})

def source_read(path, release=None, source=None, declaration=None, start_line=None, end_line=None):
    if source and source.startswith("exp:"):
        return experimental_source_read(path, source, declaration, start_line, end_line)
    if declaration is not None:
        raise C.GatewayError("declaration candidates require an experimental source; use inspect_definition for releases")
    sid = _source_for(release, source)
    rel = _clean(path)
    with _archive(sid) as z:
        try:
            if not served_path(rel):
                raise KeyError(rel)
            raw = z.read("NATIVE/" + rel)
        except KeyError:
            raise C.NotFound(f"{rel} is not in {sid}")
    regs, rels = sources_registry()
    ver = rels.get(sid)
    text = raw.decode("utf-8", errors="replace")
    result = {"source": sid, "release": ver, "path": rel, "sha256": hashlib.sha256(raw).hexdigest(),
              "url": f"{GITHUB_CASCADE}/v{ver}/NATIVE/{rel}" if ver else None}
    if start_line is not None or end_line is not None:
        lines = text.splitlines()
        a = start_line if start_line is not None else 1
        b = end_line if end_line is not None else min(len(lines), a + 199)
        if not isinstance(a, int) or not isinstance(b, int) or a < 1 or b < a or b-a >= 500:
            raise C.GatewayError("line window must be 1-based and at most 500 lines")
        result.update(from_line=a, to_line=min(b, len(lines)), line_count=len(lines), text="\n".join(lines[a-1:b])[:100_000])
    else:
        result["text"] = text[:400_000]
    return result


def module_path(module_or_path):
    x = _clean(module_or_path)
    if x.endswith(".lean") or "/" in x:
        return x if x.startswith(("LEAN/", "BOOK/", "BENCH/", "tools/")) else "LEAN/" + x
    return "LEAN/" + "/".join(x.split(".")) + ".lean"


def compare_versions(module_or_path, sources: list[str] | None = None, context: int = 3, max_lines: int = 400):
    regs, rels = sources_registry()
    active = _source_for()
    order = sources or [s for s in regs if s != active] + [active]
    rel = module_path(module_or_path)
    texts = {}
    for sid in order:
        try:
            texts[sid] = source_read(rel, source=sid)
        except C.NotFound:
            texts[sid] = None
    base = order[-1]
    out = {"path": rel, "compared_against": f"{base} (release {rels.get(base)})", "versions": {}}
    for sid in order:
        t = texts[sid]
        entry = {"release": rels.get(sid), "present": t is not None, "sha256": t["sha256"] if t else None}
        if t and texts[base] and sid != base:
            diff = list(difflib.unified_diff(t["text"].splitlines(), texts[base]["text"].splitlines(),
                                             f"{sid}/{rel}", f"{base}/{rel}", n=context, lineterm=""))
            entry["identical"] = not diff
            entry["diff"] = "\n".join(diff[:max_lines]) + ("\n… (truncated)" if len(diff) > max_lines else "")
        out["versions"][sid] = entry
    out["note"] = "byte comparison of the exact pinned archives; historical identities as registered"
    return out


# ------------------------------------------------------------------------------- ChatGPT search / fetch

def search(query: str):
    results = []
    try:
        _, ident = resolve_build()
        for r in search_theorems(query, limit=12)["results"]:
            results.append({"id": f"decl:{r['name']}", "title": f"{r['kind']} {r['name']} ({r['module']})",
                            "url": decl_url(r, ident)})
    except C.GatewayError:
        pass
    q = query.lower()
    try:
        for f in source_list("")["files"]:
            if q in f.lower():
                results.append({"id": f"src:{f}", "title": f"Cascade source {f}",
                                "url": f"{GITHUB_CASCADE}/v{C.versions()['cascade']['active_release']}/NATIVE/{f}"})
                if len(results) >= 20:
                    break
    except C.GatewayError:
        pass
    return {"results": results[:20]}


def fetch(id: str):
    if id.startswith("src:"):
        r = source_read(id[4:])
        return {"id": id, "title": f"{r['path']} ({r['source']}, release {r['release']})", "text": r["text"],
                "url": r["url"], "metadata": {"sha256": r["sha256"], "source": r["source"]}}
    if id.startswith("decl:"):
        name = id[5:]
        bname, ident = resolve_build()
        row = index_row(name, ident["build_id"])
        if row is None:
            raise C.NotFound(f"no declaration {name}")
        path = source_file(ident, row)
        text = ""
        if path and path.exists():
            lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
            short = name.split(".")[-1]
            pat = re.compile(rf"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
                             rf"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque)\s+\S*{re.escape(short)}\b")
            for i, l in enumerate(lines):
                if pat.search(l):
                    text = "\n".join(lines[max(0, i - 6):i + 40]); break
        return {"id": id, "title": f"{row['kind']} {name}",
                "text": (text or "(declaration located by index; use inspect_definition for Lean's own reading)")
                + f"\n\n-- module {row['module']} · package {row['package']} · build {bname}",
                "url": decl_url(row, ident), "metadata": row}
    raise C.NotFound("ids are decl:<name> or src:<path>")
