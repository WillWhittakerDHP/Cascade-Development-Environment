"""Mathematical inspection: declarations, sources and versions of Cascade releases (read-only).

Lean answers questions about declarations, in a sandboxed system workspace pinned to the requested build
(`inspect-<digest>`), from a probe the gateway generates; the declaration name is validated and quoted, never
interpolated as code. Sources come from the exact pinned archives registered in VERSIONS.json (historical
identities kept), read without executing anything.
"""
from __future__ import annotations

import asyncio, difflib, hashlib, importlib.util, json, re, subprocess, time, zipfile
from pathlib import Path

from . import archives as A, core as C

NAME_RE = re.compile(r"^[^\s`«»\x00-\x1f]{1,300}$")
PACKAGE_DIRS = {"mathlib": "mathlib", "batteries": "batteries", "aesop": "aesop", "Qq": "Qq",
                "proofwidgets": "proofwidgets", "plausible": "plausible", "ImportGraph": "importGraph",
                "LeanSearchClient": "LeanSearchClient"}
GITHUB_CASCADE = "https://github.com/WillWhittakerDHP/Cascade/blob"


# ------------------------------------------------------------------------------------------- builds

def resolve_build(build: str | None = None, release: str | None = None):
    if (build or "").startswith(("exp:", A.PREFIX)):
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


PROBE = """import Lean
import {module}
open Lean Elab Command Meta
run_cmd do
  let n : Name := {qname}
  let env ← getEnv
  match env.find? n with
  | none => logInfo m!"CASCADE_INSPECT:{{(Json.mkObj [("found", toJson false)]).compress}}"
  | some ci => do
    let ty ← liftTermElabM (do let f ← ppExpr ci.type; pure (toString f))
    let doc ← findDocString? env n
    let rng ← findDeclarationRanges? n
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quot"
    let tyRefs := ci.type.getUsedConstants
    let valRefs := (ci.value?.map (·.getUsedConstants)).getD #[]
    let axs ← liftCoreM (collectAxioms n)
    let modName := match env.getModuleIdxFor? n with
      | some i => (env.header.moduleNames[i.toNat]!).toString | none => ""
    let j := Json.mkObj [("found", toJson true), ("name", toJson n.toString), ("kind", toJson kind),
      ("module", toJson modName), ("type", toJson ty), ("doc", toJson doc),
      ("line", toJson (rng.map (·.range.pos.line))), ("end_line", toJson (rng.map (·.range.endPos.line))),
      ("type_refs", toJson ((tyRefs.toList.take 300).map Name.toString)),
      ("value_refs", toJson ((valRefs.toList.take 300).map Name.toString)),
      ("axioms", toJson (axs.toList.map Name.toString))]
    logInfo m!"CASCADE_INSPECT:{{j.compress}}"
"""

USED_BY = """import Lean
{imports}
open Lean Elab Command
run_cmd do
  let n : Name := {qname}
  let env ← getEnv
  let own : NameSet := ({own_modules} : List Name).foldl (·.insert ·) {{}}
  let mut hits : Array Json := #[]
  for (d, ci) in env.constants.toList do
    if d.isInternalDetail then continue
    if let some i := env.getModuleIdxFor? d then
      let m := env.header.moduleNames[i.toNat]!
      if own.contains m then
        let inTy := ci.type.getUsedConstants.contains n
        let inVal := ((ci.value?.map (·.getUsedConstants)).getD #[]).contains n
        if inTy || inVal then
          hits := hits.push (Json.mkObj [("name", toJson d.toString), ("module", toJson m.toString),
                                         ("in_type", toJson inTy), ("in_value", toJson inVal)])
  logInfo m!"CASCADE_INSPECT:{{(Json.mkObj [("used_by", toJson hits)]).compress}}"
"""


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
    info, secs, rec = await _probe(ident, PROBE.format(module=row["module"], qname=quote_name(name)))
    info["package"] = row.get("package")
    info["source"] = excerpt(source_file(ident, row), info.get("line"), info.get("end_line"))
    info["url"] = decl_url(row, ident)
    info["build"] = bname
    info["release"] = ident.get("release")
    info["verification"] = "read from the compiled build by Lean; not a fresh proof check"
    info["probe_secs"] = secs
    return info


async def trace_dependencies(name: str, direction: str = "uses", build: str | None = None,
                             release: str | None = None, limit: int = 200):
    bname, ident = resolve_build(build, release)
    row = index_row(name, ident["build_id"])
    if row is None:
        raise C.NotFound(f"{name} is not a declaration of {bname}")
    if direction == "uses":
        info, secs, _ = await _probe(ident, PROBE.format(module=row["module"], qname=quote_name(name)))
        refs = set(info.get("type_refs", [])) | set(info.get("value_refs", []))
        meta = index_rows(refs, ident["build_id"])
        items = [{"name": r, "in_type": r in info.get("type_refs", []), "in_value": r in info.get("value_refs", []),
                  **({k: meta[r].get(k) for k in ("module", "kind", "package")} if r in meta
                     else {"package": "internal or core"})}
                 for r in sorted(refs)]
        items.sort(key=lambda x: (not str(x.get("package", "")).startswith("cascade-"), x["name"]))
        return {"name": name, "build": bname, "direction": "uses", "direct_references": items[:limit],
                "count": len(items), "note": "direct constant references of the type and the value (proof term), "
                                              "as compiled; not transitive; an import is not a dependency"}
    if direction == "used_by":
        own = sorted({json.loads(l)["module"] for l in open(C.DIRECTORY / ident["build_id"] / "declarations.jsonl",
                                                              encoding="utf-8")
                      if '"package": "cascade-' in l})
        imports = "\n".join(f"import {m}" for m in own)
        mods = "[" + ", ".join(quote_name(m) for m in own) + "]"
        info, secs, _ = await _probe(ident, USED_BY.format(imports=imports, qname=quote_name(name), own_modules=mods),
                                     timeout=1800)
        hits = info.get("used_by", [])
        return {"name": name, "build": bname, "direction": "used_by", "used_by": hits[:limit], "count": len(hits),
                "probe_secs": secs, "note": f"declarations of {bname}'s own modules whose type or value refers to "
                                            f"{name} directly"}
    raise C.GatewayError('direction is "uses" or "used_by"')


def search_theorems(query, build=None, release=None, limit=20, package=None):
    bname, ident = resolve_build(build, release)
    res = C.directory_lookup(query, ident["build_id"], 2000 if package else limit)
    rows = res["results"]
    if package:
        rows = [r for r in rows if r.get("package") == package]
    return {"build": bname, "release": ident.get("release"), "results": rows[:limit]}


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


def _clean(path):
    path = (path or "").strip().lstrip("/")
    if ".." in Path(path).parts:
        raise C.GatewayError("invalid path")
    return path


def archive_files(source):
    digest = source.removeprefix(A.PREFIX)
    if not re.fullmatch("[a-f0-9]{64}", digest):
        raise C.GatewayError("archive identity needs the full lowercase SHA-256")
    entry = C.ROOT / "shared/historical-archives" / digest
    if (entry / "members.json").is_file():
        path = entry / "source.zip"
        names = set(json.loads((entry / "members.json").read_text()))
    else:
        pin = next((p for p in sources_registry()[0].values() if p.get("archive_sha256") == digest), None)
        if not pin:
            raise C.NotFound(f"{source} is not held here; the custodian can stage approved Lean members with cascade-admin archive-stage")
        path = C.REPO_SNAPSHOT / pin["archive"]
        names = None
    if A.digest(path) != digest:
        raise C.GatewayError("historical archive differs from its registered digest")
    if names is None:
        with zipfile.ZipFile(path) as z:
            names = {n for n in z.namelist() if n.startswith("NATIVE/LEAN/") and n.endswith(".lean")}
    return path, names


def source_list(path="", release=None, source=None, limit=500):
    if source and source.startswith("exp:"):
        return experimental_source_list(path, source, limit)
    if source and source.startswith(A.PREFIX):
        _, names = archive_files(source)
        matches = sorted(n for n in names if n.startswith(path))
        return {"source": source, "files": matches[:limit], "count": len(matches)}
    sid = _source_for(release, source)
    with _archive(sid) as z:
        pre = "NATIVE/" + _clean(path)
        names = sorted(n for n in z.namelist() if n.startswith(pre) and not n.endswith("/"))
    return {"source": sid, "release": sources_registry()[1].get(sid), "files": [n[len("NATIVE/"):] for n in names][:limit],
            "count": len(names)}


def allowed_experimental_file(rel):
    parts = rel.split("/")
    return (len(parts) >= 3 and
            ((parts[0] == "COMMISSIONS" and re.fullmatch(r"B\d{1,2}-[AB]\d{2,3}", parts[1])) or
             (parts[0] == "RECOVERIES" and re.fullmatch(r"RR-\d{2,3}", parts[1]))) and
            all(p and not p.startswith(".") and p.upper() not in {"INPUTS", "CASE_BANK", "CASEBANK"} for p in parts) and
            # .py: commission check scripts, readable by the archivist for instrument recovery (Owner ruling, CE-02)
            (rel.endswith((".lean", ".py")) or parts[-1] in {"README.md", "REVIEW.md", "CRITIC.md",
                                                    "SOURCE_BOUND_VERIFICATION.json", "FOUNDATION_LOCK.md"}))


def experimental_path(path):
    rel = _clean(path)
    if not allowed_experimental_file(rel):
        raise C.GatewayError("experimental source access is limited to commission or recovery Lean, Python, review, brief and verification files")
    return rel


def experimental_source_list(path, source, limit):
    rel = _clean(path).rstrip("/")
    if rel and rel.split("/")[0] not in {"COMMISSIONS", "RECOVERIES"}:
        raise C.GatewayError("experimental source trees are under COMMISSIONS/ or RECOVERIES/")
    commit, _, git = pinned_git(source, rel, link_kind="tree")
    entries = git("ls-tree", "-rz", commit, "--", *([rel] if rel else ["COMMISSIONS", "RECOVERIES"]))
    names = []
    for entry in entries.split(b"\0"):
        if entry.startswith((b"100644 blob ", b"100755 blob ")):
            try:
                name = entry.split(b"\t", 1)[1].decode("utf-8")
            except UnicodeDecodeError:
                continue
            if allowed_experimental_file(name):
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
    if source != "exp:" + commit or not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise C.GatewayError("experimental source requires exp:<full 40-character commit>")
    url = f"https://github.com/WillWhittakerDHP/Cascade-Development-Environment/{link_kind}/{commit}/{rel}"
    env = {"PATH": "/usr/bin:/bin", "HOME": str(C.STATE), "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1"}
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
    if source.startswith(A.PREFIX):
        archive, approved = archive_files(source)
        # An unapproved local dependency must not silently resolve to a same-named module in the foundation.
        with zipfile.ZipFile(archive) as z:
            paths = {n for n in z.namelist() if n.endswith(".lean")}
        url = None
        def read(path):
            if path not in approved:
                raise C.NotFound("archive member unavailable for inspection")
            with zipfile.ZipFile(archive) as z:
                return A.read_member(z, path)
    else:
        commit, url, git = pinned_git(source, rel)
        tree = git("ls-tree", "-rz", "--name-only", commit, "--", "COMMISSIONS", "RECOVERIES")
        paths = {p.decode() for p in tree.split(b"\0") if p.endswith(b".lean")}
        def read(path):
            experimental_path(path)
            return pinned_blob(git, commit, path, url.removesuffix(rel) + path)
    # Use the same import parser and nearest-directory resolution as the compiler.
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
    return url, sources


# The MCP transport can time out before a historical import closure finishes compiling.
# Keep work in the gateway's event loop and return a receipt quickly. The same principal
# and inputs retrieve the result; a gateway restart simply requires a fresh check.
_INSPECTIONS = {}


async def poll_experimental(principal, workspace, path, source, name):
    key = principal, workspace, path, source, name
    now = time.monotonic()
    for old_key, entry in list(_INSPECTIONS.items()):
        if entry["task"].done() and now - entry["last_used"] > 900:
            del _INSPECTIONS[old_key]
    if key not in _INSPECTIONS:
        active = [k for k, v in _INSPECTIONS.items() if not v["task"].done()]
        if any(k[1] == workspace for k in active):
            raise C.GatewayError("another pinned inspection is running in this workspace")
        if len(active) >= 8:
            raise C.GatewayError("eight historical inspections are running; retry shortly")
        if len(_INSPECTIONS) >= 64:
            oldest = min((k for k in _INSPECTIONS if k not in active), key=lambda k: _INSPECTIONS[k]["last_used"])
            del _INSPECTIONS[oldest]
        task = asyncio.create_task(inspect_experimental(workspace, path, source, name))
        task.add_done_callback(lambda t: None if t.cancelled() else t.exception())
        _INSPECTIONS[key] = {"task": task, "started_at": C.now(), "last_used": now}
    entry = _INSPECTIONS[key]
    entry["last_used"] = now
    task = entry["task"]
    await asyncio.wait([task], timeout=1)
    if not task.done():
        return {"state": "running", "started_at": entry["started_at"], "workspace": workspace,
                "source": source, "path": path, "name": name, "poll_after_seconds": 10,
                "note": "repeat this call with the same inputs to retrieve the compiled result"}
    if task.cancelled() or task.exception() is not None:
        if _INSPECTIONS.get(key) is entry:
            del _INSPECTIONS[key]
        if task.cancelled():
            raise C.GatewayError("inspection interrupted; repeat this call to restart it")
    return {**task.result(), "state": "complete", "started_at": entry["started_at"]}


async def inspect_experimental(workspace, path, source, name):
    rel = A.member_path(path) if source.startswith(A.PREFIX) else experimental_path(path)
    if not rel.endswith(".lean"):
        raise C.GatewayError("compiled inspection requires a commission Lean file")
    qname = quote_name(name)
    module = Path(rel).stem
    meta = C.get_ws(workspace)
    if meta.get("system") or meta.get("kind") == "release":
        raise C.GatewayError("use a research workspace pinned to the desired foundation")
    url, sources = await asyncio.to_thread(pinned_lean_inputs, rel, source)
    probe = PROBE.format(module=quote_name(module)[1:], qname=qname)
    payload = json.dumps({"target": rel, "sources": sources, "probe": probe}, ensure_ascii=False)
    job, out, err = await C.run_job(workspace, "elab", ["inspect-pinned"], stdin=payload, timeout=1800)
    report = C.parse_json_tail(out) or {}
    if job["exit"] or not report.get("ok"):
        raise C.GatewayError("experimental Lean inspection failed: " + str(report.get("error") or err)[-1800:])
    info = report["declaration"]
    if not info.get("found") or info.get("name") != name or info.get("module") != module:
        raise C.NotFound(f"{name} is not a compiled declaration of {rel} at {source}")
    receipt = {"decl": name, "source": source, "path": rel, "build": meta["build_id"],
               "sha256": hashlib.sha256(sources[rel].encode()).hexdigest(), "verified_at": C.now(),
               "module": module, "type": info["type"], "axioms": info["axioms"], "inputs": report["modules"]}
    return {**info, "source": source, "path": rel, "url": url, "build_id": meta["build_id"],
            "workspace": workspace, "modules": report["modules"],
            "lean_citation": {"decl": name, "source": source, "path": rel, "build": meta["build_id"], "receipt": receipt},
            "verification": "fresh compilation of the pinned commission module and its local imports in the named "
                            "workspace; declaration read from its compiled module against the workspace foundation"}



def source_read(path, release=None, source=None, declaration=None, start_line=None, end_line=None):
    if source and source.startswith(A.PREFIX):
        archive, paths = archive_files(source)
        if path not in paths:
            raise C.NotFound("archive member unavailable for inspection")
        with zipfile.ZipFile(archive) as z:
            return historical_excerpt(A.read_member(z, path), path, source, None, declaration, start_line, end_line)
    if source and source.startswith("exp:"):
        return experimental_source_read(path, source, declaration, start_line, end_line)
    if declaration is not None:
        raise C.GatewayError("declaration candidates require an experimental source; use inspect_definition for releases")
    sid = _source_for(release, source)
    rel = _clean(path)
    with _archive(sid) as z:
        try:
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
