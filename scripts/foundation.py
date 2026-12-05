#!/usr/bin/env python3
"""Resolve the Cascade mathematical foundation a tool should use — the one implementation of source selection.

VERSIONS.json registers foundations (exact source identity, runtime lock, compiled resources) and names the
`adopted` one.  Every live consumer (session setup and check, CascadeLab, CascadeRuntime, the research runner,
cascade-verify and CI) asks this module, so changing the adopted foundation is one reviewed edit to VERSIONS.json.

Selection precedence, reported in every context as `selected_by`:
  1. an explicit argument (`--foundation ID` on a command; tools pass it on to their children);
  2. $CASCADE_FOUNDATION — set by those tools for their child processes; a person may set it for a deliberate
     historical session, and every report then names the override;
  3. the repository's recorded `adopted` foundation (the ordinary default; nothing needs to be set).
A historical selection (`historical_selections` in VERSIONS.json) is only ever chosen explicitly.

Standard library only; importable (`load`, `resolve`) and a small CLI:
  scripts/foundation.py show [--foundation ID] [--json]   the resolved context
  scripts/foundation.py get KEY [--foundation ID]         one value, for shell scripts (e.g. id, archive, lock)
  scripts/foundation.py list                              registered foundations and the adopted one
  scripts/foundation.py check [--all]                     verify archive, lock and build-key bindings
Exit: 0 ok · 1 a pinned identity does not verify · 2 unknown foundation or invalid registry.
"""
import argparse
import hashlib
import json
import os
import re
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
SCHEMA = "CASCADE-ENV-VERSIONS-2"
ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9.+-]{0,63}$")
HEX64 = re.compile(r"^[0-9a-f]{64}$")


class FoundationError(Exception):
    """Unknown foundation or an invalid registry (exit 2)."""


class IdentityMismatch(Exception):
    """A pinned identity does not verify (exit 1)."""


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def adopted_id(v):
    """The foundation ordinary work uses: the source of VERSIONS.json `cascade.active_release` (the one pointer)."""
    try:
        c = v["cascade"]
        return c["releases"][c["active_release"]]["source"]
    except (KeyError, TypeError):
        raise FoundationError("VERSIONS.json has no cascade.active_release with a source")


def _selection_env():
    """$CASCADE_FOUNDATION selects a registered foundation by id.  The research server sets the same variable to
    the PATH of its built foundation inside job sandboxes; a path is not a selection and is ignored here."""
    e = os.environ.get("CASCADE_FOUNDATION", "")
    return e if e and "/" not in e else None


def load(repo=None):
    repo = Path(repo or REPO).resolve()
    v = json.loads((repo / "VERSIONS.json").read_text())
    if v.get("schema") != SCHEMA:
        raise FoundationError(f"VERSIONS.json schema {v.get('schema')!r} is not {SCHEMA}")
    regs = v.get("foundations") or {}
    if adopted_id(v) not in regs:
        raise FoundationError(f"the active release's source {adopted_id(v)!r} is not registered in VERSIONS.json foundations")
    for fid, f in regs.items():
        if not ID_RE.match(fid):
            raise FoundationError(f"invalid foundation id {fid!r}")
        for k in ("archive_sha256", "native_manifest_sha256"):
            if not HEX64.match(f.get(k, "")):
                raise FoundationError(f"{fid}: {k} is not a SHA-256")
        rt = f.get("runtime") or {}
        for k in ("lock", "lock_sha256", "build_key", "release", "bundle_json_sha256"):
            if k not in rt:
                raise FoundationError(f"{fid}: runtime.{k} missing (register the compatible runtime resources first)")
        for p in (f["archive"], rt["lock"], f.get("lab_input") or "VERSIONS.json"):
            if Path(p).is_absolute() or ".." in Path(p).parts:
                raise FoundationError(f"{fid}: path {p!r} must be repository-relative")
    for name, h in (v.get("historical_selections") or {}).items():
        if h.get("foundation") not in regs:
            raise FoundationError(f"historical selection {name!r} names unregistered foundation {h.get('foundation')!r}")
    return v


def cascade_home():
    return Path(os.environ.get("CASCADE_HOME") or Path.home() / ".cascade").expanduser().resolve()


def lab_work():
    w = os.environ.get("CASCADELAB_WORK")
    return Path(w).expanduser().resolve() if w else cascade_home() / "lab-work"


def resolve(foundation=None, repo=None, historical=None, versions=None):
    """The normalized context of one foundation.  Absolute paths are operational locations, never identity."""
    repo = Path(repo or REPO).resolve()
    v = versions or load(repo)
    hist = None
    if historical:
        hist = (v.get("historical_selections") or {}).get(historical)
        if hist is None:
            raise FoundationError(f"unknown historical selection {historical!r}; known: "
                                  f"{sorted(v.get('historical_selections') or {})}")
        if foundation and foundation != hist["foundation"]:
            raise FoundationError(f"historical selection {historical} uses {hist['foundation']}, not {foundation}")
        fid, by = hist["foundation"], f"historical selection {historical}"
    elif foundation:
        fid, by = foundation, "explicit argument"
    elif _selection_env():
        fid, by = _selection_env(), "CASCADE_FOUNDATION override"
    else:
        fid, by = adopted_id(v), "VERSIONS.json active_release"
    regs = v["foundations"]
    if fid not in regs:
        raise FoundationError(f"unknown foundation {fid!r}; registered: {sorted(regs)}")
    f, rt = regs[fid], regs[fid]["runtime"]
    manifest16 = f["native_manifest_sha256"][:16]
    work = lab_work()
    ctx = {
        "id": fid,
        "label": f.get("label", fid),
        "standing": f.get("standing"),
        "receipt": f.get("receipt"),
        "source_commit": f.get("source_commit"),
        "adopted": adopted_id(v),
        "active_release": v["cascade"]["active_release"],
        "is_adopted": fid == adopted_id(v),
        "selected_by": by,
        "archive": f["archive"],
        "archive_path": str(repo / f["archive"]),
        "archive_sha256": f["archive_sha256"],
        "native_manifest_sha256": f["native_manifest_sha256"],
        "native_files": f["native_files"],
        "lab_input": f.get("lab_input"),
        "lock": rt["lock"],
        "lock_path": str(repo / rt["lock"]),
        "lock_sha256": rt["lock_sha256"],
        "build_key": rt["build_key"],
        "release": rt["release"],
        "bundle_json_sha256": rt["bundle_json_sha256"],
        "repo": str(repo),
        "versions_sha256": sha256_file(repo / "VERSIONS.json"),
        # Source-bound working locations: a different identity never shares a directory with another.
        "work_root": str(work / "foundations" / f"{fid}-{manifest16}"),
        "bundle_dir": str(cascade_home() / "bundle" / f"{fid}-{rt['bundle_json_sha256'][:16]}"),
        # Each foundation's toolchain is its own lock's (1.0.1 is Lean 4.36); VERSIONS.json `runtime` is the default.
        **_lock_toolchain(repo / rt["lock"], v["runtime"]),
        "minimal_kinds": v["runtime"]["minimal_kinds"],
        "full_kinds": v["runtime"]["full_kinds"],
    }
    ctx["project"] = str(Path(ctx["work_root"]) / "NATIVE" / "LEAN")
    if hist is not None:
        ctx["historical"] = dict(hist, name=historical)
        if "release" in hist:
            ctx["release"], ctx["bundle_json_sha256"] = hist["release"], hist["bundle_json_sha256"]
            ctx["bundle_dir"] = str(cascade_home() / "bundle" / f"{fid}-{hist['bundle_json_sha256'][:16]}")
    return ctx


def _lock_toolchain(lock_path, default):
    """Lean version, commit and Mathlib revision from a foundation's runtime lock; `default` (VERSIONS.json
    `runtime`) when the lock file is absent (check() then reports it missing)."""
    try:
        lock = json.loads(Path(lock_path).read_text())
        return {"lean_version": lock["lean"]["version"], "lean_commit": lock["lean"]["commit"],
                "mathlib_rev": lock["mathlib"]["rev"]}
    except (OSError, ValueError, KeyError):
        return {k: default[k] for k in ("lean_version", "lean_commit", "mathlib_rev")}


def build_key_from_lock(lock):
    """CascadeRuntime's n-build-v1 key (cascade_runtime.ncache_key) computed from a lock alone."""
    k = {"n_manifest_sha256": lock["n"]["manifest_sha256"], "lean_commit": lock["lean"]["commit"],
         "lean_target": lock["lean"]["target"], "packages": lock["packages"], "runtime": "n-build-v1"}
    return hashlib.sha256(json.dumps(k, sort_keys=True).encode()).hexdigest()


def check(ctx, archive=True):
    """Verify the bindings this context relies on.  Returns a list of problems (empty = ok)."""
    probs = []
    lock_path = Path(ctx["lock_path"])
    if not lock_path.is_file():
        return [f"runtime lock {ctx['lock']} missing"]
    if sha256_file(lock_path) != ctx["lock_sha256"]:
        probs.append(f"runtime lock {ctx['lock']} differs from its registered digest {ctx['lock_sha256'][:16]}…")
    lock = json.loads(lock_path.read_text())
    n = lock.get("n", {})
    if (n.get("archive_sha256"), n.get("manifest_sha256"), n.get("files")) != \
            (ctx["archive_sha256"], ctx["native_manifest_sha256"], ctx["native_files"]):
        probs.append("runtime lock binds a different source than the registered foundation")
    if lock["lean"]["commit"] != ctx["lean_commit"]:
        probs.append("runtime lock pins a different Lean commit than VERSIONS.json")
    key = build_key_from_lock(lock)
    if key != ctx["build_key"]:
        probs.append(f"build key recomputed from the lock {key[:16]}… ≠ registered {ctx['build_key'][:16]}…")
    if (lock.get("artifacts", {}).get("n-build") or {}).get("key") != ctx["build_key"]:
        probs.append("the lock's pinned n-build artifact is keyed for a different source")
    if archive:
        p = Path(ctx["archive_path"])
        if not p.is_file():
            probs.append(f"archive {ctx['archive']} missing")
        elif sha256_file(p) != ctx["archive_sha256"]:
            probs.append(f"archive {ctx['archive']} differs from its registered digest")
        if ctx.get("lab_input"):
            q = Path(ctx["repo"]) / ctx["lab_input"]
            if q.is_file() and p.is_file() and sha256_file(q) != ctx["archive_sha256"]:
                probs.append(f"Lab input copy {ctx['lab_input']} differs from the registered archive")
    return probs


def _main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=("show", "get", "list", "check"))
    ap.add_argument("key", nargs="?")
    ap.add_argument("--foundation")
    ap.add_argument("--historical")
    ap.add_argument("--repo", default=str(REPO))
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--all", action="store_true", help="check: every registered foundation")
    a = ap.parse_args(argv)
    try:
        v = load(a.repo)
        if a.command == "list":
            rows = {fid: {"standing": f.get("standing"), "adopted": fid == adopted_id(v),
                          "archive_sha256": f["archive_sha256"], "build_key": f["runtime"]["build_key"]}
                    for fid, f in v["foundations"].items()}
            print(json.dumps({"adopted": adopted_id(v), "active_release": v["cascade"]["active_release"], "foundations": rows,
                              "historical_selections": sorted(v.get("historical_selections") or {})}, indent=1))
            return 0
        if a.command == "check":
            ids = list(v["foundations"]) if a.all else [None]
            out, bad = {}, False
            for fid in ids:
                ctx = resolve(fid, a.repo, a.historical, v)
                probs = check(ctx)
                out[ctx["id"]] = {"ok": not probs, "problems": probs, "selected_by": ctx["selected_by"]}
                bad |= bool(probs)
            print(json.dumps(out, indent=1))
            return 1 if bad else 0
        ctx = resolve(a.foundation, a.repo, a.historical, v)
        if a.command == "get":
            if a.key not in ctx:
                raise FoundationError(f"no key {a.key!r}; keys: {sorted(ctx)}")
            val = ctx[a.key]
            print(json.dumps(val) if isinstance(val, (dict, list)) else val)
            return 0
        if a.json:
            print(json.dumps(ctx, indent=1))
        else:
            print(f"{ctx['id']} — {ctx['label']} ({ctx['standing']})\n  selected by: {ctx['selected_by']}"
                  f"{'' if ctx['is_adopted'] else '  [NOT the adopted foundation ' + ctx['adopted'] + ']'}\n"
                  f"  archive {ctx['archive_sha256'][:16]}…  manifest {ctx['native_manifest_sha256'][:16]}… "
                  f"({ctx['native_files']} files)\n  runtime lock {ctx['lock']}  build key {ctx['build_key'][:16]}…\n"
                  f"  release {ctx['release']['tag']}  bundle {ctx['bundle_json_sha256'][:16]}…\n"
                  f"  scratch source {ctx['work_root']}")
        return 0
    except (FoundationError, KeyError, ValueError, OSError) as e:
        print(f"foundation: {type(e).__name__}: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(_main())
