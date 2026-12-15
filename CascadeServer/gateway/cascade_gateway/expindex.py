"""Experimental structural index (CASCADE-EXPINDEX-1): the commissions' Lean, compiled and traced, beside the adopted
build's index.

A *unit* is one experimental Lean file at a commit (an `exp:` source and a path), as research memory cites it or as a
published workspace added it. Each unit is compiled in the sandbox (`elab.py trace-pinned`: fresh elaboration and
admission audit of the file and its local imports, against the active build) and traced by CascadeLab's DeclTrace with
statement trees. Results are content-addressed: the key is (build_id, extractor digest, every closure file's sha256),
so a file that is identical at many commits compiles once, a commit never goes stale for its build, and a new build or
a new extractor simply adds keys. A file that does not compile is recorded as a result (with the reason) and never
retried for the same key.

    STATE/expindex/units/<key>.json      one compiled unit: closure, records (CASCADE-STREE-1 trees), or the failure
    STATE/expindex/pointers.json         "<build_id> <source> <path>" -> {key | error, at}
    STATE/expindex/status.json           the worker's last pass

Provenance is never blurred: every declaration served from here is labelled corpus "experimental:<commit>:<path>" and
"self-reported sandbox compile against <build>", never as part of the adopted build. Nothing here interprets or
adopts mathematics.

The worker (`worker`, started by the serving gateway) runs one unit at a time as engineering-class work in a system
workspace, and only while research work has room: it waits whenever any job is queued or fewer than two slots are free.
"""
from __future__ import annotations

import asyncio, hashlib, json, os, subprocess, time
from pathlib import Path

from . import core as C

SCHEMA = "CASCADE-EXPINDEX-1"
ROOT = C.STATE / "expindex"
UNITS = ROOT / "units"
POINTERS = ROOT / "pointers.json"
STATUS = ROOT / "status.json"
BODY = "CascadeLab/cascadelab/directory/DeclTrace.body.lean"
PASS_SECS = float(os.environ.get("CASCADE_EXPINDEX_PASS_SECS", "1800"))
ENABLED = os.environ.get("CASCADE_EXPINDEX", "1") == "1"
MAX_PUBLISHED_FILES = 200            # per published workspace tip
KEEP = ("name", "kind", "module", "line", "end_line", "type", "doc", "type_refs", "value_refs", "stree", "unused",
        "stree_truncated", "private", "user_name")
_KICK: asyncio.Event | None = None
_CACHE: dict = {}


def extractor():
    body = (C.REPO_SNAPSHOT / BODY).read_text()
    return body, hashlib.sha256(body.encode()).hexdigest()[:16]


def unit_key(build_id: str, ext: str, sources: dict) -> str:
    closure = sorted((p, hashlib.sha256(t.encode()).hexdigest()) for p, t in sources.items())
    return hashlib.sha256(json.dumps([SCHEMA, build_id, ext, closure]).encode()).hexdigest()[:32]


def pointer_id(build_id, source, path):
    return f"{build_id} {source} {path}"


def load_pointers() -> dict:
    try:
        return json.loads(POINTERS.read_text())
    except (OSError, ValueError):
        return {}


def _save_pointer(pid, entry):
    ptrs = load_pointers()
    ptrs[pid] = entry
    ROOT.mkdir(parents=True, exist_ok=True)
    C.atomic_json(POINTERS, ptrs)


def read_unit(key):
    return json.loads((UNITS / f"{key}.json").read_text())


# ------------------------------------------------------------------------------------------------ enumeration

async def cited_units():
    """(source, path, citing records) for every experimental Lean file research memory cites."""
    from . import research as R
    try:
        code, res = await R._request("POST", "/exp_units", {}, timeout=120)
    except Exception as e:  # noqa: BLE001 — no memory service means no cited units this pass
        print(f"expindex: research memory unavailable ({type(e).__name__})", flush=True)
        return []
    if code != 200:
        return []
    return [(u["source"], u["path"], u.get("records") or []) for u in res.get("units") or []]


def published_units():
    """Lean files each published research workspace added or changed (its latest published commit against the commit
    it started from), newest workspace first."""
    from . import inspect as I
    pub = C.STATE / "published"
    latest = {}
    for m in pub.glob("*.json") if pub.is_dir() else []:
        try:
            rec = json.loads(m.read_text())
        except (OSError, ValueError):
            continue
        ws, mt = rec.get("workspace"), m.stat().st_mtime
        if ws and (ws not in latest or mt > latest[ws][0]):
            latest[ws] = (mt, rec["commit"])
    out = []
    for ws, (mt, commit) in sorted(latest.items(), key=lambda x: -x[1][0]):
        try:
            C.check_ws_id(ws)
            meta = json.loads(C.ws_meta_path(ws).read_text())       # retired workspaces too: their Git survives
            base = meta.get("head_at_creation")
            if not base:
                continue
            r = subprocess.run(["git", f"--git-dir={C.ws_gitdir(ws)}", "diff", "--name-only", "--diff-filter=AM",
                                base, commit, "--", "*.lean"], capture_output=True, text=True, timeout=30,
                               env={"PATH": "/usr/bin:/bin", "HOME": str(C.STATE)})
        except Exception:  # noqa: BLE001 — a retired or unreadable workspace contributes nothing
            continue
        if r.returncode:
            continue
        files = [p for p in r.stdout.splitlines() if I.allowed_experimental_file(p)][:MAX_PUBLISHED_FILES]
        out += [("exp:" + commit, p, [f"published:{ws}"]) for p in files]
    return out


# ---------------------------------------------------------------------------------------------- compilation

def ensure_ws(ident):
    ws = "eng-expindex-" + hashlib.sha256(ident["build_id"].encode()).hexdigest()[:10]
    if C.ws_meta_path(ws).exists():
        return ws
    r = subprocess.run(C.job_cmd("ws-create", ws, ident["build_id"]), capture_output=True, text=True, timeout=120)
    if r.returncode and "exists" not in (r.stderr + r.stdout):
        raise C.GatewayError(f"experimental index workspace refused: {r.stderr[-300:]}")
    (C.STATE / "workspaces").mkdir(exist_ok=True)
    C.atomic_json(C.ws_meta_path(ws), {"ws": ws, "system": True, "purpose": "experimental structural index",
                                        "release": ident.get("release"), "foundation": ident["name"],
                                        "build_id": ident["build_id"], "branch": None, "created_by": "system",
                                        "created_at": C.now(), "last_used_at": C.now()})
    return ws


async def build_unit(ident, ws, source, path, cited, body=None, ext=None):
    """Compile and trace one unit (or find it already compiled under its content key); returns the pointer entry."""
    from . import inspect as I
    if body is None:
        body, ext = extractor()
    bid = ident["build_id"]
    pid = pointer_id(bid, source, path)
    try:
        url, sources = await asyncio.to_thread(I.pinned_lean_inputs, path, source)
    except C.GatewayError as e:
        entry = {"error": str(e)[:600], "at": C.now(), "cited": cited[:5]}
        _save_pointer(pid, entry)
        return entry
    key = unit_key(bid, ext, sources)
    f = UNITS / f"{key}.json"
    if not f.exists():
        payload = json.dumps({"target": path, "sources": sources, "body": body}, ensure_ascii=False)
        t0 = time.time()
        try:
            job, out, err = await C.run_job(ws, "elab", ["trace-pinned"], stdin=payload, timeout=1800)
            rep = C.parse_json_tail(out) or {}
            ok, error = bool(rep.get("ok")) and not job["exit"], rep.get("error") or (err[-1500:] if job["exit"] else None)
        except C.GatewayError as e:
            rep, ok, error = {}, False, str(e)
        unit = {"schema": SCHEMA, "key": key, "build_id": bid, "build": ident["name"], "extractor": ext,
                "source": source, "path": path, "url": url, "module": Path(path).stem,
                "closure": {p: hashlib.sha256(t.encode()).hexdigest() for p, t in sorted(sources.items())},
                "ok": ok, "error": None if ok else str(error or "no result")[-1500:],
                "secs": round(time.time() - t0, 1), "compiled_at": C.now(),
                "records": [{k: r[k] for k in KEEP if k in r} for r in rep.get("records") or []] if ok else []}
        UNITS.mkdir(parents=True, exist_ok=True)
        C.atomic_json(f, unit)
    entry = {"key": key, "at": C.now(), "cited": cited[:5]}
    _save_pointer(pid, entry)
    return entry


def _quiet():
    a = C.ADMISSION
    return not a.waiting and len(a.running) <= a.capacity() - 2


async def run_pass(log=print):
    from . import inspect as I
    bname, ident = I.resolve_build(None, None)
    ws = ensure_ws(ident)
    body, ext = extractor()
    units, seen = [], set()
    for u in await cited_units() + await asyncio.to_thread(published_units):
        if (u[0], u[1]) not in seen:
            seen.add((u[0], u[1]))
            units.append(u)
    ptrs = load_pointers()
    todo = [u for u in units if pointer_id(ident["build_id"], u[0], u[1]) not in ptrs]
    st = {"schema": SCHEMA, "build": bname, "pass_started": C.now(), "units": len(units), "pending": len(todo),
          "done_this_pass": 0, "failed_this_pass": 0}
    ROOT.mkdir(parents=True, exist_ok=True)
    C.atomic_json(STATUS, st)
    for source, path, cited in todo:
        while not _quiet():
            await asyncio.sleep(20)
        entry = await build_unit(ident, ws, source, path, cited, body, ext)
        ok = "key" in entry and read_unit(entry["key"]).get("ok")
        st["done_this_pass"] += 1
        st["failed_this_pass"] += 0 if ok else 1
        st["pending"] -= 1
        st["last_unit"] = {"source": source, "path": path, "ok": bool(ok), "at": C.now()}
        C.atomic_json(STATUS, st)
    st["pass_finished"] = C.now()
    C.atomic_json(STATUS, st)
    log(f"expindex: pass done, {st['done_this_pass']} units ({st['failed_this_pass']} not compiled)")
    from . import candidates as CA
    await CA.run_sweep()          # a no-op when nothing the sweep reads has changed


def kick():
    """A publish or a new citation: start the next pass now instead of at the interval."""
    if _KICK is not None:
        _KICK.set()


async def worker():
    global _KICK
    _KICK = asyncio.Event()
    if not ENABLED:
        return
    await asyncio.sleep(120)
    while True:
        try:
            await run_pass()
        except asyncio.CancelledError:
            raise
        except Exception as e:  # noqa: BLE001 — the worker must never take the gateway down
            print(f"expindex pass failed: {type(e).__name__}: {e}", flush=True)
        try:
            await asyncio.wait_for(_KICK.wait(), PASS_SECS)
        except asyncio.TimeoutError:
            pass
        _KICK.clear()


# ------------------------------------------------------------------------------------------------- overlay

def overlay(build_id: str):
    """(generation, [(key, tree, meta)]) of every compiled experimental declaration for this build, one copy per
    content key (the first citing (commit, path) names it). Cached on pointers.json's identity."""
    try:
        s = POINTERS.stat()
        gen = (s.st_mtime_ns, s.st_size)
    except OSError:
        return None, []
    c = _CACHE.get(build_id)
    if c and c[0] == gen:
        return c
    keys = {}
    for pid, e in sorted(load_pointers().items()):
        b, source, path = pid.split(" ", 2)
        if b == build_id and e.get("key") and e["key"] not in keys:
            keys[e["key"]] = (source, path)
    recs = []
    from .sweep import own
    for key, (source, path) in keys.items():
        try:
            u = read_unit(key)
        except (OSError, ValueError):
            continue
        if not u.get("ok"):
            continue
        corpus = f"experimental:{source.removeprefix('exp:')}:{path}"
        for r in u["records"]:
            if "stree" not in r or not own(r["name"]) or r.get("kind") not in ("theorem", "def", "opaque", "axiom"):
                continue
            recs.append(((corpus, r["name"]), r["stree"],
                         {"unused": r.get("unused") or [], "experimental": True, "kind": r.get("kind"),
                          "module": r.get("module"), "type": r.get("type"), "value_refs": r.get("value_refs"),
                          "line": r.get("line"), "source": source, "path": path, "url": u.get("url"),
                          "provenance": f"experimental: self-reported sandbox compile against {u.get('build')}"}))
    _CACHE[build_id] = (gen, recs)
    return gen, recs


_STATUS_CACHE: dict = {}


def status(build_id: str | None = None):
    """The worker's last pass and how many units are compiled (cached on pointers.json's identity)."""
    try:
        st = json.loads(STATUS.read_text())
    except (OSError, ValueError):
        st = {"state": "no pass yet"}
    try:
        s = POINTERS.stat()
        gen = (s.st_mtime_ns, s.st_size, build_id)
    except OSError:
        gen = None
    if gen is None or _STATUS_CACHE.get("gen") != gen:
        ok = fail = 0
        for pid, e in load_pointers().items():
            if build_id is not None and not pid.startswith(build_id + " "):
                continue
            try:
                good = bool(e.get("key")) and read_unit(e["key"]).get("ok")
            except (OSError, ValueError):
                good = False
            ok, fail = ok + bool(good), fail + (not good)
        _STATUS_CACHE.update(gen=gen, counts=(ok, fail))
    ok, fail = _STATUS_CACHE["counts"]
    return {**st, "enabled": ENABLED, "units_indexed": ok, "units_not_compiled": fail}
