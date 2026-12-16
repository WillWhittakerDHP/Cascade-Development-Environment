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

import asyncio, hashlib, json, os, re, subprocess, time
from pathlib import Path

from . import core as C

SCHEMA = "CASCADE-EXPINDEX-1"
ROOT = C.STATE / "expindex"
UNITS = ROOT / "units"
POINTERS = ROOT / "pointers.json"
STATUS = ROOT / "status.json"
GENERATION = ROOT / "generation.json"      # bumped at the end of a pass and every GEN_EVERY units: the overlay's key
GEN_EVERY = 20
RETRY_SECS = 6 * 3600                      # a transient failure (unreachable commit, killed job) is retried after this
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


def _phase_c(cid) -> bool:
    """A Phase C commission (C001, CT-01): its workspaces never feed the production experimental index or sweep."""
    return isinstance(cid, str) and bool(re.fullmatch(r"C\d{3}|CT-\d{2,3}", cid))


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
        if _phase_c(rec.get("commission")):           # Phase C work stays in its edition (CE-23)
            continue
        if ws and (ws not in latest or mt > latest[ws][0]):
            latest[ws] = (mt, rec["commit"])
    out = []
    for ws, (mt, commit) in sorted(latest.items(), key=lambda x: -x[1][0]):
        try:
            C.check_ws_id(ws)
            meta = json.loads(C.ws_meta_path(ws).read_text())       # retired workspaces too: their Git survives
            if _phase_c(meta.get("commission")):
                continue
            base = meta.get("head_at_creation")
            if not base:
                continue
            if not all(isinstance(x, str) and re.fullmatch(r"[0-9a-f]{40}", x) for x in (base, commit)):
                continue
            r = subprocess.run(["git", f"--git-dir={C.ws_gitdir(ws)}", "diff", "-z", "--name-only", "--diff-filter=AM",
                                base, commit, "--", "*.lean"], capture_output=True, text=True, timeout=30,
                               env={"PATH": "/usr/bin:/bin", "HOME": str(C.STATE)})
        except Exception:  # noqa: BLE001 — a retired or unreadable workspace contributes nothing
            continue
        if r.returncode:
            continue
        files = [p for p in r.stdout.split("\0") if p and I.allowed_experimental_file(p)][:MAX_PUBLISHED_FILES]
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


def _transient(pid, cited, why):
    """An infrastructure failure (commit not yet in the mirror, job killed or timed out, git timeout): recorded with
    a retry time, never as the unit's result."""
    old = load_pointers().get(pid) or {}
    entry = {"error": str(why)[:600], "transient": True, "failures": old.get("failures", 0) + 1,
             "retry_after": time.time() + RETRY_SECS, "at": C.now(), "cited": cited[:5]}
    _save_pointer(pid, entry)
    return entry


async def build_unit(ident, ws, source, path, cited, body=None, ext=None):
    """Compile and trace one unit (or find it already compiled under its content key); returns the pointer entry.
    Only a sandbox report (compiled, or refused by Lean or the admission audit) becomes the unit's result; a closure
    the gateway refuses to assemble (too large, not a research path) is a permanent pointer error; anything else is
    transient and retried later."""
    from . import inspect as I
    if body is None:
        body, ext = await asyncio.to_thread(extractor)
    bid = ident["build_id"]
    pid = pointer_id(bid, source, path)
    try:
        url, sources = await asyncio.to_thread(I.pinned_lean_inputs, path, source)
    except C.NotFound as e:
        return _transient(pid, cited, e)
    except C.GatewayError as e:
        entry = {"error": str(e)[:600], "at": C.now(), "cited": cited[:5]}
        _save_pointer(pid, entry)
        return entry
    except Exception as e:  # noqa: BLE001 — undecodable file, git timeout: never stall the pass
        if isinstance(e, UnicodeDecodeError):
            entry = {"error": "a file of the closure is not UTF-8", "at": C.now(), "cited": cited[:5]}
            _save_pointer(pid, entry)
            return entry
        return _transient(pid, cited, f"{type(e).__name__}: {e}")
    key = unit_key(bid, ext, sources)
    f = UNITS / f"{key}.json"
    if not f.exists():
        payload = json.dumps({"target": path, "sources": sources, "body": body}, ensure_ascii=False)
        t0 = time.time()
        try:
            job, out, err = await C.run_job(ws, "elab", ["trace-pinned"], stdin=payload, timeout=1800)
        except Exception as e:  # noqa: BLE001 — timeout, cancellation by a restart, admission: retry later
            return _transient(pid, cited, f"{type(e).__name__}: {e}")
        rep = C.parse_json_tail(out)
        if not isinstance(rep, dict) or "ok" not in rep:
            return _transient(pid, cited, f"no sandbox report (exit {job.get('exit')}): {err[-400:]}")
        ok = bool(rep.get("ok")) and not job["exit"]
        unit = {"schema": SCHEMA, "key": key, "build_id": bid, "build": ident["name"], "extractor": ext,
                "source": source, "path": path, "url": url, "module": Path(path).stem,
                "closure": {p: hashlib.sha256(t.encode()).hexdigest() for p, t in sorted(sources.items())},
                "ok": ok, "error": None if ok else str(rep.get("error") or "refused")[-1500:],
                "secs": round(time.time() - t0, 1), "compiled_at": C.now(),
                "records": [{k: r[k] for k in KEEP if k in r} for r in rep.get("records") or []] if ok else []}
        UNITS.mkdir(parents=True, exist_ok=True)
        C.atomic_json(f, unit)
    entry = {"key": key, "at": C.now(), "cited": cited[:5]}
    _save_pointer(pid, entry)
    return entry


def bump_generation():
    ROOT.mkdir(parents=True, exist_ok=True)
    C.atomic_json(GENERATION, {"at": C.now(), "ns": time.time_ns()})


def _quiet():
    a = C.ADMISSION
    return not a.waiting and len(a.running) <= a.capacity() - 2


async def run_pass(log=print):
    from . import inspect as I
    bname, ident = await asyncio.to_thread(I.resolve_build, None, None)
    ws = await asyncio.to_thread(ensure_ws, ident)
    body, ext = await asyncio.to_thread(extractor)
    units, seen = [], set()
    for u in await cited_units() + await asyncio.to_thread(published_units):
        if (u[0], u[1]) not in seen:
            seen.add((u[0], u[1]))
            units.append(u)
    ptrs, now = load_pointers(), time.time()

    def due(u):
        e = ptrs.get(pointer_id(ident["build_id"], u[0], u[1]))
        return e is None or (e.get("transient") and e.get("retry_after", 0) <= now)
    todo = [u for u in units if due(u)]
    st = {"schema": SCHEMA, "build": bname, "pass_started": C.now(), "units": len(units), "pending": len(todo),
          "done_this_pass": 0, "failed_this_pass": 0, "transient_this_pass": 0}
    ROOT.mkdir(parents=True, exist_ok=True)
    C.atomic_json(STATUS, st)
    for n, (source, path, cited) in enumerate(todo, 1):
        while not _quiet():
            await asyncio.sleep(20)
        try:
            entry = await build_unit(ident, ws, source, path, cited, body, ext)
            ok = "key" in entry and read_unit(entry["key"]).get("ok")
        except asyncio.CancelledError:
            raise
        except Exception as e:  # noqa: BLE001 — one unit never stops the pass
            entry, ok = _transient(pointer_id(ident["build_id"], source, path), cited, f"{type(e).__name__}: {e}"), False
        st["done_this_pass"] += 1
        st["transient_this_pass"] += 1 if entry.get("transient") else 0
        st["failed_this_pass"] += 0 if ok or entry.get("transient") else 1
        st["pending"] -= 1
        st["last_unit"] = {"source": source, "path": path, "ok": bool(ok), "at": C.now()}
        C.atomic_json(STATUS, st)
        if n % GEN_EVERY == 0:
            bump_generation()
    bump_generation()
    st["pass_finished"] = C.now()
    C.atomic_json(STATUS, st)
    log(f"expindex: pass done, {st['done_this_pass']} units ({st['failed_this_pass']} not compiled, "
        f"{st['transient_this_pass']} to retry)")
    try:
        idx, _ = await asyncio.to_thread(I.ref_index, ident)       # build the merged index off the event loop
        if idx is not None:
            await asyncio.to_thread(idx.struct_with_experimental)
    except Exception as e:  # noqa: BLE001
        log(f"expindex: merged index warm-up skipped: {type(e).__name__}: {e}")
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
    content key (the first citing (commit, path) names it). Cached on the pass generation (generation.json), which
    the worker bumps every GEN_EVERY units and at the end of a pass, so searches are not rebuilt after every unit."""
    try:
        gen = (json.loads(GENERATION.read_text())["ns"],)
    except (OSError, ValueError, KeyError):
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
FAILURES_SHOWN = 50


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
        ok = fail = retry = 0
        failures = []
        for pid, e in sorted(load_pointers().items()):
            if build_id is not None and not pid.startswith(build_id + " "):
                continue
            _, source, path = pid.split(" ", 2)
            if e.get("transient"):
                retry += 1
                failures.append({"source": source, "path": path, "state": "to_retry", "error": e.get("error"),
                                 "failures": e.get("failures"), "at": e.get("at")})
                continue
            try:
                u = read_unit(e["key"]) if e.get("key") else {}
                good, why = bool(u.get("ok")), (u.get("error") if e.get("key") else e.get("error"))
            except (OSError, ValueError) as x:
                good, why = False, f"unit file unreadable: {x}"
            ok, fail = ok + good, fail + (not good)
            if not good:
                failures.append({"source": source, "path": path, "state": "not_compiled",
                                 "error": (why or "refused")[-300:], "at": e.get("at") or u.get("at")})
        _STATUS_CACHE.update(gen=gen, counts=(ok, fail, retry), failures=failures)
    ok, fail, retry = _STATUS_CACHE["counts"]
    return {**st, "enabled": ENABLED, "units_indexed": ok, "units_not_compiled": fail, "units_to_retry": retry,
            "failures": _STATUS_CACHE["failures"][:FAILURES_SHOWN],
            "failures_note": ("each experimental unit that did not compile, with its commit, path and error, for "
                              "repair; the full list is STATE/expindex/pointers.json and units/<key>.json")}


_MENTIONS: dict = {}          # (source, path, short name) -> bool: textual mentions, cached (a pinned file never changes)


def _mentions(source: str, path: str, short: str) -> bool | None:
    k = (source, path, short)
    if k not in _MENTIONS:
        from . import inspect as I
        try:
            commit, url, git = I.pinned_git(source, path)
            text = I.pinned_blob(git, commit, path, url).decode("utf-8", "replace")
        except Exception:  # noqa: BLE001 — an unreadable file is reported as unknown, never as "no mention"
            return None
        _MENTIONS[k] = re.search(rf"(?<![\w.'])(?:[\w']+\.)*{re.escape(short)}(?![\w'])", text) is not None
    return _MENTIONS[k]


def users(build_id: str, name: str, text: bool = True, limit: int = 200) -> dict:
    """Experimental mathematics that depends on `name`, an inherited declaration (Owner, CE-23 #423.7).
    compiled: declarations of compiled experimental units whose statement or value refers to `name` (type_refs and
    value_refs as DeclTrace recorded them), and, within the same unit, declarations that refer to those (distance
    counts the steps). textual: units whose own file mentions the name's last component although no compiled
    declaration of the unit refers to it, or which did not compile at all: anonymous `example`s, uses inside a
    proof the trace attributes elsewhere, and files that no longer elaborate. Textual hits are leads to re-elaborate
    (lean_check against the candidate), never findings. Nothing is recompiled here."""
    short = name.rsplit(".", 1)[-1]
    seen, compiled, textual, unread = set(), [], [], 0
    for pid, e in sorted(load_pointers().items()):
        b, source, path = pid.split(" ", 2)
        if b != build_id:
            continue
        k = e.get("key") or f"error:{source}:{path}"
        if k in seen:
            continue
        seen.add(k)
        corpus = f"experimental:{source.removeprefix('exp:')}:{path}"
        u = None
        if e.get("key"):
            try:
                u = read_unit(e["key"])
            except (OSError, ValueError):
                u = None
        hit = []
        if u and u.get("ok"):
            recs = u.get("records") or []
            dist, frontier = {}, {name}
            for d in range(1, 6):
                nxt = set()
                for r in recs:
                    rn = r.get("name")
                    if rn in dist or rn == name:
                        continue
                    refs = set(r.get("type_refs") or []) | set(r.get("value_refs") or [])
                    if refs & frontier:
                        dist[rn] = d
                        nxt.add(rn)
                        via = ("statement" if name in (r.get("type_refs") or []) else "proof") if d == 1 else "through"
                        hit.append({"name": rn, "kind": r.get("kind"), "distance": d, "via": via,
                                    "line": r.get("line"), "corpus": corpus, "url": u.get("url")})
                if not nxt:
                    break
                frontier = nxt
            compiled.extend(hit)
        if text and not hit:
            m = _mentions(source, path, short)
            if m is None:
                unread += 1
            elif m:
                why = ("compiled, but no declaration refers to it: an anonymous example, or a use the trace "
                       "attributes elsewhere" if u and u.get("ok") else
                       f"not compiled ({(u or {}).get('error') or e.get('error') or 'no result'})"[:240])
                textual.append({"corpus": corpus, "source": source, "path": path, "why": why})
    compiled.sort(key=lambda h: (h["distance"], h["corpus"], h["name"]))
    return {"compiled": compiled[:limit], "compiled_count": len(compiled), "textual": textual[:limit],
            "textual_count": len(textual), "units_searched": len(seen), "units_unreadable": unread,
            "note": ("compiled: experimental declarations that refer to it, from the experimental index (direct, "
                     "then within their unit). textual: units whose own file names it with no compiled reference "
                     "(anonymous examples, unindexed uses, files that do not compile): re-elaborate them against "
                     "the candidate to know. Imports of other experimental files are followed only through "
                     "their compiled references.")}
