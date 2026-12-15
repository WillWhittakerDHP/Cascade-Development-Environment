"""Structural candidates (CASCADE-SWEEP-1 runs and their ledger): the sweep's ranked leads, kept reproducibly, with
what has been done about each.

A run sweeps the adopted build's own statements together with the experimental index (expindex) and the open
research questions, deterministically (sweep.run): no model reads anything. Its identity is the digest of its inputs
(build, experimental overlay generation, sweep and matcher code, questions), so the same inputs never run twice and a
run file can be reproduced from them.

    STATE/sweep/runs/<run>.json     inputs and every ranked candidate (kind, fingerprint, score, members, detail)
    STATE/sweep/latest.json         the newest run's id
    STATE/sweep/ledger.json         fingerprint -> {state, first_seen, last_seen, presented_at, marks: [...]}

A candidate's fingerprint is its kind and its members' names and statement keys, so a candidate whose statements
change comes back as new, and one that does not change keeps its ledger entry: `presented` once listed, and
`examined`, `rejected` or `promising` once someone marks it. Listing shows by default only candidates never
presented and never marked, so nothing unchanged or rejected is offered twice. A candidate is a lead for a person to
examine, never a finding: nothing here accepts an equivalence, changes mathematics or writes research memory.
"""
from __future__ import annotations

import asyncio, hashlib, json, threading, time
from pathlib import Path

from . import core as C, expindex as EX, sweep as SW

ROOT = C.STATE / "sweep"
RUNS = ROOT / "runs"
LATEST = ROOT / "latest.json"
LEDGER = ROOT / "ledger.json"
EDITIONS = ROOT / "editions"            # one ledger per working edition (Phase C), never production's
STATES = ("new", "presented", "promising", "examined", "rejected")
MARKS = ("promising", "examined", "rejected", "new")
NOTE = ("Structural leads from a deterministic sweep of the adopted build's own statements, the experimental index "
        "(commission Lean compiled against the adopted build; corpus experimental:…) and open research questions. "
        "A lead is something to read, never a finding: matching is syntactic on elaborated statements (modulo binder "
        "names and instances), nothing is unfolded, and an equivalence or generalization is a hypothesis until a "
        "person reads both statements. Mark what you examine (sweep_mark) so it is not offered again.")
_LOCK = asyncio.Lock()
_LEDGER_LOCK = threading.RLock()        # every ledger read-modify-write, from the loop or a worker thread
_READ_CACHE: dict = {}


def _cached_json(path):
    """A JSON file, parsed once per file identity (mtime, size)."""
    try:
        s = path.stat()
    except OSError:
        return None
    ident = (s.st_mtime_ns, s.st_size)
    hit = _READ_CACHE.get(path)
    if hit and hit[0] == ident:
        return hit[1]
    try:
        val = json.loads(path.read_text())
    except (OSError, ValueError):
        return None
    _READ_CACHE[path] = (ident, val)
    return val


def _code_digest():
    h = hashlib.sha256()
    for f in ("sweep.py", "structure.py"):
        h.update((Path(__file__).with_name(f)).read_bytes())
    return h.hexdigest()[:16]


def edition_ledger(name: str) -> Path:
    """A working edition's own ledger (CE-23): a copy of the production ledger taken the first time the edition's
    Phase C work reads the sweep. Its listing and marks change only this copy; production's ledger never sees them."""
    path = EDITIONS / f"{name}.json"
    with _LEDGER_LOCK:
        if not path.exists():
            EDITIONS.mkdir(parents=True, exist_ok=True)
            C.atomic_json(path, {"__snapshot__": {"from": "production", "at": C.now()}, **(_cached_json(LEDGER) or {})})
    return path


def load_ledger(path: Path | None = None) -> dict:
    """A private copy (callers modify it under _LEDGER_LOCK and write it back)."""
    led = _cached_json(path or LEDGER)
    return json.loads(json.dumps(led)) if led else {}


def _ledger_view() -> dict:
    """The ledger for reading only (shared, do not modify)."""
    return _cached_json(LEDGER) or {}


def latest_run():
    lt = _cached_json(LATEST)
    return _cached_json(RUNS / f"{lt['run']}.json") if lt and lt.get("run") else None


async def open_questions():
    from . import research as R
    try:
        code, res = await R._request("POST", "/open_questions", {}, timeout=120)
    except Exception:  # noqa: BLE001 — without the memory service the sweep runs without questions
        return []
    return (res.get("questions") or []) if code == 200 else []


def _inputs(ident):
    """The sweep's declaration records: adopted (served reference index + structure.jsonl) and experimental."""
    from . import inspect as I
    idx, state = I.ref_index(ident)
    if idx is None or idx.struct is None:
        raise C.GatewayError(f"no structural index for {ident.get('name')} ({state.get('state')}: {state.get('why')})")
    decls = []
    for (corpus, name), tree, meta in idx._struct_recs:
        d = idx.decls.get(name) or {}
        decls.append({"corpus": corpus, "name": name, "stree": tree, "unused": meta.get("unused") or [],
                      "kind": d.get("kind"), "module": d.get("module"), "type": d.get("type"),
                      "value_refs": d.get("value_refs")})
    gen, extra = EX.overlay(ident["build_id"])
    for (corpus, name), tree, meta in extra:
        decls.append({"corpus": corpus, "name": name, "stree": tree, "unused": meta.get("unused") or [],
                      "kind": meta.get("kind"), "module": meta.get("module"), "type": meta.get("type"),
                      "value_refs": meta.get("value_refs"), "source": meta.get("source"), "path": meta.get("path")})
    return idx, decls, gen


async def run_sweep(force=False, log=print):
    """Sweep now unless a run with the same inputs exists; returns the run's summary."""
    from . import inspect as I
    async with _LOCK:
        bname, ident = I.resolve_build(None, None)
        questions = await open_questions()
        idx, decls, gen = await asyncio.to_thread(_inputs, ident)
        qd = hashlib.sha256(json.dumps(questions, sort_keys=True).encode()).hexdigest()[:16]
        inputs = {"build": bname, "build_id": ident["build_id"], "experimental_generation": list(gen or []),
                  "experimental_declarations": sum(1 for d in decls if d["corpus"].startswith("experimental")),
                  "code": _code_digest(), "questions": qd, "question_count": len(questions)}
        rid = hashlib.sha256(json.dumps(inputs, sort_keys=True).encode()).hexdigest()[:16]
        if not force and (RUNS / f"{rid}.json").exists():
            run = json.loads((RUNS / f"{rid}.json").read_text())
            _record(run)                       # backfill, should an earlier run have stopped before its ledger
            C.atomic_json(LATEST, {"run": rid, "at": run["at"]})
            return summary(run, unchanged=True)
        roots = set(I.LIBRARY_ROOTS)
        res = await asyncio.to_thread(SW.run, decls, roots, 2000, lambda m: None, questions)
        run = {"schema": SW.SCHEMA, "run": rid, "at": C.now(), "inputs": inputs, **res}
        RUNS.mkdir(parents=True, exist_ok=True)
        C.atomic_json(RUNS / f"{rid}.json", run)
        _record(run)                           # the ledger before the run becomes the latest
        C.atomic_json(LATEST, {"run": rid, "at": run["at"]})
        log(f"sweep {rid}: {len(run['candidates'])} candidates in {res['secs']} s")
        return summary(run)


def _record(run):
    with _LEDGER_LOCK:
        led = load_ledger()
        changed = False
        for c in run["candidates"]:
            e = led.get(c["fingerprint"])
            if e is None:
                e = led[c["fingerprint"]] = {"state": "new", "kind": c["kind"], "first_seen": run["run"], "marks": []}
            if e.get("last_seen") != run["run"]:
                e["last_seen"], changed = run["run"], True
        if changed:
            C.atomic_json(LEDGER, led)


def summary(run, unchanged=False):
    led = _ledger_view()
    fresh = sum(1 for c in run["candidates"] if (led.get(c["fingerprint"]) or {}).get("state", "new") == "new")
    return {"run": run["run"], "at": run["at"], "inputs": run["inputs"], "counts": run["counts"],
            "candidates": len(run["candidates"]), "not_yet_presented": fresh, "secs": run.get("secs"),
            **({"unchanged": True} if unchanged else {})}


def _matches(c, query):
    if not query:
        return True
    q = query.lower()
    return any(q in (m["name"] or "").lower() or q in (m.get("module") or "").lower() for m in c["members"]) or \
        q in json.dumps(c.get("detail") or {}).lower()


def list_candidates(kind=None, state="new", query=None, limit=20, offset=0, present=True, by=None, ledger=None):
    """Ranked candidates of the latest run. state: new (never presented or marked; the default), presented,
    promising, examined, rejected, or all. Listing new candidates marks them presented (present=False doesn't)."""
    run = latest_run()
    if run is None:
        return {"run": None, "results": [], "note": "no sweep has run yet on this server"}
    if state not in STATES + ("all",):
        raise C.GatewayError(f"state: one of {', '.join(STATES + ('all',))}")
    if kind is not None and kind not in SW.KIND_WEIGHT:
        raise C.GatewayError(f"kind: one of {', '.join(SW.KIND_WEIGHT)}")
    limit = max(1, min(int(limit or 20), 100))
    offset = max(0, int(offset or 0))
    path = ledger or LEDGER
    with _LEDGER_LOCK:
        led = load_ledger(path)
        rows = [c for c in run["candidates"]
                if (kind is None or c["kind"] == kind)
                and (state == "all" or (led.get(c["fingerprint"]) or {}).get("state", "new") == state)
                and _matches(c, query)]
        page = rows[offset:offset + limit]
        if present and state == "new" and page:
            for c in page:
                e = led.setdefault(c["fingerprint"], {"state": "new", "kind": c["kind"], "marks": []})
                e["state"], e["presented_at"], e["presented_to"] = "presented", C.now(), by
            C.atomic_json(path, led)
    out = []
    for c in page:
        e = led.get(c["fingerprint"]) or {}
        out.append({**c, "members": [{k: v for k, v in m.items() if v is not None} for m in c["members"]],
                    "ledger": {"state": e.get("state", "new"), "marks": e.get("marks", [])[-3:]}})
    return {"run": run["run"], "at": run["at"], "inputs": run["inputs"], "kind": kind, "state": state,
            "total": len(rows), "offset": offset, "results": out, "note": NOTE,
            **({"ledger": f"edition:{path.stem}"} if path != LEDGER else {})}


def mark(fingerprint, state, note, by, ledger=None):
    if state not in MARKS:
        raise C.GatewayError(f"state: one of {', '.join(MARKS)}")
    if not isinstance(note, str) or not note.strip() or len(note) > 2000:
        raise C.GatewayError("note: what was examined and why this state, 1-2000 characters")
    path = ledger or LEDGER
    with _LEDGER_LOCK:
        led = load_ledger(path)
        if fingerprint not in led:
            raise C.NotFound(f"no candidate {fingerprint} in the ledger")
        e = led[fingerprint]
        e["state"] = state
        e.setdefault("marks", []).append({"state": state, "note": note.strip(), "by": by, "at": C.now()})
        C.atomic_json(path, led)
    return {"fingerprint": fingerprint, **e, **({"ledger": f"edition:{path.stem}"} if path != LEDGER else {})}


def for_names(names, limit=5):
    """New or promising candidates of the latest run that involve any of `names` (for surfacing beside a
    declaration, a commission or a concept); never marks them presented."""
    run = latest_run()
    if run is None or not names:
        return []
    want = set(names)
    led = _ledger_view()
    out = []
    for c in run["candidates"]:
        st = (led.get(c["fingerprint"]) or {}).get("state", "new")
        if st in ("rejected", "examined"):
            continue
        if any(m["name"] in want for m in c["members"]):
            out.append({"kind": c["kind"], "fingerprint": c["fingerprint"], "score": c["score"], "state": st,
                        "members": [f"{m['name']} ({m['corpus'].split(':')[0]})" for m in c["members"]][:6]})
            if len(out) >= limit:
                break
    return out


def for_text(text, limit=5):
    """Candidates whose members' names contain a word of `text` that names a declaration component (≥ 4 letters),
    for surfacing at commission preparation and research_on; new or promising only, never marked presented."""
    import re
    run = latest_run()
    if run is None or not text:
        return []
    words = {w.lower() for w in re.findall(r"[A-Za-z][A-Za-z0-9_]{3,}", text)} - STOP
    if not words:
        return []
    led = _ledger_view()
    out = []
    for c in run["candidates"]:
        st = (led.get(c["fingerprint"]) or {}).get("state", "new")
        if st in ("rejected", "examined"):
            continue
        comps = {p.lower() for m in c["members"] for p in re.split(r"[._]", m["name"]) if p}
        hit = sorted(words & comps)
        if hit:
            out.append({"kind": c["kind"], "fingerprint": c["fingerprint"], "score": c["score"], "state": st,
                        "matched": hit[:5],
                        "members": [f"{m['name']} ({m['corpus'].split(':')[0]})" for m in c["members"]][:6]})
            if len(out) >= limit:
                break
    return out


STOP = {"theorem", "lemma", "with", "that", "this", "from", "into", "what", "when", "which", "where", "does",
        "have", "about", "there", "their", "these", "those", "under", "over", "between", "commission", "question",
        "result", "results", "proof", "prove", "show", "cascade", "lean", "case", "cases", "true", "false", "some",
        "each", "every", "same", "other", "than", "then", "also", "only", "must", "should", "would", "could"}
