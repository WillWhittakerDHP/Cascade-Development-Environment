"""Gateway side of CascadeResearch, the research memory (scope `memory`).

The memory itself runs as its own service (cascade-research) behind a Unix socket that only the gateway's group
can open. This module checks the caller's scope, passes the authenticated principal's name with every write, gives
writes a request id when the caller did not (repeating a call with the returned id never writes twice), and adds
non-binding index checks for Lean declarations cited by a record.
"""
from __future__ import annotations

import asyncio, inspect, json, os, re, uuid

from . import core as C

SOCK = os.environ.get("CASCADE_RESEARCH_SOCKET", "/run/cascade-research/research.sock")
# The isolated digestion treatment: a second instance of the same service over branch pilot/digest-1. Reads reach it
# with store="pilot"; writes reach it when their commission is open there. Production is never written by the pilot.
PILOT_SOCK = os.environ.get("CASCADE_RESEARCH_PILOT_SOCKET", "/run/cascade-research-pilot/research.sock")
# Working editions (CE-23): one instance of the same service per Phase C reconstruction, over its own branch
# consolidation/<name> started from production, at <EDITIONS_RUN>-<name>/research.sock (deploy step 68 provisions the
# editions listed in deploy/files/editions.txt). A call reaches an edition with store="edition:<name>", or when the
# commission it names (in its body or as the call's attribution) is open there. Production is never written by an
# edition; an edition never reads production after it was started.
EDITIONS_RUN = os.environ.get("CASCADE_RESEARCH_EDITIONS_RUN", "/run/cascade-research-edition")
EDITION_RE = re.compile(r"^[a-z][a-z0-9-]{1,30}$")
_PILOT_COMS: dict = {"at": 0.0, "ids": set()}
_EDITION_COMS: dict = {"at": 0.0, "by": {}}       # commission id -> edition socket
SCOPE = "memory"


class Unavailable(C.GatewayError):
    status = 503


def edition_sock(name: str) -> str:
    return f"{EDITIONS_RUN}-{name}/research.sock"


def edition_of(sock) -> str | None:
    """The edition a socket belongs to, or None for production and the pilot."""
    pre = EDITIONS_RUN + "-"
    if isinstance(sock, str) and sock.startswith(pre) and sock.endswith("/research.sock"):
        return sock[len(pre):-len("/research.sock")]
    return None


def editions() -> list[str]:
    """The editions running now (their sockets exist)."""
    import glob
    return sorted(n for n in (edition_of(x) for x in glob.glob(edition_sock("*"))) if n and EDITION_RE.match(n))


async def _request(method, path, body=None, timeout=180, sock=None):
    try:
        reader, writer = await asyncio.wait_for(asyncio.open_unix_connection(sock or SOCK), 10)
    except (OSError, asyncio.TimeoutError):
        raise Unavailable("the digestion pilot's store is retired: its work was merged into production, which now "
                          "has every pilot mechanism; leave out store" if sock == PILOT_SOCK
                          else f"working edition {edition_of(sock)} is not running (editions running: "
                          f"{', '.join(editions()) or 'none'})" if edition_of(sock)
                          else "the research memory service is not running")
    raw = json.dumps(body or {}).encode()
    writer.write(f"{method} {path} HTTP/1.1\r\nHost: research\r\nContent-Type: application/json\r\n"
                 f"Content-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    await writer.drain()
    try:
        data = await asyncio.wait_for(reader.read(), timeout)
    except asyncio.TimeoutError:
        writer.close()
        raise Unavailable(f"the research memory service did not answer within {timeout}s")
    writer.close()
    head, _, payload = data.partition(b"\r\n\r\n")
    return int(head.split()[1]), json.loads(payload or b"{}")


async def pilot_commissions() -> set:
    """Commission ids open in the pilot store (cached 30 s; empty when the pilot isn't running)."""
    import time as _t
    if _t.monotonic() - _PILOT_COMS["at"] > 30:
        try:
            code, res = await _request("POST", "/commission/list", {}, timeout=20, sock=PILOT_SOCK)
            _PILOT_COMS["ids"] = set(res.get("ids") or []) if code == 200 else set()
        except Exception:  # noqa: BLE001 — no pilot running means nothing routes there
            _PILOT_COMS["ids"] = set()
        _PILOT_COMS["at"] = _t.monotonic()
    return _PILOT_COMS["ids"]


async def edition_commissions() -> dict:
    """{commission id: edition socket} for every running edition (cached 30 s). A commission open in production is
    never routed away: production is listed last and wins."""
    import time as _t
    if _t.monotonic() - _EDITION_COMS["at"] > 30:
        by = {}
        for name in editions():
            try:
                code, res = await _request("POST", "/commission/list", {}, timeout=20, sock=edition_sock(name))
            except Exception:  # noqa: BLE001 — an edition that doesn't answer routes nothing
                continue
            for cid in (res.get("ids") or []) if code == 200 else []:
                by.setdefault(cid, edition_sock(name))
        if by:
            try:
                code, res = await _request("POST", "/commission/list", {}, timeout=20, sock=SOCK)
                for cid in (res.get("ids") or []) if code == 200 else []:
                    by.pop(cid, None)
            except Exception:  # noqa: BLE001 — without production's list, keep the editions' own
                pass
        _EDITION_COMS["by"], _EDITION_COMS["at"] = by, _t.monotonic()
    return _EDITION_COMS["by"]


async def commission_sock(v):
    """The socket that holds commission v's record: an edition, the pilot, or production."""
    if not is_commission_number(v):
        return SOCK
    cid = canonical(v)
    by = await edition_commissions()
    if cid in by:
        return by[cid]
    return PILOT_SOCK if cid in await pilot_commissions() else SOCK


async def route(body: dict):
    """The socket a call goes to: store="pilot" or "edition:<name>", or the store where the commission it names (in
    its body, else as the call's attribution) is open; otherwise production."""
    store = body.pop("store", None)
    if store in ("pilot",):
        return PILOT_SOCK
    if isinstance(store, str) and store.startswith("edition:"):
        name = store[len("edition:"):]
        if not EDITION_RE.match(name):
            raise C.GatewayError('store="edition:<name>": a working edition\'s name (lowercase letters, digits, hyphens)')
        return edition_sock(name)
    if store not in (None, "", "production"):
        raise C.GatewayError('store is "production" (default), "edition:<name>" (a working edition) or "pilot"')
    named = [body.get(k) for k in ("commission", "by_commission")]
    call_ = C.CALL.get()
    if store is None and call_ and len(call_) > 2:
        named.append(call_[2])
    for v in named:
        if is_commission_number(v):
            sock = await commission_sock(v)
            if sock != SOCK:
                return sock
    return SOCK


async def call(principal: C.Principal, path: str, body: dict | None = None, write=False, method="POST"):
    C.require(principal, SCOPE)
    body = {k: v for k, v in (body or {}).items() if v is not None}
    sock = await route(body)
    if write:
        body["principal"] = principal.name
        body["owner"] = principal.is_owner          # asserted by the gateway; callers can't set it
        body.setdefault("request_id", f"{path.strip('/').replace('/', '.')}-{uuid.uuid4().hex[:20]}")
    # A batch waits behind other writes for the service's lock, then pushes; 180 s cut a queued batch off while it
    # went on to commit, and its caller resent every record (#264). Retries now acknowledge committed items.
    code, res = await _request(method, path, body, sock=sock, timeout=900 if path == "/batch" else 180)
    if code != 200:
        err = C.NotFound if code == 404 else C.GatewayError
        where = "pilot " if sock == PILOT_SOCK else f"edition {edition_of(sock)} " if edition_of(sock) else ""
        raise err(f"{where}research memory refused ({code}): {res.get('error')}")
    res.pop("ok", None)
    if sock == PILOT_SOCK:
        res["store"] = "pilot"
        if path == "/commission/open":
            _PILOT_COMS["at"] = 0.0
    elif edition_of(sock):
        res["store"] = f"edition:{edition_of(sock)}"
        if path == "/commission/open":
            _EDITION_COMS["at"] = 0.0
    if write and "request_id" not in res:
        res["request_id"] = body["request_id"]
    return res


class Unbound(C.Forbidden):
    pass


REQ_RE = C.REQUEST_ID_RE
CID_RE = re.compile(r"^(?:B(\d{1,2})-([AB])-?(\d{2,3})|(CE|CT|RR)-?(\d{2,3})|([ABC])(\d{3}))$")   # as the memory service


def is_commission_number(v) -> bool:
    return isinstance(v, str) and bool(CID_RE.match(v))


def canonical(v: str) -> str:
    m = CID_RE.match(v)
    if m.group(6):
        return f"{m.group(6)}{m.group(7)}"
    return f"{m.group(4)}-{m.group(5)}" if m.group(4) else f"B{m.group(1)}-{m.group(2)}{m.group(3)}"


async def bind(principal: C.Principal, commission, participant_id, op: str, context: str | None = None) -> dict:
    """Design #79 step 3: a bank, library or workspace write names an open commission and a participant issued in it.
    The commission records live in the research memory, so the memory service decides; this needs no `memory` scope
    (a banker's token may have only `bank`). Fails closed: if the memory can't be reached, nothing is written.
    A stopped commission refuses its lead (participant `lead`); running specialists finish. Returns the binding with
    the canonical commission number (B3-A-14 -> B3-A14). Writes that preserve ideas may leave both out: the memory
    then returns an informal binding (commission None, role `informal`), and provenance is the connection itself."""
    sock = await commission_sock(commission)
    code, res = await _request("POST", "/commission/check", {"commission": commission,
                                                             "participant_id": participant_id, "op": op,
                                                             "context": context, "principal": principal.name,
                                                             "owner": principal.is_owner}, sock=sock)
    if code != 200:
        where = f" under commission {commission!s:.40} / {participant_id!s:.40}" if commission else ""
        raise Unbound(f"refused{where}: {res.get('error')}")
    res.pop("ok", None)
    return res


def lean_index_notes(lean):
    """Non-binding: is each cited declaration in the server's index of the active build? Experimental and
    workspace declarations are not indexed, so absence is a note, never a refusal."""
    notes = []
    for x in lean or []:
        name = x.get("decl") if isinstance(x, dict) else None
        if not isinstance(name, str):
            continue
        try:
            if isinstance(x.get("source"), str):
                notes.append({"decl": name, "cited_source": x["source"], "path": x.get("path"),
                              "verification": "see the cited receipt or inspect the pinned source"})
                continue
            r = C.directory_lookup(name, None, 3)
            hit = any(d.get("name") == name for d in r["results"])
            notes.append({"decl": name, "in_active_build_index": hit, "index": r["build_id"]})
        except Exception as e:  # noqa: BLE001 — a note must never fail a completed write
            notes.append({"decl": name, "in_active_build_index": None, "why": f"index unavailable ({type(e).__name__})"})
    return notes


def check_card_fields(fn, arguments):
    """Both transports use the published Python signature. Do not echo the supplied research text."""
    if not isinstance(arguments, dict):
        raise C.GatewayError("card arguments must be an object")
    unknown = arguments.keys() - inspect.signature(fn).parameters.keys()
    if unknown:
        raise C.GatewayError(f"unknown fields {sorted(unknown)}. Put the full body, including all sections, "
                             "in claim (inside each record for a batch).")


async def create(principal, **kw):
    res = await call(principal, "/create", kw, write=True)
    if kw.get("lean"):
        res["lean_index"] = lean_index_notes(kw["lean"])
        res["lean_note"] = ("The index shows only that a name exists in the active build. Whether it establishes "
                            "the claim AS STATED is the grade's question (see research_schema).")
    return res


# ----------------------------------------------------------------- research notes on Lean inspection (Tier 1)
# Discoverability, not delivery: at most `per` one-line entries and a count, only for callers with `memory`.
NOT_INDEXED = ("Compiled references come from adopted builds only. Experimental (exp:) and workspace "
               "declarations are not in any reference index: for those, research_search(decl=NAME) finds the "
               "records that cite them, which is citation, not compiled dependency.")


async def by_decl(principal, names, per=3):
    """{name: {count, records}} of exact research citations; None without `memory`; {} when unavailable."""
    if not names or not C.has(principal, SCOPE):
        return None
    try:
        res = await call(principal, "/by_decl", {"names": list(dict.fromkeys(names))[:500], "per": per})
    except Exception:  # noqa: BLE001 — a note must never fail an inspection
        return {}
    return res.get("found") or {}


def _line(e):
    kind = e.get("kind") or "?"
    if e.get("grade"):
        kind += "/" + e["grade"]
    fl = [f for f in (e.get("flags") or []) if not f.startswith("reviews:")][:2]
    return f"{e['id']} · {kind} · {e.get('title', '')[:100]}" + (f" ({'; '.join(fl)})" if fl else "")


async def note(principal, name):
    """The short `research` block attached to an inspection of `name`."""
    found = await by_decl(principal, [name])
    if found is None:
        return None
    hit = found.get(name)
    if not hit:
        return {"count": 0, "next": f'research_search(decl="{name}") also lists same-short-name citations and mentions'}
    return {"count": hit["count"], "records": [_line(e) for e in hit["records"]],
            "next": f'research_search(decl="{name}") for all of them; research_get(id) for one'}
