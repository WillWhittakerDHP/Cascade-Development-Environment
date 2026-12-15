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


class Unrouted(C.GatewayError):
    """A Phase C commission whose working edition cannot be established: refused, never sent to production."""
    status = 409


PHASE_C_RE = re.compile(r"^(?:C\d{3}|CT-\d{2,3})$")
REGISTRY = C.STATE / "editions" / "registry.json"     # Phase C commission -> its edition; entries are never dropped


def is_phase_c(v) -> bool:
    return is_commission_number(v) and bool(PHASE_C_RE.match(canonical(v)))


def _registry() -> dict:
    try:
        d = json.loads(REGISTRY.read_text())
        return d if isinstance(d, dict) else {}
    except (OSError, ValueError):
        return {}


def _register(cid: str, name: str):
    reg = _registry()
    if reg.get(cid) not in (None, name):
        raise Unrouted(f"commission {cid} is registered in edition {reg[cid]}, not {name}: refused")
    if reg.get(cid) != name:
        reg[cid] = name
        REGISTRY.parent.mkdir(parents=True, exist_ok=True)
        C.atomic_json(REGISTRY, reg)


async def edition_commissions() -> dict:
    """{commission id: [edition names]} as the running editions list them now (cached 30 s). Discovery only adds to
    the durable registry; an edition that stops answering takes nothing out of it."""
    import time as _t
    if _t.monotonic() - _EDITION_COMS["at"] > 30:
        by: dict = {}
        for name in editions():
            try:
                code, res = await _request("POST", "/commission/list", {}, timeout=20, sock=edition_sock(name))
            except Exception:  # noqa: BLE001 — an edition that doesn't answer lists nothing; the registry keeps its own
                continue
            for cid in (res.get("ids") or []) if code == 200 else []:
                by.setdefault(cid, []).append(name)
        for cid, names in by.items():
            if len(names) == 1 and PHASE_C_RE.match(cid) and cid not in _registry():
                _register(cid, names[0])
        _EDITION_COMS["by"], _EDITION_COMS["at"] = by, _t.monotonic()
    return _EDITION_COMS["by"]


async def edition_for(v) -> str:
    """The one working edition a Phase C commission lives in. Fails closed: a C or CT commission with no edition, two
    editions, or a registry that disagrees with what the editions list is refused, never routed to production."""
    cid = canonical(v)
    reg = _registry().get(cid)
    seen = (await edition_commissions()).get(cid) or []
    if len(seen) > 1:
        raise Unrouted(f"commission {cid} is open in more than one working edition ({', '.join(seen)}): refused "
                       "until the Owner resolves it")
    if reg and seen and seen[0] != reg:
        raise Unrouted(f"commission {cid} is registered in edition {reg} but listed by edition {seen[0]}: refused")
    name = reg or (seen[0] if seen else None)
    if not name:
        raise Unrouted(f"commission {cid} is a Phase C commission and is not open in any working edition: Phase C "
                       "works only in an edition (commission_open with store=\"edition:<name>\"); nothing was sent "
                       "to production")
    return name


async def commission_sock(v):
    """The socket that holds commission v's record: a Phase C commission's edition (or a refusal), the pilot, or
    production. Production never holds a Phase C commission: the memory service refuses to open one there."""
    if not is_commission_number(v):
        return SOCK
    if is_phase_c(v):
        return edition_sock(await edition_for(v))
    return PILOT_SOCK if canonical(v) in await pilot_commissions() else SOCK


def _named(body: dict, attribution=True) -> list:
    out = [body.get(k) for k in ("commission", "by_commission", "continues")]
    call_ = C.CALL.get()
    if attribution and call_ and len(call_) > 2:
        out.append(call_[2])
    return [canonical(v) for v in out if is_commission_number(v)]


async def route(body: dict, write: bool = False, path: str = ""):
    """The socket a call goes to. A call that names a Phase C commission (in its body, as the commission a successor
    continues, or only as the call's attribution) goes to that commission's edition and nowhere else: a store naming
    anything else is refused, and so is a call naming commissions in two different stores. Otherwise
    store="edition:<name>" or "pilot" choose; then the commission named; then production."""
    store = body.pop("store", None)
    if store not in (None, "", "production", "pilot") and not (isinstance(store, str) and store.startswith("edition:")):
        raise C.GatewayError('store is "production" (default), "edition:<name>" (a working edition) or "pilot"')
    if isinstance(store, str) and store.startswith("edition:") and not EDITION_RE.match(store[len("edition:"):]):
        raise C.GatewayError('store="edition:<name>": a working edition\'s name (lowercase letters, digits, hyphens)')
    named = _named(body)
    phase_c = sorted({v for v in named if PHASE_C_RE.match(v)})
    if phase_c:
        homes = {v: await edition_for(v) for v in phase_c}
        if len(set(homes.values())) > 1 or any(not PHASE_C_RE.match(v) for v in named):
            raise Unrouted("this call names commissions in different stores (" + ", ".join(sorted(set(named))) +
                           "): a Phase C commission's calls stay in its edition")
        name = next(iter(homes.values()))
        if store not in (None, "", f"edition:{name}"):
            raise Unrouted(f"commission {phase_c[0]} works in edition {name}; store={store!r} is refused for its calls")
        return edition_sock(name)
    if path == "/commission/open" and isinstance(store, str) and store.startswith("edition:"):
        raise C.GatewayError("only Phase C commissions (C001, CT-01) open in a working edition")
    if store == "pilot":
        return PILOT_SOCK
    if isinstance(store, str) and store.startswith("edition:"):
        if write:
            raise Unrouted("a write to a working edition names its Phase C commission")
        return edition_sock(store[len("edition:"):])
    if store is None:
        for v in named:
            if v in await pilot_commissions():
                return PILOT_SOCK
    return SOCK


async def call(principal: C.Principal, path: str, body: dict | None = None, write=False, method="POST"):
    C.require(principal, SCOPE)
    body = {k: v for k, v in (body or {}).items() if v is not None}
    opening = path == "/commission/open" and is_phase_c(body.get("commission"))
    if opening:
        store = body.get("store") or ""
        if not (isinstance(store, str) and store.startswith("edition:") and EDITION_RE.match(store[8:])):
            raise Unrouted("a Phase C commission (C001, CT-01) opens only in a working edition: "
                           'commission_open(..., store="edition:<name>"); nothing was sent to production')
        reg = _registry().get(canonical(body["commission"]))
        _EDITION_COMS["at"] = 0.0
        elsewhere = [n for n in (await edition_commissions()).get(canonical(body["commission"])) or [] if n != store[8:]]
        if elsewhere:
            raise Unrouted(f"commission {canonical(body['commission'])} is already open in edition {elsewhere[0]}")
        if reg and reg != store[8:]:
            raise Unrouted(f"commission {canonical(body['commission'])} is already registered in edition {reg}")
        sock = edition_sock(store[8:])
        body.pop("store")
    else:
        sock = await route(body, write=write, path=path)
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
            if opening:
                _register(canonical(body["commission"]), edition_of(sock))
    if write and "request_id" not in res:
        res["request_id"] = body["request_id"]
    return res


class Unbound(C.Forbidden):
    pass


# What a trial of the C route (CT-nn) may do in the real bank: read cases for reference. Their exposure is recorded
# under the trial's own line, so it excludes those cases only from the trial's own draws. Draws, seals, answers and
# every contribution are refused (ENGINEERING.md §5: never draw genuine families to test).
TRIAL_BANK_OPS = {"bank_find", "bank_open"}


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
    if is_commission_number(commission) and canonical(commission).startswith("CT-") and (
            op.startswith("library_") or (op.startswith("bank_") and op not in TRIAL_BANK_OPS)):
        raise Unbound(f"refused under trial commission {canonical(commission)}: a trial of the C route never writes the "
                      f"real bank or library ({op}); bank_find and bank_open (reading cases for reference) are allowed")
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
