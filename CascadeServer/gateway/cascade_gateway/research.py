"""Gateway side of CascadeResearch, the research memory (scope `memory`).

The memory itself runs as its own service (cascade-research) behind a Unix socket that only the gateway's group
can open. This module checks the caller's scope, passes the authenticated principal's name with every write, gives
writes a request id when the caller did not (repeating a call with the returned id never writes twice), and adds
non-binding index checks for Lean declarations cited by a record.
"""
from __future__ import annotations

import asyncio, json, os, re, uuid

from . import core as C

SOCK = os.environ.get("CASCADE_RESEARCH_SOCKET", "/run/cascade-research/research.sock")
SCOPE = "memory"


class Unavailable(C.GatewayError):
    status = 503


async def _request(method, path, body=None, timeout=180):
    try:
        reader, writer = await asyncio.wait_for(asyncio.open_unix_connection(SOCK), 10)
    except (OSError, asyncio.TimeoutError):
        raise Unavailable("the research memory service is not running")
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


async def call(principal: C.Principal, path: str, body: dict | None = None, write=False, method="POST", leaves=True):
    C.require(principal, SCOPE)
    body = {k: v for k, v in (body or {}).items() if v is not None}
    if write:
        if leaves:   # everything but transcripts (kept on the server, never pushed) leaves through the repository
            await C.check_protected({k: v for k, v in body.items() if k != "request_id"}, "this research-memory write")
        body["principal"] = principal.name
        body["owner"] = principal.is_owner          # asserted by the gateway; callers can't set it
        body.setdefault("request_id", f"{path.strip('/').replace('/', '.')}-{uuid.uuid4().hex[:20]}")
    code, res = await _request(method, path, body)
    if code != 200:
        err = C.NotFound if code == 404 else C.GatewayError
        raise err(f"research memory refused ({code}): {res.get('error')}")
    res.pop("ok", None)
    if write and "request_id" not in res:
        res["request_id"] = body["request_id"]
    return res


class Unbound(C.Forbidden):
    pass


REQ_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{5,63}$")   # request ids: 6-64 of [A-Za-z0-9._-]
CID_RE = re.compile(r"^(?:B(\d{1,2})-([AB])-?(\d{2,3})|CE-?(\d{2,3}))$")   # as the memory service: B3-A14 (B3-A-14), CE-01


def is_commission_number(v) -> bool:
    return isinstance(v, str) and bool(CID_RE.match(v))


def canonical(v: str) -> str:
    m = CID_RE.match(v)
    return f"CE-{m.group(4)}" if m.group(4) else f"B{m.group(1)}-{m.group(2)}{m.group(3)}"


async def bind(principal: C.Principal, commission, participant_id, op: str) -> dict:
    """Design #79 step 3: a bank, library or workspace write names an open commission and a participant issued in it.
    The commission records live in the research memory, so the memory service decides; this needs no `memory` scope
    (a banker's token may have only `bank`). Fails closed: if the memory can't be reached, nothing is written.
    A stopped commission refuses its lead (participant `lead`); running specialists finish. Returns the binding with
    the canonical commission number (B3-A-14 -> B3-A14)."""
    if not commission or not participant_id:
        raise Unbound("commission and participant_id are required on every call that writes: the commission number "
                      "(e.g. B3-A14) and `lead` or the participant id the lead issued (e.g. critic-2)")
    code, res = await _request("POST", "/commission/check", {"commission": commission,
                                                             "participant_id": participant_id, "op": op,
                                                             "principal": principal.name,
                                                             "owner": principal.is_owner})
    if code != 200:
        raise Unbound(f"refused under commission {commission!s:.40} / {participant_id!s:.40}: {res.get('error')}")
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
            r = C.directory_lookup(name, None, 3)
            hit = any(d.get("name") == name for d in r["results"])
            notes.append({"decl": name, "in_active_build_index": hit, "index": r["build_id"]})
        except Exception as e:  # noqa: BLE001 — a note must never fail a completed write
            notes.append({"decl": name, "in_active_build_index": None, "why": f"index unavailable ({type(e).__name__})"})
    return notes


async def create(principal, **kw):
    res = await call(principal, "/create", kw, write=True)
    if kw.get("lean"):
        res["lean_index"] = lean_index_notes(kw["lean"])
        res["lean_note"] = ("The index shows only that a name exists in the active build. Whether it establishes "
                            "the claim AS STATED is the grade's question (see research_schema).")
    return res
