"""Gateway side of the commission registry (scope `memory`): commissions, their participants, and the reviews and first
readings filed under them.

The registry is its own service (cascade-research) behind a Unix socket that only the gateway's group can open. This
module checks the caller's scope, passes the authenticated principal's name with every write, and gives writes a request
id when the caller did not (repeating a call with the returned id never writes twice).
"""
from __future__ import annotations

import asyncio, json, os, re, uuid
from datetime import datetime, timedelta

from . import core as C, trials as TR, usage as U

SOCK = os.environ.get("CASCADE_RESEARCH_SOCKET", "/run/cascade-research/research.sock")
SCOPE = "memory"
COMMISSIONING = {x.strip() for x in os.environ.get("CASCADE_COMMISSIONING_CONNECTIONS", "").split(",")} - {""}


class Unavailable(C.GatewayError):
    status = 503


async def _request(method, path, body=None, timeout=180, sock=None):
    try:
        reader, writer = await asyncio.wait_for(asyncio.open_unix_connection(sock or SOCK), 10)
    except (OSError, asyncio.TimeoutError):
        raise Unavailable("the commission registry is not running")
    raw = json.dumps(body or {}).encode()
    writer.write(f"{method} {path} HTTP/1.1\r\nHost: research\r\nContent-Type: application/json\r\n"
                 f"Content-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    await writer.drain()
    try:
        data = await asyncio.wait_for(reader.read(), timeout)
    except asyncio.TimeoutError:
        writer.close()
        raise Unavailable(f"the commission registry did not answer within {timeout}s")
    writer.close()
    head, _, payload = data.partition(b"\r\n\r\n")
    return int(head.split()[1]), json.loads(payload or b"{}")


class Unrouted(C.GatewayError):
    """A call of a Phase C commission that would leave its corpus revision: refused, never sent to production."""
    status = 409


PHASE_C_RE = re.compile(r"^(?:C\d{3}|CT-\d{2,3})$")
REGISTRY = C.STATE / "editions" / "registry.json"     # Phase C commission -> its corpus revision; entries are never dropped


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
        raise Unrouted(f"commission {cid} is registered on {reg[cid]}, not {name}: refused")
    if reg.get(cid) != name:
        reg[cid] = name
        REGISTRY.parent.mkdir(parents=True, exist_ok=True)
        C.atomic_json(REGISTRY, reg)


async def commission_sock(v):
    """The socket that holds commission v's record: the registry's, whatever the commission."""
    return SOCK


async def _open_on_corpus(principal, body, rev):
    """Open a Phase C commission on one corpus revision: its record in the registry, everything it reads from there."""
    cid, name = canonical(body["commission"]), f"corpus:{rev}"
    have = _registry().get(cid)
    if have not in (None, name):
        raise Unrouted(f"commission {cid} is already registered in {have}")
    if rev in await asyncio.to_thread(C.on_main) and not C.served(rev):
        raise Unrouted(f"{rev[:12]} is an earlier tree of main than the corpus investigators are served; open {cid} on a later commit")
    body = {**body, "principal": principal.name, "owner": principal.is_owner, "corpus_revision": rev,
            "request_id": body.get("request_id") or f"commission.open-{uuid.uuid4().hex[:20]}"}
    code, res = await _request("POST", "/commission/open", body)
    if code != 200:
        raise C.GatewayError(f"the commission registry refused ({code}): {res.get('error')}")
    _register(cid, name)
    TR.pin(rev, cid)
    res.pop("ok", None)
    return {**res, "store": name, "request_id": body["request_id"],
            "reads": f"the corpus edition made from {rev[:12]}; lab_status under this commission says when it is ready"}


def commissioner(principal, participant) -> bool:
    """Whether a call may amend a brief or reopen a commission: it declares itself the Owner, or it gives no participant
    and comes over a connection the configuration names for commissioning. A declaration and not authentication: the
    sessions of one connection cannot be told apart, so what this refuses is a lead or a specialist acting as itself."""
    return participant == "owner" or not participant and principal.name in COMMISSIONING


async def call(principal: C.Principal, path: str, body: dict | None = None, write=False, method="POST"):
    C.require(principal, SCOPE)
    body = {k: v for k, v in (body or {}).items() if v is not None}
    if path == "/commission/open":
        rev, phase_c = TR.store_of(body.get("store")), is_phase_c(body.get("commission"))
        if body.pop("store", None) and not (rev and phase_c):
            raise C.GatewayError('store="corpus:<full commit>" opens a Phase C commission (C001, CT-01) on that revision; '
                                 "leave it out for any other")
        if phase_c:
            if rev is None:
                raise Unrouted('a Phase C commission (C001, CT-01) opens on a revision of the corpus: '
                               'commission_open(…, store="corpus:<full commit>"); nothing was written')
            return await _open_on_corpus(principal, body, rev)
    if write:
        body["principal"] = principal.name
        body["owner"] = principal.is_owner          # asserted by the gateway; callers can't set it
        body["commissioner"] = commissioner(principal, body.get("participant_id"))
        body.setdefault("request_id", f"{path.strip('/').replace('/', '.')}-{uuid.uuid4().hex[:20]}")
    code, res = await _request(method, path, body)
    if code != 200:
        raise (C.NotFound if code == 404 else C.GatewayError)(f"the commission registry refused ({code}): {res.get('error')}")
    res.pop("ok", None)
    cid = body.get("commission")
    if is_phase_c(cid) and TR.store_of(name := _registry().get(canonical(cid))):
        res["store"] = name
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
CID_RE = re.compile(r"^(?:B(\d{1,2})-([AB])-?(\d{2,3})|(CE|CT|RR)-?(\d{2,3})|([ABC])(\d{3}))$")   # as the registry


def is_commission_number(v) -> bool:
    return isinstance(v, str) and bool(CID_RE.match(v))


def canonical(v: str) -> str:
    m = CID_RE.match(v)
    if m.group(6):
        return f"{m.group(6)}{m.group(7)}"
    return f"{m.group(4)}-{m.group(5)}" if m.group(4) else f"B{m.group(1)}-{m.group(2)}{m.group(3)}"


async def member(principal: C.Principal, commission, participant_id) -> dict:
    """The binding of a call that reads a commission's own work: the participant was issued in it, and it is open, or
    stopped while that specialist was at work: it was issued, or made a call, within the day before. It has a day to
    finish; the lead does not go on. A closed one's work is read by none. The refusal names neither the participants nor
    anything else of the commission. `revisions`: the commits it was given to read."""
    if not participant_id:
        raise Unbound(f"participant_id: needed to read the work of {commission} (lead, or the id its lead issued you)")
    code, res = await _request("POST", "/commission/check", {"commission": commission, "participant_id": participant_id,
                                                             "op": "read_own", "principal": principal.name, "owner": principal.is_owner})
    if code != 200:
        raise Unbound(f"refused under commission {commission!s:.40}: {res.get('error')}")
    if res.get("state") not in ("open", "stopped"):
        raise Unbound(f"commission {commission} is {res.get('state')}: its workspaces, draws and revisions are not read")
    if stopped := res.get("stopped_at"):
        since = (datetime.strptime(stopped, "%Y-%m-%dT%H:%M:%SZ") - timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
        if (res.get("issued_at") or "") < since and participant_id not in await asyncio.to_thread(
                U.last_calls, commission=canonical(commission), since=since, until=stopped):
            raise Unbound(f"commission {commission} is stopped, and {participant_id} was not at work when it was")
    return res


async def known(principal: C.Principal, commission=None, participant=None) -> bool:
    """Whether this call gave a participant id issued in the commission it names, and may read its work (`member`): only
    then is it shown others'."""
    if C.ENGINEERING.get():
        return True
    commission, participant = commission or (C.CALL.get() or (None, None, None))[2], participant or C.CALL_PARTICIPANT.get()
    if not is_commission_number(commission) or not participant:
        return False
    try:
        await member(principal, canonical(commission), participant)
        return True
    except C.GatewayError:
        return False


def nameless(v):
    """An answer without participant ids."""
    if isinstance(v, dict):
        return {k: nameless(x) for k, x in v.items() if k not in ("participant_id", "participants", "sealed_by", "assigned_participant")}
    return [nameless(x) for x in v] if isinstance(v, list) else v


async def bind(principal: C.Principal, commission, participant_id, op: str, context: str | None = None) -> dict:
    """A bank, library or workspace write names an open commission and a participant issued in it. The registry
    decides; this needs no `memory` scope (a banker's token may have only `bank`). Fails closed: if the registry can't be
    reached, nothing is written. A stopped commission refuses its lead (participant `lead`); running specialists finish.
    Returns the binding with the canonical commission number (B3-A-14 -> B3-A14). Exploratory writes may leave both out:
    the registry then returns an informal binding (commission None, role `informal`), and provenance is the connection
    itself."""
    if is_commission_number(commission) and canonical(commission).startswith("CT-") and (
            op.startswith("library_") or (op.startswith("bank_") and op not in TRIAL_BANK_OPS)):
        raise Unbound(f"refused under trial commission {canonical(commission)}: a trial of the C route never writes the "
                      f"real bank or library ({op}); bank_find and bank_open (reading cases for reference) are allowed")
    code, res = await _request("POST", "/commission/check", {"commission": commission,
                                                             "participant_id": participant_id, "op": op,
                                                             "context": context, "principal": principal.name,
                                                             "owner": principal.is_owner})
    if code != 200:
        where = f" under commission {commission!s:.40} / {participant_id!s:.40}" if commission else ""
        raise Unbound(f"refused{where}: {res.get('error')}")
    res.pop("ok", None)
    return res
