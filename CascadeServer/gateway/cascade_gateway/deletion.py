"""Deleting a commission: what depends on it, what goes with it, and the call that does it.

The registry deletes (research service, /commission/delete) and refuses while anything depends on the commission. It sees
its own records; what the bank, the Library and this gateway hold is found here, for the preview and again for the deletion,
and given to it with the call. A store that cannot be asked, or a record that cannot be read, stops the deletion.

What goes with a commission is what the gateway keeps about it alone: the revision a Phase C commission is pinned to, and
what its participants were issued for (opening leads) and which related results each was told of (pointofuse). They are removed after the registry has deleted it, and repeating the
call removes any that an interruption left. Logs of calls and jobs (lab_usage) are a record of what the server did, not of
the commission, and stay; so do the registry's Git history and the sealed backups.
"""
from __future__ import annotations

import asyncio, json, subprocess

from . import core as C, leads as LE, library as L, pointofuse as PU, research as R, trials as TR

# The gateway's records of work: each file whose JSON names a commission, at any depth
RECORDS = (("workspace", "workspaces", "*.json"), ("workspace handed on or retired", "handed-on", "*/*/workspace.json"),
           ("workspace handed on or retired", "test-history", "*/*/workspace.json"), ("published commit", "published", "*.json"),
           ("release receipt", "release-receipts", "**/*.json"), ("release receipt", "release-receipts", "*.jsonl"),
           ("question", "questions", "Q-*.json"), ("comparison", "questions", "*.jsonl"))
RETAINED = ("The registry's Git history and the sealed backups made before this still hold what was committed, and the usage and job "
            "logs still count its calls. None of them is a commission: no tool lists it, binds to it or reopens it. Restoring a backup "
            "made before the deletion brings the commission back as it was then, and it is deleted again after the restore.")


def _same(v, cid):
    return R.is_commission_number(v) and R.canonical(v) == cid


def _named(v, cid):
    """Whether a record names the commission as one it belongs to."""
    if isinstance(v, dict):
        return any(_same(x, cid) if k in ("commission", "workspace_commission") else _named(x, cid) for k, x in v.items())
    return isinstance(v, list) and any(_named(x, cid) for x in v)


def _kept(cid):
    out = []
    for kind, folder, pattern in RECORDS:
        for f in sorted((C.STATE / folder).glob(pattern)):
            try:
                text = f.read_text(encoding="utf-8")
                rows = [json.loads(x) for x in (text.splitlines() if f.suffix == ".jsonl" else [text]) if x.strip()]
            except (OSError, ValueError):
                out.append({"kind": f"{kind} record that cannot be read", "id": str(f.relative_to(C.STATE))})
                continue
            if _named(rows, cid):
                out.append({"kind": kind, "id": f.parent.parent.name if f.name == "workspace.json" else f.stem})
    return out


def _jobs(cid):
    """Its jobs, those a gateway before this one started and that still run included."""
    return [t.id for t in (*C.ADMISSION.running.values(), *C.ADMISSION.waiting) if _same(t.commission, cid)] + [
        j["job"] for j in C.ADMISSION.before if _same(j.get("commission"), cid)
        and subprocess.run([*C.UNIT_ACTIVE, f"cascade-job-{j['job']}.service"], capture_output=True).returncode == 0]


async def dependents(principal, cid) -> list[dict]:
    """What depends on the commission outside the registry: [{kind, id}]."""
    try:
        code, bank = await C.bank_request("POST", "/of-commission", {"commission": cid})
    except (OSError, asyncio.TimeoutError, ValueError, IndexError):
        code, bank = 503, {}
    if code != 200:
        raise C.GatewayError(f"the case bank could not say what it holds of {cid} ({code}): nothing was deleted")
    code, lib = await L.request("POST", "/of-commission", {"commission": cid, "_caller": L.caller(principal)})
    if code != 200:
        raise C.GatewayError(f"the Library could not say what it holds of {cid} ({code}): nothing was deleted")
    out = [{"kind": f"bank {r['event']}", "id": r["id"]} for r in bank["records"]]
    if bank["count"] > len(out):
        out.append({"kind": "bank records", "id": f"{bank['count'] - len(out)} more"})
    return [*out, *({"kind": "library source", "id": x} for x in lib["sources"]),
            *({"kind": "running or waiting job", "id": x} for x in await asyncio.to_thread(_jobs, cid)),
            *await asyncio.to_thread(_kept, cid)]


def _json(path):
    try:
        return json.loads(path.read_text())
    except FileNotFoundError:
        return {}


def _with_it(cid, remove=False) -> list[str]:
    """What the gateway keeps about the commission alone; removed when asked."""
    out = []
    for f in sorted(LE.ROOT.glob(f"{cid}--*.json")):
        out.append(f"opening leads of {f.stem.partition('--')[2]}")
        if remove:
            f.unlink(missing_ok=True)
    for f in sorted((PU.ROOT / "told").glob("*--*.json")):             # named by the number as each call wrote it
        com, _, who = f.stem.partition("--")
        if _same(com, cid):
            out.append(f"the related results {who.rpartition('-')[0]} was told of")
            if remove:
                f.unlink(missing_ok=True)
    if cid in (reg := _json(R.REGISTRY)):
        out.append(f"its corpus revision ({reg.pop(cid)})")
        if remove:
            C.atomic_json(R.REGISTRY, reg)
    pins = _json(TR.PINS)
    if any(cid in row["commissions"] for row in pins.values()):
        out.append("its request for that revision's edition")
        if remove:
            kept = {rev: {**row, "commissions": [x for x in row["commissions"] if x != cid]} for rev, row in pins.items()}
            C.atomic_json(TR.PINS, {rev: row for rev, row in kept.items() if row["commissions"]})
    return out


ONE = asyncio.Lock()                                     # one deletion at a time: C.DELETIONS says what this one is doing


async def _ask(principal, cid, digest):
    """Look for what depends on the commission and put the call to the registry. A deletion is in C.DELETIONS before it
    looks, so that a workspace registered after that is undone (C.still_registered). It stays marked as under way while the
    registry has not said how it ended, which repeating the deletion settles."""
    under_way = False
    try:
        if digest is not None:
            C.DELETIONS[cid] = True
        needs = await dependents(principal, cid)
        under_way = True
        code, res = await R._request("POST", "/commission/delete", {
            "commission": cid, "digest": digest, "elsewhere": needs, "principal": principal.name, "owner": True})
        under_way = code >= 500
        return code, res
    finally:
        if digest is not None and not under_way:
            C.DELETIONS[cid] = False


async def delete(principal: C.Principal, commission: str, digest: str | None = None) -> dict:
    """The preview, or with its digest the deletion. The caller has checked what the connection may do."""
    if not R.is_commission_number(commission):
        raise C.GatewayError(f"commission: a commission number such as CE-49 (got {commission!r:.60})")
    cid = R.canonical(commission)
    async with ONE:
        code, res = await _ask(principal, cid, digest)
    if code == 404:
        left = (await R._request("POST", "/commission/status", {"commission": cid}))[0] == 404 and _with_it(cid, remove=bool(digest))
        if left and digest:
            return {"commission": cid, "deleted": True, "removed_with_it": left, "note": "the registry had already deleted it; this removed what was left"}
        raise C.NotFound(f"the commission registry refused ({code}): {res.get('error')}"
                         + (f". What the gateway kept of it is still here ({', '.join(left)}): repeat the deletion with its digest" if left else ""))
    if code != 200:
        raise C.GatewayError(f"the commission registry refused ({code}): {res.get('error')}")
    res.pop("ok", None)
    if digest is None:
        return {**res, "goes_with_it": _with_it(cid), "retained": RETAINED,
                "next": f'ops_commission_delete("{cid}", digest="{res["digest"]}") deletes it' if res["deletable"] else "nothing was changed"}
    return {**res, "removed_with_it": _with_it(cid, remove=True), "retained": RETAINED}
