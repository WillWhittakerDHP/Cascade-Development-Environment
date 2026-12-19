"""Cascade Lab gateway: authenticated MCP (Streamable HTTP at /mcp) and REST (/api/v1/…) over the same operations.

Run: uvicorn cascade_gateway.app:app --host 127.0.0.1 --port 8471   (Caddy terminates TLS in front of it)
Every request must carry `Authorization: Bearer <token>` except GET /healthz, OAuth, and the lesson site's
/_lesson/ reader routes (invite cookie; see lessons.py). Tokens carry scopes:
research (workspaces, Lean, Lab, Beam, publishing), bank (case-bank draws), admin.
"""
from __future__ import annotations

import asyncio, contextlib, contextvars, hashlib, inspect as pyinspect, json, os, re, time, uuid
from typing import Any

from starlette.applications import Starlette
from starlette.requests import Request
from starlette.responses import JSONResponse
from starlette.routing import Mount, Route

from mcp.server.mcpserver import MCPServer
from mcp.server.transport_security import TransportSecuritySettings

from mcp.types import ToolAnnotations

from . import atlas as AT, checks, core as C, inspect as I, lessons as LS, library as L, oauth as O, ops as OPS, release as RL, research as R
from . import candidates as CA, consolidation as CO, expindex as EX, maintained as MT, usage as U

RO = ToolAnnotations(read_only_hint=True, destructive_hint=False, open_world_hint=False)

PRINCIPAL: contextvars.ContextVar[C.Principal | None] = contextvars.ContextVar("principal", default=None)
HOSTNAME = os.environ.get("CASCADE_HOSTNAME", "")


def me() -> C.Principal:
    p = PRINCIPAL.get()
    if p is None:
        raise C.Forbidden("unauthenticated")
    return p


def lab_label(ws=None):
    return {"workspace": ws} if ws else {}


# ============================================================ operations (shared by MCP and REST)

def tool_scope(name: str) -> str:
    """The permission a tool needs (as its operation checks it), for the capability report."""
    for prefix, scope in (("release_publish", "release"), ("bank_", "bank"), ("retrieve_draw", "bank"), ("inspect_sampling", "bank"),
                          ("research_", "memory"), ("commission_", "memory"), ("participant_", "memory"),
                          ("handoff_", "memory"), ("return_", "memory"), ("library_", "library"), ("lesson_", "lessons"), ("ops_", "ops"),
                          ("source_", "source"), ("fetch", "inspect"), ("lab_status", "any"), ("lab_usage", "any"), ("atlas_info", "any"),
                          ("atlas_accept", "lean"),
                          ("lab", "experiment"), ("python_script", "experiment"), ("experiment_", "experiment"),
                          ("job_cancel", "lean"), ("search", "inspect"), ("inspect_definition", "inspect"),
                          ("trace_", "inspect"), ("compare_", "inspect"), ("find_related", "inspect"),
                          ("get_active", "inspect"), ("sweep_candidates", "inspect"), ("sweep_mark", "memory")):
        if name.startswith(prefix):
            return scope
    return "lean"


def deployed_commit():
    try:
        return (C.Path(__file__).resolve().parent.parent / "COMMIT").read_text().strip()[:40] or None
    except OSError:
        return None


def capabilities(my_tools: list[str] | None = None) -> dict:
    """What this server offers and what this connection may use. MCP clients cache the tool list (ChatGPT freezes it
    until the connector is refreshed), so a deploy doesn't reach a client by itself: compare your own tool list."""
    import hashlib
    p = me()
    names = sorted(t.name for t in mcp._tool_manager.list_tools())
    need = {n: tool_scope(n) for n in names}
    lacking = sorted(n for n, sc in need.items() if sc != "any" and not C.has(p, sc))
    missing = {sc: [n for n in lacking if need[n] == sc] for sc in sorted({need[n] for n in lacking})}
    if "inspect_experimental" in names and not C.has(p, "source"):
        missing.setdefault("source", []).append("inspect_experimental")
    out = {"server_commit": deployed_commit(), "tools": len(names),
           "tools_digest": hashlib.sha256("\n".join(names).encode()).hexdigest()[:12],
           "needs_permissions_you_lack": missing,
           "how_to_refresh": {"ChatGPT": "Settings → Apps & Connectors → Cascade Lab → Refresh (the tool list is frozen "
                                         "until refreshed); start a new chat afterwards",
                              "Claude": "start a new session (tools are listed at session start). Reconnecting the "
                                        "connector replaces its grant for every chat on the account: a connection "
                                        "with ops keeps it only if the new code is from `cascade-admin connect-code "
                                        "--ops`",
                              "missing permissions": "reconnect, ticking the permissions on the approval page (ops "
                                                     "comes only from a `connect-code --ops` code)"}}
    if my_tools is not None:
        mine, params = parse_my_tools(my_tools)
        out["missing_from_your_client"] = sorted(set(names) - set(mine))
        out["unknown_to_server"] = sorted(set(mine) - set(names))  # renamed or removed since your client listed them
        # Parameters (CE-21 L0): a client that refreshed its tool names can still hold an older parameter schema (a
        # parameter added to an existing tool changes no name, so neither the names nor `tools_digest` show it). Only
        # the client knows what it holds, so the comparison needs the client to say: entries written name(p1, p2).
        server_params = {t.name: sorted((t.parameters or {}).get("properties", {})) for t in mcp._tool_manager.list_tools()}
        stale = {}
        for n, ps in params.items():
            if n in server_params:
                gap = {"missing_from_your_client": sorted(set(server_params[n]) - set(ps)),
                       "unknown_to_server": sorted(set(ps) - set(server_params[n]))}
                if gap["missing_from_your_client"] or gap["unknown_to_server"]:
                    stale[n] = gap
        out["stale_parameters"] = stale
        out["current"] = not out["missing_from_your_client"] and not stale
        out["compared"] = (f"tool names, and the parameter names of {len(params)} tool(s) you listed with parameters"
                           if params else
                           "tool names only: list a tool as name(param, ...) to compare its parameters too (a tool "
                           "can gain a parameter without changing its name)")
        if stale:
            out["stale_parameters_note"] = ("your client holds an older parameter list for these tools; refresh it "
                                            "(how_to_refresh) before relying on the parameters it lacks")
    else:
        out["names"] = names
        out["check"] = ("pass my_tools (the Cascade tool names your client lists; write a tool as name(param, ...) to "
                        "compare its parameters too) to compare, or compare `tools` and `tools_digest` (names only) "
                        "with your own list")
    return out


MY_TOOL_RE = re.compile(r"^\s*(?:mcp__[A-Za-z0-9_\-]+__)?([a-z][a-z0-9_]*)\s*(?:\((.*)\))?\s*$", re.S)


def parse_my_tools(my_tools):
    """A client's own tool list as it reported it: names (with or without an mcp__<server>__ prefix), each optionally
    followed by its parameter names, e.g. "find_related_mathlib_results(build, query, limit)". Returns (names,
    {name: [params]}) for the entries that listed parameters; "name()" lists none. Unreadable entries are kept as
    given, so they show up as unknown to the server."""
    names, params = [], {}
    for t in my_tools:
        if not isinstance(t, str):
            continue
        m = MY_TOOL_RE.match(t)
        if not m:
            names.append(t.rsplit("__", 1)[-1])
            continue
        names.append(m[1])
        if m[2] is not None:
            params[m[1]] = [p.strip().split(":")[0].strip() for p in m[2].split(",") if p.strip()]
    return names, params


def op_status(my_tools: list[str] | None = None):
    me()
    import shutil
    du = shutil.disk_usage(str(C.ROOT))
    load = os.getloadavg()
    mem = dict(line.split(":", 1) for line in open("/proc/meminfo").read().splitlines()[:3])
    return {"cascade": C.foundations_summary(), "workspaces": len([w for w in C.list_ws() if not w.get("retired_at")]),
            "disk_free_gb": round(du.free / 1e9, 1), "load": [round(x, 2) for x in load],
            "mem": {k: v.strip() for k, v in mem.items()}, "principal": me().name, "scopes": me().scopes,
            "structural_index": _structural_status(), "capabilities": capabilities(my_tools)}


def _structural_status():
    """The experimental index's worker and the latest sweep, in a few lines (never fails lab_status)."""
    try:
        run = CA.latest_run()
        out = {"experimental": EX.status(), "sweep": CA.summary(run) if run else None}
        if (cons := CO.status()) is not None:      # the consolidation index of the checkout, when it has one
            out["consolidation"] = cons
        return out
    except Exception as e:  # noqa: BLE001
        return {"error": f"{type(e).__name__}: {e}"[:300]}


# Design #79, step 3: every bank, research, library and workspace write names an open commission and a participant
# issued in it. R.bind asks the research memory (where commissions live) and returns the canonical commission number.

async def bound(commission, participant_id, op):
    return await R.bind(me(), commission, participant_id, op)


async def op_ws_create(workspace: str, commission: str | None = None, participant_id: str | None = None, base: str = "main",
                       branch: str | None = None, release: str | None = None, build: str | None = None,
                       purpose: str = ""):
    b = await bound(commission, participant_id, "workspace_create")
    return C.stamp_currency(workspace, C.create_ws(me(), workspace, base=base, branch=branch, release=release,
                                                   build=build, purpose=purpose, bound=b))


async def op_ws_retire(workspace: str, commission: str | None = None, participant_id: str | None = None):
    b = await bound(commission, participant_id, "workspace_retire")
    return C.retire_ws(me(), workspace, bound=b)


async def op_file_write(workspace: str, path: str, content: str, commission: str | None = None, participant_id: str | None = None):
    C.require(me(), "lean")
    await bound(commission, participant_id, "file_write")
    return C.stamp_currency(workspace, C.write_file(workspace, path, content))


async def op_file_edit(workspace: str, path: str, edits: list[dict], commission: str | None = None,
                       participant_id: str | None = None):
    C.require(me(), "lean")
    await bound(commission, participant_id, "file_edit")
    if not isinstance(edits, list) or not 1 <= len(edits) <= 64:
        raise C.GatewayError("edits: 1-64 {old_text, new_text} replacements")
    text = C.read_file(workspace, path)
    for i, e in enumerate(edits):
        old, new = (e.get("old_text"), e.get("new_text")) if isinstance(e, dict) else (None, None)
        if not isinstance(old, str) or not old or not isinstance(new, str):
            raise C.GatewayError(f"edit {i + 1}: needs old_text (non-empty) and new_text")
        n = text.count(old)
        if n != 1:
            raise C.GatewayError(f"edit {i + 1}: old_text occurs {n} times; it must occur exactly once (nothing written)")
        text = text.replace(old, new, 1)
    return C.stamp_currency(workspace, dict(C.write_file(workspace, path, text), edits=len(edits)))


async def op_publish(workspace: str, message: str, commission: str, participant_id: str, push: bool = True):
    b = await bound(commission, participant_id, "workspace_publish")
    res = C.publish(me(), workspace, message, push, bound=b)
    EX.kick()          # the experimental structural index picks up the published Lean on its next pass, now
    return res


async def op_sync(workspace: str, commission: str | None = None, participant_id: str | None = None):
    await bound(commission, participant_id, "workspace_sync")
    return C.sync_from_remote(me(), workspace)


async def op_lean_check(workspace: str, files: list[str], connected: bool = False,
                        poll: bool = False, check_id: str | None = None):
    C.require(me(), "lean")
    if not isinstance(files, list) or not 1 <= len(files) <= 64 or not all(isinstance(f, str) for f in files):
        raise C.GatewayError("give 1-64 workspace .lean paths")

    async def elaborate(ticket=None):
        rec, out, err = await C.run_job(workspace, "elab", ["build" if connected else "check", *files], ticket=ticket)
        return C.stamp_currency(workspace, {"job": rec, "report": C.parse_json_tail(out) or {"raw_stdout": out[-4000:]},
                                            "stderr_tail": err[-2000:]})

    if poll or check_id is not None:
        h = hashlib.sha256()
        for f in files:   # the listed files' current source; a changed file never gets the earlier run's result
            try:
                h.update(f.encode() + b"\0" + C.read_file(workspace, f).encode() + b"\0")
            except (C.GatewayError, OSError):
                h.update(f.encode() + b"\0<unreadable>\0")
        # local imports and importers: every other workspace Lean file's size and modification time
        h.update(C.lean_tree_stamp(workspace).encode())
        return await checks.RUNS.poll(me().name, workspace, files, connected, check_id, elaborate,
                                      digest=h.hexdigest())
    return await elaborate()


async def op_lean_verify(workspace: str, files: list[str], paranoid: bool = False):
    C.require(me(), "lean")
    if not isinstance(files, list) or not 1 <= len(files) <= 32 or not all(isinstance(f, str) for f in files):
        raise C.GatewayError("give 1-32 workspace .lean paths")
    rec, out, err = await C.run_job(workspace, "elab", ["verify", *(["--paranoid"] if paranoid else []), *files],
                                    timeout=3600)
    return C.stamp_currency(workspace, {"job": rec, "report": C.parse_json_tail(out) or {"raw_stdout": out[-4000:]},
                                        "stderr_tail": err[-2000:]})


async def op_lean_snippet(workspace: str, code: str):
    C.require(me(), "lean")
    rec, out, err = await C.run_job(workspace, "elab", ["snippet"], stdin=code, timeout=900)
    return C.stamp_currency(workspace, {"job": rec, "report": C.parse_json_tail(out) or {"raw_stdout": out[-4000:]},
                                        "stderr_tail": err[-2000:]})


async def op_lab(workspace: str, args: list[str], timeout: int = 1800):
    C.require(me(), "experiment")
    rec, out, err = await C.run_job(workspace, "lab", list(args), timeout=min(timeout, 3600))
    return C.stamp_currency(workspace, {"job": rec, "stdout": out[-60000:], "stderr_tail": err[-4000:]})


async def op_python(workspace: str, script: str, args: list[str] | None = None, timeout: int = 1800):
    C.require(me(), "experiment")
    rec, out, err = await C.run_job(workspace, "python", [script, *(args or [])], timeout=min(timeout, 3600))
    return {"job": rec, "stdout": out[-60000:], "stderr_tail": err[-4000:]}


async def op_lake(workspace: str, args: list[str], timeout: int = 3600):
    C.require(me(), "lean")
    if not args or args[0] not in ("build", "env", "query", "lean", "check-build", "print-paths", "check"):
        raise C.GatewayError("lake subcommands: build, env, query, lean, check-build, check")
    if args[0] == "check" and list(args) != ["check"]:
        # The standard check only: --paranoid needs more memory than a job has (ops_native_check runs the kernels one
        # at a time), --inadvisably-no-sandbox drops Lake's own sandbox, --from-export checks a file, not the project.
        raise C.GatewayError("lake check takes no options here (standard check: Lean's kernel and the axiom audit "
                             "over the workspace's project; the per-kernel check is ops_native_check)")
    if args[0] == "check" and (C.get_ws(workspace).get("kind") or "research") != "release":
        # #185: the whole-project check peaked at 5,990 MiB of a research job's 6 GiB and grows with every Book. Each
        # build is already checked by Lake at deploy step 50 (identity.json), and ops_native_check runs every kernel.
        raise C.GatewayError("lake check runs only in release workspaces: each build was Lake-checked when it was "
                             "installed (deploy step 50). For your own files use lean_verify (fresh "
                             "elaboration, the admission audit and an independent kernel replay, with a receipt)")
    rec, out, err = await C.run_job(workspace, "lake", list(args), timeout=min(timeout, 3600))
    return C.stamp_currency(workspace, {"job": rec, "stdout": out[-60000:], "stderr_tail": err[-8000:]})


async def op_beam(workspace: str, tool: str, arguments: dict | None = None):
    C.require(me(), "lean")
    s = C.BEAM.get(workspace)
    return C.stamp_currency(workspace, {"workspace": workspace, "tool": tool,
                                        "result": await s.call(tool, arguments or {})})


async def op_beam_tools(workspace: str):
    C.require(me(), "lean")
    s = C.BEAM.get(workspace)
    if s.tools is None:
        await s.call("beam_version", {})
    return {"tools": [{"name": t["name"], "description": (t.get("description") or "")[:400],
                       "arguments": list((t.get("inputSchema") or {}).get("properties", {}))} for t in s.tools]}


async def op_bank_draw(families: int, commission: str, participant_id: str, purpose: str,
                       request_id: str | None = None, role: str = "investigator", kind: str = "evaluation",
                       claim: str | None = None, questions: list[str] | None = None,
                       allow_exploratory_discovery: bool = False, seal_id: str | None = None,
                       claim_record: str | None = None, casebook: str | None = None, setting: str | None = None):
    C.require(me(), "bank")
    b = await bound(commission, participant_id, "bank_draw")
    body = {"request_id": request_id or f"draw-{_rid_name(16)}-{uuid.uuid4().hex[:16]}", "families": families,
            "commission": b["commission"], "participant_id": b["participant_id"], "purpose": purpose, "role": role,
            "kind": kind, "allow_exploratory_discovery": allow_exploratory_discovery}
    if not b.get("line"):       # 1.17.0: earlier draws are excluded only within this line of work; fail closed
        raise C.GatewayError("the research memory did not return this commission's line of work; the draw is "
                             "refused rather than scoped to the commission alone (deploy the research service)")
    body["commission_line"] = b["line"]
    if b["commission"].startswith("RR-"):
        if role in ("critic", "reviewer") and b["role"] != role:
            raise R.Unbound("the recovery critic or reviewer uses its issued participant")
        if b["role"] in ("critic", "reviewer"):
            body["role"] = b["role"]
        if kind == "evaluation" and not (claim or seal_id):
            raise C.GatewayError("name the recovery claim being evaluated, or its sealed claim id")
        body["principal"] = me().name
        if claim_record:
            body["claim_record"] = claim_record
    elif claim_record:                       # 1.13.0: any draw may name the record its claim is about
        body["claim_record"] = claim_record
    if claim:
        body["claim"] = claim
    if seal_id:
        body["seal_id"] = seal_id
    if questions:
        body["questions"] = questions
    if casebook:
        body["casebook"] = casebook
    if setting:
        body["setting"] = setting
    code, res = await C.bank_request("POST", "/draw", body)
    if code != 200:
        raise C.GatewayError(f"bank refused ({code}): {res.get('error')}")
    res["request_id_to_retry_with"] = body["request_id"]
    return res


async def bank_call(path, body):
    C.require(me(), "bank")
    code, res = await C.bank_request("POST", path, body)
    if code != 200:
        raise C.GatewayError(f"bank refused ({code}): {res.get('error')}")
    return res


def rid(request_id, op):
    return request_id or f"{op}-{_rid_name(12)}-{uuid.uuid4().hex[:16]}"


def _rid_name(n):
    # connection names (e.g. an OAuth client called "Claude Code") may hold characters request IDs refuse
    return re.sub(r"[^A-Za-z0-9._-]+", "-", me().name)[:n].strip("-") or "client"


async def bank_bound(commission, participant_id, op):
    C.require(me(), "bank")           # scope first: a token without `bank` learns nothing about commissions here
    return await bound(commission, participant_id, op)


def conversation_label():
    """The bank's labels for an informal opening: the authenticated connection, under the label `conversation`."""
    return "conversation", (re.sub(r"[^A-Za-z0-9 ._:/-]+", "-", me().name).strip("-")[:80] or "client")


INFORMAL_READING = ("history only: read outside a commission, it excludes the family from no draw (CascadeLab "
                    "1.2.1: telling a person about a case does not make it unusable)")


async def same_commission(b, request_id, what):
    """A draw's later steps (answers, unsealing, amendment, closing) belong to the commission that drew it. Draws
    made before commission binding carry a free-text commission and are not checked."""
    code, res = await C.bank_request("POST", "/provenance", {"batch": request_id})
    if code != 200:
        return
    drawn = next((e.get("commission") for e in res.get("events", []) if e.get("commission")), None)
    if drawn and R.is_commission_number(drawn) and R.canonical(drawn) != b["commission"]:
        raise R.Unbound(f"{what}: draw {request_id} belongs to commission {drawn}, not {b['commission']}")


def labels(b):
    """(commission, participant) as the bank records them: the binding's, or the conversation labels."""
    return (b["commission"], b["participant_id"]) if b["commission"] else conversation_label()


async def op_bank_add(case: dict | None = None, commission: str | None = None, participant_id: str | None = None,
                      request_id: str | None = None, casebooks: list | dict | None = None,
                      developed_for: str | None = None, claim_record: str | None = None):
    if not case:
        return await bank_call("/brief", {})
    b = await bank_bound(commission, participant_id, "bank_add")
    r = rid(request_id, "add")
    com, part = labels(b)
    body = {"request_id": r, "case": case, "participant_id": part, "commission": com}
    body.update({k: v for k, v in (("casebooks", casebooks), ("developed_for", developed_for),
                                   ("claim_record", claim_record)) if v})
    return dict(await bank_call("/add", body), request_id_to_retry_with=r, commission=b["commission"])


async def op_bank_open(case_id: str, reason: str, commission: str | None = None, participant_id: str | None = None,
                       purpose: str | None = None, request_id: str | None = None):
    b = await bank_bound(commission, participant_id, "bank_open")
    r = rid(request_id, "open")
    com, part = labels(b)
    res = dict(await bank_call("/open", {"request_id": r, "case_id": case_id, "reason": reason, "participant_id":
                                         part, "commission": com, "purpose": purpose}), request_id_to_retry_with=r)
    if not b["commission"]:
        res["excluded_from"] = INFORMAL_READING
    return res


async def op_bank_note(case_id: str, commission: str | None = None, participant_id: str | None = None,
                       purpose: str | None = None, reference: str | None = None, request_id: str | None = None):
    if not purpose:
        raise C.GatewayError("purpose: required (where the case was seen, and why it matters)")
    b = await bank_bound(commission, participant_id, "bank_note")
    com, part = labels(b)
    return await bank_call("/note", {"request_id": rid(request_id, "note"), "case_id": case_id, "commission": com,
                                     "purpose": purpose, "participant_id": part, "reference": reference})


async def op_bank_flag(case_id: str, text: str, commission: str | None = None, participant_id: str | None = None,
                       request_id: str | None = None):
    b = await bank_bound(commission, participant_id, "bank_flag")
    return dict(await bank_call("/flag", {"request_id": rid(request_id, "flag"), "case_id": case_id, "text": text,
                                          "participant_id": labels(b)[1]}), commission=b["commission"])


async def op_bank_retire(case_id: str, reason: str, commission: str, participant_id: str,
                         request_id: str | None = None):
    b = await bank_bound(commission, participant_id, "bank_retire")
    return dict(await bank_call("/retire", {"request_id": rid(request_id, "retire"), "case_id": case_id,
                                            "reason": reason, "participant_id": b["participant_id"]}),
                commission=b["commission"])


async def op_bank_exposure(ids: list[str] | None = None):
    return await bank_call("/exposure", {"ids": ids or []})


async def op_bank_status():
    C.require(me(), "bank")
    code, res = await C.bank_request("GET", "/status")
    return res


async def op_bank_close(batch: str, outcome: str, commission: str, participant_id: str, note: str = ""):
    b = await bank_bound(commission, participant_id, "bank_close")
    await same_commission(b, batch, "bank_close")
    code, res = await C.bank_request("POST", "/close", {"batch": batch, "outcome": outcome,
                                                         "participant_id": b["participant_id"], "note": note})
    return res


# CascadeLab 1.2.0: sealed claims and the reference shelf (permission: bank, like every bank operation)

async def op_bank_seal(commission: str, claim: str, sealed_by: str, request_id: str | None = None):
    b = await bank_bound(commission, sealed_by, "bank_seal")
    r = rid(request_id, "seal")
    return dict(await bank_call("/seal", {"request_id": r, "commission": b["commission"], "claim": claim,
                                          "sealed_by": b["participant_id"]}), request_id_to_retry_with=r)


async def op_bank_answers(request_id: str, answers, commission: str, participant_id: str):
    b = await bank_bound(commission, participant_id, "bank_answers")
    await same_commission(b, request_id, "bank_answers")
    return await bank_call("/answers", {"request_id": request_id, "answers": answers,
                                        "participant_id": b["participant_id"]})


async def op_bank_unseal(seal_id: str, request_id: str, commission: str, participant_id: str):
    b = await bank_bound(commission, participant_id, "bank_unseal")
    await same_commission(b, request_id, "bank_unseal")
    return await bank_call("/unseal", {"seal_id": seal_id, "request_id": request_id,
                                       "participant_id": b["participant_id"]})


async def op_bank_amend(request_id: str, note: str, commission: str, participant_id: str):
    b = await bank_bound(commission, participant_id, "bank_amend")
    await same_commission(b, request_id, "bank_amend")
    return await bank_call("/amend", {"request_id": request_id, "note": note, "participant_id": b["participant_id"]})


async def op_bank_find(topic: str | None = None, commission: str | None = None, participant_id: str | None = None,
                       purpose: str | None = None, limit: int = 10, casebook: str | None = None, read: bool = False,
                       request_id: str | None = None, survey: str | None = None, offset: int = 0,
                       remaining: bool = False, variants: bool = False):
    if not purpose:
        raise C.GatewayError("purpose: required (why you are looking, in a line)")
    b = await bank_bound(commission, participant_id, "bank_find")
    com, part = labels(b)
    body = {"topic": topic, "commission": com, "participant_id": part, "purpose": purpose, "limit": limit}
    if casebook or read or survey or offset or remaining or variants or not (topic or "").strip():
        body.update(casebook=casebook, read=bool(read), request_id=rid(request_id, "read"), offset=offset,
                    remaining=bool(remaining), variants=bool(variants), random=not (topic or "").strip(),
                    **({"survey": survey} if survey else {}))
    res = await bank_call("/find", body)
    if not b["commission"]:
        res["excluded_from"] = INFORMAL_READING
    return res


async def op_bank_catalogue(document: str | None = None, start_line: int = 1):
    if document is None:
        return await bank_call("/catalogue", {})
    return await bank_call("/catalogue", {"document": document, "start_line": start_line})


async def op_bank_survey(action: str, survey: str, casebook: str | None = None, commission: str | None = None,
                         participant_id: str | None = None):
    if action == "status":
        return await bank_call("/survey", {"action": "status", "survey": survey})
    b = await bank_bound(commission, participant_id, "bank_survey")
    com, part = labels(b)
    return await bank_call("/survey", {"action": action, "survey": survey, "commission": com, "participant_id": part,
                                       **({"casebook": casebook} if casebook else {})})


async def op_bank_casebook(action: str, casebook: str, commission: str | None = None,
                           participant_id: str | None = None, title: str | None = None,
                           description: str | None = None, sketches: list[str] | None = None,
                           members: list[dict] | None = None, families: list[str] | None = None,
                           reason: str | None = None, request_id: str | None = None, coverage: str | None = None,
                           expected_revision: str | None = None, merged_into: str | None = None):
    b = await bank_bound(commission, participant_id, "bank_casebook")
    com, part = labels(b)
    r = rid(request_id, "casebook")
    body = {"request_id": r, "action": action, "casebook": casebook, "commission": com, "participant_id": part}
    body.update({k: v for k, v in (("title", title), ("description", description), ("sketches", sketches),
                                   ("coverage", coverage), ("members", members), ("families", families),
                                   ("reason", reason), ("expected_revision", expected_revision),
                                   ("merged_into", merged_into)) if v is not None})
    return dict(await bank_call("/casebook", body), request_id_to_retry_with=r)


# ============================================================ MCP

def _set_call(name, args):
    """Who is calling, for job admission (core.ADMISSION orders research before engineering before tests)."""
    a = args if isinstance(args, dict) else {}
    p = PRINCIPAL.get()
    C.CALL.set((name, getattr(p, "name", None), a.get("commission") if isinstance(a.get("commission"), str) else None))
    C.CALL_PARTICIPANT.set(a.get("participant_id") if isinstance(a.get("participant_id"), str) else None)


class RecordedMCP(MCPServer):
    """MCPServer that records every tool call (usage.py) where it enters: one place for every tool."""

    async def call_tool(self, name, arguments, context=None):
        t0, outcome, err = time.time(), "ok", None
        _set_call(name, arguments)
        try:
            # Validate the original keys before SDK argument conversion can discard extra fields.
            if name in CARD_WRITES:
                R.check_card_fields(REST[name][0], arguments)
            res = await super().call_tool(name, arguments, context)
            if getattr(res, "is_error", False):
                outcome = "error"
            return res
        except asyncio.CancelledError:
            outcome = "cancelled"
            raise
        except Exception as e:  # noqa: BLE001 — recorded, then raised unchanged
            outcome, err = "error", str(e)
            raise
        finally:
            U.record("mcp", name, arguments, PRINCIPAL.get(), outcome, err, time.time() - t0)


mcp = RecordedMCP("cascade-lab", instructions=(
    "Cascade's persistent mathematical laboratory. Start with lab_status, then workspace_create (or "
    "workspace_list to resume). Edit with file_write, elaborate with lean_check, interact with Lean through "
    "beam (Lean Beam operations; list them with beam_tools); search and read mathematics with search_theorems, "
    "inspect_definition, trace_dependencies, compare_versions, source_read and find_related_mathlib_results "
    "(search_theorems match=\"statement\" or \"docstring\" searches Cascade's statements and docstrings, "
    "match=\"shape\" finds statements of the same form; "
    "trace_dependencies used_by and transitive=true show where a result is used and what it rests on, proofs "
    "included); to learn whether a definition or statement already exists under another name, in adopted or "
    "research Lean, and where its family of equivalents stands, run python_script with "
    "CascadeMemory/consolidation/existing.py ([\"name\", DECL] or [\"file\", PATH.lean]; read-only, lab_status "
    "says what its index covers), and after changing a definition or a file there, consolidate.py beside it "
    "([\"plan\", TARGET]; read-only: what stands and what would merge); "
    "run CascadeLab with lab, and use the living case bank: bank_catalogue (its casebooks: collections on measurement, "
    "inquiry and more, alongside the whole bank), bank_find (search, or read a few cases at random from a casebook, "
    "to think with), bank_open, bank_draw (independent families, from the whole bank or one casebook), bank_add "
    "(call empty for the authoring brief), bank_casebook, bank_note, bank_flag, bank_retire, bank_exposure, and for "
    "blind examination bank_seal, bank_answers, bank_unseal, bank_amend. The card atlas (every memory card on "
    "one map, at a private URL) and how to edit its page: atlas_info. Nothing is published "
    "until workspace_publish. Checks are fresh elaboration against a cached, source-bound foundation build. "
    "The research memory (what has been thought, found, challenged and wondered about): research_on (everything "
    "bearing on a concept), research_search, research_get, research_history, research_between (how two subjects connect), research_partners "
    "(unlinked cards beside one) and research_changes (how an area changed, commit by commit); contribute with research_record, "
    "research_relate, research_maintain, research_review, research_settle; research_schema gives the rules. Every result carries its "
    "Cascade version and whether it has been checked under the active release. Every call is recorded (lab_usage shows "
    "what the Lab is used for); inside a commission, pass commission and participant_id on reads as well as writes, so the "
    "use is attributed. Recording ideas and exploring need no "
    "commission; bank evidence, reviews, conclusions and publishing belong to one (each tool says which)."),
    version="1.0.0")


@mcp.tool(annotations=RO)
def lab_status(my_tools: list[str] | None = None) -> dict:
    """Server health, the active Cascade release and its builds, your token's scopes, and `capabilities`: the deployed
    commit, the server's tool count and digest, and the tools your permissions don't cover. Clients cache tool lists,
    so pass `my_tools` (the Cascade tool names your client lists) to learn whether your copy is current and which
    tools you are missing; write a tool as name(param, ...) with the parameters your client shows for it to learn
    whether its parameter list is current too (a tool can gain a parameter without changing its name). The result
    says how to refresh."""
    return op_status(my_tools)


@mcp.tool(annotations=RO)
def lab_usage(days: int = 7, since: str | None = None, until: str | None = None) -> dict:
    """What the Lab has been used for: every tool call through the gateway (recorded since CE-15) by tool,
    commission, participant (when the call supplied one; otherwise counted as unattributed), connection and class
    (research, engineering, test), with recent failures; Lab and Python jobs by instrument back to the start of the
    job log (commissions and workspace creators taken from the workspace's own record); and the advertised Lab
    instruments with no run in the period, overall and in research. Structural tools (search_theorems by match,
    compare_unfolded by depth, trace_dependencies, find_related_mathlib_results, research_between/partners/changes)
    are also counted by role and in a joint commission × class × role × tool × mode × outcome table; these are calls,
    polls and errors included, not uses. since/until: ISO times (UTC); default the last `days` days."""
    me()
    return U.report(since=since, until=until, days=days)


@mcp.tool()
async def workspace_create(workspace: str, commission: str | None = None, participant_id: str | None = None, base: str = "main",
                           branch: str | None = None, release: str | None = None, build: str | None = None,
                           purpose: str = "") -> dict:
    """Resume the persistent research workspace (normally cascade-research), or create it once.
    Check workspace_status before editing. Reuse preserves the working tree and original commission.
    The workspace is a checkout of `branch`, default lab/<workspace>, started from `base`,
    default main, on a Cascade build. The workspace id is 1–31 lowercase letters,
    digits or hyphens, starting with a letter or digit. base accepts a branch or exact Git commit (also
    exp:<full commit>); research/book-iii is frozen history. Default build: the active release's ordinary build. Ready immediately — Lean, Mathlib
    and the compiled foundation are shared, nothing is downloaded or recompiled. The workspace records the commission
    and participant that created it."""
    return await op_ws_create(workspace, commission, participant_id, base, branch, release, build, purpose)


@mcp.tool(annotations=RO)
def workspace_list(commission: str | None = None, name_prefix: str | None = None, current_build: bool | None = None,
                   limit: int = C.WS_LIST_LIMIT, offset: int = 0, full: bool = False) -> dict:
    """Workspaces, compact and a page at a time: name (`ws`), kind, branch, build (`foundation`), `current_build`,
    last use and commission; live ones first, most recently used first, then retired ones. To resume your own
    workspace, pass its name (or the start of it) as `name_prefix`; `commission` and `current_build` narrow the list
    too. `next_offset` gives the next page. `full=true` gives every field (created_by, purpose, release, build_id,
    toolchain, and the `build_currency` notice). `current_build` is false for a workspace pinned to a build that
    ordinary work no longer uses. For the current Git state of a selected workspace, call workspace_status."""
    me(); return C.list_ws_page(commission, name_prefix, current_build, limit, offset, full)


@mcp.tool(annotations=RO)
def workspace_status(workspace: str) -> dict:
    """Read one workspace's repository, branch, requested base, checkout commit at creation, current HEAD, build
    and uncommitted-change flag. `last_known_upstream` is the locally cached commit for its remote branch (null
    if never recorded). This call uses local Git state, so it can be used offline. Ignored files are omitted from
    the uncommitted-change flag. Requires lean permission."""
    return C.workspace_status(me(), workspace)


@mcp.tool()
async def workspace_retire(workspace: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Stop a workspace's services and move its files aside (nothing is deleted)."""
    return await op_ws_retire(workspace, commission, participant_id)


@mcp.tool(annotations=RO)
def file_read(workspace: str, path: str, commission: str | None = None, participant_id: str | None = None) -> str:
    """Read a text file from the workspace checkout (path relative to the repository root)."""
    C.require(me(), "lean"); return C.read_file(workspace, path)


@mcp.tool()
async def file_write(workspace: str, path: str, content: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Create or replace a text file in the workspace checkout (atomic)."""
    return await op_file_write(workspace, path, content, commission, participant_id)


@mcp.tool()
async def file_edit(workspace: str, path: str, edits: list[dict], commission: str | None = None,
                    participant_id: str | None = None) -> dict:
    """Change part of a workspace text file without resending it: `edits` is a list of {old_text, new_text}, applied
    in order; each old_text must occur exactly once at the time it is applied, or nothing is written (atomic)."""
    return await op_file_edit(workspace, path, edits, commission, participant_id)


@mcp.tool(annotations=RO)
def file_list(workspace: str, path: str = "", commission: str | None = None, participant_id: str | None = None) -> list:
    """List a directory of the workspace checkout."""
    C.require(me(), "lean"); return C.list_dir(workspace, path)


@mcp.tool()
async def lean_check(workspace: str, files: list[str], connected: bool = False,
                     poll: bool | None = None, check_id: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Freshly elaborate research Lean files (and their local imports) against the workspace's foundation, with the
    research admission audit (no sorryAx). connected=true also checks every workspace module importing them.
    Returns per-module diagnostics, axioms and timings. If the workspace's build is no longer the ordinary one, the
    result carries `build_currency`. A check is never refused because the server is busy: it is accepted with a
    check_id and waits its turn. Each call waits up to 40 s for the result, so short checks complete in one call. If
    the reply's state is `queued` (with its position) or `running`, call again with the same inputs and the check_id
    until `complete`; repeating never starts a second check. A fresh call after delivery starts a new check.
    poll=false waits for the result in one call, however long."""
    if poll is None:
        poll = True
    return await op_lean_check(workspace, files, connected, poll, check_id)


@mcp.tool()
async def lean_verify(workspace: str, files: list[str], paranoid: bool = False, commission: str | None = None, participant_id: str | None = None) -> dict:
    """lean_check plus a kernel replay, leaving a receipt: freshly elaborate the research files (and their local
    imports) with the admission audit, then replay every compiled module's declarations through Lean's kernel with
    `leanchecker` (paranoid=true adds `leanchecker-paranoid`), independently of the elaborator, which catches a
    declaration that entered the environment without the kernel. A proof may depend only on the axioms propext,
    Classical.choice and Quot.sound (through any import); any other axiom (a declared one, or native_decide's
    Lean.ofReduceBool) refuses the entry point and is named in `axiom_policy.rejected`. For each entry point that passes, writes
    RECEIPTS/verify/<path>.json in the workspace (file digests, build, Lean, kernels, axioms); publish it with the
    work. A failing verify removes that entry point's older receipt. The foundation and Mathlib aren't replayed here."""
    return await op_lean_verify(workspace, files, paranoid)


@mcp.tool()
async def lean_snippet(workspace: str, code: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Elaborate a scratch Lean module (may `import Cascade.…`, Mathlib, …); nothing is saved."""
    return await op_lean_snippet(workspace, code)


@mcp.tool()
async def beam(workspace: str, tool: str, arguments: dict | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Call a Lean Beam operation (lean_sync, lean_goals, lean_run_at, lean_hover, lean_workspace_symbols, …) in
    the workspace's warm Lean session. Paths are relative to the workspace's foundation project; research files are
    under W/ (the workspace checkout). The `workspace` argument of Beam itself is supplied by the gateway."""
    return await op_beam(workspace, tool, arguments)


@mcp.tool(annotations=RO)
async def beam_tools(workspace: str) -> dict:
    """List the Lean Beam operations available through `beam`, with their argument names."""
    return await op_beam_tools(workspace)


async def sweep_ledger(commission):
    """The ledger a sweep call reads and marks: a Phase C commission's (named, or as the call's attribution) is its
    edition's own copy, never production's; refused if the commission's edition can't be established."""
    named = [commission] + [(C.CALL.get() or (None, None, None))[2]]
    for v in named:
        if R.is_phase_c(v):
            return CA.edition_ledger(await R.edition_for(v))
    return None


@mcp.tool(annotations=RO)
async def sweep_candidates(kind: str | None = None, state: str = "new", query: str | None = None, limit: int = 20,
                           offset: int = 0, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Ranked structural leads from the latest deterministic sweep of Cascade's own statements (the adopted build and
    the experimental index of compiled commission Lean) and the open research questions. kind: duplicate,
    equivalent, experimental_in_adopted (an experimental result already in the adopted foundation), answers_question
    (theorems mentioning every constant an open question names), generalization, unused_assumption, shared_proof,
    repeated_construction, mathlib_shaped (statements mentioning no Cascade constant: Mathlib may have them).
    state="new" (default) lists only candidates never presented or marked, and marks the ones it returns presented,
    so an unchanged lead is offered once; "presented", "promising", "examined", "rejected" or "all" list the others.
    query filters by declaration or module name. Each candidate has a fingerprint (its kind and its members'
    statements): mark what you examined with sweep_mark. A lead is never a finding."""
    C.require(me(), "inspect")
    return CA.list_candidates(kind, state, query, limit, offset, by=me().name, ledger=await sweep_ledger(commission))


@mcp.tool()
async def sweep_mark(fingerprint: str, state: str, note: str, commission: str | None = None,
               participant_id: str | None = None) -> dict:
    """Record what was done about a sweep candidate (sweep_candidates): state "examined" (read; nothing to do or
    done), "rejected" (not a real relation, or not worth pursuing: never offered again while its statements are
    unchanged), "promising" (worth a commission's attention; kept in the surfaced leads), or "new" (offer again).
    note says what was read and why. Changes no mathematics and writes no research memory."""
    C.require(me(), "memory")
    return CA.mark(fingerprint, state, note, by=me().name, ledger=await sweep_ledger(commission))


@mcp.tool(annotations=RO)
def search_theorems(query: str, build: str | None = None, limit: int = 20, match: str = "name", commission: str | None = None, participant_id: str | None = None) -> dict:
    """When you have a candidate statement and want earlier formulations of it, or a declaration whose name you half
    know: search a Cascade build (default: the active release's ordinary build) by name, wording, docstring or printed
    shape. match="name" (default): exact, prefix and substring matches on fully qualified names, Cascade and all of
    Mathlib. match="statement" or "docstring": every query word in a Cascade declaration's statement or docstring
    (e.g. "Icc count"), from the build's served reference index. match="shape": one index lookup for declarations
    whose statements, as Lean prints them, have the same form once every bound-variable and constant name is replaced
    by a placeholder; query is a Cascade declaration name (e.g. "Cascade.FinHigraph.walkLen_of_rankF") or a statement
    as Lean prints it (fully qualified names). Shape covers this build's own theorems and definitions (a definition's
    signature, not its body), not Mathlib, workspaces or experimental files. A same shape is a lead to read the two
    together, never a claim that they are related; an empty result says only what this index holds.
    match="pattern": Loogle-style search of the build's own statements for a pattern written like Lean, e.g.
    "?a + ?b = ?b + ?a", "Relation.ReflTransGen ?E ?a ?b → ?P ?a" (hypotheses → conclusion, in any order),
    "Cascade.Relational.comp ?R ?S" (anywhere in a statement); ?x variables, _ anything, constants by full name or
    unique suffix, implicit arguments omitted. match="related": query is a declaration; returns the statements it
    follows from by instantiation (generalizations), those that follow from it (specializations, with the extra
    hypotheses they carry), equivalent and identical statements, and the theorem's unused hypotheses. Pattern and
    related compare elaborated statements modulo binder names and instances, without unfolding definitions.
    Pattern and related also search the experimental index: commission Lean (cited by research memory or published
    from a workspace) compiled in the sandbox against the active build; those rows carry corpus
    "experimental:<commit>:<path>", source, path and provenance, and are never part of the adopted build.
    Results give each declaration's name, kind and module. `consolidation`, when present, names the returned
    declarations that belong to a family of equal or proved-equivalent declarations in the consolidation index
    (research Lean included) and says how to read the family."""
    C.require(me(), "inspect")
    res = I.search_theorems(query, build, None, min(max(limit, 1), 200), match=match)
    if not build:
        CO.for_results(res)
    return res


@mcp.tool()
async def lab(workspace: str, args: list[str], timeout: int = 1800, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Run a CascadeLab instrument from the workspace checkout (e.g. ["capabilities"], ["selftest"]), sandboxed."""
    return await op_lab(workspace, args, timeout)


@mcp.tool()
async def python_script(workspace: str, script: str, args: list[str] | None = None, timeout: int = 1800, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Run a Python experiment script that lives in the workspace (sandboxed: no network, workspace-only).
    The checkout's own read-only instrument for existing mathematics is CascadeMemory/consolidation/existing.py:
    args ["name", DECLARATION] (what is equal or proved equivalent to it, the family's standing, survivor and
    callers), ["file", PATH.lean] (the same for a file you are writing: only that file is elaborated),
    ["family", ID], ["residuals"], ["coverage"].  After changing a definition or a file of that tree,
    CascadeMemory/consolidation/consolidate.py with args ["plan", TARGET] says, read-only, what stands and what
    would merge."""
    return await op_python(workspace, script, args, timeout)


@mcp.tool()
async def lake(workspace: str, args: list[str], timeout: int = 3600, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Run Lake in the workspace's own copy-on-write foundation project (build, env, query, lean, check-build, check).
    `check` (release workspaces only) is Lake's standard native check of the project (build, export, replay through
    Lean's kernel, and the axiom audit), inside Lake's own sandbox nested in the job's; no options. Tens of minutes.
    In a research workspace, use lean_verify for your files; the build itself was Lake-checked when installed."""
    return await op_lake(workspace, args, timeout)


@mcp.tool()
async def workspace_publish(workspace: str, message: str, commission: str, participant_id: str,
                            push: bool = True) -> dict:
    """Commit the workspace's changes and push them to its branch on GitHub, so a record can cite a durable commit.
    Publishing is not adopting: it never touches Cascade, a release or the active release. The lead publishes any
    workspace of the commission; a specialist publishes the workspace it created under the same commission, to its
    own lab/* branch. Refuses protected branches and anything that looks like case-bank material. The commit
    carries the commission and participant as trailers. If a push fails or you committed with push=false,
    call again with push=true to send outstanding commits from the existing HEAD even when the checkout is clean."""
    return await op_publish(workspace, message, commission, participant_id, push)


@mcp.tool()
async def workspace_sync(workspace: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Fetch the workspace's branch from GitHub and fast-forward a clean checkout to that exact commit.
    Reports fetch failures, divergence and local commits ahead of GitHub while preserving local history."""
    return await op_sync(workspace, commission, participant_id)


@mcp.tool()
async def job_cancel(job: str) -> dict:
    """Stop a running job (its id is in every job result)."""
    C.require(me(), "research"); return await C.cancel_job(job)


@mcp.tool()
async def bank_draw(families: int, commission: str, participant_id: str, purpose: str,
                    request_id: str | None = None, role: str = "investigator", kind: str = "evaluation",
                    claim: str | None = None, questions: list[str] | None = None,
                    allow_exploratory_discovery: bool = False, seal_id: str | None = None,
                    claim_record: str | None = None, casebook: str | None = None,
                    setting: str | None = None) -> dict:
    """Draw independent case families, for examining a claim against situations nobody chose for it. You receive
    the reader packet (original records + neutral questions) and provenance. A draw marks its families as used:
    each is kept out of later draws in the same line of work (this commission, those it continues and those that
    continue it), of later draws for the same `claim_record`, and of every draw while this one is open; other
    commissions may draw it again once it is closed, and their provenance shows the earlier use. To read cases
    just to think with, use bank_find instead, which spends nothing for anyone else.
    `casebook`: draw from one casebook (bank_catalogue lists them, e.g. measurement and inquiry); omitted, from the
    whole bank. Either way one family per domain, with fields of fewer than 20 eligible families sharing one
    'other fields' slot (provenance shows the pooling). `setting`: `residential` (cases whose domains are all house
    trades) or `other`, to draw only families in that setting; with `casebook`, within it. `claim_record`: the research record the claim is about; families with
    a case written for it are excluded, and provenance shows where every bank-authored case came from.
    Retry with the returned request id after any interruption: the same id never draws twice. `purpose`: free text
    up to 300.
    The provenance `label` is always `exploratory`: the Lab never certifies a draw as fresh or unseen, and
    claim-relative independence is established by evidence for the specific claim (`rule.lab_label` says why).
    Blind examination: pass `seal_id` (from bank_seal) instead of `claim`; the seal must belong to the same
    `commission` and must not have been unsealed. Families you opened or found for reference under this commission
    are excluded from your draw (only yours, only in this commission)."""
    return await op_bank_draw(families, commission, participant_id, purpose, request_id, role, kind, claim,
                              questions, allow_exploratory_discovery, seal_id, claim_record, casebook, setting)


@mcp.tool()
async def bank_add(case: dict | None = None, commission: str | None = None, participant_id: str | None = None,
                   request_id: str | None = None, casebooks: list | dict | None = None,
                   developed_for: str | None = None, claim_record: str | None = None) -> dict:
    """Add a case to the living bank: from a house, a laboratory, a survey, an archive, a historical dispute or
    everyday reasoning, whenever a concrete situation sharpens a question. Call with no case to get the authoring
    brief. With a case ({"original": …, optional "family" for a sibling, "corrects" for a correction, "split_of"
    to move a variant into a family of its own, labels and any optional fields}) it is saved and its new ID
    returned. A split's new family carries all the exposure of the family it left; the named case is retired.
    `casebooks`: place it at once, ["measurement-and-inquiry"] or {"<casebook>": "<why it belongs>"}.
    `developed_for` / `claim_record`: if you wrote it while developing a claim, say so (kept in the ledger, never
    shown to readers): it is then never drawn as independent evidence for that claim record, nor by you in this
    commission, and every later draw that includes it shows its origin."""
    return await op_bank_add(case, commission, participant_id, request_id, casebooks, developed_for, claim_record)


@mcp.tool()
async def bank_open(case_id: str, reason: str, commission: str | None = None, participant_id: str | None = None,
                    purpose: str | None = None, request_id: str | None = None) -> dict:
    """Open a known case for reference (regression, rereading, comparison, or a case from bank_find). The opening and
    exactly what was shown are recorded: it excludes the family from evaluation draws by you (`participant_id`) under
    this commission only; in any other commission it can still be drawn for anyone."""
    return await op_bank_open(case_id, reason, commission, participant_id, purpose, request_id)


@mcp.tool()
async def bank_note(case_id: str, commission: str | None = None, participant_id: str | None = None, purpose: str | None = None,
                    reference: str | None = None, request_id: str | None = None) -> dict:
    """Record a use of a case that happened outside the bank (e.g. seen in another investigation, quoted in a
    lesson). It is kept as history and shown by bank_exposure as `noted`; it excludes the case from no draw."""
    return await op_bank_note(case_id, commission, participant_id, purpose, reference, request_id)


@mcp.tool()
async def bank_flag(case_id: str, text: str, commission: str | None = None, participant_id: str | None = None,
                    request_id: str | None = None) -> dict:
    """Flag a flaw in a case (it stays drawable; correct or retire it if it should not be)."""
    return await op_bank_flag(case_id, text, commission, participant_id, request_id)


@mcp.tool()
async def bank_retire(case_id: str, reason: str, commission: str, participant_id: str,
                      request_id: str | None = None) -> dict:
    """Withdraw a case and its correction chain from future draws; it stays openable for earlier investigations."""
    return await op_bank_retire(case_id, reason, commission, participant_id, request_id)


@mcp.tool(annotations=RO)
async def bank_exposure(ids: list[str] | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Known exposure for case IDs or families (openings, draws, outside uses, flags, retirement, corrections) and
    the ledger's unresolved history; with no ids, a whole-bank summary. Missing history is not evidence of 'unseen'.
    Exposure kinds: `reference` (opened or found for reference, 1.1.0 openings included: excluded only from
    evaluation draws by that participant under that commission), `evaluation` (drawn: excluded from later
    draws in the same line of work or for the same claim record, and from every draw while it is open; 1.17.0) and `noted` (outside uses, authoring, openings that recorded no commission: excludes
    nothing). `global` is always empty since CascadeLab 1.2.1. To ask "is this family still fit to test participant
    P in commission C?", look for evaluation exposure in C's line of work, or reference exposure by P in C."""
    return await op_bank_exposure(ids)


@mcp.tool(annotations=RO)
async def bank_status() -> dict:
    """Ledger head, event count, open batches and unresolved history (no narratives). For what the bank holds, see
    bank_catalogue."""
    return await op_bank_status()


@mcp.tool(annotations=RO)
async def bank_catalogue(document: str | None = None, start_line: int = 1, commission: str | None = None, participant_id: str | None = None) -> dict:
    """What the case bank holds: its casebooks (collections such as measurement and inquiry), each with a
    description of the situations it contains and why they are worth thinking with, its size and its spread across
    domains and scale; and the whole bank alongside. Reading the catalogue records nothing and spends nothing.
    From a casebook you can read a few cases at random (bank_find with `casebook` and no topic), search it
    (bank_find with a topic), or draw independent families from it to examine a claim (bank_draw with `casebook`).
    `population_documents` lists the original Gen 9 population's own documentation (its guide and freeze notes
    among them); `document=PATH` returns one, with the companion archive's digest and the member's SHA-256, from
    `start_line` (long ones page by `next_start_line`). They are historical: how that population was made, not
    current guidance (for authoring now, call bank_add with no arguments)."""
    return await op_bank_catalogue(document, start_line)


@mcp.tool()
async def bank_survey(action: str, survey: str, casebook: str | None = None, commission: str | None = None,
                      participant_id: str | None = None) -> dict:
    """Systematic reading of the whole bank or one casebook, for curators sharing the reading out. `action`:
    `start` fixes the survey's families in one order (`casebook` limits it to that casebook); positions never move.
    Read them with bank_find(survey=…, offset=…) or bank_find(survey=…, remaining=true).
    `extend` appends families added since the survey began, at the end, so assignments already made don't shift.
    `status` reports how many positions have been read, which remain, and whether families were added since.
    Families held in an examination are deferred when read, and come back through `remaining` once released."""
    return await op_bank_survey(action, survey, casebook, commission, participant_id)


@mcp.tool()
async def bank_casebook(action: str, casebook: str, commission: str | None = None, participant_id: str | None = None,
                        title: str | None = None, description: str | None = None, sketches: list[str] | None = None,
                        members: list[dict] | None = None, families: list[str] | None = None,
                        reason: str | None = None, request_id: str | None = None, coverage: str | None = None,
                        expected_revision: str | None = None, merged_into: str | None = None) -> dict:
    """Shape a casebook. `action`:
    `define` creates one (`casebook` ID of lowercase letters, digits and '-'; `title`; `description`: what kinds of
    situations it holds and why they repay thought) or revises its title, description or `sketches` (up to 12
    one-line sketches of situations, in your own words, never quoted from a case) or its `coverage` (what was
    sought, what was found, where it is thin, what was not searched). A revision needs `expected_revision`: the
    casebook's `revision` from bank_catalogue; if someone revised it since, the define is refused and nothing
    changes, so read it again and merge.
    `assign` adds `members`: [{"family" or "case_id", "note": "what makes it interesting here"}] (up to ~50 per
    call); a family may belong to several casebooks. Notes are shown with search and reading results, never to a
    blind reader.
    `unassign` removes `families`, with a `reason`.
    `retire` withdraws a casebook (merged or mistaken), with a `reason`, its `expected_revision` and, if merged,
    `merged_into` (a live casebook). It leaves the catalogue's list and can't be drawn from, read or changed.
    Every change is kept in the ledger, so the casebook any earlier draw came from can be reconstructed."""
    return await op_bank_casebook(action, casebook, commission, participant_id, title, description, sketches,
                                  members, families, reason, request_id, coverage, expected_revision, merged_into)


@mcp.tool()
async def bank_find(topic: str | None = None, commission: str | None = None, participant_id: str | None = None,
                    purpose: str | None = None, limit: int = 10, casebook: str | None = None, read: bool = False,
                    request_id: str | None = None, survey: str | None = None, offset: int = 0,
                    remaining: bool = False, variants: bool = False) -> dict:
    """Cases to think with. Reading here is not an examination and spends nothing for anyone else.
    No `topic`: a few cases chosen at random, one per family, from `casebook` (bank_catalogue lists them) or from the
    whole bank (the same `request_id` repeats the same selection). `topic`: words to match in case text, labels and
    casebook notes (within `casebook` if given). `variants=true`: every current variant of each family shown (a
    family's variants can differ in what they offer; results always say how many a family has).
    `survey` (from bank_survey): read the survey's fixed positions `offset`.. (`next_offset` continues), or with
    `remaining=true` its next unread ones; every variant is shown, and families held in an examination are deferred.
    `read=true` returns each case's text with its line; otherwise read one with bank_open. Results show which
    casebooks a case belongs to and the curators' notes on why. `purpose`: why you are looking, up to 300
    characters; `limit`: 1-25 (default 10).
    Exposure: the reading is recorded, and each family shown is excluded from evaluation draws by you under this
    commission only, so you cannot later count it as unseen evidence; informal reading (no commission) excludes
    nothing. Families held in an open draw or reserved are never shown."""
    return await op_bank_find(topic, commission, participant_id, purpose, limit, casebook, read, request_id, survey,
                              offset, remaining, variants)


@mcp.tool()
async def bank_seal(commission: str, claim: str, sealed_by: str, request_id: str | None = None) -> dict:
    """Seal a claim for blind examination. The bank keeps the claim and returns only a `seal_id`; the ledger records
    a salted digest, who sealed it and the commission. Tie draws to it with bank_draw(seal_id=…); readers register
    answers with bank_answers; bank_unseal releases it afterwards. `commission`: the commission number, open in the
    lab; `sealed_by`: the sealing participant (`lead` or an issued id), refused unless issued in that commission;
    a stopped commission refuses its lead. `claim`: text up to 20000.
    Retry with the returned request id: the same id never seals twice."""
    return await op_bank_seal(commission, claim, sealed_by, request_id)


@mcp.tool()
async def bank_answers(request_id: str, answers: dict | list | str, commission: str, participant_id: str) -> dict:
    """Register the blind answers for a draw (its request id) once it has been opened. Answers are immutable: the
    same answers again are a no-op, different ones are refused (add a dated note with bank_amend). `answers`: text,
    a list or an object, up to 60000 bytes as JSON. Their digest goes into the ledger. The commission must be the
    one the draw was made under."""
    return await op_bank_answers(request_id, answers, commission, participant_id)


@mcp.tool()
async def bank_unseal(seal_id: str, request_id: str, commission: str, participant_id: str) -> dict:
    """Release a sealed claim to the caller. Refused unless `request_id` names a draw tied to `seal_id` with
    registered answers, and every other draw tied to that seal has registered answers too. Each unsealing is
    recorded in the ledger after the answers; the result includes the nonce so the digest can be checked. The
    commission must be the one the draw was made under."""
    return await op_bank_unseal(seal_id, request_id, commission, participant_id)


@mcp.tool()
async def bank_amend(request_id: str, note: str, commission: str, participant_id: str) -> dict:
    """Append a dated note to a draw's registered answers (text up to 4000). It never replaces them; whether it came
    after the unsealing is recorded. Each call appends one note. The commission must be the one the draw was made
    under."""
    return await op_bank_amend(request_id, note, commission, participant_id)


@mcp.tool()
async def bank_close(batch: str, outcome: str, commission: str, participant_id: str, note: str = "") -> dict:
    """Close a drawn batch when its use is finished.
    batch: the draw's request id.
    outcome: exactly one of "completed" (opened and compared), "failed" (opened, comparison could not be done) or
    "withdrawn" (abandoned; the only outcome allowed for a batch that was never opened).
    commission: the commission the draw was made under (e.g. B001), open in the lab.
    participant_id: who closes it (the drawing participant, e.g. banker-1), issued in that commission; a stopped
    commission refuses its lead.
    note: optional free text, up to 2000 characters, recorded in the ledger with the closing.
    A batch already closed returns replayed=true and changes nothing."""
    return await op_bank_close(batch, outcome, commission, participant_id, note)




# ---------------------------------------------------------------- inspection, sources, versions (read-only)

@mcp.tool(annotations=RO)
def get_active_foundation() -> dict:
    """The adopted Cascade release (the one authoritative pointer), its source identity, and its computational
    builds with their status on this server."""
    C.require(me(), "inspect")
    return C.foundations_summary()


@mcp.tool(annotations=RO)
async def inspect_definition(name: str, build: str | None = None, release: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Lean's own reading of a declaration (Cascade or Mathlib): kind, pretty-printed statement/type, docstring,
    axioms it depends on, direct references, its module and the exact source lines. Default: active release.
    Use inspect_experimental for a declaration in a Git or archive source. With research access, `research` names
    up to three records that cite this declaration exactly, with their developments (superseded, objected to…).
    `consolidation`, when present, names the families of equal or proved-equivalent declarations it belongs to in
    the consolidation index (class, standing, survivor), or the survivor of a name the consolidation deleted."""
    C.require(me(), "inspect")
    res = await I.inspect_definition(name, build, release)
    if isinstance(res, dict) and (rn := await R.note(me(), name)) is not None:
        res["research"] = rn
    if isinstance(res, dict) and not build and not release and (leads := CA.for_names([name])):
        res["structural_leads"] = leads
    if isinstance(res, dict) and not build and not release and (cons := CO.for_name(name)) is not None:
        res["consolidation"] = cons
    return res


@mcp.tool(annotations=RO)
async def inspect_experimental(workspace: str, source: str, path: str, name: str, expected_build: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Compile a pinned commission or recovery Lean file (exp:<full commit>) or an approved archive member
    (archive:sha256:<digest>) in a research workspace. expected_build guards the original build pin.
    Use the workspace foundation matching the historical investigation. Returns the named declaration's type,
    axioms, references, source revision and compiled input hashes. While state is running, repeat the same call
    after poll_after_seconds. Results are retained briefly. The declaration must belong to that file."""
    C.require(me(), "lean")
    C.require(me(), "source")
    if expected_build:
        meta = C.get_ws(workspace)
        if expected_build not in (meta.get("build_id"), meta.get("foundation")):
            raise C.GatewayError("workspace foundation differs from the cited build; select the matching workspace")
    res = await I.poll_experimental(me().name, workspace, path, source, name)
    if isinstance(res, dict) and (rn := await R.note(me(), name)) is not None:
        res["research"] = rn
        res["coverage_note"] = R.NOT_INDEXED
    return res


@mcp.tool(annotations=RO)
async def compare_unfolded(a: str, b: str, depth: int = 2, build: str | None = None, release: str | None = None,
                           workspace: str | None = None, source: str | None = None, path: str | None = None,
                           commission: str | None = None, participant_id: str | None = None) -> dict:
    """When two declarations may express the same claim through differently named definitions: compare their types
    (statements; for definitions, signatures) after unfolding Cascade-owned definitions. A bounded Lean comparison:
    the first call may return state "running"; repeat the same call to collect the result. Each statement is unfolded
    for up to `depth` rounds (0-4; Cascade-owned, non-recursive, non-instance, non-projection, non-irreducible
    definitions only; Mathlib kept) and the two are compared three ways, each with its own warrant:
    `same_shape_unfolded` (printed text, search_theorems match="shape" rules) and `same_structure_unfolded` (the same
    term up to a one-to-one renaming of constants, listed in `renamed`) are agreements of form and establish nothing
    by themselves; `definitionally_equal` is Lean's isDefEq of the statements as written: true means either theorem's
    proof proves the other's statement (confirm with `example : <a's statement> := <b>` in lean_check before relying on
    it), false says only that the statements as written are not definitionally equal (it refutes no equivalence by
    proof or translation), and null is undecided, not a negative result. For definitions only signatures are
    compared, which settle neither bodies nor meanings. Default: both names in the active build. For a declaration in a pinned commission file give
    workspace (a research workspace on the intended foundation), source (exp:<full commit> or archive:sha256:...)
    and path; the other name may be in that file or in the workspace's build."""
    C.require(me(), "inspect")
    if workspace or source or path:
        C.require(me(), "lean")
        C.require(me(), "source")
    return await I.poll_compare(me().name, a, b, depth, build, release, workspace, source, path)


@mcp.tool(annotations=RO)
async def trace_dependencies(name: str, direction: str = "uses", build: str | None = None,
                             release: str | None = None, limit: int = 200, transitive: bool = False,
                             method: str = "auto", commission: str | None = None, participant_id: str | None = None,
                             experimental: bool = False) -> dict:
    """Compiled dependencies of a declaration. "uses": what its statement and value refer to (theorem proofs,
    definition bodies and opaque values; references inside Lean's generated auxiliaries are attributed to it, with
    `via`); "used_by": which declarations of Cascade's own modules refer to it. transitive=true follows the chain
    within Cascade's own modules, with each result's distance. Whole-library questions are answered from the build's
    served reference index when it is current, otherwise by a Lean probe (method="probe" forces the probe, "index"
    the index); `answered_from` and `index` say which and why. Each reply says whether it is complete. Compiled
    references, not imports. `coverage_note` says what no index covers. With research access: direction="uses"
    adds a short `research` block for the declaration; "used_by" marks each user with `research_records`, the
    number of records citing it. experimental=true with "used_by" also searches the experimental index (commission
    Lean compiled against this build): `experimental.compiled` lists experimental declarations that refer to it,
    `experimental.textual` the files that name it with no compiled reference (anonymous examples, files that no
    longer compile), to re-elaborate against a candidate. Use it before changing an inherited declaration."""
    C.require(me(), "inspect")
    res = await I.trace_dependencies(name, direction, build, release, limit, transitive, method)
    if not isinstance(res, dict):
        return res
    if experimental and direction == "used_by":
        _bn, ident = I.resolve_build(build, release)
        res["experimental"] = await asyncio.to_thread(EX.users, ident["build_id"], name, True, limit)
    res["coverage_note"] = R.NOT_INDEXED
    if direction == "used_by" and isinstance(res.get("used_by"), list):
        found = await R.by_decl(me(), [h["name"] for h in res["used_by"] if isinstance(h, dict) and h.get("name")], per=0)
        if found:
            for h in res["used_by"]:
                if isinstance(h, dict) and h.get("name") in found:
                    h["research_records"] = found[h["name"]]["count"]
    elif (rn := await R.note(me(), name)) is not None:
        res["research"] = rn
    return res


@mcp.tool(annotations=RO)
async def find_related_mathlib_results(query: str = "", limit: int = 20, pattern: str | None = None,
                                       build: str | None = None, commission: str | None = None,
                                       participant_id: str | None = None) -> dict:
    """Search Mathlib (as pinned by the active build). `query`: a declaration name fragment, e.g. "Finset.card_le".
    `pattern` (instead of query): a Loogle pattern, matched by unification against Mathlib's statements, e.g.
    "(?a + ?b = ?b + ?a)", "Real.sqrt, Real.pi" or "|- _ < _ → _". Pattern search covers Mathlib and its
    dependencies only (not Cascade, workspaces or experimental sources); when the server cannot run it the reply says
    `unavailable` and why, never an empty match. A hit is a lead to read; no hit is not evidence of absence. While
    state is running, repeat the same call."""
    C.require(me(), "inspect")
    if pattern is not None:
        if query:
            raise C.GatewayError("give query (a name fragment) or pattern (a Loogle pattern), not both")
        return await I.poll_loogle(me().name, pattern, limit, build)
    if not query:
        raise C.GatewayError("give query (a name fragment) or pattern (a Loogle pattern)")
    return I.search_theorems(query, build=build, limit=limit, package="mathlib")


@mcp.tool(annotations=RO)
def compare_versions(module_or_path: str, sources: list[str] | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Compare one module (e.g. "Cascade.Reference") or file across registered source identities (historical N,
    N-r2 = release 1.0.0, …): digests and unified diffs against the active release."""
    C.require(me(), "inspect")
    return I.compare_versions(module_or_path, sources)


@mcp.tool(annotations=RO)
def source_list(path: str = "", release: str | None = None, source: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """List release files, approved archive members, or commission and recovery files at source='exp:<full commit>'.
    For Git, path is a file or directory such as COMMISSIONS/B3-A08/organized; count gives the total."""
    C.require(me(), "source")
    return I.source_list(path, release, source)


@mcp.tool(annotations=RO)
def source_read(path: str, release: str | None = None, source: str | None = None,
                declaration: str | None = None, start_line: int | None = None, end_line: int | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Read a pinned release file, or a commission file or earlier-register record (RESEARCH/records/,
    RESEARCH/gen9-recovery/records/) at source="exp:<commit>" (full, or an abbreviation naming one commit) in the
    development mirror.
    Experimental sources default to a bounded line window; declaration optionally locates textual candidates
    (not a compiled Lean inspection). Supply start_line/end_line for bounded source reading. Release files retain
    their existing default behavior. Missing experimental objects yield the pinned GitHub link."""
    C.require(me(), "source")
    return I.source_read(path, release, source, declaration, start_line, end_line)


@mcp.tool(annotations=RO)
async def search(query: str) -> dict:
    """Search Cascade's mathematics: declarations of the active release and Mathlib, and source files. Returns ids
    for `fetch`."""
    C.require(me(), "inspect")
    return I.search(query)


@mcp.tool(annotations=RO)
async def fetch(id: str) -> dict:
    """Fetch a search result by id: a declaration ("decl:NAME") or a source file ("src:PATH")."""
    C.require(me(), "inspect" if id.startswith("decl:") else "source")
    return I.fetch(id)


# ---------------------------------------------------------------- Lean conveniences

@mcp.tool()
async def evaluate_expression(workspace: str, expression: str, imports: list[str] | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Evaluate a Lean expression with #eval (sandboxed) against the workspace's foundation, e.g.
    expression "List.range 5", imports ["Cascade.Reference"]."""
    C.require(me(), "lean")
    for m in imports or []:
        if not I.NAME_RE.match(m):
            raise C.GatewayError("imports must be module names")
    if "\n" in expression or len(expression) > 4000:
        raise C.GatewayError("one expression (no newlines, ≤4000 characters)")
    code = "".join(f"import {m}\n" for m in (imports or [])) + f"#eval {expression}\n"
    rec, out, err = await C.run_job(workspace, "elab", ["inspect"], stdin=code, timeout=900)
    return C.stamp_currency(workspace, {"job": rec, "report": C.parse_json_tail(out) or {"raw": out[-3000:]}})


@mcp.tool()
async def inspect_proof_goals(workspace: str, path: str, line: int, character: int = 0, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Proof state at a position of a workspace Lean file (0-based line/character), via Lean Beam: syncs the file,
    then reads the goals before that position."""
    C.require(me(), "lean")
    p = path if path.startswith("W/") else "W/" + path.lstrip("/")
    s = C.BEAM.get(workspace)
    sync = await s.call("lean_sync", {"path": p})
    sc = (sync or {}).get("structuredContent") or {}
    goals = await s.call("lean_goals", {"path": p, "version": sc.get("version", 0), "line": line,
                                        "character": character, "mode": "before"})
    return C.stamp_currency(workspace, {"sync": sc.get("diagnostics"),
                                        "goals": (goals or {}).get("structuredContent", goals)})


@mcp.tool()
async def experiment_with_histories(workspace: str, args: list[str] | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """CascadeLab's finite history instrument (update systems: word enumeration vs pair exploration vs descent),
    e.g. args ["--system", "…", "--seed", "3"]. Source-independent; sandboxed."""
    return await op_lab(workspace, ["history", *(args or [])])


# ---------------------------------------------------------------- case bank: earlier draws

@mcp.tool(annotations=RO)
async def retrieve_draw(request_id: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Retrieve exactly what an earlier draw returned (reader packet and provenance) by its request id; nothing is
    drawn and no new exposure is recorded (the packet's readers were recorded when it was first opened)."""
    return await bank_call("/retrieve", {"request_id": request_id, "principal": me().name})


@mcp.tool(annotations=RO)
async def inspect_sampling_provenance(batch_or_request_id: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """The ledger's record of one draw: preregistration, selection rule and strategy, selected families, opening,
    reader packets and closing, with digests and the ledger head (no narratives). For a sealed draw, also the seal,
    answers, unsealings and amendments, and `sealed_order`: whether the answers precede the unsealing."""
    return await bank_call("/provenance", {"batch": batch_or_request_id})


# ---------------------------------------------------------------- research memory (CascadeResearch)

@mcp.tool(annotations=RO)
async def research_on(concept: str, depth: str = "orient", limit: int | None = None, offset: int = 0,
                      budget: int | None = None, store: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """What the research memory holds on a concept or phrase (e.g. "bearer", "local global", "role"), ranked by
    relevance. depth="orient" (default): one line per record (id, kind, title, the claim's first sentence, flags),
    grouped by kind, with how many matched, how many are shown and how to continue. depth="dossier": the top
    records' own claims (excerpted at paragraph boundaries, cuts marked), Lean, relations and settlement grounds.
    depth="full": every match's summary. research_get(id, section=…) expands one record. Start here before an
    investigation. store="edition:<name>" reads a working edition instead of production (a call naming a Phase C commission reads its edition without it).
    `maintained`, when present, names the shown cards that a maintained subject (CascadeMemory) has a disposition for,
    one line each ("subject: disposition (its passages)"; only incorporated and partly mean the subject carries the
    card's mathematics): generated from the server's checked-out card index, at any depth and in any store."""
    res = MT.annotate_on(await R.call(me(), "/on", {"concept": concept, "depth": depth, "limit": limit, "offset": offset,
                                                    "budget": budget, "store": store}))
    if I.SHAPE_LEADS and depth == "dossier" and not store and isinstance(res, dict):
        cards = {r["id"]: [x for x in (r.get("lean") or []) if isinstance(x, str)]
                 for r in res.get("records") or [] if isinstance(r, dict) and r.get("id")}
        res["shape_leads"] = await asyncio.to_thread(I.shape_leads, cards)
    if not store and isinstance(res, dict) and (leads := CA.for_text(concept)):
        res["structural_leads"] = {"leads": leads, "next": "sweep_candidates(query=…) for the full candidates; "
                                   "leads are syntactic matches to read, never findings"}
    return res


@mcp.tool(annotations=RO)
async def research_search(query: str = "", kind: str | None = None,
                          state: str | None = None, concept: str | None = None,
                          grade: str | None = None, limit: int = 20, source_commission: str | None = None,
                          origin_commission: str | None = None, decl: str | None = None, store: str | None = None, commission: str | None = None, participant_id: str | None = None,
                          open: bool = False) -> dict:
    """Search research memory by text and filters. origin_commission limits to records created under that commission
    (read from the creating commit's trailer in Git; cards carry no provenance); source_commission also matches a
    commission the record's text cites. A bare commission ID query searches both. These are source associations,
    not evidence of participation or independent review. Results carry origin_commissions and source_commissions
    only for such a commission search; an ordinary search shows the mathematics without them (research_log and
    research_get section="sources" give a card's commissions).
    An empty query with filters lists matching records. decl (or a query that is a qualified Lean name such as
    Cascade.Support.shrink) is a declaration lookup: count is the records citing exactly that name, and each result
    says match=exact, same_short_name (possibly a different declaration) or mention (textual). Results carry
    `developments`: superseded by, refuted by, objected to by, refined by, reviews at the current revision, and
    what they rest on that has since been superseded. These say a relation exists, not that a claim is invalid. store="edition:<name>" reads a working edition instead of production (a call naming a Phase C commission reads its edition without it).
    open=true asks what is still open near the query: open questions, hypotheses and obligations, opportunities, and
    any account whose sections headed Open… match (those carry matched_section, open_items and an excerpt from that
    section). Use it when developing a related question; leave kind unset to include accounts' Open sections."""
    return await R.call(me(), "/search", {"query": query, "kind": kind, "state": state, "open": open,
                                          "concept": concept, "grade": grade, "limit": limit,
                                          "source_commission": source_commission, "origin_commission": origin_commission,
                                          "decl": decl, "store": store})


@mcp.tool(annotations=RO)
async def research_log(commission: str, since: str | None = None, participant_id: str | None = None) -> dict:
    """Every write the research memory committed under a commission, oldest first, read from the commit trailers:
    records created, relations, maintenance, reviews, settlements, handoff versions, returns and participants, with
    who (participant) made each. Also names participants who wrote but filed no return. Writes made informally (no
    commission) or outside the service are not included. since: an ISO date or time."""
    return await R.call(me(), "/commission/log", {"commission": commission, "since": since})


@mcp.tool(annotations=RO)
async def research_reuse(in_commission: str | None = None, card: str | None = None, question: str | None = None,
                         topic: str | None = None, since: str | None = None, until: str | None = None,
                         outcome: str | None = None, limit: int = 10, include_internal: bool = False,
                         commission: str | None = None, participant_id: str | None = None) -> dict:
    """When did the deck do work that would otherwise be done again? Three outcomes, which can coexist:
    duplicate_avoided (a finding brought forward to file was already stated, at that scope, by a card or section),
    reused_unchanged (an existing card was used as stated in later work, by a depends_on relation, a citation or an
    explicit application, and the commission did not change it) and answered_from_deck (a question was answered by
    results the deck already held, in full or in part, with what work remained). Ask by in_commission, card (and its
    former ids), question (key or words of the question as raised), topic, since/until (ISO dates; the default is the
    last 14 days when nothing narrows it) or outcome. Each event carries its pins: the card revisions supplied, the
    deck commit, the question as raised, where it was used. by_card shows which different questions each card has
    answered as stated (the same question asked again counts once). reused_unchanged is derived from git and the
    relations alone; the other two exist only where a return carries the judgment lines (see the archivist). An open
    of a card is consultation, not use; a blocked read, an abandoned search or silence stays unknown. Read-only.
    (commission and participant_id only attribute this read.)"""
    from . import usage
    cons = usage.consults(since=None, commission=in_commission)
    return await R.call(me(), "/reuse", {"in_commission": in_commission, "card": card, "question": question,
                                         "topic": topic, "since": since, "until": until, "outcome": outcome,
                                         "limit": limit, "include_internal": include_internal, "consults": cons})


@mcp.tool(annotations=RO)
async def research_grounds(id: str, store: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """A record's original grounds (its depends_on), its current grounds (resolved
    through carry-overs), whether warrant continues through every step, whether it is retired (and its current
    heads), and whether it is exposed (the nearest reason its grounds need reconsideration, and how far away).
    Exposure is information: the result may survive, need another argument or fail."""
    return await R.call(me(), "/grounds", {"id": id, "store": store})


@mcp.tool()
async def research_revise(id: str, reason: str, commission: str, participant_id: str, claim: str | None = None,
                          title: str | None = None, grade: str | None = None, lean_add: list[dict] | None = None,
                          substantive: bool = True, request_id: str | None = None,
                          expected_revision: str | None = None, lean_correct: list[dict] | None = None) -> dict:
    """Improve a current account in place (Git keeps the earlier text). Writes a new revision:
    reviews of the earlier one stop counting, a conclusion is withdrawn, and records established on the earlier text
    become exposed. substantive=false marks a wording-only change: it exposes nothing. lean_add appends Lean
    citations. To repair a citation use lean_correct=[{"old": {...}, "new": {...}}] with expected_revision from
    research_get. Each side gives decl, build and the exact source and path if present. Omit receipts. This is
    substantive and separate from lean_add. An existing matching replacement keeps its evidence. Put all body
    sections in claim. Check stored.sections and stored.body_chars in the result. Called with nothing to change, it records a reaffirmation: the record was re-examined against its
    current grounds, which clears exposure from earlier in-place revisions upstream and exposes nothing. A grade
    may be lowered, never raised. A retired record is revised through its current account. A pinned exp: citation
    in lean_add acquires the lean_verify receipt published at that commit for the same file digest and build
    (verify_receipt; see verify_receipts in the answer); attaching it never changes the grade."""
    lean_add, receipts = await asyncio.to_thread(I.attach_verify_receipts, lean_add)
    if lean_correct is not None:
        lean_correct, notes = await asyncio.to_thread(I.attach_correction_receipts, lean_correct)
        receipts += notes
    res = await R.call(me(), "/revise", {"id": id, "reason": reason, "commission": commission,
                                         "participant_id": participant_id, "claim": claim, "title": title,
                                         "grade": grade, "lean_add": lean_add, "substantive": substantive,
                                         "lean_correct": lean_correct, "expected_revision": expected_revision,
                                         "request_id": request_id}, write=True)
    if receipts:
        res["verify_receipts"] = receipts
    return res


@mcp.tool(annotations=RO)
async def research_get(id: str, section: str | None = None, store: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """One research record in full: frontmatter, body, inbound relations and version flag. id is the card's key;
    a former dated id reads the card it became, and says so (resolved_from). Long accounts:
    section="toc" lists the record's sections and sizes; section="<heading>" returns that section only ("claim" is
    the part before the first heading). section="revisions" returns each revision's text, when, why and by whom it was revised, and the reviews of that
    revision. section="sources" returns cited source links, origin and Lean declarations
    without expanding the full body. store="edition:<name>" reads a working edition instead of production (a call naming a Phase C commission reads its edition without it).
    `maintained`, when present, says which maintained subject (CascadeMemory) treats this card, as what (incorporated,
    partly, referenced, outside), in which passages, and what stays with the card: generated from the server's
    checked-out card index, never written into the card. A section read carries one line per subject instead."""
    return MT.annotate_get(await R.call(me(), "/get", {"id": id, "section": section, "store": store}), id)


@mcp.tool(annotations=RO)
async def research_history(id: str, depth: int = 2, store: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """The intellectual history around a record: what it relates to and what relates to it, both directions, to
    the given depth (1-4), in the order the cards were made. A former dated id reads the card it became."""
    return await R.call(me(), "/history", {"id": id, "depth": depth, "store": store})


@mcp.tool(annotations=RO)
async def research_between(a: str | list[str], b: str | list[str], max_len: int = 3, direct: int = 30,
                           paths: int = 12, middles: int = 12, at: str | None = None,
                           release: str | None = None, store: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """How one subject connects to another in research memory: direct links, the cards adjacent to both (middles,
    most specific first), witness paths of at most max_len steps (1-3) with each step's relation, the interior card
    most paths pass through and what remains without it — computed twice, over every relation ("all") and without
    `relates` ("specific"), so you can see which connections rest on typed relations. A subject is a record id, a
    list of ids, commission:<ID> (cards whose origin names it), decl:<Lean name> (cards citing it exactly),
    concept:<tag>, or a phrase (research_on's ranking, top 30). Cards in both subjects are listed apart and never
    used as evidence. The result is one JSON document (schema cascade.structure/1): deterministic for a memory head,
    with the cards and full relation objects its steps index (steps are positions in `arcs`), so it can be handed
    unchanged to the teacher or rendered as a page (scripts/structure_page.py). at=<memory commit> (the `head` of an
    earlier result) reads memory as it stood then, and release=<release> computes version flags against that
    release; every result records both in its `query`, so repeating the query reproduces the JSON exactly."""
    return await R.call(me(), "/between", {"a": a, "b": b, "max_len": max_len, "direct": direct, "paths": paths,
                                           "middles": middles, "at": at, "release": release, "store": store})


@mcp.tool(annotations=RO)
async def research_partners(seed: str | list[str], partners: int = 10, min_shared: int = 2,
                            at: str | None = None, release: str | None = None, store: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Which unlinked cards keep turning up beside a subject (usually one card), and through which neighbours: each
    partner has no relation to the seed and shares at least min_shared neighbours with it, scored so that specific
    neighbours count more than hubs. Each shared card is shown with its relations to both sides and its shape
    (co-cited: it points at both; co-citing: both point at it), for every relation and without `relates`. The seed
    takes the same forms as research_between's subjects. Same portable JSON (schema cascade.structure/1); at= and
    release= as for research_between. A view with no partners carries `next`: why (no recorded relations, only
    relates links, or neighbours no unlinked card shares) and, for a card with no relations, the exact
    research_view("unlinked", id=…, at=…, release=…) call for its dossier."""
    return await R.call(me(), "/partners", {"seed": seed, "partners": partners, "min_shared": min_shared,
                                            "at": at, "release": release, "store": store})


@mcp.tool(annotations=RO)
async def research_changes(focus: str | list[str], since: str | None = None, until: str | None = None,
                           neighbours: str | None = None, store: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """How an area of research memory changed, as recorded events read from the memory's Git history: each
    changed record is compared before and after its commit, so records created, revised (title, claim, grade,
    state) and deleted, and relations added, removed or re-qualified (note, part, preserves…) are events with their
    commit, time, commission and participant. focus takes research_between's subject forms, resolved at `until`;
    records the focus carries or supersedes join it, and neighbours="all" or "specific" adds the cards adjacent to
    it. since: a memory commit or ISO date (default: the whole history); until: a commit (default HEAD). The result
    (schema cascade.changes/1) includes the focus's starting state, so replaying the events gives its relations
    after any commit, and history_limits says where the record runs out (before the memory began, migration from
    the earlier register, commits written outside the service). Render with scripts/changes_page.py."""
    return await R.call(me(), "/changes", {"focus": focus, "since": since, "until": until, "neighbours": neighbours,
                                           "store": store})


@mcp.tool(annotations=RO)
async def research_view(name: str,
                        concept: str | None = None, id: str | None = None, min_refiners: int = 2,
                        at: str | None = None, release: str | None = None, store: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """A generated view as Markdown: register, findings, opportunities, objections,
    cross-version, settlement-candidates, concept (needs concept), history (needs id),
    preservation (commissions with preservation outstanding), exposed (current records whose grounds need
    reconsideration). Two discovery views also return a JSON `result` (schema cascade.structure/1):
    unlinked — current cards with no relation at all, each with the commission it was created under and its
    reachable sources (those its text names, or its first committed text gave as origin, read from Git, with the
    source_read call for each), exact declaration citations it shares with other cards and
    text leads; with id=<card>, a full dossier for that card (any card), adding the links it gained or lost after
    creation, read from Git. outrun — accounts refined by at least min_refiners later cards, each refiner with the
    section it takes up and whether it came after the account's last revision in place; id=<card> for one
    account. at=<memory commit> and release=<release> pin both views, as for research_between. store="edition:<name>"
    reads a working edition instead of production (a call naming a Phase C commission reads its edition without it)."""
    res = await R.call(me(), "/view", {"name": name, "concept": concept, "id": id,
                                       "min_refiners": min_refiners, "at": at, "release": release, "store": store})
    if I.SHAPE_LEADS and name == "unlinked" and id and not (at or release or store) and isinstance(res, dict):
        st = (res.get("result") or {})
        cards = {e["card"]: [x["decl"] for x in e.get("declarations") or [] if isinstance(x, dict) and x.get("decl")]
                 for e in st.get("entries") or [] if isinstance(e, dict) and e.get("card")}
        res["shape_leads"] = await asyncio.to_thread(I.shape_leads, cards)
    return res


@mcp.tool(annotations=RO)
async def research_schema(store: str | None = None) -> dict:
    """The record format's rules: kinds, grades (kind of warrant, never raised in place), relations, version
    pinning, what may be maintained and what may not. Read before contributing. store="edition:<name>" gives a
    working edition's rules (the same as production's)."""
    C.require(me(), R.SCOPE)
    return await R.call(me(), "/schema", {"store": store}, method="GET")


@mcp.tool(annotations=RO)
async def research_status() -> dict:
    """Research memory health: record counts, validity of the whole set, head commit, push state."""
    result = await R.call(me(), "/status", method="GET")
    source = C.REPO_SNAPSHOT / "CascadeServer/research/cascade_research_service.py"
    expected = C.hashlib.sha256(source.read_bytes()).hexdigest()
    result["service_matches_deployment"] = result.get("service_sha256") == expected
    return result


@mcp.tool(annotations=RO)
async def research_validate(since: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Validate the complete record set. With since (a commit), also report changes to preserved content since
    then: `changed_outside_rules` lists those no service operation made (hand edits to claims, grades, versions,
    deletions, removed relations); `changed_by_service` lists revisions (research_revise) and deletions
    (research_maintain delete) made through the service. Each entry names its commit."""
    return await R.call(me(), "/validate", {"since": since})


@mcp.tool()
async def research_record(kind: str, title: str, claim: str, commission: str | None = None, participant_id: str | None = None, context: str | None = None,
                          grade: str | None = None, version: str | None = None,
                          version_source: dict | None = None,
                          concepts: list[str] | None = None, relations: list[dict] | None = None,
                          lean: list[dict] | None = None, bridge: str | None = None,
                          reason: str | None = None, request_id: str | None = None) -> dict:
    """Preserve a new record. kind: question, hypothesis, finding, objection, opportunity, obligation, decision
    or note (when unsure, note). Put every section in claim, including examples and open questions. Context and
    reason are outside the body. Check stored.sections and stored.body_chars in the result.
    claim: the body after the title, precise enough to be wrong, with its hypotheses
    and scope (where it applies, what is proved and what is proposed); link to sources. Cards carry no provenance:
    who wrote it, and under which commission, is kept by Git. grade (hypothesis/finding/objection/note only): formal
    (Lean establishes the claim AS STATED; lean required, no bridge), argued, conjectured, remarked (default). While
    investigating, stay at remarked or conjectured unless you attach qualifying Lean or a complete argument.
    version: vocabulary of the claim's terms (default: active release; exp:<commit> for unreleased mathematics;
    archive:sha256:<digest> for an original archive). version_source, for an archive or exp: version: locator
    (where the original is durably kept; required for an archive), member (the file or passage inside it) and
    foundation (the exact earlier vocabulary an experimental result was built on). Preserve
    inspect_experimental.lean_citation in lean for a replayable check. A pinned exp: citation acquires the
    lean_verify receipt published at that commit for the same file digest and build (verify_receipt, reported in
    verify_receipts); evidence only, it never sets the grade.
    relations: [{"supports": "<key>", "note": "..."}] using motivates, supports, refutes, answers, objects_to,
    refines, supersedes, depends_on, relates. lean: [{"decl": "Name", "build": "<build or commit>"}]. The service
    issues the card's key (eight letters and digits, e.g. k7q2mxwh) and returns its name, "<key> — <title>": cite
    the card by its key, which a later retitle keeps. Retry with the returned request_id after an interruption; it
    never writes twice, and the retry gets the same key."""
    lean, receipts = await asyncio.to_thread(I.attach_verify_receipts, lean)
    res = await R.create(me(), kind=kind, title=title, claim=claim, commission=commission,
                         participant_id=participant_id, context=context, grade=grade, version=version,
                         version_source=version_source, concepts=concepts, relations=relations, lean=lean,
                         bridge=bridge, reason=reason, request_id=request_id)
    if receipts:
        res["verify_receipts"] = receipts
    return res


@mcp.tool()
async def research_record_batch(records: list[dict], dry_run: bool = True, commission: str | None = None,
                                participant_id: str | None = None, context: str | None = None,
                                request_id: str | None = None, expected_head: str | None = None) -> dict:
    """Register up to 50 new research records together. Each item uses research_record content fields, plus an
    optional `request_id` of its own (otherwise one is derived from its content). Preview (dry_run, the default)
    writes nothing and returns the proposed ids and each item's outcome. With dry_run=false and a stable request_id,
    every item that can be written goes in one commit and push, and each item reports its outcome: written,
    already_written (committed before: never resend it), or refused with the reason; a refused item doesn't block
    the others. Pass the preview's head as expected_head: if others wrote meanwhile, items are written on top, and
    an item relating to a record that changed meanwhile is refused as a conflict, naming it. Relations may name
    existing or same-batch ids. Each successful item reports preview or stored with body size, sections and
    revision. Put every section in that item's claim."""
    if not dry_run and not request_id:
        raise C.GatewayError("provide a stable request_id to commit a batch")
    receipts = []
    if isinstance(records, list):
        records = [dict(r) for r in records]
        for r in records:
            if isinstance(r, dict) and r.get("lean"):
                r["lean"], notes = await asyncio.to_thread(I.attach_verify_receipts, r["lean"])
                receipts += notes
    res = await R.call(me(), "/batch", {"records": records, "dry_run": dry_run, "commission": commission,
                       "participant_id": participant_id, "context": context, "request_id": request_id,
                       "expected_head": expected_head}, write=True)
    if receipts:
        res["verify_receipts"] = receipts
    return res


@mcp.tool()
async def research_relate(id: str, relation: str, target: str, commission: str | None = None, participant_id: str | None = None, context: str | None = None,
                          note: str | None = None, remove: bool = False,
                          retype_as: str | None = None, reason: str | None = None,
                          request_id: str | None = None, part: str | None = None, preserves: str | None = None,
                          bridge: list[dict] | None = None, complete: bool | None = None,
                          because: str | None = None, into: str | None = None) -> dict:
    """State a connection from record id to target (a newly seen connection is itself a discovery). Removing a
    relation (remove=true) or retyping it (with retype_as) is substantive and needs a reason.
    supersedes may say `because`: narrowed, corrected or withdrawn.
    relation="carries" states that record id (a current account) takes up `part` of the earlier
    record target ("all", a section heading, or a named claim), with `preserves` = "as_stated" or "reformulated"
    (note: the translation); `into` names the section of this account that now holds it (the earlier address then
    opens that section, and dependents of the earlier record rest on that section only); `complete=true` on the
    carry-over that finishes taking the target up (it then retires). Repeating an existing carry-over with `into`
    adds the section to it.
    Carrying a formal record over as_stated needs `bridge`: Lean declarations ({decl, build or source, path}) that
    derive its statement from this account. depends_on may name `part`: the section of the target it rests on,
    so that revising another section of a composed account does not expose it. A record may rest on several sections
    of one account (one depends_on per part); relating depends_on with a part to a target it already depends on
    as a whole narrows that dependence to the section. The gateway checks that an adopted bridge does not rest on the target's
    own declarations; an experimental bridge is marked for that check in its workspace."""
    body = {"id": id, "relation": relation, "target": target, "note": note, "commission": commission,
            "participant_id": participant_id, "context": context, "remove": remove, "retype_as": retype_as,
            "reason": reason, "request_id": request_id, "part": part, "preserves": preserves, "bridge": bridge,
            "complete": complete, "because": because, "into": into}
    if relation == "carries" and preserves == "as_stated" and bridge and not remove:
        body["bridge_check"] = await _bridge_check(target, bridge, commission)
    return await R.call(me(), "/relate", body, write=True)


async def _bridge_check(target: str, bridge: list[dict], commission: str | None) -> str:
    """Non-circularity: a bridge must not rest on the declarations of the record it retires."""
    got = await R.call(me(), "/get", {"id": target, "section": "sources", "commission": commission})
    old = {x.get("decl") for x in (got.get("lean") or []) if isinstance(x, dict)}
    unchecked, identity = [], []
    for x in bridge:
        name = x.get("decl") if isinstance(x, dict) else None
        if not name:
            continue
        if name in old:                       # a decomposition carries the very declaration: identity, not circularity
            identity.append(name)
            continue
        try:
            tr = await I.trace_dependencies(name, "uses", None, None, 5000, True, "auto")
        except Exception:  # noqa: BLE001 — not in the adopted build: experimental
            unchecked.append(name)
            continue
        hit = sorted(old & {r.get("name") for r in tr.get("reached", [])})
        if hit:
            raise C.GatewayError(f"bridge {name} rests on {hit}, declarations of the record it would retire: circular")
    bits = []
    if identity:
        bits.append("identity: " + ", ".join(identity) + " is the earlier record's own declaration, carried unchanged")
    if unchecked:
        bits.append("experimental bridge " + ", ".join(unchecked) + ": non-circularity not checked by the index; "
                    "check it in the workspace (CascadeLab DeclTrace, transitive uses) and say so in the note")
    rest = [x for x in bridge if isinstance(x, dict) and x.get("decl") not in identity + unchecked]
    if rest:
        bits.append("adopted bridge: transitive uses checked against the earlier record's declarations")
    return "; ".join(bits)


@mcp.tool()
async def research_maintain(id: str, reason: str, commission: str | None = None, participant_id: str | None = None, context: str | None = None,
                            concepts: list[str] | None = None, add_checked_against: list[str] | None = None,
                            mark_reviewed: bool = False, request_id: str | None = None,
                            index_citations: list[dict] | None = None, delete: str | None = None) -> dict:
    """Editorial maintenance: concepts, checked_against (add a later
    version once you have confirmed the record means the same under it), mark_reviewed (clears migrated; the
    Owner's review: refused except from the Owner's own connection, issued with --owner, which may write as
    participant `owner`). index_citations appends inspect_experimental.lean_citation receipts for exact names
    and pinned source files already cited in the record body. Original proof evidence and claim revisions are preserved.
    delete="<why>" (a commission's lead or archivist) removes the record from the corpus when it is false,
    redundant, unproductive or rests on a distinction no longer warranted, with or without a successor. Git keeps
    its text; nothing commemorates it. What depends_on it is exposed (warrant lost), anything it settled reopens, and
    its other relations are dropped. Keep any lesson its failure teaches in the current account it belongs to."""
    ch = {"concepts": concepts} if concepts is not None else {}
    return await R.call(me(), "/maintain", {"id": id, "reason": reason, "set": ch, "commission": commission,
                                            "participant_id": participant_id, "context": context,
                                            "add_checked_against": add_checked_against,
                                            "mark_reviewed": mark_reviewed, "index_citations": index_citations,
                                            "delete": delete,
                                            "request_id": request_id}, write=True)


@mcp.tool()
async def research_rekey(commission: str, participant_id: str, dry_run: bool = True, expected_head: str | None = None,
                         include_map: bool = False, request_id: str | None = None) -> dict:
    """The card-key migration (CE-09): every card with a dated id (YYYY-MM-DD-slug) gets a permanent key issued by
    the service, in one commit, by a commission's lead or the Owner. Its file, id, relations, settled_by, exact
    references in card text (not inside URLs) and its reviews' folder move to the key; the former ids are kept in
    research/keys/former-ids.json. An address change only: no revision, review, settlement or exposure changes, and
    history follows each card. dry_run (default) writes nothing: counts, a sample (former id → key — title),
    references kept (to deleted cards, inside URLs), any exception, and the head it read (include_map for the whole
    map). Apply with dry_run=false, expected_head (that head) and a stable request_id. Nothing left: nothing done."""
    if not dry_run and not (request_id and expected_head):
        raise C.GatewayError("provide expected_head (from the dry run) and a stable request_id to run the migration")
    return await R.call(me(), "/rekey", {"commission": commission, "participant_id": participant_id,
                                         "dry_run": dry_run, "expected_head": expected_head,
                                         "include_map": include_map, "request_id": request_id}, write=True)


async def verified_evidence(request_ids) -> list:
    """What the bank's ledger shows for each named draw: a completed close (`closed-draw`) or a concluded sealed
    examination (`sealed-examination`: the claim unsealed after the answers), and the commission it was drawn under.
    Read from the ledger here, so the memory never takes a caller's word for it. Withdrawn or failed draws don't
    qualify."""
    out = []
    for x in (request_ids or [])[:20]:
        if not isinstance(x, str) or not R.REQ_RE.match(x):
            raise C.GatewayError(f"evidence: request ids of draws; {C.REQUEST_ID_RULE.split(': ', 1)[1].split(' e.g.')[0]} "
                                 f"Got {str(x)[:70]!r}")
        code, res = await C.bank_request("POST", "/provenance", {"batch": x})
        if code != 200:
            out.append({"request_id": x, "kind": None, "why": f"no ledger record ({res.get('error')})"}); continue
        evs = res.get("events", [])
        com = next((e.get("commission") for e in evs if e.get("commission")), None)
        com = R.canonical(com) if R.is_commission_number(com) else com
        closed = any(e.get("event") == "close_batch" and e.get("exit", 0) == 0 and e.get("outcome") == "completed"
                     for e in evs)
        unsealed = any(e.get("event") == "unseal" and e.get("exit", 0) == 0 and e.get("batch") == x for e in evs)
        out.append({"request_id": x, "commission": com,
                    **({"claim_record": res["claim_record"]} if res.get("claim_record") else {}),
                    "kind": "sealed-examination" if unsealed else "closed-draw" if closed else None})
    return [e for e in out if e["kind"]] + [dict(e, rejected=True) for e in out if not e["kind"]]


@mcp.tool()
async def research_settle(id: str, state: str, reason: str, commission: str | None = None,
                          participant_id: str | None = None, claim_type: str | None = None, context: str | None = None,
                          settled_by: str | None = None, scope: str | None = None, evidence: list[str] | None = None,
                          conclusion: bool = False, prompted_by: str | None = None,
                          request_id: str | None = None) -> dict:
    """Change the state of a question, hypothesis or obligation: settled or withdrawn (settled_by names the
    record that settles it, often a decision: an answer, a counterexample, a theorem, a superseding question), or
    open again (prompted_by names what reopened it). Deliberate: nothing is ever settled automatically. Inside a
    commission only its lead (or the Owner) changes a state: specialists review, they don't settle. Adoption into
    Cascade is Will's, never a state here.
    The settlement keeps its grounds on the record: `scope` (the scope at which it is answered), `evidence` (draw
    request ids; the gateway reads each in the bank ledger and keeps only completed draws or concluded sealed
    examinations) and the record's reviews from other commissions (research_review). Search results and views
    show how each record was settled and whether it was independently examined.
    conclusion=true claims a CONCLUSION (commissioned research only), and the firm rule applies, by `claim_type`:
    formal (a mathematical statement: the record is graded formal with its Lean), interpretive (an account of the
    phenomena Cascade describes: `evidence` names a qualifying draw under this commission or one it continues), or
    both. Every conclusion also needs `scope` and a review from another commission (not this line, nor the record's
    own) that stands or narrows at the record's current revision, with none that fails. Draws never stand in for a
    proof, and a proof never establishes an interpretation. A later revision (a change to what the record depends
    on; other links are harmless) withdraws a conclusion (the record reopens, saying why) and marks an ordinary
    settlement as revised since."""
    body = {"id": id, "state": state, "reason": reason, "settled_by": settled_by, "prompted_by": prompted_by,
            "commission": commission, "participant_id": participant_id, "scope": scope,
            "conclusion": bool(conclusion), "claim_type": claim_type, "context": context, "request_id": request_id}
    if state == "settled" and evidence:
        body["_evidence"] = await verified_evidence(evidence)
    return await R.call(me(), "/settle", body, write=True)


@mcp.tool()
async def research_review(id: str, verdict: str, text: str, commission: str, participant_id: str,
                          scope: str | None = None, request_id: str | None = None) -> dict:
    """Review a record: your independent judgment of its claim, pinned to the record's current revision (shown by
    research_get) and never edited after filing. verdict: stands, narrowed (it stands at a narrower scope: give it
    in `scope`) or fails. text: what you checked and how (up to 20000 characters). A review counts as independent
    examination only when it comes from a commission other than the settling one (and the one that created the
    record), and only while the record's revision is unchanged. `commission` and `participant_id` (`lead`, or the id the lead issued
    you, e.g. critic-2) are required: refused unless the commission is open in the lab and the participant was
    issued in it; a stopped commission refuses its lead."""
    return await R.call(me(), "/review", {"id": id, "verdict": verdict, "text": text, "scope": scope,
                                          "commission": commission, "participant_id": participant_id,
                                          "request_id": request_id}, write=True)


# ---------------------------------------------------------------- commissions (in the research memory)
# A commission number is a phase letter and a three-digit index, A001 (Phase A) or B001 (Phase B); ChatGPT writes it
# with the commission. Historical numbers (B3-A14, RR-13, CE-01) keep working. The lab holds the commission's text, its participants, every filed
# return and, outside Phase A and B, the lead's handoff. Phase A and B keep their mathematics in the cards: no lead handoff, no lead report;
# a lead's openings return (openings-…) goes to the archivist only.

@mcp.tool()
async def commission_open(commission: str, text: str, title: str | None = None, continues: str | None = None,
                          request_id: str | None = None, store: str | None = None) -> dict:
    """Register a commission in the lab when its work begins. commission: its number, A001, B001 or C001 (a phase
    letter and an index; historical B3-A14 and the like still work); the letter is the phase and decides the lead's skill (A: phase-a-investigator, B: phase-b-synthesizer,
    C: phase-c-consolidator), returned as phase_skill. CT-01 etc. is a trial of Phase C, numbered apart from live C. RR-01 etc. opens a retrospective investigation without a development phase.
    store="edition:<name>" opens it in a working edition of the memory (Phase C): every later call naming it reaches the edition, never production. text: the commission as written (up to 60000 characters). continues: the commission this
    one continues, so its brief and its specialists' unread returns appear in commission_status (outside Phase A and B, its
    handoff too). The lead is participant `lead`."""
    res = await R.call(me(), "/commission/open", {"commission": commission, "text": text, "title": title,
                                                   "continues": continues, "request_id": request_id, "store": store},
                       write=True)
    if not store and isinstance(res, dict) and (leads := CA.for_text(text, limit=8)):
        res["structural_leads"] = {"leads": leads, "next": "sweep_candidates(query=…) for the full candidates; "
                                   "leads are syntactic matches to read, never findings"}
    return res


@mcp.tool(annotations=RO)
async def commission_status(commission: str, include_text: bool = False, include_openings: bool = False) -> dict:
    """Start here when taking up a commission: its record (phase, phase_skill, state, participants), its brief (the
    commission as registered: the questions asked) and its specialists' filed returns, unread first; for a continuing
    commission, the predecessor's brief and the returns no later commission has taken up. Phase A and B keep their
    mathematics in the current cards (`cards` says how to find them): no handoff or lead report is listed. Other
    commissions also show the lead's handoff. include_text=true includes the returns' text. commission="list"
    lists every registered commission and the next free number in each phase (next_A, next_B).
    In Phase A and B the commission's own status also lists the lead's openings returns, marked `openings`: questions
    the lead could not put into cards itself, for an archivist's PRESERVE pass to give homes in the cards. They are
    never shown in a successor's view of its predecessor. include_openings is accepted for compatibility and changes
    nothing."""
    if commission.strip().lower() == "list":
        res = await R.call(me(), "/commission/list", {})
        ids = res.get("ids") or []
        for ph in "AB":
            used = [int(i[1:]) for i in ids if re.fullmatch(rf"{ph}\d{{3}}", i)]
            res[f"next_{ph}"] = f"{ph}{(max(used) if used else 0) + 1:03d}"
        return res
    return await R.call(me(), "/commission/status", {"commission": commission, "include_text": include_text,
                                                      "include_openings": include_openings})


@mcp.tool(annotations=RO)
async def commission_preservation(commission: str, full: bool = False) -> dict:
    """What an archivist's PRESERVE pass still has to read for one commission: counts, the returns and lead writes
    outstanding, and with full=true every outstanding id and the `boundary` (returns, handoff, research log commit,
    mathematical revision) the pass must be given. A previous pass's COVERS marker counts only for what it names and
    only if its log commit still exists in this commission's history; a marker naming a commit that cannot be found
    covers nothing and is reported as unavailable. Read-only."""
    return await R.call(me(), "/commission/preservation", {"commission": commission, "full": full})


@mcp.tool(annotations=RO)
async def commission_covers(commission: str, returns: list[str] | None = None, handoff: bool = False,
                            log: str = "none") -> dict:
    """The COVERS line for a preservation pass, generated from what it actually read: the return ids examined,
    whether the handoff was read, and the log commit read through (the boundary from commission_preservation
    full=true, or "none"). Anything named that does not exist is refused, and nothing outside what is named is
    covered. Put the line in the pass's own return. Read-only."""
    return await R.call(me(), "/commission/covers", {"commission": commission,
                                                     "examined": {"returns": returns or [], "handoff": handoff,
                                                                  "log": log}})


@mcp.tool()
async def participant_issue(commission: str, role: str, purpose: str = "", request_id: str | None = None,
                            assigned_principal: str | None = None, issuer_participant: str | None = None,
                            requested_by: str | None = None) -> dict:
    """LEAD TOOL. Issue a participant id before dispatching a specialist: role plus its creation order in this
    commission (critic-1, critic-2, banker-1, ...). Give the id to the specialist with the commission number; it uses
    them as participant_id and commission on every bank, research and library call, and files its return under them.
    assigned_principal binds a recovery participant to its authenticated connection (default: the issuer).
    role: the specialist's type in lowercase (critic, formalizer, banker, librarian, archivist, ...). `lead`, `owner`
    and `informal` are never issued. A fresh participant under the same commission has the same authority ceiling as
    any other specialist, and issuing one never removes what an earlier participant was exposed to.
    issuer_participant: the issuing participant, recorded; it must be `lead` (or the Owner). requested_by: the
    specialist that saw the need for this one, recorded for attribution only; it confers nothing. A residual question
    kept as `purpose` identifies the fresh participant's work."""
    return await R.call(me(), "/commission/participant", {"commission": commission, "role": role, "purpose": purpose,
                                                           "assigned_principal": assigned_principal,
                                                           "issuer_participant": issuer_participant,
                                                           "requested_by": requested_by,
                                                           "request_id": request_id}, write=True)


@mcp.tool()
async def handoff_post(commission: str, participant_id: str, text: str, request_id: str | None = None) -> dict:
    """Not for Phase A or B commissions, which keep no handoff (refused): their mathematics goes in the cards.
    Engineering and other commissions: post or update the lead's handoff. Replaces the current text; every earlier
    version stays in the history. Allowed after the commission is stopped."""
    return await R.call(me(), "/commission/handoff", {"commission": commission, "participant_id": participant_id,
                                                       "text": text, "request_id": request_id}, write=True)


@mcp.tool()
async def return_file(commission: str, participant_id: str, report_request_id: str, text: str,
                      compacted: bool = False, request_id: str | None = None) -> dict:
    """A specialist files its report under the commission BEFORE its final message to the lead; put the returned
    return_id in ARTIFACTS. A lead may file a running specialist's report for it, under the specialist's id. Returns
    are never edited or deleted after filing, and are held for the next investigator if the lead has stopped.
    participant_id: the id the lead issued (e.g. critic-2). In Phase A and B the lead files no report of its own;
    `lead` is accepted only for an openings return (report_request_id openings-…): questions, extensions, conjectures
    or limitations worth keeping that the lead could not put into cards itself (at the end, or stopped), each with
    what it asks, why it matters, what is known and what it connects to. Mathematics only, no account of the run; the
    archivist reconciles it with the cards and successors never see it. report_request_id: the request id of the
    work reported. compacted=true if your own context was compacted (you then stop after filing)."""
    return await R.call(me(), "/commission/return", {"commission": commission, "participant_id": participant_id,
                                                      "report_request_id": report_request_id, "text": text,
                                                      "compacted": compacted, "request_id": request_id}, write=True)


@mcp.tool()
async def return_mark(commission: str, return_ids: list[str], by_commission: str, taken_up: bool = False,
                      participant_id: str = "lead", request_id: str | None = None) -> dict:
    """Mark returns of `commission` as read by `by_commission` (this commission or a later one), or with
    taken_up=true as taken up by a LATER commission. Returns themselves never change. `by_commission` must be open in
    the lab and `participant_id` (default `lead`) issued in it; a stopped commission refuses its lead."""
    return await R.call(me(), "/commission/mark", {"commission": commission, "return_ids": return_ids,
                                                    "by_commission": by_commission, "taken_up": taken_up,
                                                    "participant_id": participant_id,
                                                    "request_id": request_id}, write=True)


@mcp.tool()
async def commission_stop(commission: str, reason: str, request_id: str | None = None) -> dict:
    """Stop a commission: the ordinary end of one, when its lead finishes or its session ends. A lead stops its own;
    a successor or engineering session stops a finished one it finds left open. Afterwards only specialists' returns
    (and, outside Phase A and B, the handoff; in Phase A and B, the lead's openings return) and one preserving
    archivist are accepted, so late specialist work is still filed; a continuing commission takes it up. Nothing
    further is owed: stopped is the ordinary final state (Owner, 19 Dec 2026)."""
    return await R.call(me(), "/commission/state", {"commission": commission, "state": "stopped", "reason": reason,
                                                     "request_id": request_id}, write=True)


@mcp.tool()
async def commission_close(commission: str, reason: str, reopen: bool = False, request_id: str | None = None) -> dict:
    """Close a commission as an immutable record: afterwards nothing more can be written under it, not even a late
    specialist return. Exceptional; the ordinary end is commission_stop. reopen=true reopens a closed (or stopped)
    one, with the reason kept. Leads and successors may do either; a commission the Owner's own connection closed is
    reopened only by the Owner. reason: why, kept on the record."""
    p = me()
    return await R.call(p, "/commission/state", {"commission": commission, "state": "open" if reopen else "closed",
                                                 "reason": reason, "request_id": request_id}, write=True)


async def commission_transcript(commission: str, session_id: str, transcript: str | None = None,
                                transcript_gz_b64: str | None = None, truncated_head_chars: int = 0,
                                agent_id: str | None = None, participant_id: str | None = None,
                                trigger: str | None = None) -> dict:
    """REST only (the compaction hook): keep a compacted session's transcript on the server under the commission.
    Never committed or pushed, since it may hold reader packets."""
    return await R.call(me(), "/commission/transcript", {"commission": commission, "session_id": session_id,
                                                         "agent_id": agent_id, "participant_id": participant_id,
                                                         "trigger": trigger, "transcript": transcript,
                                                         "transcript_gz_b64": transcript_gz_b64,
                                                         "truncated_head_chars": truncated_head_chars},
                        write=True)


# ---------------------------------------------------------------- CascadeLibrary (library.py; its own service)

LIBRARY_REST = L.register(mcp, me, RO)


# ---------------------------------------------------------------- CascadeLessons (lessons.py; its own service)

LESSONS_REST = LS.register(mcp, me, RO)
ATLAS_REST = AT.register(mcp, me, RO)
OPS_REST = OPS.register(mcp, me, RO)
RELEASE_REST = RL.register(mcp, me, RO, R.bind)


# ---------------------------------------------------------------- the request-id rule, on every tool that takes one

REQUEST_ID_PARAMS = {"request_id", "report_request_id", "batch", "batch_or_request_id", "evidence"}


def document_request_ids(server):
    """Append C.REQUEST_ID_RULE to every tool with a request-id parameter, so no tool (present or future) lacks it."""
    for t in server._tool_manager.list_tools():
        props = (t.parameters or {}).get("properties", {})
        if REQUEST_ID_PARAMS & set(props) and C.REQUEST_ID_RULE not in (t.description or ""):
            t.description = (t.description or "").rstrip() + "\n" + C.REQUEST_ID_RULE
    return server


document_request_ids(mcp)

# Commission parameters: stated once per tool, by class (design #79 step 3, and the Owner's informal-work rule).
COMMISSION_OPTIONAL = {"workspace_create", "file_write", "file_edit", "workspace_sync", "workspace_retire", "bank_open", "bank_find", "bank_casebook", "bank_survey",
                       "bank_note", "bank_add", "bank_flag", "research_record", "research_record_batch", "research_relate", "research_maintain",
                       "research_settle", "library_register"}
COMMISSION_REQUIRED = {"workspace_publish", "bank_draw", "bank_seal", "bank_answers", "bank_unseal", "bank_amend",
                       "bank_close", "bank_retire", "research_review", "research_rekey", "library_rebuild",
                       "library_export"}
COMMISSION_RULES = {
    "optional": ("Commission: optional. Informal work (a conversation, exploration) leaves `commission` and "
                 "`participant_id` out and is recorded under your connection; inside a commission give both (`lead` or "
                 "the id the lead issued you)."),
    "required": ("Commission: required. `commission` (e.g. B001, CE-01) and `participant_id` (`lead` or the id the "
                 "lead issued you); a stopped commission refuses its lead.")}


def document_commissions(server):
    for t in server._tool_manager.list_tools():
        kind = "optional" if t.name in COMMISSION_OPTIONAL else "required" if t.name in COMMISSION_REQUIRED else None
        if kind and COMMISSION_RULES[kind] not in (t.description or ""):
            t.description = (t.description or "").rstrip() + "\n" + COMMISSION_RULES[kind]


document_commissions(mcp)


# ============================================================ REST (CLI) and auth

REST = {
    "status": (op_status, False), "lab_usage": (lambda days=7, since=None, until=None: (me(), U.report(since=since, until=until, days=days))[1], False),
    "ws_create": (op_ws_create, True), "ws_list": (lambda: (me(), C.list_ws())[1], False),
    "workspace_list": (lambda **k: (me(), C.list_ws_page(**k))[1], False),
    "workspace_status": (workspace_status, False),
    "ws_retire": (op_ws_retire, True),
    "file_read": (lambda workspace, path: (C.require(me(), "lean"), {"content": C.read_file(workspace, path)})[1], False),
    "file_write": (op_file_write, True), "file_edit": (op_file_edit, True),
    "file_list": (lambda workspace, path="": (C.require(me(), "lean"), C.list_dir(workspace, path))[1], False),
    "lean_check": (op_lean_check, True), "lean_verify": (op_lean_verify, True), "lean_snippet": (op_lean_snippet, True), "lab": (op_lab, True),
    "python": (op_python, True), "lake": (op_lake, True), "beam": (op_beam, True), "beam_tools": (op_beam_tools, True),
    "decl_lookup": (lambda query, build=None, limit=20: (C.require(me(), "inspect"), I.search_theorems(query, build, None, limit))[1], False),
    "publish": (op_publish, True), "sync": (op_sync, True),
    "job_cancel": (lambda job: (C.require(me(), "research"), C.cancel_job(job))[1], True),
    "bank_draw": (op_bank_draw, True), "bank_status": (op_bank_status, True), "bank_close": (op_bank_close, True),
    "search_theorems": (lambda query, build=None, limit=20, match="name": (C.require(me(), "inspect"), I.search_theorems(query, build, None, limit, match=match))[1], False),
    "sweep_candidates": (sweep_candidates, False), "sweep_mark": (sweep_mark, False),
    "inspect_experimental": (inspect_experimental, True),
    "inspect_definition": (lambda name, build=None, release=None: (C.require(me(), "inspect"), I.inspect_definition(name, build, release))[1], True),
    "compare_unfolded": (compare_unfolded, True),
    "find_related_mathlib_results": (find_related_mathlib_results, True),
    "trace_dependencies": (lambda name, direction="uses", build=None, release=None, limit=200, transitive=False, method="auto": (C.require(me(), "inspect"), I.trace_dependencies(name, direction, build, release, limit, transitive, method))[1], True),
    "compare_versions": (lambda module_or_path, sources=None: (C.require(me(), "inspect"), I.compare_versions(module_or_path, sources))[1], False),
    "source_read": (source_read, False),
    "source_list": (lambda path="", release=None, source=None: (C.require(me(), "source"), I.source_list(path, release, source))[1], False),
    "retrieve_draw": (retrieve_draw, True),
    "provenance": (lambda batch: bank_call("/provenance", {"batch": batch}), True),
    "bank_add": (op_bank_add, True), "bank_open": (op_bank_open, True), "bank_note": (op_bank_note, True),
    "bank_flag": (op_bank_flag, True), "bank_retire": (op_bank_retire, True), "bank_exposure": (op_bank_exposure, True),
    "bank_find": (op_bank_find, True), "bank_seal": (op_bank_seal, True), "bank_answers": (op_bank_answers, True),
    "bank_unseal": (op_bank_unseal, True), "bank_amend": (op_bank_amend, True),
    "bank_catalogue": (op_bank_catalogue, True), "bank_casebook": (op_bank_casebook, True),
    "bank_survey": (op_bank_survey, True),
    "research_on": (research_on, True), "research_search": (research_search, True), "research_get": (research_get, True),
    "research_history": (research_history, True), "research_view": (research_view, True),
    "research_between": (research_between, True), "research_partners": (research_partners, True),
    "research_changes": (research_changes, True),
    "research_log": (research_log, True), "research_reuse": (research_reuse, True), "research_grounds": (research_grounds, True),
    "research_revise": (research_revise, True),
    "research_schema": (research_schema, True), "research_status": (research_status, True),
    "research_validate": (research_validate, True), "research_record": (research_record, True),
    "commission_open": (commission_open, True), "commission_status": (commission_status, True),
    "participant_issue": (participant_issue, True), "commission_preservation": (commission_preservation, True),
    "commission_covers": (commission_covers, True), "handoff_post": (handoff_post, True),
    "return_file": (return_file, True), "return_mark": (return_mark, True), "commission_stop": (commission_stop, True),
    "commission_close": (commission_close, True), "commission_transcript": (commission_transcript, True),
    "research_relate": (research_relate, True), "research_maintain": (research_maintain, True),
    "research_rekey": (research_rekey, True),
    "research_record_batch": (research_record_batch, True), "research_settle": (research_settle, True), "research_review": (research_review, True),
}
CARD_WRITES = {"research_record", "research_record_batch", "research_revise"}
ATTRIBUTION_ONLY = ("commission", "participant_id")
REST.update(LIBRARY_REST)
REST.update(LESSONS_REST)
REST.update(ATLAS_REST)
REST.update(OPS_REST)
REST.update(RELEASE_REST)


async def rest(request: Request):
    name = request.path_params["op"]
    if name not in REST:
        return JSONResponse({"ok": False, "error": "unknown operation"}, 404)
    fn, is_async = REST[name]
    t0, outcome, err, args = time.time(), "ok", None, {}
    try:
        args = await request.json() if request.method == "POST" else {}
        if not isinstance(args, dict):
            raise C.GatewayError("body must be a JSON object")
        call = dict(args)
        _set_call(name, args)
        if name in CARD_WRITES:
            R.check_card_fields(fn, args)
        try:                                   # attribution fields are recorded; an operation that has no use for them
            params = pyinspect.signature(fn).parameters        # doesn't receive them
            if not any(p.kind == p.VAR_KEYWORD for p in params.values()):
                for k in ATTRIBUTION_ONLY:
                    if k not in params:
                        call.pop(k, None)
        except (TypeError, ValueError):
            pass
        res = fn(**call)
        if is_async or hasattr(res, "__await__"):
            res = await res
        return JSONResponse({"ok": True, "result": res})
    except TypeError as e:
        outcome, err = "error", f"bad arguments: {e}"
        return JSONResponse({"ok": False, "error": f"bad arguments: {e}"}, 400)
    except C.GatewayError as e:
        outcome, err = "error", str(e)
        return JSONResponse({"ok": False, "error": str(e)}, e.status)
    except asyncio.CancelledError:
        outcome = "cancelled"
        raise
    except Exception as e:  # noqa: BLE001
        outcome, err = "error", f"internal error: {type(e).__name__}"
        return JSONResponse({"ok": False, "error": f"internal error: {type(e).__name__}"}, 500)
    finally:
        U.record("rest", name, args, PRINCIPAL.get(), outcome, err, time.time() - t0)


async def healthz(request: Request):
    return JSONResponse({"ok": True, "service": "cascade-lab-gateway"})


ALERTS_FILE = C.STATE / "alerts.json"


async def status_alerts(request: Request):
    """Public: what has failed or gone stale on the server (failed cascade units, backups, the restore drill), as
    `cascade-ops alerts --write` last recorded it every 30 minutes. Read by the repository's alert workflow, which
    opens, deduplicates and closes GitHub issues labelled `alert`. Holds no secrets."""
    try:
        d = json.loads(ALERTS_FILE.read_text())
    except (OSError, ValueError) as e:
        return JSONResponse({"ok": False, "error": f"no alert snapshot: {type(e).__name__}"}, 503)
    age = time.time() - ALERTS_FILE.stat().st_mtime
    if age > 2 * 3600:
        d.setdefault("alerts", []).append({"key": "alerts-stale", "title": "the server's alert check has not run "
                                           "for over 2 hours", "detail": f"snapshot {int(age)} s old"})
    return JSONResponse({"ok": True, **d})


class Auth:
    """Bearer-token gate for everything except /healthz; sets the request's principal."""

    def __init__(self, app):
        self.app = app

    async def __call__(self, scope, receive, send):
        if scope["type"] != "http" or scope["path"] in ("/atlas", "/status/alerts") or \
                scope["path"].startswith(O.PUBLIC_PREFIXES + (LS.PUBLIC_PREFIX, AT.PUBLIC_PREFIX)):
            return await self.app(scope, receive, send)
        hdr = dict(scope["headers"]).get(b"authorization", b"").decode()
        p = C.authenticate(hdr)
        if p is None:
            r = JSONResponse({"ok": False, "error": "authentication required"}, 401,
                             headers={"WWW-Authenticate": O.www_authenticate("invalid_token" if hdr else None,
                                                                             path=scope["path"])})
            return await r(scope, receive, send)
        tok = PRINCIPAL.set(p)
        try:
            return await self.app(scope, receive, send)
        finally:
            PRINCIPAL.reset(tok)


hosts = ["127.0.0.1:*", "localhost:*"] + ([HOSTNAME, f"{HOSTNAME}:*"] if HOSTNAME else [])
_security = TransportSecuritySettings(enable_dns_rebinding_protection=True, allowed_hosts=hosts, allowed_origins=[])
mcp_app = mcp.streamable_http_app(streamable_http_path="/mcp", stateless_http=True, json_response=True,
                                  transport_security=_security)

# The Cascade Ops connector (/ops/mcp): the ops tools alone, for a claude.ai connector of its own whose OAuth grant is
# ops-only (oauth.OPS_RESOURCE). Claude's per-tool permissions (Needs approval) then put each deploy in front of the
# Owner, on any device; research connections never list these tools. ops_connect_code stays off it: minting
# connection codes is not something to approve from a phone card.
ops_mcp = RecordedMCP("cascade-ops", instructions=(
    "Cascade server operations: ops_status and ops_deploy_log before anything else (other agents deploy too), "
    "ops_deploy for a commit merged to main (e2e follows), ops_e2e, ops_health, ops_reconcile, ops_backup_drill, "
    "ops_native_check. Research tools are on the Cascade Lab connector."), version="1.0.0")
OPS.register(ops_mcp, me, RO)
ops_mcp.remove_tool("ops_connect_code")
ops_app = ops_mcp.streamable_http_app(streamable_http_path="/mcp", stateless_http=True, json_response=True,
                                      transport_security=_security)


async def _probe_sweeper():
    """Mode B probes retire after 14 days unused (#251): checked at start and every six hours."""
    while True:
        try:
            await asyncio.to_thread(RL.retire_idle_probes)
        except Exception as e:  # noqa: BLE001 — the sweep must never take the gateway down
            print(f"probe idle retirement: {e}", flush=True)
        await asyncio.sleep(6 * 3600)


async def _warm_shapes():
    """Build the active build's statement shapes (about 4 s, 4 MB) off the event loop at startup."""
    try:
        def warm():
            idx, _ = I.ref_index(I.resolve_build(None, None)[1])
            return idx.shapes["secs"] if idx is not None else None
        print(f"shape index ready in {await asyncio.to_thread(warm)} s", flush=True)
    except Exception as e:  # noqa: BLE001 — a cold cache only makes the first shape search slower
        print(f"shape index warm-up skipped: {type(e).__name__}: {e}", flush=True)
    try:
        print(f"structural sweep: {(await CA.run_sweep())['run']}", flush=True)    # no-op when inputs are unchanged
    except Exception as e:  # noqa: BLE001 — the sweep reruns after the next experimental pass
        print(f"structural sweep skipped: {type(e).__name__}: {e}", flush=True)


@contextlib.asynccontextmanager
async def _lifespan(app):
    C.ADMISSION.start_publishing()   # only the serving gateway writes jobs-active.json (never cascade-admin or tests)
    sweeper = asyncio.create_task(_probe_sweeper())
    warming = asyncio.create_task(_warm_shapes())
    holds = asyncio.create_task(C.ADMISSION.watch())   # acknowledges admission holds even while idle (CE-21 L0)
    expindex = asyncio.create_task(EX.worker())        # experimental structural index (CASCADE-EXPINDEX-1)
    try:
        async with mcp_app.router.lifespan_context(app), ops_app.router.lifespan_context(app):
            yield
    finally:
        sweeper.cancel(); warming.cancel(); holds.cancel(); expindex.cancel()

inner = Starlette(routes=[Route("/healthz", healthz), Route("/status/alerts", status_alerts), *O.ROUTES, *LS.ROUTES, *AT.ROUTES, Route("/api/v1/{op}", rest, methods=["GET", "POST"]),
                          Mount("/ops", app=ops_app), Mount("/", app=mcp_app)], lifespan=_lifespan)
app = Auth(inner)
