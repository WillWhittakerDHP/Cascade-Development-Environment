"""Cascade Lab gateway: authenticated MCP (Streamable HTTP at /mcp) and REST (/api/v1/…) over the same operations.

Run: uvicorn cascade_gateway.app:app --host 127.0.0.1 --port 8471   (Caddy terminates TLS in front of it)
Every request must carry `Authorization: Bearer <token>` except GET /healthz. Tokens carry scopes:
research (workspaces, Lean, Lab, Beam, publishing), bank (case-bank draws), admin.
"""
from __future__ import annotations

import contextvars, json, os, uuid
from typing import Any

from starlette.applications import Starlette
from starlette.requests import Request
from starlette.responses import JSONResponse
from starlette.routing import Mount, Route

from mcp.server.mcpserver import MCPServer
from mcp.server.transport_security import TransportSecuritySettings

from . import core as C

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

def op_status():
    me()
    import shutil
    du = shutil.disk_usage(str(C.ROOT))
    load = os.getloadavg()
    mem = dict(line.split(":", 1) for line in open("/proc/meminfo").read().splitlines()[:3])
    return {"cascade": C.foundations_summary(), "workspaces": len([w for w in C.list_ws() if not w.get("retired_at")]),
            "disk_free_gb": round(du.free / 1e9, 1), "load": [round(x, 2) for x in load],
            "mem": {k: v.strip() for k, v in mem.items()}, "principal": me().name, "scopes": me().scopes}


def op_ws_create(workspace: str, base: str = "research/book-iii", branch: str | None = None,
                 release: str | None = None, build: str | None = None, purpose: str = ""):
    return C.create_ws(me(), workspace, base=base, branch=branch, release=release, build=build, purpose=purpose)


async def op_lean_check(workspace: str, files: list[str], connected: bool = False):
    C.require(me(), "research")
    if not files or len(files) > 64:
        raise C.GatewayError("give 1-64 workspace .lean paths")
    rec, out, err = await C.run_job(workspace, "elab", ["build" if connected else "check", *files])
    return {"job": rec, "report": C.parse_json_tail(out) or {"raw_stdout": out[-4000:]}, "stderr_tail": err[-2000:]}


async def op_lean_snippet(workspace: str, code: str):
    C.require(me(), "research")
    rec, out, err = await C.run_job(workspace, "elab", ["snippet"], stdin=code, timeout=900)
    return {"job": rec, "report": C.parse_json_tail(out) or {"raw_stdout": out[-4000:]}, "stderr_tail": err[-2000:]}


async def op_lab(workspace: str, args: list[str], timeout: int = 1800):
    C.require(me(), "research")
    rec, out, err = await C.run_job(workspace, "lab", list(args), timeout=min(timeout, 3600))
    return {"job": rec, "stdout": out[-60000:], "stderr_tail": err[-4000:]}


async def op_python(workspace: str, script: str, args: list[str] | None = None, timeout: int = 1800):
    C.require(me(), "research")
    rec, out, err = await C.run_job(workspace, "python", [script, *(args or [])], timeout=min(timeout, 3600))
    return {"job": rec, "stdout": out[-60000:], "stderr_tail": err[-4000:]}


async def op_lake(workspace: str, args: list[str], timeout: int = 3600):
    C.require(me(), "research")
    if not args or args[0] not in ("build", "env", "query", "lean", "check-build", "print-paths"):
        raise C.GatewayError("lake subcommands: build, env, query, lean, check-build")
    rec, out, err = await C.run_job(workspace, "lake", list(args), timeout=min(timeout, 3600))
    return {"job": rec, "stdout": out[-60000:], "stderr_tail": err[-8000:]}


async def op_beam(workspace: str, tool: str, arguments: dict | None = None):
    C.require(me(), "research")
    s = C.BEAM.get(workspace)
    return {"workspace": workspace, "tool": tool, "result": await s.call(tool, arguments or {})}


async def op_beam_tools(workspace: str):
    C.require(me(), "research")
    s = C.BEAM.get(workspace)
    if s.tools is None:
        await s.call("beam_version", {})
    return {"tools": [{"name": t["name"], "description": (t.get("description") or "")[:400],
                       "arguments": list((t.get("inputSchema") or {}).get("properties", {}))} for t in s.tools]}


async def op_bank_draw(families: int, commission: str, participant_id: str, purpose: str,
                       request_id: str | None = None, role: str = "investigator", kind: str = "evaluation",
                       claim: str | None = None, questions: list[str] | None = None,
                       allow_exploratory_discovery: bool = False):
    C.require(me(), "bank")
    body = {"request_id": request_id or f"{me().name[:16]}-{uuid.uuid4().hex[:16]}", "families": families,
            "commission": commission, "participant_id": participant_id, "purpose": purpose, "role": role,
            "kind": kind, "allow_exploratory_discovery": allow_exploratory_discovery}
    if claim:
        body["claim"] = claim
    if questions:
        body["questions"] = questions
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
    return request_id or f"{op}-{me().name[:12]}-{uuid.uuid4().hex[:16]}"


async def op_bank_add(case: dict | None = None, participant_id: str = "claude", request_id: str | None = None):
    if not case:
        return await bank_call("/brief", {})
    r = rid(request_id, "add")
    return dict(await bank_call("/add", {"request_id": r, "case": case, "participant_id": participant_id}),
                request_id_to_retry_with=r)


async def op_bank_open(case_id: str, reason: str, participant_id: str = "claude", commission: str | None = None,
                       purpose: str | None = None, request_id: str | None = None):
    r = rid(request_id, "open")
    return dict(await bank_call("/open", {"request_id": r, "case_id": case_id, "reason": reason, "participant_id":
                                          participant_id, "commission": commission, "purpose": purpose}),
                request_id_to_retry_with=r)


async def op_bank_note(case_id: str, commission: str, purpose: str, participant_id: str = "claude",
                       reference: str | None = None, request_id: str | None = None):
    return await bank_call("/note", {"request_id": rid(request_id, "note"), "case_id": case_id, "commission": commission,
                                     "purpose": purpose, "participant_id": participant_id, "reference": reference})


async def op_bank_flag(case_id: str, text: str, participant_id: str = "claude", request_id: str | None = None):
    return await bank_call("/flag", {"request_id": rid(request_id, "flag"), "case_id": case_id, "text": text,
                                     "participant_id": participant_id})


async def op_bank_retire(case_id: str, reason: str, participant_id: str = "claude", request_id: str | None = None):
    return await bank_call("/retire", {"request_id": rid(request_id, "retire"), "case_id": case_id, "reason": reason,
                                       "participant_id": participant_id})


async def op_bank_exposure(ids: list[str] | None = None):
    return await bank_call("/exposure", {"ids": ids or []})


async def op_bank_status():
    C.require(me(), "bank")
    code, res = await C.bank_request("GET", "/status")
    return res


async def op_bank_close(batch: str, outcome: str, participant_id: str):
    C.require(me(), "bank")
    code, res = await C.bank_request("POST", "/close", {"batch": batch, "outcome": outcome, "participant_id": participant_id})
    return res


# ============================================================ MCP

mcp = MCPServer("cascade-lab", instructions=(
    "Cascade's persistent mathematical laboratory. Start with lab_status, then workspace_create (or "
    "workspace_list to resume). Edit with file_write, elaborate with lean_check, interact with Lean through "
    "beam (Lean Beam operations; list them with beam_tools), search inherited mathematics with decl_lookup, "
    "run CascadeLab with lab, and use the living case bank: bank_draw (independent family draws), bank_open, "
    "bank_add (call empty for the authoring brief), bank_note, bank_flag, bank_retire, bank_exposure. Nothing is published "
    "until workspace_publish. Checks are fresh elaboration against a cached, source-bound foundation build."),
    version="1.0.0")


@mcp.tool()
def lab_status() -> dict:
    """Server health, the active Cascade release and its builds, and your token's scopes."""
    return op_status()


@mcp.tool()
def workspace_create(workspace: str, base: str = "research/book-iii", branch: str | None = None,
                     release: str | None = None, build: str | None = None, purpose: str = "") -> dict:
    """Create a persistent research workspace (a checkout of `branch`, default lab/<workspace>, started from `base`)
    pinned to a Cascade build: by default the active release's ordinary build. Ready immediately — Lean, Mathlib
    and the compiled foundation are shared, nothing is downloaded or recompiled."""
    return op_ws_create(workspace, base, branch, release, build, purpose)


@mcp.tool()
def workspace_list() -> list:
    """All workspaces with their branch, pinned release/build and last use."""
    me(); return C.list_ws()


@mcp.tool()
def workspace_retire(workspace: str) -> dict:
    """Stop a workspace's services and move its files aside (nothing is deleted)."""
    return C.retire_ws(me(), workspace)


@mcp.tool()
def file_read(workspace: str, path: str) -> str:
    """Read a text file from the workspace checkout (path relative to the repository root)."""
    C.require(me(), "research"); return C.read_file(workspace, path)


@mcp.tool()
def file_write(workspace: str, path: str, content: str) -> dict:
    """Create or replace a text file in the workspace checkout (atomic)."""
    C.require(me(), "research"); return C.write_file(workspace, path, content)


@mcp.tool()
def file_list(workspace: str, path: str = "") -> list:
    """List a directory of the workspace checkout."""
    C.require(me(), "research"); return C.list_dir(workspace, path)


@mcp.tool()
async def lean_check(workspace: str, files: list[str], connected: bool = False) -> dict:
    """Freshly elaborate research Lean files (and their local imports) against the workspace's foundation, with the
    research admission audit (no sorryAx). connected=true also checks every workspace module importing them.
    Returns per-module diagnostics, axioms and timings."""
    return await op_lean_check(workspace, files, connected)


@mcp.tool()
async def lean_snippet(workspace: str, code: str) -> dict:
    """Elaborate a scratch Lean module (may `import Cascade.…`, Mathlib, …); nothing is saved."""
    return await op_lean_snippet(workspace, code)


@mcp.tool()
async def beam(workspace: str, tool: str, arguments: dict | None = None) -> dict:
    """Call a Lean Beam operation (lean_sync, lean_goals, lean_run_at, lean_hover, lean_workspace_symbols, …) in
    the workspace's warm Lean session. Paths are relative to the workspace's foundation project; research files are
    under W/ (the workspace checkout). The `workspace` argument of Beam itself is supplied by the gateway."""
    return await op_beam(workspace, tool, arguments)


@mcp.tool()
async def beam_tools(workspace: str) -> dict:
    """List the Lean Beam operations available through `beam`, with their argument names."""
    return await op_beam_tools(workspace)


@mcp.tool()
def decl_lookup(query: str, build: str | None = None, limit: int = 20) -> dict:
    """Search declarations of a Cascade build (default: the active release's ordinary build) and full Mathlib:
    exact, prefix and substring matches on fully qualified names, with module and kind."""
    C.require(me(), "research")
    bid = C.foundation_identity(build)["build_id"] if build else None
    return C.directory_lookup(query, bid, min(max(limit, 1), 200))


@mcp.tool()
async def lab(workspace: str, args: list[str], timeout: int = 1800) -> dict:
    """Run a CascadeLab instrument from the workspace checkout (e.g. ["capabilities"], ["selftest"]), sandboxed."""
    return await op_lab(workspace, args, timeout)


@mcp.tool()
async def python_script(workspace: str, script: str, args: list[str] | None = None, timeout: int = 1800) -> dict:
    """Run a Python experiment script that lives in the workspace (sandboxed: no network, workspace-only)."""
    return await op_python(workspace, script, args, timeout)


@mcp.tool()
async def lake(workspace: str, args: list[str], timeout: int = 3600) -> dict:
    """Run Lake in the workspace's own copy-on-write foundation project (build, env, query, lean, check-build)."""
    return await op_lake(workspace, args, timeout)


@mcp.tool()
def workspace_publish(workspace: str, message: str, push: bool = True) -> dict:
    """Commit the workspace's changes and push them to its branch on GitHub. Refuses protected branches and
    anything that looks like case-bank material."""
    return C.publish(me(), workspace, message, push)


@mcp.tool()
def workspace_sync(workspace: str) -> dict:
    """Fast-forward the workspace to its branch on GitHub (refuses if there are unpublished changes)."""
    return C.sync_from_remote(me(), workspace)


@mcp.tool()
async def job_cancel(job: str) -> dict:
    """Stop a running job (its id is in every job result)."""
    C.require(me(), "research"); return await C.cancel_job(job)


@mcp.tool()
async def bank_draw(families: int, commission: str, participant_id: str, purpose: str,
                    request_id: str | None = None, role: str = "investigator", kind: str = "evaluation",
                    claim: str | None = None, questions: list[str] | None = None,
                    allow_exploratory_discovery: bool = False) -> dict:
    """Draw independent case families from the protected Gen 9 bank and receive only the reader packet (original
    narratives + neutral questions) and provenance. Retry with the returned request id after any interruption: the
    same id never draws twice. Labels are qualified; missing history is never treated as 'unseen'."""
    return await op_bank_draw(families, commission, participant_id, purpose, request_id, role, kind, claim,
                              questions, allow_exploratory_discovery)


@mcp.tool()
async def bank_add(case: dict | None = None, participant_id: str = "claude", request_id: str | None = None) -> dict:
    """Add a case to the living bank. Call with no case to get the authoring brief. With a case
    ({"original": …, optional "family" for a sibling, "corrects" for a correction, labels and any optional
    fields}) it is saved and its new ID returned. Authoring is recorded as your exposure."""
    return await op_bank_add(case, participant_id, request_id)


@mcp.tool()
async def bank_open(case_id: str, reason: str, participant_id: str = "claude", commission: str | None = None,
                    purpose: str | None = None, request_id: str | None = None) -> dict:
    """Open a known case (regression, rereading, comparison). The opening and exactly what was shown are recorded."""
    return await op_bank_open(case_id, reason, participant_id, commission, purpose, request_id)


@mcp.tool()
async def bank_note(case_id: str, commission: str, purpose: str, participant_id: str = "claude",
                    reference: str | None = None, request_id: str | None = None) -> dict:
    """Record a use of a case that happened outside the bank (e.g. seen in another investigation)."""
    return await op_bank_note(case_id, commission, purpose, participant_id, reference, request_id)


@mcp.tool()
async def bank_flag(case_id: str, text: str, participant_id: str = "claude", request_id: str | None = None) -> dict:
    """Flag a flaw in a case (it stays drawable; correct or retire it if it should not be)."""
    return await op_bank_flag(case_id, text, participant_id, request_id)


@mcp.tool()
async def bank_retire(case_id: str, reason: str, participant_id: str = "claude", request_id: str | None = None) -> dict:
    """Withdraw a case and its correction chain from future draws; it stays openable for earlier investigations."""
    return await op_bank_retire(case_id, reason, participant_id, request_id)


@mcp.tool()
async def bank_exposure(ids: list[str] | None = None) -> dict:
    """Known exposure for case IDs or families (openings, draws, outside uses, flags, retirement, corrections) and
    the ledger's unresolved history; with no ids, a whole-bank summary. Missing history is not evidence of 'unseen'."""
    return await op_bank_exposure(ids)


@mcp.tool()
async def bank_status() -> dict:
    """Ledger head, event count, open batches and unresolved history (no narratives)."""
    return await op_bank_status()


@mcp.tool()
async def bank_close(batch: str, outcome: str, participant_id: str) -> dict:
    """Close a drawn batch with an outcome note when the comparison is finished."""
    return await op_bank_close(batch, outcome, participant_id)


# ============================================================ REST (CLI) and auth

REST = {
    "status": (op_status, False), "ws_create": (op_ws_create, False), "ws_list": (lambda: (me(), C.list_ws())[1], False),
    "ws_retire": (lambda workspace: C.retire_ws(me(), workspace), False),
    "file_read": (lambda workspace, path: (C.require(me(), "research"), {"content": C.read_file(workspace, path)})[1], False),
    "file_write": (lambda workspace, path, content: (C.require(me(), "research"), C.write_file(workspace, path, content))[1], False),
    "file_list": (lambda workspace, path="": (C.require(me(), "research"), C.list_dir(workspace, path))[1], False),
    "lean_check": (op_lean_check, True), "lean_snippet": (op_lean_snippet, True), "lab": (op_lab, True),
    "python": (op_python, True), "lake": (op_lake, True), "beam": (op_beam, True), "beam_tools": (op_beam_tools, True),
    "decl_lookup": (lambda query, build=None, limit=20: (C.require(me(), "research"), C.directory_lookup(
        query, C.foundation_identity(build)["build_id"] if build else None, limit))[1], False),
    "publish": (lambda workspace, message, push=True: C.publish(me(), workspace, message, push), False),
    "sync": (lambda workspace: C.sync_from_remote(me(), workspace), False),
    "job_cancel": (lambda job: (C.require(me(), "research"), C.cancel_job(job))[1], True),
    "bank_draw": (op_bank_draw, True), "bank_status": (op_bank_status, True), "bank_close": (op_bank_close, True),
    "bank_add": (op_bank_add, True), "bank_open": (op_bank_open, True), "bank_note": (op_bank_note, True),
    "bank_flag": (op_bank_flag, True), "bank_retire": (op_bank_retire, True), "bank_exposure": (op_bank_exposure, True),
}


async def rest(request: Request):
    name = request.path_params["op"]
    if name not in REST:
        return JSONResponse({"ok": False, "error": "unknown operation"}, 404)
    fn, is_async = REST[name]
    try:
        args = await request.json() if request.method == "POST" else {}
        if not isinstance(args, dict):
            raise C.GatewayError("body must be a JSON object")
        res = fn(**args)
        if is_async or hasattr(res, "__await__"):
            res = await res
        return JSONResponse({"ok": True, "result": res})
    except TypeError as e:
        return JSONResponse({"ok": False, "error": f"bad arguments: {e}"}, 400)
    except C.GatewayError as e:
        return JSONResponse({"ok": False, "error": str(e)}, e.status)
    except Exception as e:  # noqa: BLE001
        return JSONResponse({"ok": False, "error": f"internal error: {type(e).__name__}"}, 500)


async def healthz(request: Request):
    return JSONResponse({"ok": True, "service": "cascade-lab-gateway"})


class Auth:
    """Bearer-token gate for everything except /healthz; sets the request's principal."""

    def __init__(self, app):
        self.app = app

    async def __call__(self, scope, receive, send):
        if scope["type"] != "http" or scope["path"] == "/healthz":
            return await self.app(scope, receive, send)
        hdr = dict(scope["headers"]).get(b"authorization", b"").decode()
        p = C.authenticate(hdr)
        if p is None:
            r = JSONResponse({"ok": False, "error": "authentication required"}, 401,
                             headers={"WWW-Authenticate": 'Bearer realm="cascade-lab"'})
            return await r(scope, receive, send)
        tok = PRINCIPAL.set(p)
        try:
            return await self.app(scope, receive, send)
        finally:
            PRINCIPAL.reset(tok)


hosts = ["127.0.0.1:*", "localhost:*"] + ([HOSTNAME, f"{HOSTNAME}:*"] if HOSTNAME else [])
mcp_app = mcp.streamable_http_app(
    streamable_http_path="/mcp", stateless_http=True, json_response=True,
    transport_security=TransportSecuritySettings(enable_dns_rebinding_protection=True, allowed_hosts=hosts,
                                                 allowed_origins=[]))
inner = Starlette(routes=[Route("/healthz", healthz), Route("/api/v1/{op}", rest, methods=["GET", "POST"]),
                          Mount("/", app=mcp_app)], lifespan=mcp_app.router.lifespan_context)
app = Auth(inner)
