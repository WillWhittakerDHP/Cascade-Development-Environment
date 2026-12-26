"""Cascade Lab gateway: authenticated MCP (Streamable HTTP at /mcp) and REST (/api/v1/…) over the same operations.

Run: uvicorn cascade_gateway.app:app --host 127.0.0.1 --port 8471   (Caddy terminates TLS in front of it)
Every request must carry `Authorization: Bearer <token>` except GET /healthz, OAuth, and the lesson site's
/_lesson/ reader routes (invite cookie; see lessons.py). Tokens carry scopes:
research (workspaces, Lean, Lab, Beam, publishing), bank (case-bank draws), admin.
"""
from __future__ import annotations

import asyncio, contextlib, contextvars, hashlib, inspect as pyinspect, json, os, re, time, uuid

from starlette.applications import Starlette
from starlette.requests import Request
from starlette.responses import JSONResponse
from starlette.routing import Mount, Route

from mcp.server.mcpserver import MCPServer
from mcp.server.transport_security import TransportSecuritySettings

from mcp.types import TextContent, ToolAnnotations

from . import access as AX, atlas as AT, brief as BR, checks, core as C, inspect as I, landing as LN, lessons as LS, library as L, oauth as O, ops as OPS, release as RL, research as R
from . import candidates as CA, cited as CI, consolidation as CO, edition as ED, facts as FA, leads as LE, orientation as OR, pointofuse as PU, migrate as MG, named as NP, present as PR, questions as Q, sync as SY, reviews as RV, trials as TR, usage as U, words as W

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
                          ("commission_", "memory"), ("participant_", "memory"), ("question_answer", "memory"), ("library_", "library"), ("lesson_", "lessons"), ("ops_", "ops"),
                          ("source_", "source"), ("fetch", "inspect"), ("lab_status", "any"), ("lab_usage", "any"), ("atlas_info", "any"),
                          ("atlas_accept", "lean"),
                          ("lab", "experiment"), ("python_script", "experiment"), ("experiment_", "experiment"),
                          ("job_cancel", "lean"), ("search", "inspect"), ("inspect_definition", "inspect"),
                          ("trace_", "inspect"), ("compare_", "inspect"), ("find_related", "inspect"),
                          ("get_active", "inspect"), ("landscape", "inspect"), ("development", "inspect"), ("migrate", "experiment"),
                          ("existing", "inspect"), ("opening_leads", "inspect"), ("residual_questions", "inspect"),
                          ("first_reading", "memory"), ("review_declaration", "memory"),
                          ("sweep_candidates", "inspect")):
        if name.startswith(prefix):
            return scope
    return "lean"


def deployed_commit():
    try:
        return (C.Path(__file__).resolve().parent.parent / "COMMIT").read_text().strip()[:40] or None
    except OSError:
        return None


HOW_TO_REFRESH = {
    "ChatGPT": "in ChatGPT's plugin or connector settings open {0} and choose Refresh, then start a new chat (in a workspace an "
               "admin may have to publish the new list)",
    "Claude": "on claude.ai/customize/connectors/yours select {0}, open its three-dot menu and choose Refresh tools list, then start a "
              "new session. Do not reconnect for this: reconnecting replaces the connection for every chat on the account"}


def tool_list(server, connector: str, my_tools: list[str] | None = None) -> dict:
    """What one of our MCP servers offers, compared with what the caller's client lists. MCP clients cache the tool list
    (ChatGPT freezes it until the connector is refreshed), so a deploy doesn't reach a client by itself."""
    import hashlib
    offered = server._tool_manager.list_tools()
    names = sorted(t.name for t in offered)
    out = {"server_commit": deployed_commit(), "tools": len(names), "offered": names,
           "tools_digest": hashlib.sha256("\n".join(names).encode()).hexdigest()[:12],
           "how_to_refresh": {k: v.format(connector) for k, v in HOW_TO_REFRESH.items()}}
    if my_tools is not None:
        mine, params = parse_my_tools(my_tools)
        out["missing_from_your_client"] = sorted(set(names) - set(mine))
        out["unknown_to_server"] = sorted(set(mine) - set(names))  # renamed or removed since your client listed them
        # Parameters: a client that refreshed its tool names can still hold an older parameter schema (a
        # parameter added to an existing tool changes no name, so neither the names nor `tools_digest` show it). Only
        # the client knows what it holds, so the comparison needs the client to say: entries written name(p1, p2).
        server_params = {t.name: sorted((t.parameters or {}).get("properties", {})) for t in offered}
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
        out["check"] = (f"pass my_tools (the {connector} tool names your client lists; write a tool as name(param, ...) to "
                        "compare its parameters too) to compare, or compare `tools` and `tools_digest` (names only) "
                        "with your own list")
    return out


def capabilities(my_tools: list[str] | None = None) -> dict:
    """What this server offers and what this connection may use, for lab_status: compare your own tool list."""
    p = me()
    out = tool_list(mcp, "Cascade Lab", my_tools)
    names = out.pop("offered")
    need = {n: tool_scope(n) for n in names}
    lacking = sorted(n for n, sc in need.items() if sc != "any" and not C.has(p, sc))
    missing = {sc: [n for n in lacking if need[n] == sc] for sc in sorted({need[n] for n in lacking})}
    if "inspect_experimental" in names and not C.has(p, "source"):
        missing.setdefault("source", []).append("inspect_experimental")
    out["needs_permissions_you_lack"] = missing
    out["how_to_refresh"]["missing permissions"] = ("reconnect; the Owner ticks the permissions on the approval page. Server operations "
                                                    "are on the Cascade Ops connector")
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


def op_status(my_tools: list[str] | None = None, commission: str | None = None, participant_id: str | None = None):
    me()
    asked = Q.beside_now(R.canonical(commission)) if commission and participant_id in (None, "lead") else None
    import shutil
    du = shutil.disk_usage(str(C.ROOT))
    load = os.getloadavg()
    mem = dict(line.split(":", 1) for line in open("/proc/meminfo").read().splitlines()[:3])
    return {"cascade": C.foundations_summary(), "workspaces": len([w for w in C.list_ws() if not w.get("retired_at")]),
            "disk_free_gb": round(du.free / 1e9, 1), "load": [round(x, 2) for x in load],
            "mem": {k: v.strip() for k, v in mem.items()}, "principal": me().name, "scopes": me().scopes,
            "structural_index": _structural_status(), **({"questions": asked} if asked else {}),
            "capabilities": capabilities(my_tools)}


def _structural_status():
    """Each generated index's revision, build, state and last failure (never fails lab_status: a part that cannot
    be read says so and the others stand)."""
    ident = lambda: C.foundation_identity(C.ordinary_build_name())

    def loogle():
        st = I.loogle_corpus_state(ident(), C.ordinary_build_name())
        return {k: st[k] for k in ("state", "reason", "index") if k in st}
    parts = {"corpus": lambda: ED.status(ident()["build_id"]), "loogle": loogle, "consolidation": CO.status,
             "sweep": lambda: (run := CA.latest_run()) and CA.summary(run)}
    out = {}
    for name, read in parts.items():
        try:
            if (value := read()) is not None:
                out[name] = value
        except Exception as e:  # noqa: BLE001
            out[name] = {"error": f"{type(e).__name__}: {e}"[:300]}
    return out


# Every bank, library and workspace write names an open commission and a participant issued in it. R.bind asks the
# commission registry and returns the canonical commission number.

async def bound(commission, participant_id, op):
    return await R.bind(me(), commission, participant_id, op)


async def op_ws_create(workspace: str, commission: str | None = None, participant_id: str | None = None, base: str = "main",
                       branch: str | None = None, release: str | None = None, build: str | None = None):
    b = await bound(commission, participant_id, "workspace_create")
    ws = workspace.partition(":")[0]
    held = next((m.get("commission") for m in C.list_ws() if m["ws"] == ws), None)
    ended = missing = None
    if held and held != b["commission"]:
        code, r = await R._request("POST", "/commission/status", {"commission": held})
        if code == 200 and r["commission"]["state"] in ("stopped", "closed"):
            ended = held
        elif code == 404:
            missing = held
    return C.stamp_currency(ws, C.create_ws(me(), workspace, base=base, branch=branch, release=release, build=build, bound=b,
                                            ended=ended, missing=missing))


async def op_ws_retire(workspace: str, commission: str | None = None, participant_id: str | None = None):
    b = await bound(commission, participant_id, "workspace_retire")
    return C.retire_ws(me(), workspace, bound=b)


async def op_file_write(workspace: str, path: str, content: str, commission: str | None = None, participant_id: str | None = None):
    C.require(me(), "lean")
    C.may_write(workspace, path, (await bound(commission, participant_id, "file_write"))["role"])
    return C.stamp_currency(workspace, C.write_file(workspace, path, content))


async def op_file_edit(workspace: str, path: str, edits: list[dict], commission: str | None = None,
                       participant_id: str | None = None):
    C.require(me(), "lean")
    C.may_write(workspace, path, (await bound(commission, participant_id, "file_edit"))["role"])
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


async def op_publish(workspace: str, commission: str, participant_id: str, push: bool = True):
    b = await bound(commission, participant_id, "workspace_publish")
    res = C.publish(me(), workspace, push, bound=b)
    try:
        notice = await asyncio.to_thread(PU.after_publish, me(), workspace, res.get("files") or [])
    except Exception:  # noqa: BLE001 — the publication is done; a notice never makes it look otherwise
        notice = None
    return {**res, **({"corpus": notice} if notice else {})}


async def op_sync(workspace: str, commission: str | None = None, participant_id: str | None = None, main: str | None = None):
    b = await bound(commission, participant_id, "workspace_sync")
    if main is None:
        return C.sync_from_remote(me(), workspace)
    C.require(me(), "lean")
    who = me()
    work = (lambda: SY.examine(workspace, main, b)) if main in ("plan", "assess") else (lambda: SY.apply(who, workspace, main, b))
    return await I.poll_workspace(who.name, workspace, work, main=main, commission=commission, participant_id=participant_id)


GLOSSED = re.compile(r"/--(?:(?!-/).)*-/\s*(?:@\[[^\n]*\]\s*|(?:private|protected|nonrec)\s+)*(?:theorem|lemma)\s+([^\s:({\[]+)", re.S)


def glossed_theorems(workspace, files):
    """What the corpus refuses before a change joins main (integrity.py, theorem_docs), said while the file is being written."""
    found = {}
    for f in files:
        if f.startswith("CascadeMemory/"):
            try:
                found[f] = GLOSSED.findall(C.read_file(workspace, f))
            except (C.GatewayError, OSError):
                pass
    found = {f: names for f, names in found.items() if names}
    return {"theorem_docstrings": {"in": found, "what": "The corpus takes no docstring on a theorem or lemma: its statement says what it says. "
                                   "Say what a reader needs in the module header or on a definition."}} if found else {}


async def op_lean_check(workspace: str, files: list[str], connected: bool = False,
                        poll: bool = True, check_id: str | None = None, must_not_use: list[str] | None = None,
                        must_not_import: list[str] | None = None, detail: str = "full"):
    C.require(me(), "lean")
    if detail not in ("brief", "full"):
        raise C.GatewayError('detail: "brief" or "full"')
    shown = BR.brief if detail == "brief" else (lambda r: r)      # how a finished check is given; never what is checked or kept
    if not isinstance(files, list) or not 1 <= len(files) <= 64 or not all(isinstance(f, str) for f in files):
        raise C.GatewayError("give 1-64 workspace .lean paths")
    limits = {"uses": list(must_not_use or []), "imports": list(must_not_import or [])}
    if not all(isinstance(x, str) and re.fullmatch(r"[^\s\"\\]{1,300}", x) for v in limits.values() for x in v) or \
            sum(map(len, limits.values())) > 60:
        raise C.GatewayError("must_not_use and must_not_import take up to 60 names of modules, namespaces or declarations")

    release = (C.get_ws(workspace).get("kind") or "research") == "release"
    look = None if release else PU.edition()

    async def elaborate(ticket):
        rec, out, err = await C.run_job(workspace, "elab", ["build" if connected else "check",
                                                            *(["--corpus", look] if look else []),
                                                            *(["--limits", json.dumps(limits)] if any(limits.values()) else []),
                                                            *files], ticket=ticket)
        report = C.parse_json_tail(out) or {"raw_stdout": out[-4000:]}
        try:
            notice = PU.after_check(me(), workspace, files, report)
        except Exception as e:  # noqa: BLE001 — a notice never costs anyone their check
            notice = {"not_looked_up": f"{type(e).__name__}: {e}"[:300]}
        return C.stamp_currency(workspace, {"job": rec, "report": report, **({"corpus": notice} if notice else {}),
                                            **(glossed_theorems(workspace, files) if not release else {}), "stderr_tail": err[-2000:]})

    return shown(await followed("lean_check", workspace, files, (connected, json.dumps(limits), look), elaborate, check_id, poll, named=files))


async def followed(tool, workspace, inputs, options, execute, check_id=None, poll=True, named=(), also=()):
    """execute(ticket) as a run with a receipt (checks.py), or, with poll=False and no check_id, in this one call. `inputs` and
    `options` are everything given that bears on what is done; how the answer is shown is not among them. `named`: the files
    whose content is part of what is asked. `also`: arguments that may name a file, whose changes are only reported."""
    if not poll and check_id is None:
        return await execute(None)
    p, call = me(), C.CALL.get() or (None, None, None)
    who = (p.connection or p.token_id, R.canonical(call[2]) if R.is_commission_number(call[2]) else call[2], C.CALL_PARTICIPANT.get())
    use, kind = await asyncio.to_thread(C.incarnation, workspace), checks.KINDS[tool]
    return await checks.RUNS.poll(who, workspace, inputs, (options, use, ED.PIN.get()), check_id, execute, kind=kind,
                                  look=checks.reader(workspace, use, kind, named, also))


async def op_lean_verify(workspace: str, files: list[str], paranoid: bool = False, check_id: str | None = None, poll: bool = False):
    C.require(me(), "lean")
    if not isinstance(files, list) or not 1 <= len(files) <= 32 or not all(isinstance(f, str) for f in files):
        raise C.GatewayError("give 1-32 workspace .lean paths")

    async def verify(ticket):
        rec, out, err = await C.run_job(workspace, "elab", ["verify", *(["--paranoid"] if paranoid else []), *files],
                                        timeout=3600, ticket=ticket)
        return C.stamp_currency(workspace, {"job": rec, "report": C.parse_json_tail(out) or {"raw_stdout": out[-4000:]},
                                            "stderr_tail": err[-2000:]})
    return await followed("lean_verify", workspace, files, bool(paranoid), verify, check_id, poll, named=files)


async def op_lean_snippet(workspace: str, code: str, check_id: str | None = None, poll: bool = False):
    C.require(me(), "lean")

    async def snippet(ticket):
        rec, out, err = await C.run_job(workspace, "elab", ["snippet"], stdin=code, timeout=900, ticket=ticket)
        return C.stamp_currency(workspace, {"job": rec, "report": C.parse_json_tail(out) or {"raw_stdout": out[-4000:]},
                                            "stderr_tail": err[-2000:]})
    return await followed("lean_snippet", workspace, [hashlib.sha256(code.encode()).hexdigest()], None, snippet, check_id, poll)


async def op_lab(workspace: str, args: list[str], timeout: int = 1800, check_id: str | None = None, poll: bool = False):
    C.require(me(), "experiment")
    limit = min(timeout, 3600)

    async def lab(ticket):
        rec, out, err = await C.run_job(workspace, "lab", list(args), timeout=limit, ticket=ticket)
        return C.stamp_currency(workspace, {"job": rec, "stdout": out[-60000:], "stderr_tail": err[-4000:]})
    return await followed("lab", workspace, args, limit, lab, check_id, poll, also=args)


async def op_python(workspace: str, script: str, args: list[str] | None = None, timeout: int = 1800, check_id: str | None = None,
                    poll: bool = False):
    C.require(me(), "experiment")
    limit = min(timeout, 3600)

    async def python(ticket):
        rec, out, err = await C.run_job(workspace, "python", [script, *(args or [])], timeout=limit, ticket=ticket)
        return {"job": rec, "stdout": out[-60000:], "stderr_tail": err[-4000:]}
    return await followed("python_script", workspace, [script, *(args or [])], limit, python, check_id, poll, named=[script], also=args or ())


async def op_lake(workspace: str, args: list[str], timeout: int = 3600, check_id: str | None = None, poll: bool = False):
    C.require(me(), "lean")
    if not args or args[0] not in ("build", "env", "query", "lean", "check-build", "print-paths", "check"):
        raise C.GatewayError("lake subcommands: build, env, query, lean, check-build, check")
    if args[0] == "check" and list(args) != ["check"]:
        # The standard check only: --paranoid needs more memory than a job has (ops_native_check runs the kernels one
        # at a time), --inadvisably-no-sandbox drops Lake's own sandbox, --from-export checks a file, not the project.
        raise C.GatewayError("lake check takes no options here (standard check: Lean's kernel and the axiom audit "
                             "over the workspace's project; the per-kernel check is ops_native_check)")
    if args[0] == "check" and (C.get_ws(workspace).get("kind") or "research") != "release":
        # The whole-project check peaked at 5,990 MiB of a research job's 6 GiB and grows with every Book. Each
        # build is already checked by Lake at deploy step 50 (identity.json), and ops_native_check runs every kernel.
        raise C.GatewayError("lake check runs only in release workspaces: each build was Lake-checked when it was "
                             "installed (deploy step 50). For your own files use lean_verify (fresh "
                             "elaboration, the admission audit and an independent kernel replay, with a receipt)")
    limit = min(timeout, 3600)

    async def lake(ticket):
        rec, out, err = await C.run_job(workspace, "lake", list(args), timeout=limit, ticket=ticket)
        return C.stamp_currency(workspace, {"job": rec, "stdout": out[-60000:], "stderr_tail": err[-8000:]})
    return await followed("lake", workspace, args, limit, lake, check_id, poll, also=args)


async def op_job_cancel(job: str):
    C.require(me(), "research")
    return await checks.RUNS.cancel(job) or await C.cancel_job(job)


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


async def claim_ids(claim_record):
    """Every id a claim was once recorded under, so the bank recognizes earlier uses under a former one. A Lean
    declaration needs none: the bank follows it through the shared resolver."""
    if not claim_record or not re.fullmatch(r"[a-z0-9]{8}|\d{4}-\d{2}-\d{2}-[a-z0-9-]{1,79}", claim_record):
        return {}
    res = await R.call(me(), "/keys/former", {"id": claim_record})
    return {"claim_record_ids": sorted({claim_record, res["id"], *res["former_ids"]})}


async def op_bank_draw(families: int, commission: str, participant_id: str,
                       request_id: str | None = None, role: str = "investigator", kind: str = "evaluation",
                       claim: str | None = None, questions: list[str] | None = None,
                       allow_exploratory_discovery: bool = False, seal_id: str | None = None,
                       claim_record: str | None = None, casebook: str | None = None, setting: str | None = None):
    C.require(me(), "bank")
    b = await bound(commission, participant_id, "bank_draw")
    body = {"request_id": request_id or f"draw-{_rid_name(16)}-{uuid.uuid4().hex[:16]}", "families": families,
            "commission": b["commission"], "participant_id": b["participant_id"], "role": role,
            "kind": kind, "allow_exploratory_discovery": allow_exploratory_discovery}
    if not b.get("line"):       # 1.17.0: earlier draws are excluded only within this line of work; fail closed
        raise C.GatewayError("the commission registry did not return this commission's line of work; the draw is "
                             "refused rather than scoped to the commission alone")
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
    body.update(await claim_ids(claim_record))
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
    return res if await R.known(me()) else R.nameless(res)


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
    code, res = await C.bank_request("POST", "/provenance", {"batch": request_id, "viewer": "engineering"})
    if code != 200:
        return
    drawn = next((e.get("commission") for e in res.get("events", []) if e.get("commission")), None)
    if drawn and R.is_commission_number(drawn) and R.canonical(drawn) != b["commission"]:
        raise R.Unbound(f"{what}: draw {request_id} belongs to commission {drawn}, not {b['commission']}")


def labels(b):
    """(commission, participant) as the bank records them: the binding's, or the conversation labels."""
    return (b["commission"], b["participant_id"]) if b["commission"] else conversation_label()


async def op_bank_add(case: dict | None = None, commission: str | None = None, participant_id: str | None = None,
                      request_id: str | None = None, casebooks: list | None = None,
                      claim_record: str | None = None, developed_for: list[str] | None = None):
    if not case:
        return await bank_call("/brief", {})
    b = await bank_bound(commission, participant_id, "bank_add")
    r = rid(request_id, "add")
    com, part = labels(b)
    body = {"request_id": r, "case": case, "participant_id": part, "commission": com}
    body.update({k: v for k, v in (("casebooks", casebooks),
                                   ("claim_record", claim_record), ("developed_for", developed_for)) if v})
    if ids := [i["claim_record_ids"] for x in [claim_record, *(developed_for or [])] if (i := await claim_ids(x))]:
        body["claim_record_ids"] = ids
    return dict(await bank_call("/add", body), request_id_to_retry_with=r, commission=b["commission"])


async def op_bank_open(case_id: str, reason: str, commission: str | None = None, participant_id: str | None = None,
                       request_id: str | None = None):
    b = await bank_bound(commission, participant_id, "bank_open")
    r = rid(request_id, "open")
    com, part = labels(b)
    res = dict(await bank_call("/open", {"request_id": r, "case_id": case_id, "reason": reason, "participant_id":
                                         part, "commission": com}), request_id_to_retry_with=r)
    if not b["commission"]:
        res["excluded_from"] = INFORMAL_READING
    return res


async def op_bank_note(case_id: str, commission: str | None = None, participant_id: str | None = None,
                       use: str | None = None, reference: str | None = None, request_id: str | None = None):
    b = await bank_bound(commission, participant_id, "bank_note")
    com, part = labels(b)
    return await bank_call("/note", {"request_id": rid(request_id, "note"), "case_id": case_id, "commission": com,
                                     "use": use, "participant_id": part, "reference": reference})


async def op_bank_flag(case_id: str, problem: str, commission: str | None = None, participant_id: str | None = None,
                       field: str | None = None, reference: str | None = None, request_id: str | None = None):
    b = await bank_bound(commission, participant_id, "bank_flag")
    return dict(await bank_call("/flag", {"request_id": rid(request_id, "flag"), "case_id": case_id, "problem": problem,
                                          "field": field, "reference": reference,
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


async def op_bank_close(batch: str, outcome: str, commission: str, participant_id: str):
    b = await bank_bound(commission, participant_id, "bank_close")
    await same_commission(b, batch, "bank_close")
    code, res = await C.bank_request("POST", "/close", {"batch": batch, "outcome": outcome,
                                                         "participant_id": b["participant_id"]})
    return res


# CascadeLab 1.2.0: sealed claims and the reference shelf (permission: bank, like every bank operation)

async def op_bank_apply(case_id: str, declarations: list, commission: str, participant_id: str,
                        relation: str = "application", outstanding: list | None = None, concludes: bool = False,
                        replaces: str | None = None, request_id: str | None = None, evidence: list | None = None):
    b = await bank_bound(commission, participant_id, "bank_apply")
    r = rid(request_id, "apply")
    body = {"request_id": r, "case_id": case_id, "declarations": declarations, "commission": b["commission"],
            "participant_id": b["participant_id"], "relation": relation, **RV.check_application(declarations, outstanding)}
    body.update({k: v for k, v in (("outstanding", outstanding), ("concludes", concludes), ("replaces", replaces),
                                   ("evidence", evidence)) if v})
    res = dict(await bank_call("/apply", body), request_id_to_retry_with=r)
    if concludes:
        drawn = res.pop("evidence", [])
        await conclusions([a := {"application_id": res["application_id"], "commission": b["commission"],
                                 "concludes": True, "evidence": drawn}])
        res["conclusion_standing"] = a["conclusion_standing"]
    return res


async def conclusions(apps):
    """Give each application its reviews, and each conclusion drawn from one its standing, computed now."""
    judged = await RV.of_applications(me(), apps)
    for a in apps:
        j = (judged or {}).get(a["application_id"])
        if j and j["reviews"]:
            a["reviews"] = j["reviews"]
        if a.get("concludes"):
            try:
                evidence = await verified_evidence([e["request_id"] for e in a["evidence"]])
            except C.GatewayError as e:
                evidence = [{"request_id": x["request_id"], "rejected": True, "why": str(e)} for x in a["evidence"]]
            a["conclusion_standing"] = RV.conclusion(a, evidence, j)


async def op_bank_applications(declaration: str | None = None, case_id: str | None = None,
                               commission: str | None = None, participant_id: str | None = None,
                               count_only: bool = False, limit: int = 10):
    b = await bank_bound(commission, participant_id, "bank_applications")
    com, part = labels(b)
    res = await bank_call("/applications", {"declaration": declaration, "case_id": case_id,
                                            "commission": com, "participant_id": part, "count_only": count_only,
                                            "limit": limit})
    if not count_only and res["applications"]:
        for a in res["applications"]:
            RV.show_application(a)
        await conclusions(res["applications"])
    return res


async def op_bank_seal(commission: str, claim: str, sealed_by: str, request_id: str | None = None,
                       claim_record: str | None = None):
    b = await bank_bound(commission, sealed_by, "bank_seal")
    r = rid(request_id, "seal")
    return dict(await bank_call("/seal", {"request_id": r, "commission": b["commission"], "claim": claim,
                                          **({"claim_record": claim_record} if claim_record else {}),
                                          **await claim_ids(claim_record),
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


async def op_bank_amend(request_id: str, correction: dict, commission: str, participant_id: str):
    b = await bank_bound(commission, participant_id, "bank_amend")
    await same_commission(b, request_id, "bank_amend")
    return await bank_call("/amend", {"request_id": request_id, "correction": correction, "participant_id": b["participant_id"]})


async def op_bank_find(topic: str | None = None, commission: str | None = None, participant_id: str | None = None,
                       limit: int = 10, casebook: str | None = None, read: bool = False,
                       request_id: str | None = None, survey: str | None = None, offset: int = 0,
                       remaining: bool = False, variants: bool = False):
    b = await bank_bound(commission, participant_id, "bank_find")
    com, part = labels(b)
    body = {"topic": topic, "commission": com, "participant_id": part, "limit": limit}
    if casebook or read or survey or offset or remaining or variants or not (topic or "").strip():
        body.update(casebook=casebook, read=bool(read), request_id=rid(request_id, "read"), offset=offset,
                    remaining=bool(remaining), variants=bool(variants), random=not (topic or "").strip(),
                    **({"survey": survey} if survey else {}))
    res = await bank_call("/find", body)
    if b.get("role") != "banker" and not C.ENGINEERING.get():
        # which collections a curator put a case in can say what its answer is; a reader has the case, and the collection asked for
        for r in res.get("results") or ():
            r.pop("casebooks", None)
    if not b["commission"]:
        res["excluded_from"] = INFORMAL_READING
    return res


async def op_bank_catalogue():
    return await bank_call("/catalogue", {})


def bank_viewer(commission):
    """Whose view of a draw this is: engineering's, or that of the commission the call belongs to."""
    return "engineering" if C.ENGINEERING.get() else R.canonical(commission) if R.is_commission_number(commission) else commission


async def op_provenance(batch: str, commission: str | None = None):
    """What the bank says of a draw to this viewer. To another line that is how it was made, and only that: a review from
    outside rests on it, so it is given whatever became of the commission that drew."""
    return await bank_call("/provenance", {"batch": batch, "viewer": bank_viewer(commission)})


async def op_retrieve(request_id: str, commission: str | None = None):
    return await bank_call("/retrieve", {"request_id": request_id, "principal": me().name, "viewer": bank_viewer(commission)})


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
                           reason: str | None = None, request_id: str | None = None,
                           expected_revision: str | None = None, merged_into: str | None = None):
    b = await bank_bound(commission, participant_id, "bank_casebook")
    com, part = labels(b)
    r = rid(request_id, "casebook")
    body = {"request_id": r, "action": action, "casebook": casebook, "commission": com, "participant_id": part}
    body.update({k: v for k, v in (("title", title), ("description", description), ("sketches", sketches),
                                   ("members", members), ("families", families),
                                   ("reason", reason), ("expected_revision", expected_revision),
                                   ("merged_into", merged_into)) if v is not None})
    return dict(await bank_call("/casebook", body), request_id_to_retry_with=r)


def op_usage(days: int = 7, since: str | None = None, until: str | None = None, commission: str | None = None):
    me()
    return U.report(since=since, until=until, days=days, everyone=C.ENGINEERING.get(),
                    commission=R.canonical(commission) if R.is_commission_number(commission) else commission or None)


# ============================================================ MCP

def _set_call(name, args):
    """Who is calling, for job admission (core.ADMISSION orders research before engineering before tests)."""
    a = args if isinstance(args, dict) else {}
    p = PRINCIPAL.get()
    C.CALL.set((name, getattr(p, "name", None), a.get("commission") if isinstance(a.get("commission"), str) else None))
    C.CALL_PARTICIPANT.set(a.get("participant_id") if isinstance(a.get("participant_id"), str) else None)


async def _with_leads(name, args, res):
    """A specialist's opening leads, put beside the answer of the first call it makes (leads.py)."""
    a = args if isinstance(args, dict) else {}
    if name in ("opening_leads", "participant_issue", "question_answer", "first_reading"):
        return
    if name in RV.DURING_READING and isinstance(a.get("participant_id"), str) and await RV.reading_open(a):
        return
    got = await asyncio.to_thread(LE.with_first_call, a.get("commission"), a.get("participant_id"))
    if got and isinstance(getattr(res, "content", None), list):
        res.content.append(TextContent(type="text", text=json.dumps({"opening_leads": got}, ensure_ascii=False)))
        if isinstance(res.structured_content, dict):
            res.structured_content["opening_leads"] = got


class RecordedMCP(MCPServer):
    """MCPServer that records every tool call (usage.py) where it enters: one place for every tool."""

    def _declared(self, name, arguments):
        """The SDK drops an argument a tool does not declare, in silence, and the caller believes it was heard. Refuse it.
        `commission` and `participant_id` go with any call: the gate and the usage record read them (as in `rest`)."""
        tool = self._tool_manager.get_tool(name)
        takes = set((tool.parameters or {}).get("properties") or ()) if tool else set()
        if tool and (more := set(arguments or {}) - takes - set(ATTRIBUTION_ONLY)):
            raise C.GatewayError(f"{name} takes no {', '.join(sorted(map(str, more)))}: nothing was done. It takes "
                                 + (", ".join(sorted(takes)) or "no arguments"))

    async def call_tool(self, name, arguments, context=None):
        t0, outcome, err = time.time(), "ok", None
        _set_call(name, arguments)
        try:
            self._declared(name, arguments)
            await PR.gate(name, arguments, PRINCIPAL.get())
            await TR.gate(name, arguments)
            await RV.gate(name, arguments)
            res = await super().call_tool(name, arguments, context)
            if getattr(res, "is_error", False):
                outcome = "error"
            else:
                await _with_leads(name, arguments, res)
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
    "Cascade's research server. landscape shows what mathematics there is, development(name) opens "
    "one part of it and inspect_definition one declaration, all from the current corpus. For work, start with "
    "lab_status, then workspace_create (or "
    "workspace_list to resume). Edit with file_write, elaborate with lean_check, interact with Lean through "
    "beam (Lean Beam operations; list them with beam_tools); search and read mathematics with search_theorems, "
    "inspect_definition, trace_dependencies, source_read and find_related_mathlib_results "
    "(search_theorems match=\"statement\" or \"docstring\" searches Cascade's statements and docstrings, "
    "match=\"shape\" finds statements of the same form, match=\"loogle\" runs Loogle over Cascade's own statements). "
    "Before adding or revising mathematics, consider reuse, simplification or removal. For a read-only lookup, call existing"
    "(name=DECL, callers=true) to find equivalents. Follow consumers with trace_dependencies(direction='used_by', "
    "transitive=true). In a workspace, migrate merges, renames and moves mathematics (a call plans, apply=true executes). "
    "After editing, migrate(action='assess') checks the workspace changes. "
    "For a question in ordinary words, search_theorems match=\"words\"; "
    "run the Laboratory's instruments (CascadeLab) with lab, and use the living case bank: bank_catalogue (its casebooks: collections on measurement, "
    "inquiry and more, alongside the whole bank), bank_find (search, or read a few cases at random from a casebook, "
    "to think with), bank_open, bank_draw (independent families, from the whole bank or one casebook), bank_add "
    "(call empty for the authoring brief), bank_casebook, bank_note, bank_flag, bank_retire, bank_exposure, and for "
    "blind examination bank_seal, bank_answers, bank_unseal, bank_amend. The Atlas (the corpus on "
    "one map, open to anyone) and how to edit its page: atlas_info. Nothing is published "
    "until workspace_publish. Checks are fresh elaboration against a cached, source-bound foundation build. "
    "Every result carries its "
    "Cascade version and whether it has been checked under the active release. Every call is recorded (lab_usage shows "
    "what the server is used for); inside a commission, pass commission and participant_id on reads as well as writes, so the "
    "use is attributed. Exploring needs no "
    "commission; bank evidence, reviews, conclusions and publishing belong to one (each tool says which)."),
    version="1.0.0")


@mcp.tool(annotations=RO)
def lab_status(my_tools: list[str] | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Server health, the active Cascade release and its builds, your token's scopes, and `capabilities`: the deployed
    commit, the server's tool count and digest, and the tools your permissions don't cover. Clients cache tool lists,
    so pass `my_tools` (the Cascade tool names your client lists) to learn whether your copy is current and which
    tools you are missing; write a tool as name(param, ...) with the parameters your client shows for it to learn
    whether its parameter list is current too (a tool can gain a parameter without changing its name). The result
    says how to refresh. For a commission's lead, `questions`: what comparisons of the mathematics left unsettled."""
    return op_status(my_tools, commission, participant_id)


@mcp.tool(annotations=RO)
def lab_usage(days: int = 7, since: str | None = None, until: str | None = None, commission: str | None = None,
              participant_id: str | None = None) -> dict:
    """What your `commission` has used the server for (without one: the calls that named none): every tool call through the gateway (recorded since CE-15) by tool,
    commission, participant (when the call supplied one; otherwise counted as unattributed), connection and class
    (research, engineering, test), with recent failures; Lab and Python jobs by instrument back to the start of the
    job log (commissions and workspace creators taken from the workspace's own record); and the advertised Lab
    instruments with no run in the period, overall and in research. Structural tools (search_theorems by match,
    compare_unfolded by depth, trace_dependencies, find_related_mathlib_results) are also counted by role and in a joint commission × class × role × tool × mode × outcome table; these are calls,
    polls and errors included, not uses. since/until: ISO times (UTC); default the last `days` days."""
    return op_usage(days, since, until, commission)


@mcp.tool()
async def workspace_create(workspace: str, commission: str | None = None, participant_id: str | None = None, base: str = "main",
                           branch: str | None = None, release: str | None = None, build: str | None = None) -> dict:
    """A research workspace for your commission: cascade-research, or cascade-research-2 and on while others are at
    work. Your commission's own one is resumed with its working tree (see workspace_status before editing), without
    files of the kinds a workspace does not publish; a stopped or closed commission's slot can be reused as soon
    as its running and queued jobs finish. Its checkout is archived on reuse. Other slots require an idle interval
    and an open commission must also have published its work. It is the current tree of main on your commission's branch (`branch`, default
    lab/<commission>), on the adopted release's ordinary build; a branch that stands on an earlier tree comes forward, its
    Lean, instruments and data on the current one (`brought_forward`). `base`: main; exp:<full commit> for one your
    commission was given to read (`revisions` in commission_status) or its own workspaces published; "atlas", with
    workspace atlas-<name>, for a draft of the Atlas page. Without a commission the workspace is yours alone: pass the
    `ws` this returns, key and all, wherever a workspace is asked for. Ready immediately: Lean, Mathlib and the compiled
    foundation are shared, nothing is downloaded or recompiled."""
    return await op_ws_create(workspace, commission, participant_id, base, branch, release, build)


@mcp.tool(annotations=RO)
def workspace_list(commission: str | None = None, participant_id: str | None = None, name_prefix: str | None = None, current_build: bool | None = None,
                   limit: int = C.WS_LIST_LIMIT, offset: int = 0, full: bool = False) -> dict:
    """Your commission's workspaces (`commission`), compact and a page at a time: name (`ws`), kind, branch, build (`foundation`), `current_build` and last use; live ones first, most
    recently used first. `name_prefix` and `current_build` narrow the list; `next_offset` gives the next page.
    `full=true` gives every field (created_by, release, build_id, toolchain, and the `build_currency` notice). `current_build` is false for a workspace pinned to a build that
    ordinary work no longer uses. For the current Git state of a selected workspace, call workspace_status."""
    me(); return C.list_ws_page(commission, name_prefix, current_build, limit, offset, full)


@mcp.tool(annotations=RO)
def workspace_status(workspace: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Read one workspace's repository, branch, requested base, checkout commit at creation, current HEAD, build
    and uncommitted-change flag. `last_known_upstream` is the locally cached commit for its remote branch (null
    if never recorded). `changed_on_main_since` names files of yours that main changed too and that stand here as main
    has them. This call uses local Git state, so it can be used offline. Ignored files are omitted from
    the uncommitted-change flag. Requires lean permission."""
    return C.workspace_status(me(), workspace)


@mcp.tool()
async def workspace_retire(workspace: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Stop a workspace's services and move its files aside (nothing is deleted). For a page draft or a probe: a research
    workspace is handed on by itself, once its work is published or its commission ends."""
    return await op_ws_retire(workspace, commission, participant_id)


@mcp.tool(annotations=RO)
def file_read(workspace: str, path: str, commission: str | None = None, participant_id: str | None = None) -> str:
    """Read a text file from the workspace checkout (path relative to the repository root)."""
    C.require(me(), "lean"); return C.read_file(workspace, path)


@mcp.tool()
async def file_write(workspace: str, path: str, content: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Create or replace a text file in the workspace checkout (atomic). A research workspace takes Lean, instruments and
    data; prose files (.md, .txt, .tex, .html and the like) are refused."""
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
                     poll: bool | None = None, check_id: str | None = None, commission: str | None = None, participant_id: str | None = None,
                     must_not_use: list[str] | None = None, must_not_import: list[str] | None = None,
                     detail: str = "brief") -> dict:
    """Freshly elaborate research Lean files (and their local imports) against the workspace's foundation, with the
    research admission audit (no sorryAx). connected=true also checks every workspace module importing them.
    Returns per-module diagnostics, axioms and timings, and, when something new to you is found, `corpus`: which of the
    declarations you wrote or changed the corpus already has under another name (matches to read, never findings). If the workspace's build is no longer the ordinary one, the
    result carries `build_currency`. A check is never refused because the server is busy: it is accepted with a
    check_id and waits its turn. Each call waits up to 40 s for the result, so short checks complete in one call. If
    the reply's state is `queued` (with its position) or `running`, call again with the same inputs and the check_id
    until `complete`; repeating never starts a second check. A fresh call after delivery starts a new check.
    poll=false waits for the result in one call, however long.
    must_not_use: modules, namespaces or declarations the files may not rest on, directly or through anything else
    (is this really proved without that?); the check fails if they do, and `boundary` gives a path. must_not_import:
    the same for imports, whether used or not: a separate question, answered separately.
    detail: "brief" (default) gives the files you named (and, with connected, those importing them), each message once,
    any import that failed, and a count of the imported modules that passed (`left_out`). "full" gives every module; with
    the check_id of a check already delivered it starts nothing, while that check is kept (15 minutes)."""
    if poll is None:
        poll = True
    return await op_lean_check(workspace, files, connected, poll, check_id, must_not_use, must_not_import, detail)


@mcp.tool()
async def lean_verify(workspace: str, files: list[str], paranoid: bool = False, check_id: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """lean_check plus a kernel replay, leaving a receipt: freshly elaborate the research files (and their local
    imports) with the admission audit, then replay every compiled module's declarations through Lean's kernel with
    `leanchecker` (paranoid=true adds `leanchecker-paranoid`), independently of the elaborator, which catches a
    declaration that entered the environment without the kernel. A proof may depend only on the axioms propext,
    Classical.choice and Quot.sound (through any import); any other axiom (a declared one, or native_decide's
    Lean.ofReduceBool) refuses the entry point and is named in `axiom_policy.rejected`. For each entry point that passes, writes
    RECEIPTS/verify/<path>.json in the workspace (file digests, build, Lean, kernels, axioms); publish it with the
    work. A failing verify removes that entry point's older receipt. The foundation and Mathlib aren't replayed here."""
    return await op_lean_verify(workspace, files, paranoid, check_id, poll=True)


@mcp.tool()
async def lean_snippet(workspace: str, code: str, check_id: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Elaborate a scratch Lean module; nothing is saved. It may import the adopted foundation (`Cascade.…`) and Mathlib,
    not the research corpus: a file that imports `CascadeMemory.…` goes in a workspace, checked with lean_check."""
    return await op_lean_snippet(workspace, code, check_id, poll=True)


@mcp.tool()
async def beam(workspace: str, tool: str, arguments: dict | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Call a Lean Beam operation (lean_sync, lean_goals, lean_run_at, lean_hover, lean_workspace_symbols, …) in
    the workspace's warm Lean session. Paths are relative to the workspace's foundation project; research files are
    under W/ (the workspace checkout). The `workspace` argument of Beam itself is supplied by the gateway."""
    return await op_beam(workspace, tool, arguments)


@mcp.tool(annotations=RO)
async def beam_tools(workspace: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """List the Lean Beam operations available through `beam`, with their argument names."""
    return await op_beam_tools(workspace)


@mcp.tool(annotations=RO)
async def sweep_candidates(kind: str | None = None, query: str | None = None, limit: int = 20,
                           offset: int = 0, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Ranked structural leads from the latest deterministic sweep of Cascade's own statements: the adopted build and
    the current research corpus. kind: duplicate, equivalent, already_adopted (a research result already in the adopted
    foundation), answers_question (a theorem that is an instance of an open statement, or that statement under
    further hypotheses), limit_on_hypothesis (a proved limit that may show a theorem needs one of its hypotheses),
    generalization, unused_assumption (an explicit hypothesis the proof never uses), shared_proof,
    repeated_construction, mathlib_shaped (statements mentioning no Cascade constant: Mathlib may have them).
    From proofs: proved_inside (a proof establishes again what a theorem states) and common_part (proofs establish one
    claim from the same premises), each with what Lean's kernel made of the reuse and the proof sizes; same_goal (one
    conclusion reached from different premises: alternatives to compare), fewer_premises (a theorem's conclusion reached
    from fewer of its premises), fields_unused (laws of a structure this proof does not use).
    query filters by declaration or module name; offset reads on. Each candidate has a fingerprint (its kind and its
    members' statements). A lead is never a finding."""
    C.require(me(), "inspect")
    return CA.list_candidates(kind, query, limit, offset)


@mcp.tool(annotations=RO)
async def search_theorems(query: str, build: str | None = None, limit: int = 20, match: str = "name", population: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """When you have a candidate statement and want earlier formulations of it, or a declaration whose name you half
    know: search a Cascade build (default: the active release's ordinary build) by name, wording, docstring or printed
    shape. match="name" (default): exact, prefix and substring matches on fully qualified names, Cascade and all of
    Mathlib. match="statement" or "docstring": every query word in a Cascade declaration's statement or docstring
    (e.g. "Icc count"), from the build's served reference index. match="words": ranked search in ordinary words over
    names (split into words), docstrings, the constants statements mention and files' opening comments, the research
    corpus included; the one to use for a question. `parts` names the parts of the corpus the best results lie in.
    match="shape": one index lookup for declarations
    whose statements, as Lean prints them, have the same form once every bound-variable and constant name is replaced
    by a placeholder; query is a Cascade declaration name (e.g. "Cascade.FinHigraph.walkLen_of_rankF") or a statement
    as Lean prints it (fully qualified names). Shape covers this build's own theorems and definitions (a definition's
    signature, not its body), not Mathlib or workspaces. A same shape is a lead to read the two
    together, never a claim that they are related; an empty result says only what this index holds.
    match="pattern": Loogle-style search of the build's own statements for a pattern written like Lean, e.g.
    "?a + ?b = ?b + ?a", "Relation.ReflTransGen ?E ?a ?b → ?P ?a" (hypotheses → conclusion, in any order),
    "Cascade.Relational.comp ?R ?S" (anywhere in a statement, inside binders too), "Finset.card, Set.Finite"
    (constants alone: every statement mentioning them, as in Loogle); ?x variables, _ anything, constants by full
    name or unique suffix, implicit arguments omitted. Matching is first-order: ?P ?a matches an application whose
    last argument is ?a (?P stands for the rest), never "any statement", so write _ for an arbitrary conclusion.
    match="loogle": the same kind of pattern, run by Loogle itself over its index of Cascade: the adopted foundation
    and the whole compiling research corpus (CascadeMemory) at the deployed commit, with what they import of Mathlib
    (Loogle's own syntax, e.g. "Cascade.Relational.comp ?R ?S", "|- Relation.ReflTransGen _ _ _", "Finset.card, _ ≤ _").
    Loogle answers higher-order patterns pattern does not (e.g. ?P ?a as any predicate applied to ?a); it refuses
    patterns with no constant and can run out of heartbeats on very general ones, which pattern answers. The reply's
    `index` names the indexed commit and whether it is current; while state is running, repeat the same call.
    match="related": query is a declaration; returns the statements it
    follows from by instantiation (generalizations), those that follow from it (specializations, with the extra
    hypotheses they carry), equivalent and identical statements, and the theorem's unused hypotheses. Pattern and
    related compare elaborated statements modulo binder names and instances, without unfolding definitions.
    Pattern and related read the one current population when the server serves it: the adopted foundation and the
    whole compiling research tree at one revision, each declaration once at its home (rows carry corpus
    "<tier>:<revision>", file and line); `population` in the answer names it, its revision, foundation build,
    generation time, whether it is current, and the units left out (did not compile, blocked, negative controls,
    declared history). population="current" refuses when it is not served; population="adopted" searches the
    adopted build alone. Omitted,
    the current population is used when served, otherwise the adopted build with the reason in `population`.
    name, statement, docstring and shape read the same population (name also covers Mathlib).
    population="workspace:<name>" searches the Lean a workspace of your commission has written or changed, unpublished
    work included; "revision:<commit>" a revision your commission's brief names. The first search of one compiles it:
    while state is running, repeat the call.
    Results give each declaration's name, kind and module. `consolidation`, when present, names the returned
    declarations that belong to a family of equal or proved-equivalent declarations in the consolidation index
    (research Lean included) and says how to read the family."""
    C.require(me(), "inspect")
    if NP.parse(population)[0] and match not in ("loogle", "words"):
        waiting = await NP.use(me(), population, build)
        if waiting:
            return waiting
    if match == "loogle":
        if population not in (None, "current"):
            raise C.GatewayError("match=\"loogle\" reads Loogle's index of the current corpus; no other population "
                                 "applies")
        return await I.poll_loogle(me().name, query, limit, build, corpus="cascade")
    if match == "words":
        if build or population not in (None, "current"):
            raise C.GatewayError('match="words" reads the current corpus; no other population applies')
        res = await asyncio.to_thread(W.search, query, min(max(limit, 1), 100))
        CO.for_results(res)
        return res
    res = I.search_theorems(query, build, None, min(max(limit, 1), 200), match=match, population=population)
    if match == "name" and " " in query.strip() and isinstance(res, dict) and res.get("results") == []:
        res["next"] = 'match="name" reads names only; match="words" ranks declarations for a question in ordinary words'
    if not build:
        CO.for_results(res)
    return res


@mcp.tool(annotations=RO)
async def existing(name: str | None = None, workspace: str | None = None, files: list[str] | None = None,
                   family: str | None = None, residuals: bool = False, coverage: bool = False,
                   family_class: str | None = None, standing: str | None = None, callers: bool = False,
                   limit: int = 20, offset: int = 0, commission: str | None = None,
                   participant_id: str | None = None) -> dict:
    """Does this already exist? Whether a declaration, or what you are writing, is already in Cascade under another
    name. One question at a time: `name`, a declaration (or its last components): its copies, the families of equal
    and proved-equivalent declarations it belongs to, where each stands and its survivor;
    callers=true adds who uses them. `workspace` with `files`: every declaration of those files that the corpus
    already holds (only they are elaborated; while that runs the answer is state=running: repeat the same call).
    `family`, an id from another answer. residuals=true: the families
    the finder reports, filtered by `family_class` and `standing`. coverage=true: what the index covers and leaves out.
    Every answer names its revision and build. A name it does not hold may be unpublished, not compiled or newer than
    the index: that is not evidence that the mathematics is new."""
    asked = [x for x in (name, files, family, residuals, coverage) if x]
    if len(asked) != 1 or bool(files) != bool(workspace):
        raise C.GatewayError("ask one thing: name, workspace with files, family, residuals=true or coverage=true")
    if files:
        async def look():
            res = await op_python(workspace, CO.SCRIPT, ["file", *files, "--summary"], 1800)
            return {**res, "population": "the workspace's files against the index committed in its checkout"}
        # a file changed since the last call is a new question
        now = hashlib.sha256("\0".join(C.read_file(workspace, f) for f in files).encode()).hexdigest()
        return await I.poll_workspace(me().name, workspace, look, files=files, stamp=now)
    C.require(me(), "inspect")
    limit, offset = str(min(max(limit, 1), 100)), str(max(offset, 0))
    if name:
        return await CO.ask("name", [f"--limit={limit}", *(["--callers"] if callers else []), "--", name])
    if family:
        return await CO.ask("family", ["--", family])
    if coverage:
        return await CO.ask("coverage", [])
    return await CO.ask("residuals", [f"--limit={limit}", f"--offset={offset}", *([f"--class={family_class}"] if family_class else []),
                                      *([f"--standing={standing}"] if standing else [])])


@mcp.tool()
async def lab(workspace: str, args: list[str], timeout: int = 1800, check_id: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Run a CascadeLab instrument from the workspace checkout (e.g. ["capabilities"], ["selftest"]), sandboxed."""
    return await op_lab(workspace, args, timeout, check_id, poll=True)


@mcp.tool()
async def python_script(workspace: str, script: str, args: list[str] | None = None, timeout: int = 1800, check_id: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Run a Python experiment script that lives in the workspace (sandboxed: no network, workspace-only).
    The checkout's own read-only instrument for existing mathematics is CascadeMemory/consolidation/existing.py:
    args ["name", DECLARATION] (what is equal or proved equivalent to it, the family's standing, survivor and
    callers), ["file", PATH.lean] (the same for a file you are writing: only that file is elaborated),
    ["family", ID], ["residuals"], ["coverage"].  After changing a definition or a file of that tree,
    CascadeMemory/consolidation/consolidate.py with args ["plan", TARGET] says, read-only, what stands and what
    would merge."""
    return await op_python(workspace, script, args, timeout, check_id, poll=True)


@mcp.tool()
async def lake(workspace: str, args: list[str], timeout: int = 3600, check_id: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Run Lake in the workspace's own copy-on-write foundation project (build, env, query, lean, check-build, check).
    `check` (release workspaces only) is Lake's standard native check of the project (build, export, replay through
    Lean's kernel, and the axiom audit), inside Lake's own sandbox nested in the job's; no options. Tens of minutes.
    In a research workspace, use lean_verify for your files; the build itself was Lake-checked when installed."""
    return await op_lake(workspace, args, timeout, check_id, poll=True)


@mcp.tool()
async def workspace_publish(workspace: str, commission: str, participant_id: str,
                            push: bool = True) -> dict:
    """Commit the workspace's Lean and evidence files and push them to its branch on GitHub, so a record can cite a
    durable commit. The commit message is made from the change: the files, and the declarations added, changed and
    removed. Any other file stays in the workspace, uncommitted, and is listed (`not_published`).
    Publishing is not adopting: it never touches Cascade, a release or the active release. The lead publishes any
    workspace of the commission; a specialist publishes the workspace it created under the same commission, to its
    own lab/* branch. Refuses protected branches and anything that looks like case-bank material. The commit
    carries the commission and participant as trailers. If a push fails or you committed with push=false,
    call again with push=true to send outstanding commits from the existing HEAD even when the checkout is clean."""
    return await op_publish(workspace, commission, participant_id, push)


@mcp.tool()
async def workspace_sync(workspace: str, commission: str | None = None, participant_id: str | None = None,
                         main: str | None = None) -> dict:
    """Fetch the workspace's branch from GitHub and fast-forward a clean checkout to that exact commit.
    Reports fetch failures, divergence and local commits ahead of GitHub while preserving local history.
    With `main`, look at the workspace against the corpus instead, which only happens when you ask. main="plan": what
    coming up to the served corpus would do to the files you changed: names it would rewrite, names since used for
    something else, declarations both sides changed. It changes nothing. main="<plan id>": do that plan; your own
    declarations are checked to say what they said, and if anything fails the workspace is put back. main="assess":
    what the check before a merge would say of your changes. The first call elaborates your files and what they
    import, which can take many minutes: while it runs the answer is state=running; repeat the same call for the result."""
    return await op_sync(workspace, commission, participant_id, main)


@mcp.tool()
async def migrate(workspace: str, action: str, commission: str, participant_id: str, targets: list[str] | None = None,
                  names: dict[str, str] | None = None, namespaces: dict[str, str] | None = None,
                  modules: dict[str, str] | None = None, apply: bool = False, label: str | None = None) -> dict:
    """Merge, rename or move mathematics of the corpus in a workspace, carrying every user of it along and proving that
    nothing else changed. A call plans and changes nothing; apply=true does the same thing, in this workspace alone.
    consolidate: `targets` (files, modules, declarations): merge what is equal and proved equivalent, one survivor for
    each; apply needs a `label` for the run. rename: `names` or `namespaces`, {old: new}. move: `modules`, {old: new}.
    prepare: compile and read the corpus here, which a first rename or move needs (most of an hour). status: what is
    running and the last results. assess: compare actual workspace edits with the pinned corpus. To explore a
    removal before editing, use trace_dependencies(direction="used_by"). A declaration may go without a successor.
    Preserve independent results and explain losses. Where something outside the corpus cites a removed name,
    the integrating commit's message says `Removed: NAME` on a line of its own. Integration checks downstream builds and external citations separately.
    While it runs the answer is state=running: repeat the same call for the result."""
    b = await bound(commission, participant_id, "workspace_publish" if apply else "file_write")
    C.require(me(), "experiment")
    return await I.poll_workspace(me().name, workspace, lambda: MG.run(workspace, action, targets, names, namespaces, modules, apply, label, b),
                                  action=action, targets=targets, names=names, namespaces=namespaces, modules=modules,
                                  apply=apply, label=label, commission=commission, participant_id=participant_id)


@mcp.tool()
async def job_cancel(job: str) -> dict:
    """Stop a job, running or still waiting its turn (`job` in a reply that is queued or running, and in every job result)."""
    return await op_job_cancel(job)


@mcp.tool()
async def bank_draw(families: int, commission: str, participant_id: str,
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
    trades) or `other`, to draw only families in that setting; with `casebook`, within it. `claim_record`: what the claim is about, a Lean
    declaration (`Cascade.Some.name`, kept at the statement digest it has now, or `name@digest`). Families with a case written for it, applied to it or used to build it are excluded, also where the
    declaration was since renamed, moved or merged. Without one, claim-specific independence is not certified.
    Provenance shows where every bank-authored case came from, and `independent_sources`: families that share a
    source (`shared_sources`) count as one.
    Retry with the returned request id after any interruption: the same id never draws twice.
    The provenance `label` is always `exploratory`: the server never certifies a draw as fresh or unseen, and
    claim-relative independence is established by evidence for the specific claim (`rule.lab_label` says why).
    Blind examination: pass `seal_id` (from bank_seal) instead of `claim`; the seal must belong to the same
    `commission` and must not have been unsealed. Families you opened or found for reference under this commission
    are excluded from your draw (only yours, only in this commission)."""
    return await op_bank_draw(families, commission, participant_id, request_id, role, kind, claim,
                              questions, allow_exploratory_discovery, seal_id, claim_record, casebook, setting)


@mcp.tool()
async def bank_add(case: dict | None = None, commission: str | None = None, participant_id: str | None = None,
                   request_id: str | None = None, casebooks: list[str] | None = None,
                   developed_for: list[str] | None = None, claim_record: str | None = None) -> dict:
    """Add a case to the living bank: from a house, a laboratory, a survey, an archive, a historical dispute or
    everyday reasoning, whenever a concrete situation sharpens a question. Call with no case to get the authoring
    brief. With a case ({"original": …, optional "family" for a sibling, "corrects" for a correction, "split_of"
    to move a variant into a family of its own, `source_ref` and labels}) it is saved and its new ID
    returned. A split's new family carries all the exposure of the family it left; the named case is retired.
    `casebooks`: place it at once, ["measurement-and-inquiry"].
    `developed_for`: if you wrote it while developing a claim, the declarations the claim is about, by name, or the
    claim's record id (kept in the ledger, never shown to readers): it is then never drawn as independent evidence for
    a claim about any of them, nor by you in this commission, and every later draw that includes it shows its origin.
    `claim_record` says the same of a single one."""
    return await op_bank_add(case, commission, participant_id, request_id, casebooks, claim_record, developed_for)


@mcp.tool()
async def bank_open(case_id: str, reason: str, commission: str | None = None, participant_id: str | None = None,
                    request_id: str | None = None) -> dict:
    """Open a known case for reference. `reason`: regression, rereading, comparison, examination or authoring. The opening and
    exactly what was shown are recorded: it excludes the family from evaluation draws by you (`participant_id`) under
    this commission only; in any other commission it can still be drawn for anyone."""
    return await op_bank_open(case_id, reason, commission, participant_id, request_id)


@mcp.tool()
async def bank_note(case_id: str, commission: str | None = None, participant_id: str | None = None, use: str | None = None,
                    reference: str | None = None, request_id: str | None = None) -> dict:
    """Record a use of a case that happened outside the bank . `use`: examination, application,
    construction, teaching, publication or authoring. `reference`: a full commit, a source in the Library (SRC-…) or another case.
    bank_exposure shows it as `noted`; it excludes the case from no draw."""
    return await op_bank_note(case_id, commission, participant_id, use, reference, request_id)


@mcp.tool()
async def bank_flag(case_id: str, problem: str, commission: str | None = None, participant_id: str | None = None,
                    field: str | None = None, reference: str | None = None, request_id: str | None = None) -> dict:
    """Flag a flaw in a case (it stays drawable; correct or retire it if it should not be). `problem`: wording, fact,
    source, units, duplicate, answer-in-text, vocabulary, family or labels. `field`: the case's field it is in.
    `reference`: what shows it: another case's id, a source in the Library (SRC-…) or a full commit."""
    return await op_bank_flag(case_id, problem, commission, participant_id, field, reference, request_id)


@mcp.tool()
async def bank_retire(case_id: str, reason: str, commission: str, participant_id: str,
                      request_id: str | None = None) -> dict:
    """Withdraw a case and its correction chain from future draws; it stays openable. `reason`: wording, fact,
    source, units, duplicate, answer-in-text, merged, mistake or out-of-scope."""
    return await op_bank_retire(case_id, reason, commission, participant_id, request_id)


@mcp.tool(annotations=RO)
async def bank_exposure(ids: list[str] | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Known exposure for case IDs or families (openings, draws, outside uses, flags, retirement, corrections) and
    how many items of the ledger's history are unresolved; with no ids, a whole-bank summary. Missing history is not evidence of 'unseen'.
    Exposure kinds: `reference` (opened or found for reference, 1.1.0 openings included: excluded only from
    evaluation draws by that participant under that commission), `evaluation` (drawn: excluded from later
    draws in the same line of work or for the same claim record, and from every draw while it is open; 1.17.0) and `noted` (outside uses, authoring, openings that recorded no commission: excludes
    nothing). `global` is always empty since CascadeLab 1.2.1. To ask "is this family still fit to test participant
    P in commission C?", look for evaluation exposure in C's line of work, or reference exposure by P in C."""
    return await op_bank_exposure(ids)


@mcp.tool(annotations=RO)
async def bank_status() -> dict:
    """Ledger head, event count, open batches and how many items of history are unresolved. For what the bank holds, see
    bank_catalogue."""
    return await op_bank_status()


@mcp.tool(annotations=RO)
async def bank_catalogue(commission: str | None = None, participant_id: str | None = None) -> dict:
    """What the case bank holds: its casebooks (collections such as measurement and inquiry), each with a
    description of the situations it contains, its size and its spread across
    domains and scale; and the whole bank alongside. Reading the catalogue records nothing and spends nothing.
    From a casebook you can read a few cases at random (bank_find with `casebook` and no topic), search it
    (bank_find with a topic), or draw independent families from it to examine a claim (bank_draw with `casebook`)."""
    return await op_bank_catalogue()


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
                        reason: str | None = None, request_id: str | None = None,
                        expected_revision: str | None = None, merged_into: str | None = None) -> dict:
    """Shape a casebook. `action`:
    `define` creates one (`casebook` ID of lowercase letters, digits and '-'; `title`; `description`: which
    situations it collects, up to 400 characters) or revises its title, description or `sketches` (up to 12
    one-line sketches of situations, never quoted from a case). A revision needs `expected_revision`: the
    casebook's `revision` from bank_catalogue; if someone revised it since, the define is refused and nothing
    changes, so read it again and merge.
    `assign` adds `members`: [{"family"} or {"case_id"}] (up to ~50 per call); a family may belong to several casebooks.
    `unassign` removes `families`, with a `reason`: one of bank_retire's.
    `retire` withdraws a casebook (merged or mistaken), with a `reason`, its `expected_revision` and, if merged,
    `merged_into` (a live casebook). It leaves the catalogue's list and can't be drawn from, read or changed.
    Every change is kept in the ledger, so the casebook any earlier draw came from can be reconstructed."""
    return await op_bank_casebook(action, casebook, commission, participant_id, title, description, sketches,
                                  members, families, reason, request_id, expected_revision, merged_into)


@mcp.tool()
async def bank_find(topic: str | None = None, commission: str | None = None, participant_id: str | None = None,
                    limit: int = 10, casebook: str | None = None, read: bool = False,
                    request_id: str | None = None, survey: str | None = None, offset: int = 0,
                    remaining: bool = False, variants: bool = False) -> dict:
    """Cases to think with. Reading here is not an examination and spends nothing for anyone else.
    No `topic`: a few cases chosen at random, one per family, from `casebook` (bank_catalogue lists them) or from the
    whole bank (the same `request_id` repeats the same selection). `topic`: words to match in case text and
    labels (within `casebook` if given). `variants=true`: every current variant of each family shown (a
    family's variants can differ in what they offer; results always say how many a family has).
    `survey` (from bank_survey): read the survey's fixed positions `offset`.. (`next_offset` continues), or with
    `remaining=true` its next unread ones; every variant is shown, and families held in an examination are deferred.
    `read=true` returns each case's text with its line; otherwise read one with bank_open. Results show which
    casebooks a case belongs to. `limit`: 1-25 (default 10).
    Exposure: the reading is recorded, and each family shown is excluded from evaluation draws by you under this
    commission only, so you cannot later count it as unseen evidence; informal reading (no commission) excludes
    nothing. Families held in an open draw or reserved are never shown."""
    return await op_bank_find(topic, commission, participant_id, limit, casebook, read, request_id, survey,
                              offset, remaining, variants)


@mcp.tool()
async def bank_apply(case_id: str, declarations: list[dict], commission: str, participant_id: str,
                     relation: str = "application", outstanding: list[str] | None = None,
                     concludes: bool = False, evidence: list[str] | None = None,
                     replaces: str | None = None, request_id: str | None = None) -> dict:
    """Record that Lean declarations were applied to a case you have read. The mathematics never refers to cases;
    this is where the relationship is kept. `declarations`: [{"declaration": "Cascade.Some.name",
    "premises": [{"premise": "a hypothesis, as the statement writes it, or its name", "evidence": "the
    observation that satisfies it, quoted from the case; or the declaration, source in the Library (SRC-…), path or commit that does"}]}], the
    main one first; a premise without `evidence` is outstanding. A bare name is kept at its present statement digest.
    `relation`: `application`, or `built-from` when a construction or witness was made from the case. `outstanding`:
    other hypotheses still open. `replaces`: an earlier application id on this case that this one corrects.
    `concludes=true`: the main declaration is taken to hold of the case, at the hypotheses listed. Its
    standing is computed, never yours to assert: `provisional` until both hold, then `concluded`. (a) `evidence`: request ids
    of draws; one counts if the bank's ledger shows it completed, or a concluded sealed examination, under this
    commission or one it continues, and it holds no case of this case's family. (b) A review of this application from
    another line of work (review_declaration with application=its id) stands or narrows it at the declarations' present
    digests, and none fails it. A changed declaration, a failing review or a replacement makes it provisional again.
    What a proof establishes needs neither. The case's family is then never drawn as independent
    evidence for these declarations, in any commission or under a later name. Refused while the case is in an open
    draw or under your unopened seal."""
    return await op_bank_apply(case_id, declarations, commission, participant_id, relation, outstanding, concludes,
                               replaces, request_id, evidence)


@mcp.tool()
async def bank_applications(declaration: str | None = None, case_id: str | None = None,
                            commission: str | None = None, participant_id: str | None = None,
                            count_only: bool = False, limit: int = 10) -> dict:
    """Where a Lean declaration has been applied to cases, or what has been applied to one case (give one of
    `declaration`, `case_id`): the hypotheses, the observations taken to satisfy them, what is outstanding, whether the
    declaration is still what was assessed, the reviews of the application, and for a conclusion its present standing
    (`provisional` or `concluded`) with what is missing. Reading is recorded like a bank_find reading: each family shown is
    excluded from evaluation draws by you under this commission. Cases in an open draw, reserved, or that you are
    examining blind are withheld. `count_only=true` returns the number you could
    read, and shows and records nothing."""
    return await op_bank_applications(declaration, case_id, commission, participant_id, count_only, limit)


@mcp.tool()
async def bank_seal(commission: str, claim: str, sealed_by: str, request_id: str | None = None,
                    claim_record: str | None = None) -> dict:
    """Seal a claim for blind examination. The bank keeps the claim and returns only a `seal_id`; the ledger records
    a salted digest, who sealed it and the commission. Tie draws to it with bank_draw(seal_id=…); readers register
    answers with bank_answers; bank_unseal releases it afterwards. `commission`: the commission number, open in the
    lab; `sealed_by`: the sealing participant (`lead` or an issued id), refused unless issued in that commission;
    a stopped commission refuses its lead. `claim`: text up to 20000.
    `claim_record`: what the claim is about, a Lean declaration, as in bank_draw. Give it:
    the bank keeps it as private as the claim, and uses it to leave out families already used for the same
    mathematics, which it cannot do otherwise. Draws tied to the seal then omit `claim_record`.
    Retry with the returned request id: the same id never seals twice."""
    return await op_bank_seal(commission, claim, sealed_by, request_id, claim_record)


@mcp.tool()
async def bank_answers(request_id: str, answers: dict | list | str, commission: str, participant_id: str) -> dict:
    """Register the blind answers for a draw (its request id) once it has been opened. Answers are immutable: the
    same answers again are a no-op, different ones are refused (correct one with bank_amend). `answers`: text,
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
async def bank_amend(request_id: str, correction: dict, commission: str, participant_id: str) -> dict:
    """Append a dated correction to a draw's registered answers: {"question": which one, "answer": the corrected
    answer}. It never replaces them; whether it came after the unsealing is recorded. The commission must be the one the draw was made
    under."""
    return await op_bank_amend(request_id, correction, commission, participant_id)


@mcp.tool()
async def bank_close(batch: str, outcome: str, commission: str, participant_id: str) -> dict:
    """Close a drawn batch when its use is finished.
    batch: the draw's request id.
    outcome: exactly one of "completed" (opened and compared), "failed" (opened, comparison could not be done) or
    "withdrawn" (abandoned; the only outcome allowed for a batch that was never opened).
    commission: the commission the draw was made under (e.g. B001), open in the commission registry.
    participant_id: who closes it (the drawing participant, e.g. banker-1), issued in that commission; a stopped
    commission refuses its lead.
    A batch already closed returns replayed=true and changes nothing."""
    return await op_bank_close(batch, outcome, commission, participant_id)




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
    `consolidation`, when present, names the families of equal or proved-equivalent declarations it belongs to in
    the consolidation index (class, standing, survivor).
    `corpus` is the declaration's view in the current corpus, the research mathematics included: statement, home, what
    it is stated with and used by, open statements it assumes, roles, limits, digests, `file_opens` (the opening
    comment of its file, with the publications it cites: library_read opens one by its id) and `reviews` (each with
    whether it still speaks of today's statement). A research declaration has only that view."""
    C.require(me(), "inspect")
    view = None if build or release else await asyncio.to_thread(OR.declaration, name)
    try:
        res = await I.inspect_definition(name, build, release)
    except C.NotFound:
        if view is None:
            raise await _unknown(name, build or release)
        res = {"name": name}
    if view:
        if rv := await RV.of(me(), [name]):
            view["reviews"] = rv
        res["corpus"] = view
    if isinstance(res, dict) and not build and not release and (leads := CA.for_names([name])):
        res["structural_leads"] = leads
    if isinstance(res, dict) and not build and not release and (cons := CO.for_name(name)) is not None:
        res["consolidation"] = cons
    return res


@mcp.tool(annotations=RO)
async def landscape(detail: str = "compact", commission: str | None = None, participant_id: str | None = None) -> dict:
    """What mathematics there is: every development of the corpus (the adopted foundation and the research tree) with
    the names of its parts and its open statements. Generated from the compiled corpus. detail="extended" gives sizes,
    limits, the signatures of the central constructions, every link and the glosses of all types. Open one with
    development(name)."""
    C.require(me(), "inspect")
    return await asyncio.to_thread(OR.landscape, detail)


@mcp.tool(annotations=RO)
async def development(name: str, detail: str = "budgeted", group: str | None = None, commission: str | None = None,
                      participant_id: str | None = None) -> dict:
    """One development in reading order (`name`: as the landscape gives it; a part such as "Settling/Parity" opens the
    development it is in): its constructions, limits with their witnesses, open statements, the results
    used elsewhere and those nothing rests on, in full within a size budget; the rest by name. `group`: one of its
    constructions, for every statement about it in full. detail="full" gives the whole development (large)."""
    C.require(me(), "inspect")
    return await asyncio.to_thread(OR.development, name, detail, group)


@mcp.tool()
async def first_reading(declaration: str, commission: str, participant_id: str, account: str | None = None,
                        reader: str | None = None, claim: str | None = None, claim_source: str | None = None,
                        request_id: str | None = None) -> dict:
    """Read a statement before anything said about it. Without `account`: opens your first reading and returns the
    statement and the definitions it is stated with, as Lean prints them, with no comment, gloss or claim. With
    `account` (what the statement says, in your words): records its digest once, so that it is known to have come before
    the rest (the words come back to you and are not kept), then discloses the intended claim, the
    glosses and earlier reviews. Until then every other tool is refused to calls naming your participant. The lead can
    open one for a reader about to be dispatched (`reader`), with the `claim` the statement is meant to express and
    where that is from (`claim_source`: a declaration, a path of the repository, a full commit or a commission's number,
    or a place in a publication, "SRC-0176, Theorem 1, p. 10"); the reader is shown these only after recording."""
    C.require(me(), "memory")
    return await RV.first_reading(me(), declaration, commission, participant_id, reader, account, claim, claim_source, request_id)


@mcp.tool()
async def review_declaration(declarations: list[dict], verdict: str, commission: str, participant_id: str,
                             grounds: list[dict] | None = None, scope: list[str] | None = None,
                             claim_source: str | None = None,
                             answers: list[str] | None = None, older_scope: bool = False,
                             application: str | None = None, request_id: str | None = None) -> dict:
    """File your judgment of one or more declarations, at the digests you read: each {name, statement, closure, gloss}
    from inspect_definition (`corpus.digests`) or first_reading. verdict: stands, narrowed (give the `scope` it stands
    at: hypotheses the statement has, as it writes them, or declarations; a condition it lacks is stated by a declaration) or fails. A narrowed or fails verdict names what it rests
    on, `grounds`: [{"kind", "name"}] with kind hypothesis (as the statement writes it, or its name), declaration (the one that
    shows it, such as a counterexample), limit (a declared limit's declaration), bank_evidence (a draw's or
    application's id) or intended_claim (where the claim is from). `claim_source`: where the version of the intended
    claim a fidelity review compared with is: a declaration, a path of the repository, a full commit or a commission's number;
    or a place in a publication you read there, "SRC-0176, Theorem 1, p. 10" (`narrowed`, with its scope, where the declaration is a
    case of what stands there). Such a `stands` is outrun too when the Library's text of it changes,
    or its record of which work and edition it is. It counts as independent only if you did not write the statement, which nothing here checks.
    `answers`: ids of earlier reviews this one answers. Refused when a statement, a definition under it or a gloss has
    changed since you read it, unless older_scope=true, which keeps the judgment for exactly what you read; once the
    edition you read is no longer kept, its hypotheses cannot be looked up and only declarations can be named. Never
    edited afterwards; shown with the declaration, as outrun once it changes.
    `application`: the id of an application in the case bank (app-…) that you have read with bank_applications under
    this commission. The review then judges that application, and what is concluded from it, not the mathematics: give
    every declaration it cites. It is shown by bank_applications to whoever may see the application, and nowhere
    else, so what bears on the case stays with the case. A conclusion needs one from another line of work."""
    C.require(me(), "memory")
    if application:
        b = await bank_bound(commission, participant_id, "review")
        cited = await bank_call("/application", {"application_id": application, "commission": b["commission"],
                                                 "participant_id": b["participant_id"]})
        return await RV.file(me(), declarations, verdict, grounds, commission, participant_id, scope, claim_source,
                             answers, older_scope, request_id, application, cited["declarations"])
    return await RV.file(me(), declarations, verdict, grounds, commission, participant_id, scope, claim_source, answers,
                         older_scope, request_id)


@mcp.tool(annotations=RO)
async def inspect_experimental(workspace: str, source: str, path: str, name: str, expected_build: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Compile a Lean file of a revision your commission's brief names or its workspaces published (`source`:
    exp:<full commit>) in one of its workspaces. expected_build guards the build it is read against. Returns the named declaration's type,
    axioms, references, source revision and compiled input hashes. While state is running, repeat the same call
    after poll_after_seconds. Results are retained briefly. The declaration must belong to that file."""
    C.require(me(), "lean")
    C.require(me(), "source")
    if expected_build:
        meta = C.get_ws(workspace)
        if expected_build not in (meta.get("build_id"), meta.get("foundation")):
            raise C.GatewayError("workspace foundation differs from the cited build; select the matching workspace")
    return await I.poll_experimental(me().name, workspace, path, source, name)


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
    compared, which settle neither bodies nor meanings. Default: both names in the active build. For a declaration in a file
    of a revision your commission's brief names, give workspace, source (exp:<full commit>) and path; the other name may be in that file or in the workspace's build."""
    C.require(me(), "inspect")
    if workspace or source or path:
        C.require(me(), "lean")
        C.require(me(), "source")
    return await I.poll_compare(me().name, a, b, depth, build, release, workspace, source, path)


async def _unknown(name, named_build):
    """The refusal of a name nothing has, with the names it may have meant."""
    f, _ = (None, None) if named_build else await asyncio.to_thread(FA.load)
    near = await asyncio.to_thread(f.like, name) if f else []
    return C.NotFound(f"{name} is not a declaration of the active build" + (" or the current corpus" if f else "")
                      + (". Did you mean: " + ", ".join(near) if near else ""))


def _corpus_trace(name, direction, limit, transitive):
    """The same question asked of the served corpus, or None when it does not hold the declaration."""
    f, _ = FA.load()
    if f is None or name not in f.rows or direction not in ("uses", "used_by"):
        return None
    limit = max(1, min(int(limit), 5000))
    rows = f.trace(name, direction, transitive)
    if direction == "used_by" and f.rows[name]["tier"] == "foundation":
        rows = [r for r in rows if r.get("tier") != "foundation"]            # the release's own answer has the others
    return {direction: rows[:limit], "count": len(rows), "truncated": len(rows) > limit, "from": ED.stamp(),
            "note": "Written declarations only, in the foundation and the corpus; Mathlib is not listed."}


@mcp.tool(annotations=RO)
async def trace_dependencies(name: str, direction: str = "uses", build: str | None = None,
                             release: str | None = None, limit: int = 200, transitive: bool = False,
                             method: str = "auto", commission: str | None = None, participant_id: str | None = None) -> dict:
    """Compiled dependencies of a declaration. "uses": what its statement and value refer to (theorem proofs,
    definition bodies and opaque values; references inside Lean's generated auxiliaries are attributed to it, with
    `via`); "used_by": which declarations of Cascade's own modules refer to it. transitive=true follows the chain
    within Cascade's own modules, with each result's distance. Whole-library questions are answered from the build's
    served reference index when it is current, otherwise by a Lean probe (method="probe" forces the probe, "index"
    the index); `answered_from` and `index` say which and why. Each reply says whether it is complete. Compiled
    references, not imports. Use it before changing an inherited declaration.
    A research declaration is traced in the current corpus and the foundation together (`answered_from`: "corpus").
    For an adopted one the release cannot say who uses it in the corpus, so without build or release "used_by" adds
    `corpus`: its research users, with how many there are."""
    C.require(me(), "inspect")
    corpus = None if build or release else await asyncio.to_thread(_corpus_trace, name, direction, limit, transitive)
    try:
        res = await I.trace_dependencies(name, direction, build, release, limit, transitive, method)
    except C.NotFound:
        if corpus is None:
            raise await _unknown(name, build or release)
        res = {"name": name, "direction": direction, "transitive": bool(transitive), "answered_from": "corpus", **corpus}
    else:
        if corpus and direction == "used_by" and isinstance(res, dict):
            res["corpus"] = corpus
    if not isinstance(res, dict):
        return res
    if direction == "used_by":
        res["revision_hint"] = ("Before replacing or removing a declaration, check alternatives with existing(name=…, callers=true). "
                                "After editing, migrate(action='assess') compares the workspace changes with its base.")
    return res


@mcp.tool(annotations=RO)
async def find_related_mathlib_results(query: str = "", limit: int = 20, pattern: str | None = None,
                                       build: str | None = None, commission: str | None = None,
                                       participant_id: str | None = None) -> dict:
    """Search Mathlib (as pinned by the active build). `query`: a declaration name fragment, e.g. "Finset.card_le".
    `pattern` (instead of query): a Loogle pattern, matched by unification against Mathlib's statements, e.g.
    "(?a + ?b = ?b + ?a)", "Real.sqrt, Real.pi" or "|- _ < _ → _". Pattern search covers Mathlib and its
    dependencies only (for Cascade's own statements use search_theorems(match="loogle")); when the server cannot run it the reply says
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
    """Release engineering: compare one module (e.g. "Cascade.Reference") or file across registered releases of the
    foundation: digests and unified diffs against the active release. Needs the ops or release permission."""
    C.require(me(), "inspect")
    return I.compare_versions(module_or_path, sources)


@mcp.tool(annotations=RO)
def source_list(path: str = "", release: str | None = None, source: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """List the adopted foundation's Lean files; or, at source="exp:<full commit>", the Lean and evidence files of a
    revision your commission's brief names. `path` narrows it to a directory; count gives the total."""
    C.require(me(), "source")
    return I.source_list(path, release, source)


@mcp.tool(annotations=RO)
def source_read(path: str, release: str | None = None, source: str | None = None,
                declaration: str | None = None, start_line: int | None = None, end_line: int | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Read a Lean file of the adopted foundation; or, at source="exp:<full commit>", a Lean or evidence file of a
    revision your commission's brief names. start_line/end_line give a window (a revision's file defaults to its first
    200 lines); for a revision, declaration locates textual candidates (not a compiled inspection)."""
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
async def experiment_with_histories(workspace: str, args: list[str] | None = None, check_id: str | None = None, commission: str | None = None, participant_id: str | None = None) -> dict:
    """CascadeLab's finite history instrument (update systems: word enumeration vs pair exploration vs descent),
    e.g. args ["--system", "…", "--seed", "3"]. Source-independent; sandboxed."""
    return await op_lab(workspace, ["history", *(args or [])], check_id=check_id, poll=True)


# ---------------------------------------------------------------- case bank: earlier draws

@mcp.tool(annotations=RO)
async def retrieve_draw(request_id: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """Retrieve what an earlier draw of your commission returned (reader packet and provenance) by its request id; nothing is
    drawn and no new exposure is recorded (the packet's readers were recorded when it was first opened)."""
    return await op_retrieve(request_id, commission)


@mcp.tool(annotations=RO)
async def inspect_sampling_provenance(batch_or_request_id: str, commission: str | None = None, participant_id: str | None = None) -> dict:
    """The ledger's record of one draw: preregistration, selection rule and strategy, selected families, opening,
    reader packets and closing, with digests and the ledger head: whole for a draw of your `commission`, its mechanical part for another's. For a sealed draw, also the seal,
    answers, unsealings and amendments, and `sealed_order`: whether the answers precede the unsealing."""
    return await op_provenance(batch_or_request_id, commission)


# ---------------------------------------------------------------- commissions (the registry: research.py)

async def verified_evidence(request_ids) -> list:
    """What the bank's ledger shows for each named draw: a completed close (`closed-draw`) or a concluded sealed
    examination (`sealed-examination`: the claim unsealed after the answers), and the commission it was drawn under.
    Read from the ledger here, so nobody's word is taken for it. Withdrawn or failed draws don't
    qualify."""
    out = []
    for x in (request_ids or [])[:20]:
        if not isinstance(x, str) or not R.REQ_RE.match(x):
            raise C.GatewayError(f"evidence: request ids of draws; {C.REQUEST_ID_RULE.split(': ', 1)[1].split(' e.g.')[0]} "
                                 f"Got {str(x)[:70]!r}")
        code, res = await C.bank_request("POST", "/provenance", {"batch": x, "viewer": "engineering"})
        if code != 200:
            out.append({"request_id": x, "kind": None, "why": f"no ledger record ({res.get('error')})"}); continue
        evs = res.get("events", [])
        com = next((e.get("commission") for e in evs if e.get("commission")), None)
        com = R.canonical(com) if R.is_commission_number(com) else com
        closed = any(e.get("event") == "close_batch" and e.get("exit", 0) == 0 and e.get("outcome") == "completed"
                     for e in evs)
        dropped = any(e.get("event") == "close_batch" and e.get("exit", 0) == 0 and e.get("outcome") != "completed"
                      for e in evs)
        unsealed = not dropped and any(e.get("event") == "unseal" and e.get("exit", 0) == 0 and e.get("batch") == x
                                       for e in evs)
        out.append({"request_id": x, "commission": com,
                    **({"claim_record": res["claim_record"]} if res.get("claim_record") else {}),
                    "kind": "sealed-examination" if unsealed else "closed-draw" if closed else None})
    return [e for e in out if e["kind"]] + [dict(e, rejected=True) for e in out if not e["kind"]]


# A commission number is a phase letter and a three-digit index, A001 (Phase A) or B001 (Phase B). Historical numbers
# (B3-A14, RR-13, CE-01) keep working. The registry holds the commission's brief, its state and its participants.

@mcp.tool()
async def commission_open(commission: str, text: str, title: str | None = None, continues: str | None = None,
                          request_id: str | None = None, store: str | None = None, revisions: list[str] | None = None) -> dict:
    """Register a commission in the commission registry when its work begins. commission: its number, A001, B001 or C001 (a phase
    letter and an index; historical B3-A14 and the like still work); the letter is the phase and decides the lead's
    skill (A: phase-a-investigator, B: phase-b-synthesizer, C: phase-c-consolidator), returned as phase_skill. CT-01
    etc. is a trial of Phase C, numbered apart from live C. RR-01 etc. opens a retrospective investigation without a
    development phase. Phase C opens on one revision of the Lean corpus, store="corpus:<full commit>", and every later
    call naming it reads that revision. text: the commission as written (up to 60000 characters). continues: the number
    of the commission this one continues: the two are one line of work, so neither is independent of the other and a
    case drawn in one is not drawn again in the other. revisions: full commits of main the commission may read beside the
    corpus; a commit written in the text is not one. The lead is participant `lead`."""
    res = await R.call(me(), "/commission/open", {"commission": commission, "text": text, "title": title,
                                                   "continues": continues, "request_id": request_id, "store": store, "revisions": revisions},
                       write=True)
    if not store and isinstance(res, dict) and (leads := CA.for_text(text, limit=8)):
        res["structural_leads"] = {"leads": leads, "next": "sweep_candidates(query=…) for the full candidates; "
                                   "leads are syntactic matches to read, never findings"}
    return res


@mcp.tool()
async def commission_amend(commission: str, text: str, participant_id: str | None = None, request_id: str | None = None,
                           revisions: list[str] | None = None) -> dict:
    """Replace the brief of an open commission, as whoever commissioned it now puts it. text: the whole brief as it now
    stands (up to 60000 characters); commission_status then gives this one. revisions: the full commits of main it may
    read beside the corpus; left out, those it has stay. participant_id: `owner`, or nothing over a commissioning
    connection. The lead and the specialists do not amend what they were asked (an engineering commission's lead does).
    `owner` is a statement and not a proof: the server cannot tell the sessions of one connection apart. Refused once the
    commission is stopped or closed."""
    return await R.call(me(), "/commission/amend", {"commission": commission, "text": text, "participant_id": participant_id,
                                                    "revisions": revisions, "request_id": request_id}, write=True)


@mcp.tool(annotations=RO)
async def commission_status(commission: str, participant_id: str | None = None) -> dict:
    """Start here when taking up a commission: an open one's record (phase, phase_skill, revision), its brief (the
    questions asked) and, given a participant_id of it, its participants, each with when it last called the server
    and any first reading it still has open. A stopped or closed commission is its number and state. commission="list" gives the open commissions and
    the next free number of each series. participant_id="lead" adds `orientation`: the compact landscape of the corpus."""
    if commission.strip().lower() == "list":
        return await R.call(me(), "/commission/list", {})
    res = await R.call(me(), "/commission/status", {"commission": commission})
    if res["commission"]["state"] != "open":
        return res
    com = res["commission"]["id"]
    if await R.known(me(), com, participant_id):
        calls = await asyncio.to_thread(U.last_calls, 24 * 14, com)
        for p in res["participants"]:
            p["last_call"] = calls.get(p["id"])
    else:
        del res["participants"]
    if participant_id == "lead":
        try:
            res["orientation"] = await asyncio.to_thread(OR.landscape)
        except C.GatewayError:                                       # no edition serves views: `landscape` says why
            pass
    if participant_id in (None, "lead") and (q := await Q.beside(com)):
        res["questions"] = q
    return res


@mcp.tool()
async def participant_issue(commission: str, role: str, purpose: str = "", request_id: str | None = None,
                            assigned_principal: str | None = None, issuer_participant: str | None = None,
                            requested_by: str | None = None, scope: list[str] | None = None,
                            independent: bool | None = None) -> dict:
    """LEAD TOOL. Issue a participant id before dispatching a specialist: role plus its creation order in this
    commission (critic-1, critic-2, banker-1, ...). Give the id to the specialist with the commission number; it uses
    them as participant_id and commission on every call.
    assigned_principal binds a recovery participant to its authenticated connection (default: the issuer).
    role: the specialist's type in lowercase (critic, formalizer, banker, librarian, archivist, ...). `lead`, `owner`
    and `informal` are never issued. A fresh participant under the same commission has the same authority ceiling as
    any other specialist, and issuing one never removes what an earlier participant was exposed to.
    issuer_participant: the issuing participant, recorded; it must be `lead` (or the Owner). requested_by: the
    specialist that saw the need for this one, recorded for attribution only; it confers nothing. A residual question's
    key (Q-…) in `purpose` ties the participant to it: the wrong specialist is refused, and so is a second one on the
    same evidence. Nothing else of `purpose` is kept.
    An architect or lexicographer finds opening leads beside the answer to its first call: what the generated indexes
    show for `scope` (declarations, namespaces, modules, files or developments; default: what `purpose` names, else
    the whole corpus). independent=true for a juror or a blind reading, which gets none (default: whether `purpose`
    says so)."""
    LE.check_scope(scope)
    question = await asyncio.to_thread(Q.issuing, R.canonical(commission), role, purpose)
    res = await R.call(me(), "/commission/participant", {"commission": commission, "role": role, "purpose": question or "",
                                                          "assigned_principal": assigned_principal,
                                                          "issuer_participant": issuer_participant,
                                                          "requested_by": requested_by,
                                                          "request_id": request_id}, write=True)
    if isinstance(res, dict):
        await asyncio.to_thread(LE.assign, R.canonical(commission), res.get("participant_id"), purpose, scope, independent)
        if question and res.get("participant_id"):
            await asyncio.to_thread(Q.issued, question, R.canonical(commission), res["participant_id"])
    return res


@mcp.tool(annotations=RO)
async def opening_leads(commission: str, participant_id: str, scope: list[str] | None = None, kind: str | None = None,
                        offset: int = 0) -> dict:
    """An architect's or lexicographer's leads, generated from the current indexes: families not consolidated, special
    cases, unused hypotheses, imports nothing refers to, statements Mathlib may have; or names that differ or carry a
    label, and comments that name what no declaration has. They arrive by themselves with your first call. Ask here for a new `scope` (declarations,
    namespaces, modules, files or developments), or again for the same one: you get only what you have not been given.
    kind lists one kind in full. A lead is something to read, never a finding, and nothing is owed on it."""
    p = me(); C.require(p, "inspect")
    LE.check_scope(scope)
    return await asyncio.to_thread(LE.give, R.canonical(commission), participant_id, scope, kind, max(0, offset))


@mcp.tool(annotations=RO)
async def residual_questions(commission: str, participant_id: str = "lead", key: str | None = None, report: bool = False) -> dict:
    """What comparisons of the mathematics could not settle: is this the successor of that, can these two be proved
    equivalent, why does this no longer compile. Without `key`: those unsettled in this commission's view, each with
    the specialist it asks for. With `key`: one with its evidence, and how to issue and brief that specialist. Nothing
    is owed on a question, and one that was sent or answered is not sent again until its evidence changes.
    report=true: what was settled mechanically and what needed a specialist, and how they answered, with the whole
    corpus against the last adopted edition. An engineering commission also sees the questions of main, of an edition and of a toolchain."""
    C.require(me(), "inspect")
    com = R.canonical(commission)
    if report:
        return await asyncio.to_thread(Q.report, com)
    if key:
        await asyncio.to_thread(Q.absorb)
        return await asyncio.to_thread(Q.packet, key, com)
    return await asyncio.to_thread(Q.listed, com)


@mcp.tool()
async def question_answer(commission: str, participant_id: str, key: str, response: str, disposition: str,
                          refer: str | None = None) -> dict:
    """Answer a residual question you were sent for, before you finish and whether or not it is settled. key: Q-….
    response: "deterministic remedy" (an operation settles it), "judgment-dependent" (it took a mathematical judgment),
    "premise disputed" (what it rests on is not so) or "question reframed" (another question was the right one).
    disposition: settled, inapplicable, or open when it is not settled. refer: another specialist (lexicographer,
    formalizer, critic, architect, migration-assistant) when the question is not yours. Only the participant issued
    for the question answers it."""
    b = await bound(commission, participant_id, "question_answer")
    return await asyncio.to_thread(Q.answer, b["commission"], b["participant_id"], key, response, disposition, refer)


@mcp.tool()
async def commission_stop(commission: str, request_id: str | None = None) -> dict:
    """Stop a commission: the ordinary end of one, when its lead finishes or its session ends. A lead stops its own;
    a later lead or an engineering session stops a finished one it finds left open. Specialists already running finish
    their work, but once queued and running jobs finish another commission can claim the workspace immediately.
    Publish work that specialists will still need before stopping. One already stopped stays as it is; a closed one is not stopped."""
    return await R.call(me(), "/commission/state", {"commission": commission, "state": "stopped",
                                                     "request_id": request_id}, write=True)


@mcp.tool()
async def commission_close(commission: str, reopen: bool = False, text: str | None = None, request_id: str | None = None,
                           participant_id: str | None = None) -> dict:
    """Close a commission: afterwards nothing more can be written under it. Exceptional; the ordinary end is
    commission_stop. reopen=true reopens a closed (or stopped) one and answers with its `brief`; it takes participant_id
    `owner`, or a commissioning connection, as commission_amend does, and one the Owner's own connection closed is
    reopened only over that. text: a brief, needed only to reopen one whose brief the server does not hold (the refusal
    says so)."""
    return await R.call(me(), "/commission/state", {"commission": commission, "state": "open" if reopen else "closed",
                                                    "text": text, "participant_id": participant_id,
                                                    "request_id": request_id}, write=True)


async def session_brief(commission: str) -> dict:
    """REST only (the session hook): what a session of this commission is told when it starts or publishes. Its
    unsettled questions and the first one's packet and, for an engineering session, the open commissions that have made
    no call for a day."""
    C.require(me(), "inspect")
    com = R.canonical(commission)
    out = {}
    if asked := await Q.beside(com):
        out["questions"] = asked
        if first := next((k for k in [Q.KEY.search(x) for x in asked.get("questions") or ()] if k), None):
            if asked["awaiting_a_specialist"]:
                out["packet"] = await asyncio.to_thread(Q.packet, first.group(0), com)
    if com.startswith("CE-"):
        listed = (await R.call(me(), "/commission/list", {}))["open"]
        live = await asyncio.to_thread(U.last_calls)
        quiet = [c["id"] for c in listed if c["id"] != com and c["id"] not in live and not c["id"].startswith("CT-")]
        if quiet:
            out["quiet"] = {"count": len(quiet), "commissions": quiet[-12:]}
    return out


# ---------------------------------------------------------------- CascadeLibrary (library.py; its own service)

LIBRARY_REST = L.register(mcp, me, RO)


# ---------------------------------------------------------------- CascadeLessons (lessons.py; its own service)

LESSONS_REST = LS.register(mcp, me, RO)
ATLAS_REST = AT.register(mcp, me, RO)

# The Cascade Ops connector (/ops/mcp): the ops tools alone, for a connector of its own whose OAuth grant is ops-only
# (oauth.OPS_RESOURCE). Research connections never list them.
ops_mcp = RecordedMCP("cascade-ops", instructions=(
    "Cascade server operations. ops_status and ops_deploy_log before anything else (other agents deploy too), "
    "ops_land to check a change and put it on main, ops_deploy_plan for what a commit needs, ops_deploy for a commit on main (e2e follows), ops_e2e, ops_health, "
    "ops_backup_drill, ops_native_check, and ops_release for a release checked from its sources. ops_diagnose reads a service's log and ops_restart restarts it; ops_branches and ops_disk "
    "show what can be cleared and give a plan for the deletion; ops_recover goes back to the last release that passed its "
    "checks; ops_commission_delete removes a commission opened by mistake. Each tool needs "
    "a capability that the Owner grants to this connection: ops_access shows yours, and when a call is refused "
    "ops_access_request gives a link for the Owner to approve on a phone. If a tool named here is not in your list, "
    "ops_capabilities says how to refresh it. Research tools are on the Cascade Lab connector."), version="1.0.0")
OPS_REST = OPS.register(ops_mcp, me, RO)
RELEASE_REST = RL.register(mcp, me, RO, R.bind)


# ---------------------------------------------------------------- the request-id rule, on every tool that takes one

REQUEST_ID_PARAMS = {"request_id", "batch", "batch_or_request_id", "evidence"}


def document_request_ids(server):
    """Append C.REQUEST_ID_RULE to every tool with a request-id parameter, so no tool (present or future) lacks it."""
    for t in server._tool_manager.list_tools():
        props = (t.parameters or {}).get("properties", {})
        if REQUEST_ID_PARAMS & set(props) and C.REQUEST_ID_RULE not in (t.description or ""):
            t.description = (t.description or "").rstrip() + "\n" + C.REQUEST_ID_RULE
    return server


document_request_ids(mcp)


def document_receipts(server):
    """Append checks.RULE to every tool that takes a check_id. lean_check says it in its own words, with what is its alone."""
    for t in server._tool_manager.list_tools():
        if "check_id" in (t.parameters or {}).get("properties", {}) and "`check_id`" not in (t.description or "") and t.name != "lean_check":
            t.description = (t.description or "").rstrip() + "\n" + checks.RULE


document_receipts(mcp)

# Commission parameters: stated once per tool, by class, with the Owner's informal-work rule.
COMMISSION_OPTIONAL = {"workspace_create", "file_write", "file_edit", "workspace_sync", "workspace_retire", "bank_open", "bank_find", "bank_casebook", "bank_survey",
                       "bank_note", "bank_add", "bank_flag", "bank_applications", "library_register"}
COMMISSION_REQUIRED = {"workspace_publish", "bank_draw", "bank_seal", "bank_answers", "bank_unseal", "bank_amend",
                       "bank_close", "bank_retire", "bank_apply"}
COMMISSION_RULES = {
    "optional": ("Commission: optional. Informal work (a conversation, exploration) leaves `commission` and "
                 "`participant_id` out and is recorded under your connection; a workspace made that way opens only by the name "
                 "and key workspace_create returned. Inside a commission give both (`lead` or the id the lead issued you)."),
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
    "status": (op_status, False), "lab_usage": (op_usage, False),
    "ws_create": (op_ws_create, True), "ws_list": (lambda commission=None: (me(), C.list_ws_page(commission, limit=C.WS_LIST_MAX, full=True)["workspaces"])[1], False),
    "workspace_list": (lambda **k: (me(), C.list_ws_page(**{x: v for x, v in k.items() if x != "participant_id"}))[1], False),
    "workspace_status": (workspace_status, False),
    "ws_retire": (op_ws_retire, True),
    "file_read": (lambda workspace, path: (C.require(me(), "lean"), {"content": C.read_file(workspace, path)})[1], False),
    "file_write": (op_file_write, True), "file_edit": (op_file_edit, True),
    "file_list": (lambda workspace, path="": (C.require(me(), "lean"), C.list_dir(workspace, path))[1], False),
    "lean_check": (op_lean_check, True), "lean_verify": (op_lean_verify, True), "lean_snippet": (op_lean_snippet, True), "lab": (op_lab, True),
    "python": (op_python, True), "lake": (op_lake, True), "beam": (op_beam, True), "beam_tools": (op_beam_tools, True),
    "decl_lookup": (lambda query, build=None, limit=20: (C.require(me(), "inspect"), I.search_theorems(query, build, None, limit))[1], False),
    "publish": (op_publish, True), "sync": (op_sync, True),
    "job_cancel": (op_job_cancel, True),
    "bank_draw": (op_bank_draw, True), "bank_status": (op_bank_status, True), "bank_close": (op_bank_close, True),
    "search_theorems": (search_theorems, True),
    "existing": (existing, True),
    "opening_leads": (opening_leads, True), "residual_questions": (residual_questions, True), "landscape": (landscape, True), "development": (development, True),
    "first_reading": (first_reading, True), "review_declaration": (review_declaration, True),
    "sweep_candidates": (sweep_candidates, False),
    "inspect_experimental": (inspect_experimental, True),
    "inspect_definition": (inspect_definition, True),
    "compare_unfolded": (compare_unfolded, True),
    "find_related_mathlib_results": (find_related_mathlib_results, True),
    "trace_dependencies": (trace_dependencies, True),
    "compare_versions": (lambda module_or_path, sources=None: (C.require(me(), "inspect"), I.compare_versions(module_or_path, sources))[1], False),
    "source_read": (source_read, False),
    "source_list": (lambda path="", release=None, source=None: (C.require(me(), "source"), I.source_list(path, release, source))[1], False),
    "retrieve_draw": (retrieve_draw, True),
    "provenance": (op_provenance, True),
    "bank_add": (op_bank_add, True), "bank_open": (op_bank_open, True), "bank_note": (op_bank_note, True),
    "bank_flag": (op_bank_flag, True), "bank_retire": (op_bank_retire, True), "bank_exposure": (op_bank_exposure, True),
    "bank_find": (op_bank_find, True), "bank_seal": (op_bank_seal, True), "bank_answers": (op_bank_answers, True),
    "bank_apply": (op_bank_apply, True), "bank_applications": (op_bank_applications, True),
    "bank_unseal": (op_bank_unseal, True), "bank_amend": (op_bank_amend, True),
    "bank_catalogue": (op_bank_catalogue, True), "bank_casebook": (op_bank_casebook, True),
    "bank_survey": (op_bank_survey, True),
    "commission_open": (commission_open, True), "commission_amend": (commission_amend, True), "commission_status": (commission_status, True),
    "participant_issue": (participant_issue, True), "session_brief": (session_brief, False), "migrate": (migrate, True),
    "question_answer": (question_answer, True), "commission_stop": (commission_stop, True), "commission_close": (commission_close, True),
}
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
        _set_call(name, args)
        await PR.gate(name, args, PRINCIPAL.get())
        call = dict(args)
        await TR.gate(name, args)
        await RV.gate(name, args)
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
    `cascade-ops alerts --write` last recorded it every 30 minutes. 200 while there is nothing, 503 while there is something,
    so that any monitor outside this server can watch it. Holds no secrets."""
    try:
        d = json.loads(ALERTS_FILE.read_text())
    except (OSError, ValueError) as e:
        return JSONResponse({"ok": False, "error": f"no alert snapshot: {type(e).__name__}"}, 503)
    age = time.time() - ALERTS_FILE.stat().st_mtime
    if age > 2 * 3600:
        d.setdefault("alerts", []).append({"key": "alerts-stale", "title": "the server's alert check has not run "
                                           "for over 2 hours", "detail": f"snapshot {int(age)} s old"})
    return JSONResponse({"ok": not d.get("alerts"), **d}, 503 if d.get("alerts") else 200)


async def _left(receive):
    """Whether the client of this request has gone: its next message is a disconnect, and there is one already."""
    try:
        return (await asyncio.wait_for(receive(), 0.01))["type"] == "http.disconnect"
    except asyncio.TimeoutError:
        return False


class Auth:
    """Bearer-token gate for everything but the public routes and the Owner's pages, which have a session of their own
    (access.py) and never by a token; sets the request's principal."""

    def __init__(self, app):
        self.app = app

    async def __call__(self, scope, receive, send):
        if scope["type"] != "http" or scope["path"] in ("/atlas", "/status/alerts", "/status/cited", *AX.PUBLIC_PATHS, *LN.PUBLIC_PATHS) or \
                scope["path"].startswith(O.PUBLIC_PREFIXES + (LS.PUBLIC_PREFIX, AT.PUBLIC_PREFIX)):
            return await self.app(scope, receive, send)
        hdr = dict(scope["headers"]).get(b"authorization", b"").decode()
        p = C.authenticate(hdr)
        if p is None:
            r = JSONResponse({"ok": False, "error": "authentication required"}, 401,
                             headers={"WWW-Authenticate": O.www_authenticate("invalid_token" if hdr else None,
                                                                             path=scope["path"])})
            return await r(scope, receive, send)
        tok, sent = PRINCIPAL.set(p), []
        checks.ON_SENT.set(sent)

        async def answer(message):
            """An outcome counts as collected once it has gone to a client that is still there. uvicorn says nothing when it
            sends to one that has left, and the MCP transport runs the call to its end for nobody."""
            here = message["type"] != "http.response.body" or message.get("more_body") or not sent or not await _left(receive)
            await send(message)
            if here and message["type"] == "http.response.body" and not message.get("more_body"):
                for collected in sent:
                    collected()
        try:
            return await self.app(scope, receive, answer)
        finally:
            PRINCIPAL.reset(tok)


hosts = ["127.0.0.1:*", "localhost:*"] + ([HOSTNAME, f"{HOSTNAME}:*"] if HOSTNAME else [])
_security = TransportSecuritySettings(enable_dns_rebinding_protection=True, allowed_hosts=hosts, allowed_origins=[])
mcp_app = mcp.streamable_http_app(streamable_http_path="/mcp", stateless_http=True, json_response=True,
                                  transport_security=_security)

ops_app = ops_mcp.streamable_http_app(streamable_http_path="/mcp", stateless_http=True, json_response=True,
                                      transport_security=_security)


async def _probe_sweeper():
    """Mode B probes retire after 14 days unused: checked at start and every six hours."""
    while True:
        try:
            await asyncio.to_thread(RL.retire_idle_probes)
        except Exception as e:  # noqa: BLE001 — the sweep must never take the gateway down
            print(f"probe idle retirement: {e}", flush=True)
        await asyncio.sleep(6 * 3600)


async def _watch_edition(every=60):
    """Load each newly served corpus edition and sweep it, off the event loop, so that no search waits for it."""
    seen = None
    while True:
        try:
            key = ED.key()
            if key and key != seen:
                await asyncio.to_thread(I.warm_population)
                await asyncio.to_thread(W.index)
                print(f"corpus edition {key} loaded; sweep: {(await CA.run_sweep())['run']}", flush=True)
                seen = key
        except Exception as e:  # noqa: BLE001 — the watcher must never take the gateway down; it tries again
            print(f"corpus edition not loaded: {type(e).__name__}: {e}", flush=True)
        await asyncio.sleep(every)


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
    except Exception as e:  # noqa: BLE001 — the sweep reruns with the next edition
        print(f"structural sweep skipped: {type(e).__name__}: {e}", flush=True)


@contextlib.asynccontextmanager
async def _lifespan(app):
    C.ADMISSION.start_publishing()   # only the serving gateway writes jobs-active.json (never cascade-admin or tests)
    sweeper = asyncio.create_task(_probe_sweeper())
    warming = asyncio.create_task(_warm_shapes())
    holds = asyncio.create_task(C.ADMISSION.watch())   # acknowledges admission holds even while idle
    owed = asyncio.create_task(asyncio.to_thread(C.cut_all_owed))      # cuts of workspaces that were at work (core.cut)
    edition = asyncio.create_task(_watch_edition())    # the corpus edition the refresh job serves (edition.py)
    try:
        async with mcp_app.router.lifespan_context(app), ops_app.router.lifespan_context(app):
            yield
    finally:
        sweeper.cancel(); warming.cancel(); holds.cancel(); edition.cancel(); owed.cancel()

inner = Starlette(routes=[Route("/healthz", healthz), Route("/status/alerts", status_alerts), Route("/status/cited", CI.route, methods=["POST"]), *O.ROUTES, *AX.ROUTES, *LN.ROUTES, *LS.ROUTES, *AT.ROUTES, Route("/api/v1/{op}", rest, methods=["GET", "POST"]),
                          Mount("/ops", app=ops_app), Mount("/", app=mcp_app)], lifespan=_lifespan)
app = Auth(inner)
