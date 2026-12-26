"""Server operations over the gateway (handoff item 0a): deploy, e2e, health, the deploy log and the
backup restore drill, so no
one needs the Owner's Mac to run the server. SSH stays for break-glass and recovery.

Permission `ops`: never grantable through OAuth's consent page. It comes only from cascade-admin, either a static
token (`cascade-admin token create NAME ops`) or a one-time connect code that adds it to an OAuth connection
(`cascade-admin connect-code --ops`). Admin tokens include it.

ops_connect_code is the exception: the gateway owns its OAuth state, so it issues the code itself (never an owner
code). Every other operation goes through /usr/local/sbin/cascade-ops (root, through sudo), which validates its arguments and
adds no power beyond cascade-admin and apply.sh: deploys keep apply.sh's rules (merged commits only, one deployer,
never dropping the live commit, every attempt logged), and --unmerged/--rollback are not reachable from here.
"""
from __future__ import annotations

import asyncio, json, os

from . import core as C

SCOPE = "ops"
OPS_CMD = os.environ.get("CASCADE_OPS_CMD", "sudo -n /usr/local/sbin/cascade-ops").split()


async def _ops(*args, timeout=1300) -> dict:
    proc = await asyncio.create_subprocess_exec(*OPS_CMD, *args, stdout=asyncio.subprocess.PIPE,
                                                stderr=asyncio.subprocess.PIPE)
    try:
        out, err = await asyncio.wait_for(proc.communicate(), timeout)
    except asyncio.TimeoutError:
        proc.kill()
        raise C.GatewayError(f"ops {args[0]}: no answer within {timeout} s")
    text = (out or err).decode(errors="replace").strip().splitlines()
    try:
        res = json.loads(text[-1]) if text else {}
    except json.JSONDecodeError:
        raise C.GatewayError(f"ops {args[0]}: unreadable answer: {text[-1][:300] if text else ''}")
    if res.get("ok") is False and "error" in res:
        raise C.GatewayError(f"ops {args[0]}: {res['error']}")
    return res


def _by(p: C.Principal) -> str:
    return p.name[:64]


def _step_args(steps: list[str] | None) -> list[str]:
    # No positional arguments selects the full run. REST also reaches here without MCP validation.
    if steps is None:
        return []
    if not isinstance(steps, list) or not steps:
        raise C.GatewayError("steps must be a non-empty list; omit steps only for a full run")
    if any(not isinstance(s, str) or not s or s.startswith("-") for s in steps):
        raise C.GatewayError("steps must contain step names or numbers, never command options")
    return steps


def register(mcp, me, RO):
    """Add the ops tools to the gateway's MCP server; returns the REST operations."""

    async def op_health():
        C.require(me(), SCOPE); return await _ops("health", timeout=150)

    async def op_deploy_log(lines: int = 20):
        C.require(me(), SCOPE); return await _ops("deploy-log", str(int(lines)), timeout=90)

    async def op_deploy(commit: str, steps: list[str] | None = None, then_e2e: bool = True, when_idle: bool = False,
                        plan: str | None = None):
        p = me(); C.require(p, SCOPE)
        if plan is not None and (not isinstance(plan, str) or not plan or plan.startswith("-")):
            raise C.GatewayError("plan: the digest ops_deploy_plan gave; omit it to deploy without a plan")
        return await _ops("deploy", _by(p), commit, *([] if then_e2e else ["--no-e2e"]),
                          *(["--when-idle"] if when_idle else []), *(["--plan", plan] if plan else []),
                          *_step_args(steps), timeout=90)

    async def op_deploy_plan(commit: str | None = None):
        C.require(me(), SCOPE)
        if commit is not None and (not isinstance(commit, str) or not commit or commit.startswith("-")):
            raise C.GatewayError("commit: a commit id; omit it for the head of main")
        return await _ops("deploy-plan", *([commit] if commit else []), timeout=120)

    async def op_e2e(steps: list[str] | None = None):
        p = me(); C.require(p, SCOPE)
        return await _ops("e2e", _by(p), *_step_args(steps), timeout=90)

    async def op_status(op: str | None = None):
        C.require(me(), SCOPE); return await _ops("status", *([op] if op else []), timeout=60)

    async def op_backup_drill():
        p = me(); C.require(p, SCOPE); return await _ops("backup-drill", _by(p), timeout=90)

    async def op_connect_code(minutes: int = 15, ops: bool = False, note: str = "", release: bool = False):
        p = me(); C.require(p, SCOPE)
        from . import oauth as O
        if not isinstance(minutes, int) or not 1 <= minutes <= 30:
            raise C.GatewayError("minutes: 1 to 30")
        note = f"issued over ops_connect_code by {_by(p)}" + (f": {note.strip()[:120]}" if note and note.strip() else "")
        code = O.new_connect_code(minutes, note=note, ops=bool(ops), release=bool(release))  # never an owner code
        return {"code": code, "expires_in_minutes": minutes, "ops": bool(ops), "release": bool(release),
                "single_use": True, "note": note,
                "use": "paste it into the approval page when connecting Claude or ChatGPT to https://api.cascadelab.dev/mcp;"
                       " a claude.ai reconnect replaces that account's grant, so ask for ops=true (release=true) if the"
                       " connection had ops (release)."
                       " The Cascade Ops connector (https://api.cascadelab.dev/ops/mcp) takes only an ops=true code"}

    @mcp.tool()
    async def ops_connect_code(minutes: int = 15, ops: bool = False, note: str = "", release: bool = False) -> dict:
        """A one-time code to approve a Claude or ChatGPT connection (ops), so connecting needs no SSH. Valid 1–30
        minutes (default 15), single use. ops=true makes the approved connection carry `ops` too (a claude.ai reconnect
        replaces the account's grant, so reconnect a connection that had ops with an ops code). release=true adds
        `release`, publishing candidate/* and port/* branches to Cascade: only for connections that publish (the
        Owner's and the migration assistant's). Never an owner code:
        those stay `cascade-admin connect-code --owner` on the server. The code is a credential until used or expired:
        hand it only to the person approving the connection."""
        return await op_connect_code(minutes, ops, note, release)

    async def op_native_check(build: str, include_nanoda: bool = False, again: bool = False):
        p = me(); C.require(p, SCOPE)
        return await _ops("native-check", _by(p), build, *(["--include-nanoda"] if include_nanoda else []),
                          *(["--again"] if again else []), timeout=90)

    @mcp.tool()
    async def ops_native_check(build: str, include_nanoda: bool = False, again: bool = False) -> dict:
        """The per-kernel native check of a registered, verified foundation build (ops), e.g. "1.0.1+lean4.36.0":
        export the build once (as `lake check` does), then run each kernel Lean bundles alone on that export, in its own
        capped unit: `lake check --from-export` (Lean's kernel and the axiom audit), con-leche and con-ron (the formally
        verified kernels), Lean paranoid, lean4lean. nanoda needs more than 33 GiB and is skipped unless asked for (on
        this host it would be OOM-killed). Hours; one at a time; returns an operation id at once. ops_status gives the
        per-kernel result (`native_check`: verdict line, time, memory and swap peaks per kernel, export digest).
        Adoption evidence, never an adoption; a kernel is accepted only with its verdict line. When a recorded check of
        the same build id by the same tools passed, it is named (`reused`) and nothing starts; again=true runs it anew."""
        return await op_native_check(build, include_nanoda, again)

    @mcp.tool(annotations=RO)
    async def ops_scheduler_status() -> dict:
        """Read the Scheduler release SHA, pending upgrade and delivery key readiness (ops)."""
        C.require(me(), SCOPE)
        return await _ops("scheduler-status", timeout=30)

    @mcp.tool()
    async def ops_scheduler_deploy(commit: str) -> dict:
        """Upgrade scheduler.cascadelab.dev to the full Scheduler integration tip SHA (ops).
        Follow ops_status(op), confirm ops_scheduler_status(), then verify Admin and Wizard."""
        p = me()
        C.require(p, SCOPE)
        return await _ops("scheduler-deploy", _by(p), commit, timeout=90)

    @mcp.tool(annotations=RO)
    async def ops_health() -> dict:
        """Server health (ops): services, disk, memory, load, foundation builds, bank head and commission registry, as
        `cascade-admin health` reports them; any cascade unit in the failed state; and the backup and restore-drill
        units' last result, end time and journal tail (to diagnose a failed scheduled run without SSH)."""
        return await op_health()

    @mcp.tool(annotations=RO)
    async def ops_deploy_log(lines: int = 20) -> dict:
        """The deploy log (ops): every apply.sh attempt, refusals included: time, who, commit, previous commit,
        steps and result. Read it before deploying or running e2e: other agents deploy too."""
        return await op_deploy_log(lines)

    @mcp.tool(annotations=RO)
    async def ops_deploy_plan(commit: str | None = None) -> dict:
        """What deploying a commit needs (ops); omit `commit` for the head of main. Changes nothing. For each step:
        `needed` (an input changed since that step last ran, that run failed, or an installed file is not the commit's),
        `current`, or `unverified` (the log does not say, with what is known). `steps`: those needed, in the order to
        run them; `restarts`: those that restart services; `decide`: what a plan cannot settle; `refusals`: apply.sh's
        rules this commit breaks now; `e2e_of_deployed`: the last full e2e recorded against the deployed commit. With
        main's head it also shows how the server differs from main. `plan` is a digest of all of it: pass it to
        ops_deploy, which refuses it once anything it rests on has changed. A plan is a finding, not a permission."""
        return await op_deploy_plan(commit)

    @mcp.tool()
    async def ops_deploy(commit: str, steps: list[str] | None = None, then_e2e: bool = True,
                         when_idle: bool = False, plan: str | None = None) -> dict:
        """Deploy a commit merged to main (ops), through apply.sh and its rules: merged commits only, one deployer
        at a time, never dropping the live commit, each apply.sh attempt logged under your connection's name.
        `steps`: deploy step numbers (e.g. ["60", "65"]); omit or pass null only to run every step from 20 on. An
        empty list is refused. The deploy guard refuses while another deploy or e2e runs, and refuses steps that
        restart services (60 65 67, or all) while research jobs run or wait; when_idle=true waits for them in
        the deploy's own unit (up to 2 hours, then records `deferred` and deploys nothing). Interrupting research is
        break-glass over SSH, never this tool. Runs in its own unit and returns an operation id at once. E2e follows
        by default (then_e2e=false only for a deploy you will test some other way). Follow with ops_status.
        `plan`: the digest from ops_deploy_plan for this commit. The plan is made again now, and again when a wait for
        research ends, and refused if it is no longer the same. Then omit `steps` to run the plan's own; where the plan
        has something to `decide`, settle it and name the steps."""
        return await op_deploy(commit, steps, then_e2e, when_idle, plan)

    @mcp.tool()
    async def ops_e2e(steps: list[str] | None = None) -> dict:
        """Run the server's end-to-end test (ops), about 12 minutes, in its own unit; returns an operation id at once.
        It holds the deploy lock, so it never runs beside a deploy; it never draws genuine bank families. Omit steps
        or pass null for the default suite. An empty list is refused. Selectable steps: auth commission ws check
        snippet probe beam lab decl deps bank release concurrency queue cleanup."""
        return await op_e2e(steps)

    @mcp.tool(annotations=RO)
    async def ops_status(op: str | None = None) -> dict:
        """One deploy or e2e operation (ops): state, exit codes, e2e pass/fail counts and the log's tail; without
        `op`, the last 20 operations."""
        return await op_status(op)

    @mcp.tool()
    async def ops_backup_drill() -> dict:
        """The backup restore drill (ops): decrypt the newest archive of every kind and check it the way a restore
        would use it (bank snapshot restored into a scratch copy, research bundle cloned, library unpacked, lessons
        store integrity-checked, lab archives read), compare the off-server copy with the local one, check each
        archive's age, and that archives are also sealed to the Owner's recovery key. Touches no service. Runs in its
        own unit and returns an operation id at once; ops_status gives the result (`drill`). Also monthly by timer;
        ops_health shows the last result."""
        return await op_backup_drill()

    return {"ops_scheduler_status": (ops_scheduler_status, True),
            "ops_scheduler_deploy": (ops_scheduler_deploy, True),
            "ops_connect_code": (lambda **k: op_connect_code(**k), True),
            "ops_native_check": (lambda **k: op_native_check(**k), True),
            "ops_backup_drill": (lambda: op_backup_drill(), True), "ops_health": (lambda: op_health(), True), "ops_deploy_log": (lambda **k: op_deploy_log(**k), True),
            "ops_deploy_plan": (lambda **k: op_deploy_plan(**k), True),
            "ops_deploy": (lambda **k: op_deploy(**k), True), "ops_e2e": (lambda **k: op_e2e(**k), True),
            "ops_status": (lambda **k: op_status(**k), True)}
