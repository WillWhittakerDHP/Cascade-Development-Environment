"""Server operations over the gateway (handoff item 0a): deploy, e2e, health, the deploy log and the
backup restore drill, so no
one needs the Owner's Mac to run the server. SSH stays for break-glass and recovery.

These tools are on the Cascade Ops connector (/ops/mcp) and on REST. The `ops` scope reaches them; what a connection may
do with them is granted to it capability by capability, by the Owner (access.py), and every tool asks for its own:
NEEDS says which. ops_access and ops_access_request need only the scope: they show, ask and give up, and grant nothing.

Every operation goes through /usr/local/sbin/cascade-ops (root, through sudo), which validates its arguments and
adds no power beyond cascade-admin and apply.sh: deploys keep apply.sh's rules (merged commits only, one deployer,
never dropping the live commit, every attempt logged). --unmerged is not reachable from here, and going back is, only to the
last release that passed its checks.
"""
from __future__ import annotations

import asyncio, json, os, re

from . import access as AX, core as C

NEEDS = {   # tool: the capability it asks for, for ops_capabilities (None: only an ops connection)
    "ops_access": None, "ops_access_request": None, "ops_backup_drill": "check", "ops_capabilities": "read", "ops_deploy": "deploy", "ops_commission_delete": "commissions",
    "ops_branches": "read", "ops_branches_delete": "branches", "ops_diagnose": "read", "ops_restart": "services", "ops_disk": "read",
    "ops_disk_cleanup": "services", "ops_recover": "recover", "ops_land": "land", "ops_setup": "read", "ops_github": "github",
    "ops_deploy_log": "read", "ops_deploy_plan": "read", "ops_e2e": "check", "ops_health": "read", "ops_native_check": "check", "ops_release": "check", "ops_scheduler_deploy": "deploy",
    "ops_scheduler_status": "read", "ops_status": "read"}
OPS_CMD = os.environ.get("CASCADE_OPS_CMD", "sudo -n /usr/local/sbin/cascade-ops").split()


async def _ops(*args, timeout=1300, input=None) -> dict:
    proc = await asyncio.create_subprocess_exec(*OPS_CMD, *args, stdout=asyncio.subprocess.PIPE, stdin=asyncio.subprocess.PIPE,
                                                stderr=asyncio.subprocess.PIPE)
    try:
        out, err = await asyncio.wait_for(proc.communicate((input or "").encode()), timeout)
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
    return AX.actor(p)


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
    """Add the ops tools to the Cascade Ops server; returns the REST operations."""

    async def op_health():
        AX.require(me(), "read"); return await _ops("health", timeout=150)

    async def op_deploy_log(lines: int = 20):
        AX.require(me(), "read"); return await _ops("deploy-log", str(int(lines)), timeout=90)

    async def op_deploy(commit: str, steps: list[str] | None = None, then_e2e: bool = True, when_idle: bool = False,
                        plan: str | None = None):
        p = me(); AX.require(p, "deploy", "cascade")
        if plan is not None and (not isinstance(plan, str) or not plan or plan.startswith("-")):
            raise C.GatewayError("plan: the digest ops_deploy_plan gave; omit it to deploy without a plan")
        return await _ops("deploy", _by(p), commit, *([] if then_e2e else ["--no-e2e"]),
                          *(["--when-idle"] if when_idle else []), *(["--plan", plan] if plan else []),
                          *_step_args(steps), timeout=90)

    async def op_deploy_plan(commit: str | None = None):
        AX.require(me(), "read")
        if commit is not None and (not isinstance(commit, str) or not commit or commit.startswith("-")):
            raise C.GatewayError("commit: a commit id; omit it for the head of main")
        return await _ops("deploy-plan", *([commit] if commit else []), timeout=120)

    async def op_e2e(steps: list[str] | None = None):
        p = me(); AX.require(p, "check")
        return await _ops("e2e", _by(p), *_step_args(steps), timeout=90)

    async def op_status(op: str | None = None):
        AX.require(me(), "read"); return await _ops("status", *([op] if op else []), timeout=60)

    async def op_backup_drill():
        p = me(); AX.require(p, "check"); return await _ops("backup-drill", _by(p), timeout=90)

    async def op_native_check(build: str, include_nanoda: bool = False, again: bool = False):
        p = me(); AX.require(p, "check")
        return await _ops("native-check", _by(p), build, *(["--include-nanoda"] if include_nanoda else []),
                          *(["--again"] if again else []), timeout=90)

    @mcp.tool()
    async def ops_native_check(build: str, include_nanoda: bool = False, again: bool = False) -> dict:
        """The per-kernel native check of a registered, verified foundation build (check), e.g. "1.0.1+lean4.36.0":
        export the build once (as `lake check` does), then run each kernel Lean bundles alone on that export, in its own
        capped unit: `lake check --from-export` (Lean's kernel and the axiom audit), con-leche and con-ron (the formally
        verified kernels), Lean paranoid, lean4lean. nanoda needs more than 33 GiB and is skipped unless asked for (on
        this host it would be OOM-killed). Hours; one at a time; returns an operation id at once. ops_status gives the
        per-kernel result (`native_check`: verdict line, time, memory and swap peaks per kernel, export digest).
        Adoption evidence, never an adoption; a kernel is accepted only with its verdict line. When a recorded check of
        the same build id by the same tools passed, it is named (`reused`) and nothing starts; again=true runs it anew."""
        return await op_native_check(build, include_nanoda, again)

    @mcp.tool()
    async def ops_release(what: str, of: str, commit: str | None = None) -> dict:
        """Check or pack a Cascade release on this server, from its sources (check; publish needs land:server). what:
        "kernels": of is a branch, tag or commit of the Cascade repository, e.g. "v1.0.1". It is compiled and exported once,
        and every kernel Lean bundles then runs alone on that export (nanoda, which needs over 33 GiB, is skipped).
        "foundation": of is a registered foundation, e.g. "1.0.1". The release tier: compiled anew from official sources,
        kernel replay, negative controls, the Laboratory's self-tests and their receipt.
        "bundle": of is a new foundation's id and commit the full commit of this repository that brings sources/ID and
        CascadeRuntime/locks/ID.json. Its runtime bundle is built, checked and pinned; nothing is published.
        "publish": of is the operation id of a finished bundle, which becomes the immutable release cascade-ID-foundation-1.
        Hours, one at a time; returns an operation id at once, and ops_status gives the result (`release`). Evidence for the
        Owner's adoption decision, never an adoption."""
        p = me()
        if what == "publish":
            AX.require(p, "land", "server")
        else:
            AX.require(p, "check")
        if (commit is not None) != (what == "bundle"):
            raise C.GatewayError("commit goes with what=\"bundle\", and only with it")
        given = [word(of, "of"), *([word(commit, "commit")] if commit is not None else [])]
        return await _ops("release", _by(p), word(what, "what"), *given, timeout=90)

    @mcp.tool(annotations=RO)
    async def ops_scheduler_status() -> dict:
        """Read the Scheduler release SHA, pending upgrade and delivery key readiness (read)."""
        AX.require(me(), "read")
        return await _ops("scheduler-status", timeout=30)

    @mcp.tool()
    async def ops_scheduler_deploy(commit: str) -> dict:
        """Upgrade scheduler.cascadelab.dev to the tip of the Scheduler's main, given as its full SHA (deploy: scheduler).
        Follow ops_status(op), confirm ops_scheduler_status(), then verify Admin and Wizard."""
        p = me()
        AX.require(p, "deploy", "scheduler")
        return await _ops("scheduler-deploy", _by(p), commit, timeout=90)

    @mcp.tool(annotations=RO)
    async def ops_health() -> dict:
        """Server health (read): services, disk, memory, load, foundation builds, bank head and commission registry, as
        `cascade-admin health` reports them; any cascade unit in the failed state; and the backup and restore-drill
        units' last result, end time and journal tail (to diagnose a failed scheduled run without SSH)."""
        return await op_health()

    @mcp.tool(annotations=RO)
    async def ops_deploy_log(lines: int = 20) -> dict:
        """The deploy log (read): every apply.sh attempt, refusals included: time, who, commit, previous commit,
        steps and result. Read it before deploying or running e2e: other agents deploy too."""
        return await op_deploy_log(lines)

    @mcp.tool(annotations=RO)
    async def ops_deploy_plan(commit: str | None = None) -> dict:
        """What deploying a commit needs (read); omit `commit` for the head of main. Changes nothing. For each step:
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
        """Deploy a commit merged to main (deploy: cascade), through apply.sh and its rules: merged commits only, one deployer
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
        """Run the server's end-to-end test (check), about 12 minutes, in its own unit; returns an operation id at once.
        It holds the deploy lock, so it never runs beside a deploy; it never draws genuine bank families. Omit steps
        or pass null for the default suite. An empty list is refused. Selectable steps: auth commission ws check
        snippet probe beam lab decl deps bank release concurrency queue cleanup."""
        return await op_e2e(steps)

    @mcp.tool(annotations=RO)
    async def ops_status(op: str | None = None) -> dict:
        """One deploy or e2e operation (read): state, exit codes, e2e pass/fail counts and the log's tail; without
        `op`, the last 20 operations."""
        return await op_status(op)

    @mcp.tool()
    async def ops_backup_drill() -> dict:
        """The backup restore drill (check): decrypt the newest archive of every kind and check it the way a restore
        would use it (bank snapshot restored into a scratch copy, research bundle cloned, library unpacked, lessons
        store integrity-checked, lab archives read), compare the off-server copy with the local one, check each
        archive's age, and that archives are also sealed to the Owner's recovery key. Touches no service. Runs in its
        own unit and returns an operation id at once; ops_status gives the result (`drill`). Also monthly by timer;
        ops_health shows the last result."""
        return await op_backup_drill()

    @mcp.tool()
    async def ops_commission_delete(commission: str, digest: str | None = None) -> dict:
        """Delete a commission opened by mistake, so that it exists nowhere but in the registry's Git history and the
        sealed backups. Without `digest`, a preview that changes nothing: the exact record (number, title, state, when and
        by whom opened, participants), its digest, everything that depends on it, and what would go with it. With that
        digest, the deletion of exactly that record; a record that changed since is refused. Refused while the commission
        is open or its specialists may still be writing, and while anything depends on it (a commission that continues it,
        reviews, first readings, workspaces, publications, questions, jobs, bank and library records): those are listed,
        and never deleted with it. A finished commission is stopped, not deleted. The preview needs `read`; the deletion
        needs `commissions`."""
        from . import deletion
        p = me()
        AX.require(p, "read" if digest is None else "commissions")
        return await deletion.delete(p, commission, digest)

    # ---- access: what this connection may do, asking for more, and whether the client's tool list is current
    @mcp.tool(annotations=RO)
    async def ops_capabilities(my_tools: list[str] | None = None) -> dict:
        """Is your tool list current, and what may you do (read)? Pass my_tools, the Cascade Ops tools your client lists (a tool
        as name(param, ...) compares its parameters too): the answer names what this server offers that you do not see,
        what has gone, and how to refresh Claude or ChatGPT. `needs` gives the capability each tool asks for; `access`
        what this connection holds. A new permission needs no refresh and no reconnection."""
        from .app import tool_list
        p = me()
        AX.require(p, "read")
        out = tool_list(mcp, "Cascade Ops", my_tools)
        return {**out, "needs": {n: NEEDS.get(n) or "an ops connection" for n in out.pop("offered")}, "access": AX.describe(p)}

    @mcp.tool()
    async def ops_access(give_up: list[str] | None = None) -> dict:
        """What this connection may do and until when, what it may not, and what became of its requests. give_up drops
        permissions you hold (e.g. ["deploy:cascade"]); only the Owner can give them back. Nothing here adds one."""
        return AX.own(me(), give_up)

    @mcp.tool()
    async def ops_access_request(capabilities: list[str], reason: str, resources: list[str] | None = None,
                                 hours: float | None = None) -> dict:
        """Ask the Owner for permissions this connection lacks. Returns a link; give it to the Owner, who signs in with
        GitHub on any phone and approves, narrows or denies. Asking grants nothing. capabilities: read, check, land, deploy, recover,
        branches, services, commissions, github. resources, for land, deploy, recover and branches: cascade, scheduler
        (branches also cascade-publication); omit for all of them. hours: how long you need it; omit for no end. reason:
        one sentence the Owner reads. Ask for what the task needs, once; ops_access() shows the answer, and then the
        call that was refused works as it is."""
        return AX.ask(me(), capabilities, resources, hours, reason)

    # ---- housekeeping and going back. A preview only reads and gives a plan; the act takes the plan and its own permission.
    def may(capability, resource=None):
        p = me()
        AX.require(p, capability, resource)
        return _by(p)

    def words(value, what):
        if value is None:
            return []
        if not isinstance(value, list) or any(not isinstance(v, str) or not v or v.startswith("-") for v in value):
            raise C.GatewayError(f"{what}: a list of names")
        return value

    def word(value, what):
        if not isinstance(value, str) or not value or value.startswith("-"):
            raise C.GatewayError(f"{what} is missing or is not a name")
        return value

    async def ops_branches(repository: str, branches: list[str] | None = None) -> dict:
        """Every branch of a repository (cascade, cascade-publication or scheduler) with its tip, age and a verdict with the
        reason (read): `integrated` (main holds everything in it, squashed landings included), `unique work`, `in use` (an
        open pull request, a server workspace, or a push within the last day), `protected` or `release`. Only integrated
        ones can be deleted. When there are any (among `branches`, if given), the answer carries a `plan` for
        ops_branches_delete, good once, for 30 minutes and for this connection. Deletes nothing."""
        by = may("read")
        return await _ops("branches", by, word(repository, "repository"), *words(branches, "branches"), timeout=100)

    async def ops_branches_delete(plan: str) -> dict:
        """Delete the branches an ops_branches plan lists (branches, for that repository). Each is looked at again first: one
        that moved, came into use or holds anything main lacks is left alone and reported, and GitHub deletes a branch only
        at the exact tip shown. The answer names every branch deleted, with its tip, and every one refused, with why."""
        m = re.fullmatch(r"branches-(cascade|cascade-publication|scheduler)-\d{8}T\d{6}Z-[0-9a-f]{8}", word(plan, "plan"))
        if not m:
            raise C.GatewayError("plan: the id an ops_branches preview gave")
        return await _ops("branches-delete", may("branches", m[1]), plan, timeout=100)

    async def ops_diagnose(unit: str | None = None, lines: int = 60) -> dict:
        """The state and latest log lines of one server unit (read), or without `unit` the state of all of them. Credentials
        are taken out. The services that handle cases, Library texts, readers' answers and briefs show only requests, starts
        and the kind and place of an error; `withheld_lines` counts the rest. The Scheduler and Caddy show their state only."""
        may("read")
        return await _ops("diagnose", *([word(unit, "unit"), str(int(lines))] if unit is not None else []), timeout=120)

    async def ops_restart(unit: str) -> dict:
        """Restart one service (services): cascade-gateway, cascade-bank, cascade-research, cascade-library, cascade-lessons
        or dhp-office (the Scheduler). Refused while a deploy, e2e or landing runs, and while a running service's restart
        would interrupt research jobs. Runs in its own unit, so the gateway can restart itself: follow ops_status(op), which
        says whether the service answers again."""
        return await _ops("restart", may("services"), word(unit, "unit"), timeout=120)

    async def ops_disk() -> dict:
        """What takes space on the server and can be deleted safely (read): only files that are made again when needed or
        that belong to nothing, each with why and how it comes back. Workspaces with unpublished work, evidence, backups, the
        bank and the registries are never among them. The answer carries a `plan` for ops_disk_cleanup, good once and for 30
        minutes. Sizing can take minutes: then follow ops_status(op). Deletes nothing."""
        return await _ops("disk", may("read"), timeout=100)

    async def ops_disk_cleanup(plan: str) -> dict:
        """Delete what an ops_disk plan lists (services), each checked again: anything changed since, or no longer safe to
        delete, is left and reported. Refused while a deploy or e2e runs."""
        return await _ops("disk-cleanup", may("services"), word(plan, "plan"), timeout=100)

    async def ops_recover(repository: str, commit: str | None = None, when_idle: bool = False) -> dict:
        """Go back to the last release that passed its checks, or after a failed deploy to the one before it (repository:
        cascade or scheduler). Without `commit` it only says which that is, whether going back is sound and why (read). With
        exactly that commit it goes back (recover).
        Cascade: through apply.sh, whose refusals stay (a release that cannot read this host's records), running the steps
        deployed since, then e2e; research jobs block it unless when_idle. Scheduler: its code only, on the present database,
        and only when no migration lies between; otherwise the answer says how to go forward instead. Follow ops_status(op)."""
        word(repository, "repository")
        if commit is None:
            return await _ops("recover", may("read"), repository, timeout=330)
        return await _ops("recover", may("recover", repository), repository, word(commit, "commit"),
                          *(["--when-idle"] if when_idle else []), timeout=330)

    for look in (ops_branches, ops_diagnose, ops_disk):
        mcp.tool(annotations=RO)(look)
    for act in (ops_branches_delete, ops_restart, ops_disk_cleanup, ops_recover):
        mcp.tool()(act)

    from . import landing
    return {**landing.register(mcp, me, RO, _ops, _by), **{f.__name__: (f, True) for f in (ops_branches, ops_branches_delete, ops_diagnose, ops_restart, ops_disk,
                                               ops_disk_cleanup, ops_recover)},
            "ops_commission_delete": (ops_commission_delete, True),
            "ops_capabilities": (ops_capabilities, True), "ops_access": (ops_access, True), "ops_access_request": (ops_access_request, True),
            "ops_scheduler_status": (ops_scheduler_status, True),
            "ops_scheduler_deploy": (ops_scheduler_deploy, True),
            "ops_native_check": (lambda **k: op_native_check(**k), True), "ops_release": (ops_release, True),
            "ops_backup_drill": (lambda: op_backup_drill(), True), "ops_health": (lambda: op_health(), True), "ops_deploy_log": (lambda **k: op_deploy_log(**k), True),
            "ops_deploy_plan": (lambda **k: op_deploy_plan(**k), True),
            "ops_deploy": (lambda **k: op_deploy(**k), True), "ops_e2e": (lambda **k: op_e2e(**k), True),
            "ops_status": (lambda **k: op_status(**k), True)}
