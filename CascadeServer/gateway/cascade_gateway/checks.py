"""Receipts for computations that can outlast a client's wait: lean_check, lean_verify, lean_snippet, lab, python_script, lake.

An accepted computation gets a check_id at once and waits for an admission slot (core.ADMISSION) instead of being refused: its
reply says `queued` with a position, then `running`, then `complete` with the result. Each call waits up to LONG_POLL seconds
before answering, so a short one completes in the first call. The computation belongs to this gateway, not to the call that
asked for it: a client that goes away cancels nothing, and only job_cancel (or, for the kinds that write nothing, a later call
whose source has changed) stops it.

  Which run a call means. With a check_id: that one, if the connection, commission, participant, workspace and inputs are the
  ones it was made with. Without: the run of the same inputs whose outcome has not been collected, so a retry joins it; if there
  is none, a new one. An outcome is collected when it has been sent to a client that was still there (app.Auth).

  What it read. The files a call names are part of what was asked. A run whose turn comes after one of them changed does not
  start: it would do something else under this receipt. Other source files are read as they are when the run starts, and what
  changed while it waited or ran is named. While a run is going its own output cannot be told from somebody's edit, so for the
  kinds that write in the workspace such a change starts nothing and stops nothing; it is reported.

  How long. An outcome that nobody collected is kept UNCOLLECTED_SECS after the run ended, a collected one RETAIN_SECS after it
  was last read. Past MAX_RETAINED or MAX_BYTES the collected go first. Everything here is in memory: a restarted gateway knows
  no receipt, and what a run wrote in its workspace by then stays there."""
import asyncio
import contextvars
import hashlib
import json
import os
import time
import uuid
from dataclasses import dataclass, field

from . import core as C

# Kept below the client and proxy timeouts (Caddy allows 4 h; MCP clients give up sooner, and the measured figures
# were measured under load); 30-45 s was the candidate range.
LONG_POLL = float(os.environ.get("CASCADE_CHECK_LONG_POLL_SECS", "40"))
RETAIN_SECS = 900
UNCOLLECTED_SECS = 3600
MAX_RETAINED = 256      # outcomes held at once. Not an admission limit: a queued or running one is never dropped.
MAX_BYTES = 64_000_000
SHOWN = 10

# What to call once the answer to this request has been sent to a client that was still there; None outside a request.
ON_SENT: contextvars.ContextVar[list | None] = contextvars.ContextVar("cascade_on_sent", default=None)


@dataclass(frozen=True)
class Kind:
    """How one tool's runs behave. `on_change`: what an identical call without a check_id does when other source files changed
    since the run began. "replace": it writes nothing, so it is stopped and started again. "beside": it never writes source,
    so the change is somebody's edit and a second run is started. "join": it may have written them itself."""
    tool: str
    profile: str
    on_change: str
    sources: tuple = (".lean",)


KINDS = {k.tool: k for k in (
    Kind("lean_check", "elab", "replace"),
    Kind("lean_snippet", "elab", "replace"),
    Kind("lean_verify", "elab", "beside"),
    Kind("lab", "lab", "join", (".py", ".lean", ".toml")),
    Kind("python_script", "python", "join", (".py", ".lean", ".toml")),
    Kind("lake", "lake", "join", (".lean", ".toml", "lake-manifest.json", "lean-toolchain")))}

# Tools that start a job and have no check_id, each with why. checks_test.py reads the code and refuses one that is not here.
OTHERWISE = {
    "evaluate_expression": "suitable, not converted: one #eval line, which writes nothing, so asking again costs only its time",
    "inspect_definition": "a lookup that writes nothing; it starts a job only for a workspace or an unusual build",
    "inspect_experimental": "repeat the call: inspect.poll_experimental keeps the run by its inputs",
    "compare_unfolded": "repeat the call: inspect.poll_compare keeps the run by its inputs",
    "find_related_mathlib_results": "repeat the call: inspect.poll_loogle keeps the run by its inputs",
    "search_theorems": "repeat the call: inspect.poll_loogle and named.py keep the run by its inputs",
    "trace_dependencies": "a lookup that writes nothing; over a workspace or revision, repeat the call: named.py keeps the run",
    "existing": "repeat the call: inspect.poll_workspace keeps the run by its inputs",
    "workspace_sync": "repeat the call: inspect.poll_workspace keeps the run by its inputs",
    "migrate": "repeat the call: inspect.poll_workspace keeps the run by its inputs",
    "release_check": "suitable, not converted: engineering only, and its result is also a file on the server (release.RECEIPTS)",
    "beam": "a warm session, not a job: each call holds a slot only while it computes",
    "beam_tools": "a warm session, not a job",
    "inspect_proof_goals": "a warm session, not a job",
}

RULE = ("Following a run: each call waits up to 40 s. If the reply's `state` is `queued` or `running`, call again with the same "
        "arguments and its `check_id` until it is `complete`; that never starts a second run. If a call timed out before you had "
        "a check_id, repeat it as it was: it joins the run. An outcome is kept an hour, or 15 minutes once you have had it; "
        "without the check_id a call after that starts a new run. job_cancel(job) stops one; a client that goes away does not.")


class Superseded(C.GatewayError):
    """The run did not start: what it was asked to read is no longer there."""


@dataclass
class Source:
    """What a run would read now. `named`: a digest of the files the call names. `rest`: the other source files, by path."""
    named: str | None = None
    rest: dict = field(default_factory=dict)
    shown: dict = field(default_factory=dict)       # path -> sha256 of the named files, for the receipt
    marks: dict = field(default_factory=dict)       # path -> which write of a named file this is

    def __post_init__(self):
        self.digest = hashlib.sha256(json.dumps(sorted(self.rest.items())).encode()).hexdigest() if self.rest else ""


def changed(a, b):
    """The files that differ between two readings, as far as they are shown."""
    x, y = {**a.rest, **a.marks}, {**b.rest, **b.marks}
    paths = sorted(p for p in x.keys() | y.keys() if x.get(p) != y.get(p))
    return paths[:SHOWN] + ([f"and {len(paths) - SHOWN} more"] if len(paths) > SHOWN else [])


@dataclass(eq=False)
class Run:
    id: str
    kind: Kind
    key: tuple
    ticket: C.Ticket
    source: Source
    started_at: str
    task: asyncio.Task | None = None
    last_used: float = 0.0
    calls: int = 0
    collected: bool = False
    stopped: str | None = None          # why it was stopped, when somebody stopped it
    outcome: tuple | None = None        # (True, result) or (False, exception)
    size: int = 0
    notes: dict = field(default_factory=dict)

    @property
    def done(self):
        return self.outcome is not None


class CheckRuns:
    def __init__(self):
        self.runs: dict[str, Run] = {}

    # ---- keeping

    def _prune(self, keep=None):
        now, done = time.monotonic(), []
        for r in list(self.runs.values()):
            if not r.done or r.id == keep:
                continue
            if now - r.last_used > (RETAIN_SECS if r.collected else UNCOLLECTED_SECS):
                del self.runs[r.id]
            else:
                done.append(r)
        done.sort(key=lambda r: (not r.collected, r.last_used))
        held = sum(r.size for r in done)
        while done and (len(done) > MAX_RETAINED or held > MAX_BYTES):
            r = done.pop(0)
            held -= r.size
            if r.collected or len(done) >= MAX_RETAINED:
                del self.runs[r.id]
            else:                      # it ended, and that is still said
                r.outcome, r.size = (False, C.GatewayError(f"{r.ticket.id} finished, and its result was dropped before it was "
                                                           "collected: too many were waiting. What it wrote is in the workspace")), 0

    # ---- running

    async def _execute(self, run, execute, look):
        """One run, start to end, in a task of its own. Never raises: how it ended is its outcome."""
        begun = None

        async def begin():            # core.run_job calls this when the run has its slot, before anything is started
            nonlocal begun
            now = await look()
            if now.named != run.source.named:
                raise Superseded("nothing was run: a file this call names changed while it waited its turn. Call again without "
                                 "check_id to run the files as they are now")
            if moved := changed(run.source, now):
                run.notes["changed_while_queued"] = moved
            begun = run.source = now
        if look is not None:
            run.ticket.begin = begin
        try:
            result = await execute(run.ticket)
            if begun is not None:
                try:
                    now = await look()
                    if moved := changed(begun, now):
                        run.notes["changed_while_running"] = moved
                    if run.kind.on_change == "join":      # its own output is not a later change
                        run.source = Source(begun.named, now.rest, begun.shown, begun.marks)
                except C.GatewayError:           # the workspace has gone since: the run is as good as it was
                    pass
            run.size = len(json.dumps(result, default=str))
            run.outcome = (True, result)
        except asyncio.CancelledError:
            run.outcome = (False, C.GatewayError(run.stopped or "interrupted before it finished; start it again"))
        except C.GatewayError as e:
            run.outcome = (False, type(e)(run.stopped or str(e)))
        except Exception as e:  # noqa: BLE001 — a defect here is an outcome too, and the caller is told
            run.outcome = (False, C.GatewayError(f"{type(e).__name__}: {e}"))
        run.source = _short(run.source)
        run.last_used = time.monotonic()
        self._prune(keep=run.id)

    def _start(self, kind, key, workspace, execute, look, source):
        t = C.ADMISSION.ticket(workspace, kind.profile)
        run = Run(uuid.uuid4().hex, kind, key, t, source, C.now(), last_used=time.monotonic())
        self.runs[run.id] = run
        run.task = asyncio.create_task(self._execute(run, execute, look))

        def ended(_):                 # stopped before its first step, so that nothing above could say it
            if not run.done:
                run.outcome = (False, C.GatewayError(run.stopped or "interrupted before it started; start it again"))
        run.task.add_done_callback(ended)
        return run

    def _stop(self, run, why):
        run.stopped = why
        run.task.cancel()             # its job leaves the queue or is stopped (core.run_job)

    async def cancel(self, job):
        """job_cancel, for a job of a receipt: also one that is still waiting. None when no receipt has it."""
        run = next((r for r in self.runs.values() if r.ticket.id == job and not r.done), None)
        if run is None:
            return None
        if run.ticket.state == "queued":
            self._stop(run, f"{job} was cancelled with job_cancel before it started; nothing was run")
            await asyncio.wait([run.task], timeout=10)
            return {"job": job, "stopped": True, "note": "it was waiting its turn; nothing was run"}
        got = await C.cancel_job(job)
        if got["stopped"]:
            run.notes["stopped"] = "with job_cancel, before it finished"
        return got

    # ---- asking

    def _uncollected(self, kind, key, source):
        """The run this call without a check_id joins, or None. May stop one that this call replaces."""
        for r in reversed([r for r in self.runs.values() if r.key == key and not r.collected]):
            waiting = not r.done and r.ticket.state == "queued"
            if source is None or r.source.named == source.named and (waiting or r.source.digest == source.digest):
                return r              # one that waits reads the other files when its turn comes
            if kind.on_change == "replace":
                if not r.done:
                    self._stop(r, "superseded: a later call asked for the same with its files changed")
                r.collected = True
            elif kind.on_change == "join" and r.source.named == source.named:
                return r
        return None

    async def poll(self, who, workspace, inputs, options, check_id, execute, long_poll=None, digest=None, look=None,
                   kind=KINDS["lean_check"]):
        """execute(ticket) does the work once admitted. `look` reads what it would read, now (a Source); it is asked at each
        call, when the run gets its slot and when it ends. `digest` is a Source, or the digest of the named files, already read."""
        key = (kind.tool, who, workspace, tuple(inputs), options)
        source = digest if isinstance(digest, Source) or digest is None else Source(digest)
        if look is not None and source is None:
            source = await look()
        self._prune(keep=check_id)
        new = False
        if check_id is not None:
            run = self.runs.get(check_id)
            if run is None or run.key[1] != who:
                raise C.NotFound(f"no {kind.tool} run is kept under this check_id for this connection, commission and participant. "
                                 "It may have expired, or the gateway restarted; then nothing here says how it ended: look at "
                                 "what it wrote before you start it again")
            if run.key != key:
                raise C.NotFound(f"this check_id is of a run with other inputs, or of an earlier use of the workspace ({run.kind.tool}). "
                                 "Give the arguments it was started with")
        else:
            run = self._uncollected(kind, key, source)
            if run is None:
                run, new = self._start(kind, key, workspace, execute, look, source or Source()), True
        run.last_used = time.monotonic()
        run.calls += 1
        was_done = run.done
        # Waiting (including a disconnected request) must never cancel the run: asyncio.wait does not cancel.
        wait = LONG_POLL if long_poll is None else long_poll
        await asyncio.wait([run.task], timeout=max(0.05, wait))
        run.last_used = time.monotonic()
        t = run.ticket
        receipt = {"check_id": run.id, "submitted_at": run.started_at, "workspace": workspace, "calls": run.calls,
                   "new_submission": new, **({"source": run.source.shown} if run.source.shown else {}), **run.notes}
        # What waits has read nothing yet; and what this call read before a run ended lacks what the run wrote last.
        comparable = (run.done or t.state != "queued") and (was_done or not run.done or kind.on_change != "join")
        if source is not None and (run.source.named != source.named or comparable and run.source.digest != source.digest):
            receipt["source_changed"] = self._said(run, source)
        if not run.done:
            state = "running" if t.started_at else "queued"
            r = {**receipt, "state": state, "job": t.id, "poll_after_seconds": 1,
                 "queued_secs": round((t.started_at or time.time()) - t.queued_at, 1),
                 "note": f"Accepted; call {kind.tool} again with the same inputs and this check_id (each call waits up "
                         f"to {int(wait)} s for the result). Repeating never starts a second run."}
            if (pos := C.ADMISSION.position(t)) is not None:
                # jobs ahead right now; research arriving later can move ahead of engineering and test work
                r.update(position=pos, running=len(C.ADMISSION.running), slots=C.ADMISSION.slots)
            elif t.started_at:
                r["running_secs"] = round(time.time() - t.started_at, 1)
            return r
        sent = ON_SENT.get()
        if sent is None:
            run.collected = True
        else:
            sent.append(lambda: setattr(run, "collected", True))
        good, what = run.outcome
        if not good:
            raise type(what)(f"{what} (check_id {run.id})")
        return {**receipt, **what, "state": "complete"}

    @staticmethod
    def _said(run, now):
        if run.source.named != now.named:
            return ("a file this call names changed after it was submitted: " + (
                "this result is for the earlier source" if run.done else "when its turn comes nothing will be run" if run.ticket.state == "queued"
                else "this run is of the earlier source") + "; call without check_id for the current source")
        if run.kind.on_change == "join" and not run.done:
            return ("other source files changed after this run began, by the run itself or by an edit: once it is complete, call "
                    "without check_id if it should be run on them as they are then")
        return "other source files changed after this run read them: it is of the files as they were; call without check_id for the current ones"


def _short(s):
    """A reading without its list of files: a digest is enough to compare a kept outcome with the present."""
    out = Source(s.named, shown=s.shown, marks=s.marks)
    out.digest = s.digest
    return out


RUNS = CheckRuns()


def reader(workspace, incarnation, kind, named=(), also=()):
    """`look` for a run in a workspace: the files it names by content, its other source files by size, times and inode (a write
    always moves the change time, which nothing in a workspace can set back)."""
    def rel(p):
        try:
            return "/".join(C._rel_parts(p))
        except C.GatewayError:
            return p

    def read():
        if C.incarnation(workspace) != incarnation:
            raise Superseded(f"{workspace} was handed on to other work since this was asked; nothing was run")
        files = {p: C.file_mark(workspace, p) for p in map(rel, named)}
        return Source(hashlib.sha256(json.dumps([[p, sha] for p, (sha, _) in files.items()]).encode()).hexdigest() if files else None,
                      C.source_files(workspace, kind.sources, also, skip=files),
                      {p: sha for p, (sha, _) in files.items() if sha}, {p: m for p, (_, m) in files.items()})
    return lambda: asyncio.to_thread(read)
