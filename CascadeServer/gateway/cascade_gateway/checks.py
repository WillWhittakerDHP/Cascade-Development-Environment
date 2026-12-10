"""Receipts for workspace Lean checks (CE-16). Receipts live on this gateway for 15 minutes.

An accepted check gets a stable check_id at once and waits for an admission slot (core.ADMISSION) instead of being
refused: its reply says `queued` with a position, then `running`, then `complete` with the report. Each call waits
up to LONG_POLL seconds for the check to finish before answering, so a short check completes in the first call and a
check of about a minute needs one or two follow-up calls. Retrying or polling an accepted check, with or without its
check_id, returns the same run: it never starts a second job. A fresh call after the result was delivered starts a
new check (source may have changed)."""
import asyncio
import os
import time
import uuid

from . import core as C

# Kept below the client and proxy timeouts (Caddy allows 4 h; MCP clients give up sooner, and the measured figures
# are in the CE-16 PR); 30-45 s was the candidate range.
LONG_POLL = float(os.environ.get("CASCADE_CHECK_LONG_POLL_SECS", "40"))
RETAIN_SECS = 900
MAX_RETAINED = 256      # receipts held at once; older delivered ones are dropped first. Not an admission limit.


class CheckRuns:
    def __init__(self):
        self.runs = {}
        self.pending = {}

    def discard(self, check_id):
        run = self.runs.pop(check_id)
        if self.pending.get(run["key"]) == check_id:
            del self.pending[run["key"]]

    def _prune(self, now):
        for ident, run in list(self.runs.items()):
            if run["task"].done() and now - run["last_used"] > RETAIN_SECS:
                self.discard(ident)
        while len(self.runs) >= MAX_RETAINED:
            done = [i for i, r in self.runs.items() if r["task"].done()]
            if not done:
                break
            self.discard(min(done, key=lambda i: self.runs[i]["last_used"]))

    async def poll(self, principal, workspace, files, connected, check_id, elaborate, long_poll=None, digest=None):
        """elaborate(ticket) runs the check once admitted. Returns queued, running or complete. `digest` identifies
        the listed files' current source: a call without check_id whose source differs from the pending run's
        replaces that run (cancelling it) instead of returning a result for the old source."""
        key = principal, workspace, tuple(files), connected
        now = time.monotonic()
        self._prune(now)
        submitted = False
        if check_id is not None:
            run = self.runs.get(check_id)
            if run is None or run["key"] != key:
                raise C.NotFound("no retained Lean check for these inputs and this connection")
        else:
            check_id = self.pending.get(key)
            if check_id is not None and digest is not None and self.runs[check_id].get("digest") not in (None, digest):
                old = self.runs[check_id]
                if not old["task"].done():
                    old["task"].cancel()          # its job leaves the queue or is stopped (run_job cancels it)
                self.discard(check_id)
                check_id = None
            if check_id is None:
                ticket = C.ADMISSION.ticket(workspace, "elab")
                check_id = uuid.uuid4().hex
                task = asyncio.create_task(elaborate(ticket))
                entry = {"task": task, "key": key, "ticket": ticket, "started_at": C.now(), "last_used": now,
                         "calls": 0, "digest": digest}

                def finished(done):
                    entry["last_used"] = time.monotonic()
                    if not done.cancelled():
                        done.exception()

                task.add_done_callback(finished)
                self.runs[check_id] = entry
                self.pending[key] = check_id
                submitted = True
        run = self.runs[check_id]
        run["last_used"] = now
        run["calls"] += 1
        task = run["task"]
        # Waiting (including a disconnected request) must never cancel the compiler: asyncio.wait does not cancel.
        wait = LONG_POLL if long_poll is None else long_poll
        await asyncio.wait([task], timeout=max(0.05, wait))
        run["last_used"] = time.monotonic()
        t = run["ticket"]
        receipt = {"check_id": check_id, "submitted_at": run["started_at"], "workspace": workspace,
                   "calls": run["calls"], "new_submission": submitted}
        if digest is not None and run.get("digest") not in (None, digest):
            receipt["source_changed"] = ("the listed files changed after this check was submitted: this result is "
                                         "for the earlier source; call without check_id to check the current source")
        if not task.done():
            pos = C.ADMISSION.position(t)
            state = "running" if t.started_at else "queued"
            r = {**receipt, "state": state, "poll_after_seconds": 1,
                 "queued_secs": round((t.started_at or time.time()) - t.queued_at, 1),
                 "note": "Accepted; call lean_check again with the same inputs and this check_id (each call waits up "
                         f"to {int(wait)} s for the result). Repeating never starts a second check."}
            if pos is not None:
                # jobs ahead right now; research arriving later can move ahead of engineering and test work
                r.update(position=pos, running=len(C.ADMISSION.running), slots=C.ADMISSION.slots)
            elif t.started_at:
                r["running_secs"] = round(time.time() - t.started_at, 1)
            return r
        # A new call without a receipt starts a fresh check after delivery, including after source edits.
        if self.pending.get(run["key"]) == check_id:
            del self.pending[run["key"]]
        if task.cancelled():
            raise C.GatewayError("Lean check interrupted; start a fresh check")
        return {**receipt, **task.result(), "state": "complete"}


RUNS = CheckRuns()
