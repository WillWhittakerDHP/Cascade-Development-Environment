"""Short requests for long workspace elaborations. Receipts live on this gateway for 15 minutes."""
import asyncio
import time
import uuid

from . import core as C


class CheckRuns:
    def __init__(self):
        self.runs = {}
        self.pending = {}

    def discard(self, check_id):
        run = self.runs.pop(check_id)
        if self.pending.get(run["key"]) == check_id:
            del self.pending[run["key"]]

    async def poll(self, principal, workspace, files, connected, check_id, elaborate):
        key = principal, workspace, tuple(files), connected
        now = time.monotonic()
        for ident, run in list(self.runs.items()):
            if run["task"].done() and now - run["last_used"] > 900:
                self.discard(ident)
        if check_id is not None:
            run = self.runs.get(check_id)
            if run is None or run["key"] != key:
                raise C.NotFound("no retained Lean check for these inputs and this connection")
        else:
            check_id = self.pending.get(key)
            if check_id is None:
                active = [r for r in self.runs.values() if not r["task"].done()]
                if any(r["key"][1] == workspace for r in active):
                    raise C.GatewayError("another pollable Lean check is running in this workspace")
                if len(active) >= 8:
                    raise C.GatewayError("eight Lean checks are running; retry shortly")
                if len(self.runs) >= 32:
                    completed = (i for i, r in self.runs.items() if r["task"].done())
                    self.discard(min(completed, key=lambda i: self.runs[i]["last_used"]))
                check_id = uuid.uuid4().hex
                task = asyncio.create_task(elaborate())
                entry = {"task": task, "key": key, "started_at": C.now(), "last_used": now}

                def finished(done):
                    entry["last_used"] = time.monotonic()
                    if not done.cancelled():
                        done.exception()

                task.add_done_callback(finished)
                self.runs[check_id] = entry
                self.pending[key] = check_id
            run = self.runs[check_id]
        run["last_used"] = now
        task = run["task"]
        # Polling (including a disconnected request) must never cancel the compiler.
        await asyncio.wait([task], timeout=0.2)
        receipt = {"check_id": check_id, "started_at": run["started_at"], "workspace": workspace}
        if not task.done():
            return {**receipt, "state": "running", "poll_after_seconds": 10,
                    "note": "Repeat lean_check with the same inputs; pass check_id to retrieve this exact run."}
        # A new call without a receipt starts a fresh check after delivery, including after source edits.
        if self.pending.get(key) == check_id:
            del self.pending[key]
        if task.cancelled():
            raise C.GatewayError("Lean check interrupted; start a fresh check")
        return {**receipt, **task.result(), "state": "complete"}


RUNS = CheckRuns()
