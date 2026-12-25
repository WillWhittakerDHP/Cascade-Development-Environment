"""CE-16: one admission limit for every compute job; queued work waits its turn instead of being refused.

Runs without a server: jobs are simulated by coroutines that hold an admission slot (as run_job and Beam calls do)."""
import asyncio
import os
import sys
import tempfile
from pathlib import Path

os.environ["CASCADE_GW_STATE"] = tempfile.mkdtemp()
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import checks, core as C  # noqa: E402

C.get_ws = lambda ws, principal=None: {"commission": {"e2e-a": "CE-99", "eng-x": "CE-16"}.get(ws, "A010")}


async def job(adm, ws, profile, secs, log, call=None):
    if call:
        C.CALL.set(call)
    t = adm.ticket(ws, profile)
    await adm.acquire(t)
    try:
        log.append(("start", ws, profile, t.klass))
        await asyncio.sleep(secs)
    finally:
        adm.release(t)
    log.append(("end", ws, profile))


async def main():
    # 1. cap two, five checks in one workspace, a snippet in another, a test job: all finish, nothing refused, and
    #    research (the snippet) starts before the earlier-queued test job.
    adm = C.ADMISSION = C.Admission(2)
    adm.start_publishing()
    adm.AGE = 3600
    log = []
    tasks = [asyncio.create_task(job(adm, "ws-a", "elab", 0.3, log)) for _ in range(5)]
    await asyncio.sleep(0.01)
    tasks.append(asyncio.create_task(job(adm, "e2e-a", "elab", 0.1, log, ("lean_snippet", "e2e-test", "CE-99"))))
    await asyncio.sleep(0.01)
    tasks.append(asyncio.create_task(job(adm, "ws-b", "elab", 0.1, log, ("lean_snippet", "oauth:Claude", None))))
    await asyncio.sleep(0.01)
    snap = adm.snapshot()
    assert snap["running"] == 2 and snap["queued"] == 5, snap
    queued = [j for j in snap["jobs"] if j["state"] == "queued"]
    assert [j["position"] for j in queued] == [1, 2, 3, 4, 5]
    # the snippet's workspace has nothing running, so it is next; the test job is last
    assert queued[0]["workspace"] == "ws-b" and queued[-1]["class"] == "test", queued
    assert C.Admission.FILE.exists()
    await asyncio.gather(*tasks)
    starts = [e for e in log if e[0] == "start"]
    assert len(starts) == 7
    order = [e[1] for e in starts]
    assert order.index("ws-b") < order.index("e2e-a") and order[-1] == "e2e-a", order
    assert adm.snapshot()["running"] == 0 and adm.snapshot()["queued"] == 0

    # a job that is not running is not said to have been stopped (cascade-job cancel exits 0 and prints ok: false)
    real, C.job_cmd = C.job_cmd, lambda *a: ["echo", f'{{"ok": {"true" if a[1] == "there" else "false"}}}']
    assert (await C.cancel_job("there"))["stopped"] is True and (await C.cancel_job("nowhere"))["stopped"] is False
    C.job_cmd = real

    # 2. never more than `slots` running at once
    adm = C.ADMISSION = C.Admission(2)
    peak = 0

    async def watch():
        nonlocal peak
        while True:
            peak = max(peak, len(adm.running)); await asyncio.sleep(0.005)
    w = asyncio.create_task(watch())
    await asyncio.gather(*(job(adm, f"w{i % 3}", "elab", 0.05, []) for i in range(9)))
    w.cancel()
    assert peak == 2, peak

    # 3. cancellation while queued leaves the queue; cancellation or failure while running frees the slot
    adm = C.ADMISSION = C.Admission(1)
    hold = asyncio.create_task(job(adm, "ws-a", "elab", 0.3, []))
    await asyncio.sleep(0.01)
    waiter = asyncio.create_task(job(adm, "ws-b", "elab", 0.1, []))
    await asyncio.sleep(0.01)
    assert len(adm.waiting) == 1
    waiter.cancel()
    await asyncio.gather(waiter, return_exceptions=True)
    assert len(adm.waiting) == 0
    hold.cancel()
    await asyncio.gather(hold, return_exceptions=True)
    assert len(adm.running) == 0

    async def dies():
        t = adm.ticket("ws-a", "elab"); await adm.acquire(t)
        try:
            raise RuntimeError("process died")
        finally:
            adm.release(t)
    try:
        await dies()
    except RuntimeError:
        pass
    assert len(adm.running) == 0
    await asyncio.wait_for(job(adm, "ws-a", "elab", 0.01, []), 1)

    # 4. aging: a test job queued long enough starts ahead of fresh research work
    adm = C.ADMISSION = C.Admission(1)
    adm.AGE = 0.05
    log = []
    hold = asyncio.create_task(job(adm, "ws-a", "elab", 0.2, log))
    await asyncio.sleep(0.01)
    old = asyncio.create_task(job(adm, "e2e-a", "elab", 0.01, log, ("lean_check", "e2e-test", "CE-99")))
    await asyncio.sleep(0.15)
    new = asyncio.create_task(job(adm, "ws-c", "elab", 0.01, log, ("lean_check", "oauth:Claude", None)))
    await asyncio.gather(hold, old, new)
    order = [e[1] for e in log if e[0] == "start"]
    assert order == ["ws-a", "e2e-a", "ws-c"], order

    # 5. lean_check receipts: five checks with cap two are accepted, report queued positions, and finish; repeated
    #    calls never start a second job; a short check completes inside one long poll.
    adm = C.ADMISSION = C.Admission(2)
    runs = checks.CheckRuns()
    started = []

    def elaborate_for(name, secs):
        async def elaborate(ticket):
            await adm.acquire(ticket)
            try:
                started.append(name); await asyncio.sleep(secs)
            finally:
                adm.release(ticket)
            return {"job": {"exit": 0}, "report": {"ok": True, "file": name}}
        return elaborate
    C.CALL.set(("lean_check", "oauth:Claude", "A010"))
    first = [await runs.poll("p", "ws-q", [f"F{i}.lean"], False, None, elaborate_for(f"F{i}", 1.0), long_poll=0.05)
             for i in range(5)]
    states = [r["state"] for r in first]
    assert states.count("queued") == 3, states
    assert sorted(r["position"] for r in first if r["state"] == "queued") == [1, 2, 3]
    again = await runs.poll("p", "ws-q", ["F4.lean"], False, None, elaborate_for("dup", 0.4), long_poll=0.05)
    assert again["check_id"] == first[4]["check_id"] and not again["new_submission"]
    results = await asyncio.gather(*(runs.poll("p", "ws-q", [f"F{i}.lean"], False, r["check_id"], None, long_poll=5)
                                     for i, r in enumerate(first)))
    assert all(r["state"] == "complete" for r in results) and sorted(started) == [f"F{i}" for i in range(5)]
    quick = await runs.poll("p", "ws-q", ["Q.lean"], False, None, elaborate_for("Q", 0.05), long_poll=2)
    assert quick["state"] == "complete" and quick["calls"] == 1
    # 6. a changed source replaces the pending run instead of returning the old run's result
    adm = C.ADMISSION = C.Admission(1)
    runs = checks.CheckRuns()
    a = await runs.poll("p", "ws-s", ["S.lean"], False, None, elaborate_for("S-old", 1.0), long_poll=0.05, digest="d1")
    b = await runs.poll("p", "ws-s", ["S.lean"], False, None, elaborate_for("S-new", 0.05), long_poll=2, digest="d2")
    assert b["check_id"] != a["check_id"] and b["state"] == "complete" and b["report"]["file"] == "S-new", b
    assert "S-old" not in started or len(adm.running) == 0

    # 7. only a publishing process (the serving gateway) writes jobs-active.json
    C.Admission.FILE.unlink(missing_ok=True)
    quiet = C.Admission(1)
    t = quiet.ticket("ws-a", "elab"); await quiet.acquire(t); quiet.release(t)
    assert not C.Admission.FILE.exists()
    quiet.start_publishing()
    assert C.Admission.FILE.exists()
    print("PASS admission: queue not refusal, cap held, class order and workspace fairness, aging, cancellation and "
          "failure release slots, lean_check receipts with positions and long poll")


asyncio.run(main())
