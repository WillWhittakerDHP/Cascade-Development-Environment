"""An interrupted poll leaves one active check; receipts stay scoped to the caller and inputs."""
import asyncio
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import checks, core as C


async def main():
    runs = checks.CheckRuns()
    ready = asyncio.Event()
    calls = 0
    args = ("fixture", "work", ["A.lean", "B.lean"], False)
    async def elaborate(ticket=None):
        nonlocal calls
        calls += 1
        await ready.wait()
        return {"job": {"exit": 0}, "report": {"ok": True, "generation": calls}}
    async def poll(ident=None):
        return await runs.poll(*args, ident, elaborate, long_poll=0.2)

    first, again = await asyncio.gather(poll(), poll())
    ident = first["check_id"]
    assert first["state"] in ("queued", "running") and again["check_id"] == ident and calls == 1
    for wrong in (("other", *args[1:]), (*args[:2], ["B.lean"], False), (*args[:3], True)):
        try:
            await runs.poll(*wrong, ident, elaborate, long_poll=0.2)
        except C.NotFound:
            pass
        else:
            raise AssertionError("receipt accepted for different caller or input")
    pending = asyncio.create_task(poll(ident))
    await asyncio.sleep(0)
    pending.cancel()
    try:
        await pending
    except asyncio.CancelledError:
        pass
    ready.set()
    done = await poll()
    assert done["check_id"] == ident and done["state"] == "complete" and done["report"]["ok"]
    strip = lambda d: {k: v for k, v in d.items() if k not in ("calls", "new_submission")}
    assert strip(await poll(ident)) == strip(done)
    fresh = await poll()
    assert fresh["check_id"] != ident and fresh["report"]["generation"] == 2
    async def failed(ticket=None):
        return {"job": {"exit": 1}, "report": {"ok": False, "errors": ["fixture"]}}
    assert not (await runs.poll(*args, None, failed, long_poll=0.2))["report"]["ok"]
    print("PASS input-bound polling, simultaneous callers, disconnect, retained completion, fresh runs and compiler errors")


asyncio.run(main())
