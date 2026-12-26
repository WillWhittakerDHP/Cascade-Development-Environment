"""Receipts (checks.py): one execution for one request, whatever happens to the client, over core's real run_job and admission.
The host is a stand-in that runs what it is given; workspaces are plain directories.  python3 CascadeServer/tests/checks_test.py"""
import ast, asyncio, json, os, sys, tempfile, time
from pathlib import Path

T = Path(tempfile.mkdtemp())
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"), CASCADE_CHECK_LONG_POLL_SECS="0.15", CASCADE_HOSTNAME="")
GW = Path(__file__).resolve().parents[1] / "gateway"
sys.path.insert(0, str(GW))
from cascade_gateway import app as A, checks as K, core as C  # noqa: E402

RAN, GO = T / "ran", T / "go"            # one line per execution; a job whose arguments hold "wait" ends when `go` exists
host = T / "host.py"
host.write_text(f'''import json, os, runpy, sys, time
cmd, job, ws, profile, *args = [*sys.argv[1:], *[""] * 4][:max(4, len(sys.argv) - 1)]
if cmd == "cancel": print(json.dumps({{"ok": True}})); sys.exit()
os.chdir("{T}/workspaces/" + ws + "/repo"); code = "" if sys.stdin is None or profile != "elab" or args[0] != "snippet" else sys.stdin.read()
with open("{RAN}", "a") as f: f.write(json.dumps([job, profile, args, code]) + "\\n")
while any("wait" in a for a in [*args, code]) and not os.path.exists("{GO}"): time.sleep(0.01)
if profile == "python": sys.argv = args; runpy.run_path(args[0], run_name="__main__")
if "fail" in args: sys.stderr.write("it failed"); sys.exit(3)
if profile == "lake": open("built.lean", "a").write("x")
if profile == "elab": print(json.dumps({{"ok": True, "modules": [], "args": args, "read": {{a: open(a).read() for a in args if os.path.isfile(a)}}}}))
''')
C.JOB_CMD = [sys.executable, str(host)]
C.stamp_currency = lambda ws, r: {**r, "build_currency": "said"}
A.PU.edition = lambda: None
A.PU.after_check = lambda *a: None
ME = C.Principal("t1", "oauth:Claude", ["lean", "experiment", "inspect"], connection="family-1")
A.PRINCIPAL.set(ME)
COUNT = [0, 0]


def ok(good, what, seen=""):
    COUNT[not good] += 1
    print(("PASS " if good else "FAIL ") + what + ("" if good else f"\n     {str(seen)[:900]}"))


def workspace(ws, **kw):
    """A new use of the name, as ws-retire and ws-create leave it: another directory under it."""
    repo = T / "workspaces" / ws / "repo"
    if repo.exists():
        repo.rename(T / f"old-{time.monotonic_ns()}")
    repo.mkdir(parents=True)
    p = C.ws_meta_path(ws); p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps({"ws": ws, "created_at": "2026-12-26T00:00:00Z", "commission": None, "build_id": "b1", "kind": "research", **kw}))
    (repo / "A.lean").write_text("a"); (repo / "B.lean").write_text("b")
    (repo / "x.py").write_text("print('one')\n"); (repo / "helper.py").write_text("h = 1\n")
    (repo / "own.py").write_text("import sys\nopen('out.py', 'a').write('#\\n'); print('own')\n")
    return repo


def runs():
    return [json.loads(x) for x in RAN.read_text().splitlines()] if RAN.exists() else []


def reset(slots=4):
    C.ADMISSION, K.RUNS = C.Admission(slots), K.CheckRuns()
    A.checks.RUNS = K.RUNS
    RAN.unlink(missing_ok=True); GO.unlink(missing_ok=True)
    return workspace("w")


async def call(tool, *, who=ME, participant=None, **args):
    A.PRINCIPAL.set(who); A._set_call(tool, {"participant_id": participant, "commission": "CE-42" if participant else None})
    return await A.mcp._tool_manager._tools[tool].fn(**{**({"workspace": "w"} if tool != "job_cancel" else {}), **args})


async def refused(aw, *words):
    try:
        r = await aw
    except C.GatewayError as e:
        return all(w in str(e) for w in words) and str(e) or False
    return print("     answered:", r) or False


async def finish(tool, first, **args):
    for _ in range(80):
        r = await call(tool, check_id=first["check_id"], **args)
        if r["state"] == "complete":
            return r


async def settled():
    await asyncio.wait([r.task for r in K.RUNS.runs.values()], timeout=20)


async def busy(n=1):
    """Take slots, as other work does."""
    held = [C.ADMISSION.ticket("other", "elab") for _ in range(n)]
    for t in held:
        await C.ADMISSION.acquire(t)
    return lambda: [C.ADMISSION.release(t) for t in held]

ASKS = {   # tool: (the arguments of a job that waits, its profile, arguments that differ)
    "python_script": ({"script": "x.py", "args": ["wait"]}, "python", [{"args": ["wait", "2"]}, {"timeout": 5}]),
    "lake": ({"args": ["build", "wait"]}, "lake", [{"args": ["build", "wait", "Y"]}]),
    "lab": ({"args": ["wait"]}, "lab", [{"args": ["wait", "2"]}]),
    "lean_verify": ({"files": ["A.lean", "wait.lean"]}, "elab", [{"paranoid": True}, {"files": ["wait.lean", "A.lean"]}]),
    "lean_snippet": ({"code": "-- wait"}, "elab", [{"code": "-- wait 2"}]),
    "lean_check": ({"files": ["A.lean", "wait.lean"]}, "elab", [{"connected": True}, {"must_not_use": ["X"]}])}


async def every_tool():
    for tool, (args, profile, others) in ASKS.items():
        reset(2)
        a, b = await asyncio.gather(call(tool, **args), call(tool, **args))
        ok(a["check_id"] == b["check_id"] and [a["new_submission"], b["new_submission"]].count(True) == 1 and a["state"] == "running"
           and a["job"] == b["job"] and "running_secs" in a, f"{tool}: two identical calls at once are one run", (a, b))
        c = await call(tool, **args)                       # its first answers never arrived
        for other in others:
            await call(tool, **{**args, **other})
        GO.touch()
        d = await finish(tool, a, **args)
        e = await call(tool, check_id=a["check_id"], **args)
        await settled()
        seen = [r for r in runs() if r[0] == a["job"]]
        ok(c["check_id"] == a["check_id"] and len(seen) == 1 and seen[0][1] == profile and len(runs()) == 1 + len(others),
           f"{tool}: a retry joins it, other arguments do not; one job, profile {profile}", runs())
        ok(d["job"]["job"] == a["job"] and d["job"]["exit"] == 0 and d.get("build_currency") == (None if tool == "python_script" else "said") and {**e, "calls": 0} == {**d, "calls": 0},
           f"{tool}: its result is whole and is given again without another run", (d, e))
        n = len(runs()); f = await call(tool, **args)
        ok(f["new_submission"] and f["check_id"] != a["check_id"] and f["state"] == "complete" and len(runs()) == n + 1,
           f"{tool}: once collected, a call without the check_id is a new run, answered at once when it is short", f)
        ok(await refused(call(tool, **{**args, **others[0], "check_id": a["check_id"]}), "other inputs"), f"{tool}: a check_id does not answer other inputs")
        ok(C.ADMISSION.counts["admitted"] == C.ADMISSION.counts["released"] == len(runs()) and not C.ADMISSION.running, f"{tool}: one ticket for each run, every slot given back")


async def queue():
    repo = reset(1); free = await busy()
    q = await call("python_script", script="x.py", participant="lead")
    ok(q["state"] == "queued" and q["position"] == 1 and q["slots"] == 1 and "running_secs" not in q, "a run without a slot says it is queued, and where", q)
    waiter = asyncio.create_task(call("python_script", script="x.py", participant="lead")); await asyncio.sleep(0.02); waiter.cancel()
    await asyncio.gather(waiter, return_exceptions=True)
    ok(len(C.ADMISSION.waiting) == 1 and C.ADMISSION.waiting[0].klass == "engineering" and C.ADMISSION.waiting[0].tool == "python_script",
       "a caller that leaves takes nothing out of the queue, and the job is attributed to the call", C.ADMISSION.snapshot())
    C.ADMISSION.HOLD_FILE.parent.mkdir(parents=True, exist_ok=True)
    real, C.Admission.hold = C.Admission.hold, lambda self: {"record": {"id": "h"}, "valid": True, "why": "", "reserve": 1}
    free(); r = await call("python_script", script="x.py", check_id=q["check_id"], participant="lead")
    ok(r["state"] == "queued" and not runs(), "an admission hold holds it", r)
    C.Admission.hold = real; C.ADMISSION._dispatch()
    r = await finish("python_script", q, script="x.py", participant="lead")
    ok(r["stdout"] == "one\n" and r["calls"] > 2, "and it runs when the hold ends", r)
    line = json.dumps(r["source"])
    ok("x.py" in line and len(r["source"]["x.py"]) == 64, "the receipt names the script by its content", r)

    # what it was asked to read changes while it waits
    for tool, args, path in (("python_script", {"script": "x.py"}, "x.py"), ("lean_verify", {"files": ["A.lean"]}, "A.lean"), ("lean_check", {"files": ["A.lean"]}, "A.lean")):
        repo = reset(1); free = await busy()
        q = await call(tool, **args); st = (repo / path).stat(); was = (repo / path).read_text()
        (repo / path).write_text(was.swapcase()); os.utime(repo / path, ns=(st.st_atime_ns, st.st_mtime_ns))
        p = await call(tool, check_id=q["check_id"], **args)
        ok(p["state"] == "queued" and "nothing will be run" in p["source_changed"], f"{tool}: an edit of {path} while it waits, same size and times, is seen", p)
        new = await call(tool, **args); free(); await asyncio.sleep(0.3)
        why = await refused(call(tool, check_id=q["check_id"], **args), "superseded" if tool == "lean_check" else "nothing was run")
        r = await finish(tool, new, **args)
        ok(why and new["check_id"] != q["check_id"] and len(runs()) == 1 and r["state"] == "complete", f"{tool}: the first does not run under its receipt; a new call is a run of the new file", (why, runs()))
    repo = reset(1); free = await busy(); q = await call("python_script", script="x.py")
    st = (repo / "helper.py").stat(); (repo / "helper.py").write_text("h = 2\n"); os.utime(repo / "helper.py", ns=(st.st_atime_ns, st.st_mtime_ns)); same = await call("python_script", script="x.py"); free()
    r = await finish("python_script", q, script="x.py")
    ok(same["check_id"] == q["check_id"] and r["changed_while_queued"] == ["helper.py"] and "source_changed" not in r,
       "another source file that changed while it waited, same size and times, is read as it is then, and named", r)
    repo = reset(1); free = await busy(); q = await call("python_script", script="x.py"); workspace("w", commission="B001"); free(); await asyncio.sleep(0.2)
    ok(not runs() and await refused(call("python_script", script="x.py", check_id=q["check_id"]), "earlier use of the workspace"),
       "a workspace handed on while it waited: nothing runs in the new one, and its receipt is not the new work's", runs())


async def while_running():
    repo = reset()
    r = await call("python_script", script="own.py"); s = await call("python_script", script="own.py", check_id=r["check_id"])
    ok(r["state"] == "complete" and r["changed_while_running"] == ["out.py"] and "source_changed" not in s and len(runs()) == 1, "a script's own output is named and starts nothing", (r, s))
    (repo / "slow.py").write_text("import time, os\nopen('out.py', 'a').write('#')\nwhile not os.path.exists(%r): time.sleep(0.01)\n" % str(GO))
    a = await call("python_script", script="slow.py"); await asyncio.sleep(0.1); b = await call("python_script", script="slow.py")
    ok(a["check_id"] == b["check_id"] and "by the run itself or by an edit" in b["source_changed"], "nor while it goes on: a retry joins it and is told that files changed", b)
    (repo / "slow.py").write_text("print('new')\n"); c = await call("python_script", script="slow.py")
    d = await call("python_script", script="slow.py", check_id=a["check_id"]); GO.touch()
    e = await finish("python_script", a, script="slow.py")
    ok(c["stdout"] == "new\n" and c["check_id"] != a["check_id"] and "earlier source" in d["source_changed"] and "slow.py" in e["changed_while_running"] and e["stdout"] == "",
       "a script edited while its run goes on: a call gets the new one's result, and the first is not stopped", (c, d, e))
    repo = reset(); v = {"files": ["A.lean", "wait.lean"]}
    a = await call("lean_verify", **v); (repo / "B.lean").write_text("b2"); b = await call("lean_verify", **v)
    x = await call("lean_check", **v); (repo / "B.lean").write_text("b3"); y = await call("lean_check", **v); GO.touch()
    ok(b["check_id"] != a["check_id"] and (await finish("lean_verify", a, **v))["changed_while_running"] == ["B.lean"], "an import changed while lean_verify runs: a second run, and the first says so")
    ok(y["check_id"] != x["check_id"] and await refused(call("lean_check", check_id=x["check_id"], **v), "superseded"), "while lean_check runs: it is replaced, and says so")


async def boundaries():
    repo = reset(); s = {"script": "x.py", "args": ["wait"]}
    a = await call("python_script", **s)
    twin = C.Principal("t2", "oauth:Claude", ME.scopes, connection="family-2")
    renewed = C.Principal("t9", "oauth:Claude", ME.scopes, connection="family-1")
    b = await call("python_script", who=twin, **s); p = await call("python_script", participant="critic-1", **s); q = await call("python_script", participant="critic-2", **s)
    ok(len({x["check_id"] for x in (a, b, p, q)}) == 4 and await refused(call("python_script", who=twin, check_id=a["check_id"], **s), "no python_script run is kept"),
       "another connection of the same name, and another participant, have runs of their own")
    ok(await refused(call("python_script", participant="critic-2", check_id=p["check_id"], **s), "no python_script run is kept"), "and do not reach each other's")
    GO.touch(); r = await finish("python_script", a, who=renewed, **s)
    ok(r["check_id"] == a["check_id"], "a connection whose token was renewed keeps its receipts", r)
    ok(await refused(call("python_script", who=C.Principal("t9", "x", ["inspect"], connection="family-1"), check_id=a["check_id"], **s), "experiment"), "one that lost the permission does not read them")
    workspace("w"); ok(await refused(call("python_script", check_id=a["check_id"], **s), "earlier use"), "nor does a later use of the workspace's name, made in the same second")
    repo = reset(); a = await call("lake", args=["build"]); m = json.loads(C.ws_meta_path("w").read_text()); C.ws_meta_path("w").write_text(json.dumps({**m, "build_id": "b2"}))
    ok(await refused(call("lake", args=["build"], check_id=a["check_id"]), "other inputs"), "another foundation build is another request")


async def endings():
    reset(1)
    r = await call("python_script", script="x.py", args=["fail"]); ok(r["job"]["exit"] == 3 and "it failed" in r["stderr_tail"], "a nonzero exit is a result, with what it said", r)
    r = await call("lake", args=["build"]); again = await refused(call("lake", args=["check"]), "only in release workspaces")
    ok(r["changed_while_running"] == ["built.lean"] and again, "lake's build output is named, and its check is still refused here", r)
    s = {"script": "x.py", "args": ["wait"]}
    K.LONG_POLL = 1; why = await refused(call("python_script", timeout=0.1, **s), "stopped at its 0.1 s limit", "check_id"); K.LONG_POLL = 0.15
    ident = why.split("check_id ")[-1].rstrip(")"); n = len(runs())
    ok(why and await refused(call("python_script", timeout=0.1, check_id=ident, **s), "0.1 s limit") and len(runs()) == n, "a timeout is kept as an outcome", why)
    a = await call("python_script", **s); b = await call("lab", args=["later"])
    got = await call("job_cancel", job=b["job"]); why = await refused(call("lab", args=["later"], check_id=b["check_id"]), "job_cancel", "nothing was run")
    ok(b["state"] == "queued" and got["stopped"] and why and not C.ADMISSION.waiting, "job_cancel stops one that waits, and its receipt says so", (got, why))
    got = await call("job_cancel", job=a["job"]); r = await finish("python_script", a, **s)
    ok(got["stopped"] and "job_cancel" in r["stopped"] and r["job"]["exit"] != 0 and not C.ADMISSION.running, "and one that runs, whose slot is given back", r)
    real, C.touch_ws = C.touch_ws, lambda ws: 1 / 0
    ok(await refused(call("lab", args=["x"]), "ZeroDivisionError") and not C.ADMISSION.running, "a defect is an outcome too"); C.touch_ws = real


async def keeping():
    reset(); live = await call("python_script", script="x.py", args=["wait"]); K.MAX_RETAINED = 3
    first = await call("lab", args=["0"]); sent = K.ON_SENT.set([])           # from here on no answer arrives
    lost = [await call("lab", args=[str(i)]) for i in range(1, 4)]
    ok((await call("lab", args=["2"]))["check_id"] == lost[1]["check_id"] and first["check_id"] not in K.RUNS.runs and len(runs()) == 5,
       "a result nobody received is given to the next identical call, and outlives the collected ones", K.RUNS.runs.keys())
    ok(live["check_id"] in K.RUNS.runs and (await call("lab", args=["1"], check_id=lost[0]["check_id"]))["state"] == "complete" and len(K.RUNS.runs) == 4,
       "reading one at capacity drops neither it nor a run that goes on")
    K.MAX_RETAINED, K.MAX_BYTES = 256, 1; await call("lab", args=["9"]); K.MAX_BYTES = 64_000_000
    ok(await refused(call("lab", args=["1"], check_id=lost[0]["check_id"]), "dropped before it was collected"), "one dropped for its size still says that it ended")
    K.ON_SENT.reset(sent); r = K.RUNS.runs[lost[2]["check_id"]]; r.outcome = (True, {}); r.last_used -= K.RETAIN_SECS + 1; K.RUNS._prune(); kept = r.id in K.RUNS.runs
    r.collected = True; K.RUNS._prune()
    ok(kept and r.id not in K.RUNS.runs, "an uncollected outcome has the longer time")
    GO.touch(); K.RUNS = A.checks.RUNS = K.CheckRuns(); n = len(runs())
    ok(await refused(call("python_script", script="x.py", args=["wait"], check_id=live["check_id"]), "gateway restarted") and len(runs()) == n, "after a restart a check_id is unknown, and starts nothing")


async def over_http():
    """Through the real transports: a client that leaves before the answer has not collected it, on REST or MCP."""
    import uvicorn
    from starlette.applications import Starlette
    from starlette.routing import Mount, Route
    C.STATE.mkdir(exist_ok=True); _, secret = C.create_token("tester", ["lean", "experiment", "inspect", "ops"])
    app = A.Auth(Starlette(routes=[Route("/api/v1/{op}", A.rest, methods=["POST"]), Mount("/", app=A.mcp_app)], lifespan=lambda _: A.mcp_app.router.lifespan_context(A.mcp_app)))
    server = uvicorn.Server(uvicorn.Config(app, port=0, log_level="error")); task = asyncio.create_task(server.serve())
    while not server.started:
        await asyncio.sleep(0.02)
    port = server.servers[0].sockets[0].getsockname()[1]

    async def ask(path, body, stay=True):
        raw = json.dumps(body).encode(); r, w = await asyncio.open_connection("127.0.0.1", port)
        w.write(f"POST {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nAuthorization: Bearer {secret}\r\nContent-Type: application/json\r\nAccept: application/json, text/event-stream\r\nConnection: close\r\nContent-Length: {len(raw)}\r\n\r\n".encode() + raw)
        await w.drain()
        if not stay:
            await asyncio.sleep(0.15); w.close(); await asyncio.sleep(0.05); GO.touch(); await asyncio.sleep(0.6); return None
        out = await r.read(); w.close()
        return json.loads(out.split(b"\r\n\r\n", 1)[1])
    K.LONG_POLL = 1.5; tool = lambda name, a: {"jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": {"name": name, "arguments": a}}  # noqa: E731
    for how, path, body, read in (("REST with poll=true", "/api/v1/python", {"workspace": "w", "script": "x.py", "args": ["wait"], "poll": True}, lambda r: r["result"]),
                                  ("MCP", "/mcp", tool("python_script", {"workspace": "w", "script": "x.py", "args": ["wait"]}), lambda r: (r.get("result") or print(r)) and (r["result"].get("structuredContent") or json.loads(r["result"]["content"][0]["text"])))):
        reset(); await ask(path, body, stay=False); n = len(runs()); r = read(await ask(path, body)); again = read(await ask(path, body))
        ok(n == 1 and r["state"] == "complete" and not r["new_submission"] and again["new_submission"] and len(runs()) == 2,
           f"{how}: a client that left before the answer gets the finished result on its next call; after that, a call is a new run", (n, r, again))
    reset(); r = await ask("/api/v1/python", {"workspace": "w", "script": "x.py"}); s = await ask("/api/v1/lean_snippet", {"workspace": "w", "code": "x"})
    ok(set(r["result"]) == {"job", "stdout", "stderr_tail"} and set(s["result"]) == {"job", "report", "stderr_tail", "build_currency"} and not K.RUNS.runs,
       "REST without it answers as it always has", (r, s))
    K.LONG_POLL = 0.15; server.should_exit = True; await task


# ---- every tool that starts a job has a check_id, or a reason not to

def starters(sources):
    """The tools whose code can start a job, with their parameters: from each function, every function it names, until core.run_job
    or a Beam session."""
    refs, tools = {}, {}
    for mod, text in sources.items():
        tree, alias = ast.parse(text), {}
        for n in ast.walk(tree):
            if isinstance(n, ast.ImportFrom) and n.level == 1:
                alias.update({a.asname or a.name: (n.module, a.name) if n.module else (a.name, None) for a in n.names})
        for f in ast.walk(tree):
            if not isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)):
                continue
            out = refs.setdefault((mod, f.name), set())
            for x in ast.walk(f):
                if isinstance(x, ast.Attribute) and isinstance(x.value, ast.Attribute) and (x.value.attr, x.attr) == ("BEAM", "get"):
                    out.add(("core", "run_job"))
                elif isinstance(x, ast.Attribute) and isinstance(x.value, ast.Name) and alias.get(x.value.id, (0, 0))[1] is None:
                    out.add((alias[x.value.id][0], x.attr))
                elif isinstance(x, ast.Name):
                    out.add(alias[x.id] if alias.get(x.id, (0, 0))[1] else (mod, x.id))
            if any(isinstance(d, ast.Call) and getattr(d.func, "attr", "") == "tool" for d in f.decorator_list):
                tools[mod, f.name] = {a.arg for a in [*f.args.args, *f.args.kwonlyargs]}

    def starts(at):
        seen, todo = set(), [at]
        while todo:
            x = todo.pop()
            if x == ("core", "run_job"):
                return True
            if x not in seen:
                seen.add(x); todo += refs.get(x, ())
    return {name: params for (mod, name), params in tools.items() if starts((mod, name))}


def coverage():
    src = {p.stem: p.read_text() for p in (GW / "cascade_gateway").glob("*.py")}
    bare = lambda s: {t for t, params in starters(s).items() if "check_id" not in params}  # noqa: E731
    ok(bare(src) == set(K.OTHERWISE), "every tool that can start a job takes a check_id, or checks.OTHERWISE says why not", bare(src) ^ set(K.OTHERWISE))
    late = src["app"] + '\n\nasync def _far(w):\n    return await C.run_job(w, "python", ["n.py"])\n\n\n@mcp.tool()\nasync def new_long_tool(workspace: str) -> dict:\n    return await I.poll(lambda: _far(workspace))\n'
    ok(bare({**src, "app": late}) - set(K.OTHERWISE) == {"new_long_tool"}, "and one added without either is found")
    took = {n: t for n, t in A.mcp._tool_manager._tools.items() if "check_id" in t.parameters["properties"]}
    ok(set(K.KINDS) <= set(took) and all(n == "lean_check" or K.RULE in t.description for n, t in took.items()), "each of them says how to follow a run", took.keys())


async def main():
    for part in (every_tool, queue, while_running, boundaries, endings, keeping, over_http):
        await part()
    coverage()


asyncio.run(main())
print(f"\n{COUNT[0]} passed, {COUNT[1]} failed")
sys.exit(1 if COUNT[1] else 0)
