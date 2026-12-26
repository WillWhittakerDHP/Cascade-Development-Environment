"""Server operations over the gateway: the ops scope, the --ops connect code, the tools of the Cascade Ops connector
and cascade-ops' argument checks. What each connection may do is access_test's.  python3 CascadeServer/tests/ops_test.py   (needs the gateway's requirements)
No root, no systemd: cascade-ops runs in its test mode (CASCADE_OPS_TEST=1), which records operations but starts
nothing; the gateway's tools are pointed at it with CASCADE_OPS_CMD.
"""
import asyncio, json, os, subprocess, sys, tempfile
from pathlib import Path
REPO = Path(__file__).resolve().parents[2]
T = tempfile.mkdtemp(prefix="ops-test-")
OPS = REPO / "CascadeServer/sbin/cascade-ops"
ENV = dict(os.environ, CASCADE_OPS_TEST="1", CASCADE_OPS_DIR=T + "/ops", CASCADE_OPS_SRC=T + "/src", CASCADE_OPS_NATIVE_OUT=T + "/native",
           CASCADE_OPS_DRILL_JSON=T + "/drill.json", CASCADE_OPS_TIDY=str(OPS.with_name("cascade-tidy")))
os.environ.update(CASCADE_ROOT=T, CASCADE_GW_STATE=T + "/gw", CASCADE_OPS_TEST="1", CASCADE_OPS_DIR=T + "/ops",
                  CASCADE_OPS_SRC=T + "/src", CASCADE_OPS_CMD=f"{sys.executable} -I {OPS}")
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import access as AX, app as A, core as C, oauth as O, ops as gateway_ops  # noqa: E402
P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:300]}]" if not c else ""))


def ops(*a):
    r = subprocess.run([sys.executable, "-I", str(OPS), *a], capture_output=True, text=True, env=ENV)
    return r.returncode, json.loads(r.stdout.strip().splitlines()[-1])


# ---- landing: one operation, its message on stdin, one at a time for a repository
def lops(*a, message=""):
    r = subprocess.run([sys.executable, "-I", str(OPS), "land", *a], capture_output=True, text=True, input=message, env=dict(ENV, CASCADE_OPS_DIR=T + "/ops-land", CASCADE_OPS_TEST_BUSY="1"))
    return r.returncode, json.loads(r.stdout.strip().splitlines()[-1])


X, Y = "a" * 40, "b" * 40
rc, r = lops("ann", "scheduler", X, Y, message="Why; $(it) is needed")
rec = json.loads((Path(T) / "ops-land" / f"{r['op']}.json").read_text())
check(rc == 0 and rec["argv"] == ["/usr/local/sbin/cascade-land", "run", r["op"], "scheduler", X, Y, "land"] and rec["message"] == "Why; $(it) is needed", "land: recorded, the message apart from the command", rec)
rc, again = lops("ann", "scheduler", X, Y, message="Why; $(it) is needed")
check(rc == 0 and again["op"] == r["op"] and again["started"] is False, "land: the same call again follows the same operation", again)
rc, no = lops("ann", "scheduler", Y, X)
check(rc != 0 and r["op"] in no["error"], "land: another one waits its turn", no)
rc, r = lops("ann", "cascade", X, Y, "--check")
check(rc == 0 and json.loads((Path(T) / "ops-land" / f"{r['op']}.json").read_text())["asked"][3] == "check", "land: another repository does not wait", r)
for bad in (("ann", "cascade-publication", X, Y), ("ann", "cascade", X[:7], Y), ("ann", "cascade", X, "main"), ("a b", "cascade", X, Y), ("ann", "cascade", X, Y, "--force")):
    check(lops(*bad)[0] != 0, f"land: refused {bad[1:]}")

# ---- the deploy guard and alerts (Owner, 19 Dec 2026)
JA = Path(T) / "jobs-active.json"
GENV = dict(ENV, CASCADE_OPS_JOBS_ACTIVE=str(JA), CASCADE_OPS_DIR=T + "/ops-guard", CASCADE_OPS_ALERTS=T + "/alerts.json")


def gops(*a, **env):
    r = subprocess.run([sys.executable, "-I", str(OPS), *a], capture_output=True, text=True, env=dict(GENV, **env))
    return r.returncode, json.loads(r.stdout.strip().splitlines()[-1])


JA.write_text(json.dumps({"running": 1, "queued": 1, "running_by_class": {"research": 1},
                          "queued_by_class": {"research": 1}, "jobs": [{"class": "research", "commission": "B070"}]}))
rc, r = gops("deploy", "x", "e53e24c", "60")
check(rc != 0 and "deploy guard" in r.get("error", "") and "B070" in r["error"],
      "guard: a gateway-restarting step is refused while research jobs run, naming their commissions", r)
rc, r = gops("deploy", "x", "e53e24c")
check(rc != 0 and "deploy guard" in r.get("error", ""), "guard: all steps (the default) count as restarting", r)
rc, r = gops("deploy", "x", "e53e24c", "50")
check(rc == 0, "guard: a step that restarts nothing goes ahead beside research", r)
rc, r = gops("deploy", "x", "e53e24c", "--when-idle", "60")
grec = json.loads((Path(T) / "ops-guard" / f"{r['op']}.json").read_text()) if rc == 0 else {}
check(rc == 0 and r["when_idle"] is True and grec.get("when_idle") is True,
      "guard: when_idle records the deploy to wait in its own unit", r)
JA.write_text(json.dumps({"running": 0, "queued": 0, "running_by_class": {}, "queued_by_class": {}, "jobs": []}))
rc, r = gops("deploy", "x", "e53e24c", "60", CASCADE_OPS_TEST_BUSY="1")
check(rc != 0 and "one deploy or e2e at a time" in r.get("error", ""), "guard: refused while another deploy runs", r)
rc, r = gops("deploy", "x", "e53e24c", "60")
check(rc == 0, "guard: with research idle and nothing else running, the deploy goes ahead", r)
for bad in (["--force"], ["--interrupt"]):
    rc, r = gops("deploy", "x", "e53e24c", *bad)
    check(rc != 0, f"guard: no override option ({bad[0]}) exists over ops", r)

Path(T, "drill.json").write_text(json.dumps({"at": "2020-01-01T00:00:00Z", "ok": False,
                                             "checks": {"offsite": {"ok": False, "detail": "remote behind"}}}))
rc, r = gops("alerts", "--write", CASCADE_OPS_TEST_FAILED='["cascade-backup.service"]',
             CASCADE_OPS_TEST_UNIT=json.dumps({"cascade-backup.service": {"result": "exit-code"}}))
keys = [x["key"] for x in r.get("alerts", [])]
check(rc == 0 and "unit-failed:cascade-backup.service" in keys and "drill-failed" in keys,
      "alerts: a failed unit and a failed drill are reported by key", keys)
check(json.loads(Path(T, "alerts.json").read_text())["alerts"] == r["alerts"], "alerts --write saves the snapshot")
Path(T, "drill.json").write_text(json.dumps({"at": "2020-01-01T00:00:00Z", "ok": True, "checks": {}}))
rc, r = gops("alerts", CASCADE_OPS_TEST_UNIT=json.dumps({"cascade-backup.service": {
    "result": "success", "last_ended": "Wed 2020-01-01 00:00:00 UTC"}}))
keys = [x["key"] for x in r.get("alerts", [])]
check(keys == ["backup-stale", "drill-stale"], "alerts: an old successful backup and an old drill are stale", keys)

# ---- cascade-ops: what it accepts
rc, r = ops("deploy", "lead-engineer", "e53e24c", "60", "65")
check(rc == 0 and r["op"].startswith("deploy-") and r["then_e2e"] is True, "deploy of a commit id and steps: recorded, e2e follows", r)
rec = json.loads((Path(T) / "ops" / f"{r['op']}.json").read_text())
check(rec["argv"][1:] == ["--by", "lead-engineer via gateway", "e53e24c", "60", "65"], "apply.sh gets --by NAME via gateway, the commit and the steps only", rec["argv"])
rc, r2 = ops("deploy", "x", "e53e24c", "--no-e2e")
check(rc == 0 and r2["then_e2e"] is False, "--no-e2e is the only option", r2)
for args, why in ((["deploy", "x", "main"], "a branch name"), (["deploy", "x", "e53e24c", "10"], "step 10 (SSH hardening)"),
                  (["deploy", "x", "e53e24c", "--unmerged", "why"], "--unmerged"),
                  (["deploy", "x", "e53e24c", "--rollback", "why"], "--rollback"),
                  (["deploy", "x y", "e53e24c"], "a name with a space"), (["deploy", "x", "E53E24C;rm"], "shell text"),
                  (["e2e", "x", "bank", "draw-genuine"], "an unknown e2e step"), (["deploy-log", "9999"], "a huge log"),
                  (["status", "../../etc/passwd"], "a path as op id"), (["reconcile"], "an operation it does not have"),
                  (["_run", "nope"], "a bad op id to the unit entry")):
    rc, r = ops(*args)
    check(rc != 0 and r["ok"] is False, f"refuses {why}", r)
rc, r = ops("e2e", "lead-engineer", "auth", "commission")
check(rc == 0 and r["op"].startswith("e2e-"), "e2e with named steps", r)
rc, r = ops("status")
check(rc == 0 and len(r["ops"]) == 3 and all("argv" not in o for o in r["ops"]), "status lists operations", r)
rc, r = ops("status", rec["op"])
check(rc == 0 and r["state"] == "starting" and r["log_tail"] == [], "status of one operation", r)

# ---- the backup drill: one at a time, its result attached to its status
rc, r = ops("backup-drill", "lead-engineer")
check(rc == 0 and r["op"].startswith("backup-"), "backup-drill starts an operation", r)
drec = json.loads((Path(T) / "ops" / f"{r['op']}.json").read_text())
check(drec["argv"][-1] == "drill" and drec["argv"][0].endswith("cascade-backup"), "it runs cascade-backup drill and nothing else", drec["argv"])
rc, r2 = ops("backup-drill", "lead-engineer")
check(rc != 0 and "already running" in r2.get("error", ""), "a second drill while one runs is refused", r2)
rc, r3 = ops("backup-drill", "x", "--now")
check(rc != 0, "backup-drill takes no options", r3)
def drilled(at):
    Path(T, "drill.json").write_text(json.dumps({"at": at, "ok": False, "checks": {"offsite": {"ok": False, "detail": "remote behind"}}}))


drilled("2026-12-25T13:15:27Z")
drec.update(state="done", exit=1, outcome="drill failed", started_at="2026-12-25T13:04:15Z", finished_at="2026-12-25T13:15:28Z")
(Path(T) / "ops" / f"{drec['op']}.json").write_text(json.dumps(drec))
rc, r4 = ops("status", drec["op"])
check(rc == 0 and r4["drill"]["checks"]["offsite"]["detail"] == "remote behind", "status of a finished drill carries DRILL.json", r4)
drilled("2026-12-26T01:59:11Z")
rc, r4 = ops("status", drec["op"])
check(rc == 0 and "checks" not in r4["drill"] and "another run" in r4["drill"]["error"], "a later drill's result is not given as this one's", r4)
script = Path(T, "drill.sh")
script.write_text(f"""#!/bin/sh
printf '{{"at": "%s", "ok": true, "checks": {{}}}}' "$(date -u +%FT%TZ)" > {T}/drill.json
""")
drec.update(state="starting", argv=["/bin/sh", str(script)]); [drec.pop(k) for k in ("started_at", "finished_at")]
(Path(T) / "ops" / f"{drec['op']}.json").write_text(json.dumps(drec))
subprocess.run([sys.executable, "-I", str(OPS), "_run", drec["op"]], env=ENV)
drilled("2027-01-26T01:59:11Z")
rc, r4 = ops("status", drec["op"])
check(rc == 0 and r4["drill"].get("ok") is True, "a drill keeps its own result when another follows", r4)
rc, r4 = ops("status")
check(all("drill" not in o for o in r4["ops"]), "the list of operations leaves results out", r4)

# ---- the native check: a registered build id only, one at a time, its RESULT.json attached to its status
rc, r = ops("native-check", "lead-engineer", "1.0.1+lean4.36.0")
check(rc == 0 and r["op"].startswith("native-"), "native-check starts an operation", r)
nrec = json.loads((Path(T) / "ops" / f"{r['op']}.json").read_text())
check(nrec["argv"][0].endswith("cascade-native-check") and nrec["argv"][1] == "1.0.1+lean4.36.0"
      and nrec["argv"][2].endswith(r["op"]) and len(nrec["argv"]) == 3, "it runs cascade-native-check BUILD OUT and nothing else", nrec["argv"])
rc, r2 = ops("native-check", "lead-engineer", "1.0.0+lean4.35.0")
check(rc != 0 and "already running" in r2.get("error", ""), "a second native check while one runs is refused", r2)
for args, why in ((["native-check", "x", "v1.0.0"], "a tag instead of a build id"),
                  (["native-check", "x", "1.0.1+lean4.36.0;rm"], "shell text in the build"),
                  (["native-check", "x", "../../etc"], "a path"),
                  (["native-check", "x", "1.0.1+lean4.36.0", "--paranoid"], "an unknown option")):
    rc, rr = ops(*args)
    check(rc != 0 and rr["ok"] is False, f"native-check refuses {why}", rr)
outd = Path(nrec["argv"][2]) / "nc"; outd.mkdir(parents=True)
(outd / "RESULT.json").write_text(json.dumps({"title": "lean ✓ con-leche ✓ con-ron ✓ paranoid ✓ lean4lean ✓ nanoda skipped (needs >33 GiB)",
                                              "conclusion": "success", "kernels": []}))
nrec.update(state="done", exit=0, outcome="ok")
(Path(T) / "ops" / f"{nrec['op']}.json").write_text(json.dumps(nrec))
rc, r3 = ops("status", nrec["op"])
check(rc == 0 and r3["native_check"]["conclusion"] == "success" and "nanoda skipped" in r3["native_check"]["title"],
      "status of a finished native check carries its RESULT.json", r3)
def rel(*a):
    r = subprocess.run([sys.executable, "-I", str(OPS), "release", *a], capture_output=True, text=True, env=dict(ENV, CASCADE_OPS_DIR=T + "/ops-release"))
    return r.returncode, json.loads(r.stdout)


for what, given in (("kernels", ["v1.0.1"]), ("foundation", ["1.0.1"]), ("bundle", ["1.0.2", "a" * 40]), ("publish", ["release-20260101T000000Z-aaaaaa"])):
    rc, rr = rel("lead-engineer", what, *given)
    argv = json.loads(Path(T, "ops-release", f"{rr['op']}.json").read_text())["argv"] if rc == 0 else None
    check(rc == 0 and argv == ["/usr/local/sbin/cascade-release", what, rr["op"], *given], f"release {what} runs cascade-release with exactly that", argv or rr)
for args, why in ((["kernels", "--upload-pack=x"], "an option as a ref"), (["kernels", "a/../b"], "a path"), (["foundation", "1.0.1;rm"], "shell text"), (["bundle", "1.0.2"], "a bundle of no commit"),
                  (["bundle", "1.0.2", "main"], "a branch for a commit"), (["publish", "native-20260101T000000Z-aaaaaa"], "another operation's result"), (["adopt", "1.0.1"], "anything else")):
    rc, rr = rel("x", *args)
    check(rc != 0 and rr["ok"] is False, f"release refuses {why}", rr)
rc, r4 = ops("native-check", "lead-engineer", "1.0.1+lean4.36.0", "--include-nanoda")
check(rc == 0 and json.loads((Path(T) / "ops" / f"{r4['op']}.json").read_text())["argv"][-1] == "--include-nanoda",
      "--include-nanoda is passed through", r4)

# a check that passed is named again only for the same build id and the same tools
Path(T, "found/1.0.1+lean4.36.0-aaaa").mkdir(parents=True); Path(T, "found/1.0.1+lean4.36.0").symlink_to("1.0.1+lean4.36.0-aaaa")
Path(T, "src/scripts").mkdir(parents=True, exist_ok=True); tool = Path(T, "src/scripts/native_check.py"); tool.write_text("1")
Path(T, "native-tool").write_text("1")
IDENTITY = json.dumps({"toolchain": {"elan": "leanprover/lean4:v4.36.0"}})
Path(T, "found/1.0.1+lean4.36.0-aaaa/identity.json").write_text(IDENTITY)
TC = Path(T, "elan/toolchains/leanprover--lean4---v4.36.0"); (TC / "bin").mkdir(parents=True); (TC / "lib/lean").mkdir(parents=True)
(TC / "bin/lake").write_text("1"); lib = TC / "lib/lean/libleanshared.so"; lib.write_text("1")
NENV = dict(ENV, CASCADE_OPS_DIR=T + "/ops-native", CASCADE_OPS_FOUNDATIONS=T + "/found", CASCADE_OPS_NATIVE=T + "/native-tool")


def native(*a, finish=None):
    r = json.loads(subprocess.run([sys.executable, "-I", str(OPS), "native-check", "x", "1.0.1+lean4.36.0", *a],
                                  capture_output=True, text=True, env=NENV).stdout.strip().splitlines()[-1])
    if finish and r.get("started"):
        f = Path(T, "ops-native", r["op"] + ".json"); rec = json.loads(f.read_text())
        rec.update(state="done", exit=0, native_conclusion=finish, outcome="x"); f.write_text(json.dumps(rec))
        d = Path(rec["argv"][2]) / "nc"; d.mkdir(parents=True); (d / "RESULT.json").write_text("{}")
    return r


r = native(finish="neutral")
r1 = native(finish="success")
check(r["started"] and r1["started"], "an incomplete native check is not evidence: the next one runs", r1)
r2 = native()
check(r2.get("reused") is True and r2["op"] == r1["op"] and r2["started"] is False, "one that passed is named for the same build and tools", r2)
check(native("--include-nanoda", finish="neutral")["started"], "but not for a kernel it did not run")
check(native("--again", finish="neutral")["started"], "and --again runs it anew")
tool.write_text("2")
check(native(finish="neutral")["started"], "a changed tool asks for a new check")
tool.write_text("1"); lib.write_text("2")
check(native(finish="neutral")["started"], "so does a changed kernel library under the same toolchain name")
lib.write_text("1"); check(native().get("reused") is True, "with everything as it was, the pass is named again")
Path(T, "found/1.0.1+lean4.36.0-bbbb").mkdir(); Path(T, "found/1.0.1+lean4.36.0-bbbb/identity.json").write_text(IDENTITY); Path(T, "found/1.0.1+lean4.36.0").unlink(); Path(T, "found/1.0.1+lean4.36.0").symlink_to("1.0.1+lean4.36.0-bbbb")
check(native(finish="neutral")["started"], "and so does another build under the same name")
Path(T, "found/1.0.1+lean4.36.0").unlink()
check(native()["started"], "without the build's identity nothing is reused")

# ---- the ops scope
Path(T, "gw").mkdir(parents=True, exist_ok=True)
check("ops" in C.SCOPES and "ops" not in O.OWNER_GRANTABLE, "ops is a permission, never a box on Cascade Lab's approval page")
tools = A.ops_mcp._tool_manager._tools
check(set(tools) == set(gateway_ops.NEEDS) == set(A.OPS_REST), "every ops tool says which capability it asks for, and is on REST", set(tools) ^ set(gateway_ops.NEEDS))
check(not any(n.startswith("ops_") for n in A.mcp._tool_manager._tools), "Cascade Lab lists none of them")
check(all(k in A.REST for k in ("ops_deploy", "ops_status", "ops_scheduler_status", "ops_scheduler_deploy")), "ops tools are REST operations too")



async def call(name, **k):
    return await tools[name].fn(**k)


A.PRINCIPAL.set(C.Principal("t1", "oauth:Claude", ["inspect", "source", "experiment", "lean", "bank", "memory", "library"]))
try:
    asyncio.run(call("ops_status")); check(False, "a research connection is refused ops")
except C.Forbidden as e:
    check("ops" in str(e), "a research connection is refused ops", e)
for name, args in (("ops_scheduler_status", {}), ("ops_scheduler_deploy", {"commit":"b"*40}), ("ops_deploy_plan", {}),
                   ("ops_deploy", {"commit": "e53e24c", "plan": "0" * 20})):
    try:
        asyncio.run(call(name, **args))
        check(False, "research grant cannot use "+name)
    except C.Forbidden:
        check(True, "research grant cannot use "+name)
AX.start("t2", "lead-engineer-cloud", dict.fromkeys(AX.BASE), "test")
A.PRINCIPAL.set(C.Principal("t2", "lead-engineer-cloud", ["ops"], connection="t2"))
# Step selection must be checked before starting an operation on either transport.
from unittest.mock import AsyncMock, patch

for interface, invoke in (("MCP", lambda name: tools[name].fn),
                          ("REST", lambda name: A.REST[name][0])):
    for name, kwargs, selected in (("ops_deploy", {"commit": "e53e24c"}, ["65", "60"]),
                                   ("ops_e2e", {}, ["auth", "commission"])):
        fn = invoke(name)
        prefix = (name[4:], "lead-engineer-cloud", *kwargs.values())
        for bad in ([], ["--no-e2e"], [""], {}, "60", [None]):
            with patch.object(gateway_ops, "_ops", new_callable=AsyncMock) as run:
                try:
                    asyncio.run(fn(**kwargs, steps=bad))
                    refused = False
                except C.GatewayError as exc:
                    refused = "steps" in str(exc)
                check(refused and not run.called, f"{interface} {name} refuses {bad!r} before execution")
        for args, tail in (({}, ()), ({"steps": None}, ()), ({"steps": selected}, tuple(selected))):
            with patch.object(gateway_ops, "_ops", new_callable=AsyncMock) as run:
                asyncio.run(fn(**kwargs, **args))
                run.assert_awaited_once_with(*prefix, *tail, timeout=90)
                check(True, f"{interface} {name} preserves selection {args}")
    with patch.object(gateway_ops, "_ops", new_callable=AsyncMock) as run:
        asyncio.run(invoke("ops_deploy")(commit="e53e24c", steps=["60"], then_e2e=False))
        run.assert_awaited_once_with("deploy", "lead-engineer-cloud", "e53e24c", "--no-e2e", "60", timeout=90)
        check(True, f"{interface} explicit then_e2e flag remains independent of steps")
    with patch.object(gateway_ops, "_ops", new_callable=AsyncMock) as run:
        asyncio.run(invoke("ops_deploy")(commit="e53e24c", plan="0" * 20))
        run.assert_awaited_once_with("deploy", "lead-engineer-cloud", "e53e24c", "--plan", "0" * 20, timeout=90)
        run.reset_mock(); asyncio.run(invoke("ops_deploy_plan")())
        run.assert_awaited_once_with("deploy-plan", timeout=120)
        run.reset_mock(); refused = 0
        for name, args in (("ops_deploy", {"commit": "e53e24c", "plan": "--no-e2e"}), ("ops_deploy", {"commit": "e53e24c", "plan": ""}),
                           ("ops_deploy_plan", {"commit": "--fetch"})):
            try:
                asyncio.run(invoke(name)(**args))
            except C.GatewayError:
                refused += 1
        check(refused == 3 and not run.called, f"{interface} takes a plan's digest, never an option in its place")

rc, result = gops("scheduler-deploy", "agent", "a"*40, CASCADE_OPS_TEST_BUSY="1")
check(rc != 0 and "progress" in result["error"], "Scheduler refuses an overlapping deploy", result)
for bad in ("main", "abc1234", "f"*40+"\n", "../branch", "--rollback"):
    check(ops("scheduler-deploy", "agent", bad)[0] != 0, "Scheduler requires exact SHA")
r = asyncio.run(call("ops_scheduler_deploy", commit="a"*40))
record = json.loads((Path(T) / "ops" / (r["op"]+".json")).read_text())
check(record["argv"] == ["/usr/local/sbin/cascade-scheduler","a"*40] and record["by"] == "lead-engineer-cloud"
      and record["then_e2e"] is False, "Scheduler dispatch is fixed and attributed")
r = asyncio.run(call("ops_deploy", commit="e53e24c", steps=["60"]))
check(r["op"].startswith("deploy-"), "an ops token deploys through cascade-ops", r)
check(json.loads((Path(T) / "ops" / f"{r['op']}.json").read_text())["by"] == "lead-engineer-cloud", "the deploy log names the connection")
try:
    asyncio.run(call("ops_deploy", commit="e53e24c", steps=["00"])); check(False, "step 00 refused")
except C.GatewayError as e:
    check("steps" in str(e), "cascade-ops' refusal reaches the caller with its reason", e)
AX.start("t3", "admin", dict.fromkeys(AX.BASE), "test")
A.PRINCIPAL.set(C.Principal("t3", "admin", ["admin"], connection="t3"))
check(asyncio.run(call("ops_status"))["ok"], "admin tokens reach the ops tools, with the permissions they were given")
# Housekeeping and going back: who may, and what reaches cascade-ops. The store of permissions is a stand-in here.
import types  # noqa: E402
HELD, plan = {("read", None)}, "branches-cascade-20260101T000000Z-0011aabb"


def require(p, capability, resource=None):
    if (capability, resource) not in HELD:
        raise C.Forbidden(f"no {capability} {resource}")


gateway_ops.AX, kept = types.SimpleNamespace(require=require, actor=lambda p: f"{p.name}:abcd1234"), gateway_ops.AX
who = "admin:abcd1234"
for name, args, sent, grant in (
        ("ops_branches", {"repository": "cascade", "branches": ["a", "b"]}, ("branches", who, "cascade", "a", "b"), ("read", None)),
        ("ops_branches_delete", {"plan": plan}, ("branches-delete", who, plan), ("branches", "cascade")),
        ("ops_diagnose", {"unit": "cascade-bank", "lines": 5}, ("diagnose", "cascade-bank", "5"), ("read", None)), ("ops_diagnose", {}, ("diagnose",), ("read", None)),
        ("ops_restart", {"unit": "cascade-gateway"}, ("restart", who, "cascade-gateway"), ("services", None)),
        ("ops_disk", {}, ("disk", who), ("read", None)), ("ops_disk_cleanup", {"plan": "disk-x"}, ("disk-cleanup", who, "disk-x"), ("services", None)),
        ("ops_recover", {"repository": "cascade"}, ("recover", who, "cascade"), ("read", None)),
        ("ops_recover", {"repository": "scheduler", "commit": "a" * 40}, ("recover", who, "scheduler", "a" * 40), ("recover", "scheduler"))):
    for interface, invoke in (("MCP", lambda name: tools[name].fn), ("REST", lambda name: A.REST[name][0])):
        with patch.object(gateway_ops, "_ops", new_callable=AsyncMock) as run:
            HELD.clear(); HELD.update({("read", None), ("branches", "scheduler"), ("recover", "cascade")} - {grant})
            try:
                asyncio.run(invoke(name)(**args)); without = True
            except C.Forbidden:
                without = run.called
            HELD.add(grant); asyncio.run(invoke(name)(**args))
            check(not without and run.await_args.args == sent, f"{interface} {name}: only with {grant[0]} {grant[1] or ''}, and exactly what was asked", run.await_args)
HELD.update({("services", None), ("branches", "cascade")})
for name, args in (("ops_branches", {"repository": "--x"}), ("ops_branches", {"repository": "cascade", "branches": ["--force"]}), ("ops_branches_delete", {"plan": "disk-20260101T000000Z-0011aabb"}),
                   ("ops_branches", {"repository": "cascade", "branches": "main"}), ("ops_restart", {"unit": ""}), ("ops_restart", {"unit": "--check"}), ("ops_disk_cleanup", {"plan": None})):
    with patch.object(gateway_ops, "_ops", new_callable=AsyncMock) as run:
        try:
            asyncio.run(tools[name].fn(**args)); stopped = False
        except C.GatewayError:
            stopped = not run.called
        check(stopped, f"{name} refuses {args} before anything runs")
gateway_ops.AX = kept

# ---- the --ops connect code adds ops to an OAuth grant; an ordinary code doesn't; the page never offers it
import base64, hashlib, re  # noqa: E402
from starlette.applications import Starlette  # noqa: E402
from starlette.testclient import TestClient  # noqa: E402
tc = TestClient(Starlette(routes=O.ROUTES))
cl = tc.post("/oauth/register", json={"client_name": "Claude", "redirect_uris": ["https://claude.ai/cb"]}).json()


def connect(code, asked=("inspect", "lean", "ops")):
    v = "v" * 50
    ch = base64.urlsafe_b64encode(hashlib.sha256(v.encode()).digest()).rstrip(b"=").decode()
    page = tc.get("/oauth/authorize", params={"client_id": cl["client_id"], "redirect_uri": "https://claude.ai/cb",
                                              "response_type": "code", "code_challenge": ch,
                                              "code_challenge_method": "S256", "scope": " ".join(asked)})
    req = re.search(r'name="req" value="([^"]+)"', page.text)[1]
    r = tc.post("/oauth/authorize", data={"req": req, "code": code, "scope": list(asked)}, follow_redirects=False)
    authz = re.search(r"code=([^&]+)", r.headers["location"])[1]
    t = tc.post("/oauth/token", data={"grant_type": "authorization_code", "code": authz, "client_id": cl["client_id"],
                                      "redirect_uri": "https://claude.ai/cb", "code_verifier": v}).json()
    return page.text, t


page, t = connect(O.new_connect_code(5, ops=True))
check('value="ops"' not in page, "the approval page never offers ops, even when a client asks for it")
check("ops" in t["scope"].split() and "lean" in t["scope"].split(), "a --ops code adds ops to the connection", t)
check("ops" in C.authenticate("Bearer " + t["access_token"]).scopes, "its access token carries ops")
r = tc.post("/oauth/token", data={"grant_type": "refresh_token", "refresh_token": t["refresh_token"],
                                  "client_id": cl["client_id"]}).json()
check("ops" in r["scope"].split(), "a refresh keeps ops", r)
_, t2 = connect(O.new_connect_code(5))
check("ops" not in t2["scope"].split(), "an ordinary code never grants ops, whatever the client asks", t2)
# 4 Dec regression (notes S-9): a re-approval with an ordinary code gives a grant without ops; the earlier --ops grant
# is untouched and still refreshes with ops. Losing ops on reconnect is the client switching grants, not the server.
check("ops" not in C.authenticate("Bearer " + t2["access_token"]).scopes, "the re-approved grant has no ops")
r2 = tc.post("/oauth/token", data={"grant_type": "refresh_token", "refresh_token": r["refresh_token"],
                                   "client_id": cl["client_id"]}).json()
check("ops" in r2["scope"].split(), "the earlier --ops grant still refreshes with ops after a re-approval", r2)
r3 = tc.post("/oauth/token", data={"grant_type": "refresh_token", "refresh_token": r2["refresh_token"], "scope": "inspect lean",
                                   "client_id": cl["client_id"]}).json()
check("ops" not in r3["scope"].split(), "a refresh that asks for fewer scopes narrows the grant (RFC 6749 6)", r3)

# ---- release (Owner, 6 Dec 2026): like ops, added only by a server-made code, never offered by the page
page, t7 = connect(O.new_connect_code(5, release=True), asked=("inspect", "lean", "release"))
check('value="release"' not in page, "the approval page never offers release, even when a client asks for it")
check("release" in t7["scope"].split() and "ops" not in t7["scope"].split(), "a --release code adds release only", t7)
_, t8 = connect(O.new_connect_code(5), asked=("inspect", "lean", "release"))
check("release" not in t8["scope"].split(), "an ordinary code never grants release", t8)

code = O.new_connect_code(5)
connect(code)
try:
    connect(code); check(False, "a code is single use")
except Exception:
    check(True, "a code is single use")

# ---- the Cascade Ops connector (/ops/mcp): ops tools only; its OAuth grant is ops-only and needs an --ops code
def connect_ops(code):
    v = "w" * 50
    ch = base64.urlsafe_b64encode(hashlib.sha256(v.encode()).digest()).rstrip(b"=").decode()
    page = tc.get("/oauth/authorize", params={"client_id": cl["client_id"], "redirect_uri": "https://claude.ai/cb",
                                              "response_type": "code", "code_challenge": ch, "code_challenge_method": "S256",
                                              "resource": O.OPS_RESOURCE, "scope": "inspect lean bank"})
    req = re.search(r'name="req" value="([^"]+)"', page.text)[1]
    r = tc.post("/oauth/authorize", data={"req": req, "code": code, "scope": ["inspect", "bank"]}, follow_redirects=False)
    if r.status_code != 302:
        return page.text, r.text, None
    authz = re.search(r"code=([^&]+)", r.headers["location"])[1]
    t = tc.post("/oauth/token", data={"grant_type": "authorization_code", "code": authz, "client_id": cl["client_id"],
                                      "redirect_uri": "https://claude.ai/cb", "code_verifier": v}).json()
    return page.text, r.text, t


plain = O.new_connect_code(5)
page, body, t7 = connect_ops(plain)
check("Connect to Cascade Ops" in page and 'name="scope"' not in page, "the Ops approval page offers no permission boxes", page[:200])
check(t7 is None and "needs a code made with connect-code --ops" in body, "the Ops connector refuses an ordinary code", body[:200])
_, _, t8 = connect_ops(O.new_connect_code(5, ops=True))
check(t8 and t8["scope"].split() == ["ops"], "an --ops code gives the Ops connector ops and nothing else, whatever is asked", t8)
_, t9 = connect(plain)
check("ops" not in t9["scope"].split(), "the refused ordinary code was not spent, and still never grants ops on /mcp", t9)
r8 = tc.post("/oauth/token", data={"grant_type": "refresh_token", "refresh_token": t8["refresh_token"],
                                   "client_id": cl["client_id"]}).json()
check(r8["scope"].split() == ["ops"], "an Ops grant refreshes ops-only", r8)
meta = tc.get("/.well-known/oauth-protected-resource/ops/mcp").json()
check(meta["resource"] == O.OPS_RESOURCE and meta["scopes_supported"] == ["ops"], "the Ops resource metadata", meta)
check("oauth-protected-resource/ops/mcp" in O.www_authenticate(path="/ops/mcp")
      and "oauth-protected-resource/mcp" in O.www_authenticate(path="/mcp"), "401s point each endpoint at its own metadata")
gw = TestClient(A.app)
r = gw.post("/ops/mcp", json={"jsonrpc": "2.0", "id": 1, "method": "tools/list"},
            headers={"Accept": "application/json, text/event-stream", "Host": "localhost"})
check(r.status_code == 401 and "ops/mcp" in r.headers.get("www-authenticate", ""), "/ops/mcp needs a token and says where to get one",
      (r.status_code, r.headers.get("www-authenticate")))
with TestClient(A.app) as gw:
    r = gw.post("/ops/mcp", json={"jsonrpc": "2.0", "id": 1, "method": "tools/list"},
                headers={"Accept": "application/json, text/event-stream", "Host": "127.0.0.1:8471",
                         "Authorization": "Bearer " + t8["access_token"], "MCP-Protocol-Version": "2025-06-18"})
    names = sorted(x["name"] for x in r.json()["result"]["tools"]) if r.status_code == 200 else r.text[:300]
    check(r.status_code == 200 and "ops_deploy" in names and "lean_check" not in names, "an Ops token lists the ops tools over /ops/mcp", names)
    r = gw.post("/mcp", json={"jsonrpc": "2.0", "id": 1, "method": "tools/list"},
                headers={"Accept": "application/json, text/event-stream", "Host": "127.0.0.1:8471",
                         "Authorization": "Bearer " + t8["access_token"], "MCP-Protocol-Version": "2025-06-18"})
    check(r.status_code == 200 and len(r.json()["result"]["tools"]) > 50, "/mcp still serves the full research server", r.status_code)
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
