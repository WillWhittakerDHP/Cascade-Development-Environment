"""A workspace pinned to a build that ordinary work no longer uses says so in every result.
    python3 CascadeServer/tests/build_currency_test.py   (needs the gateway's requirements; no server, no jobs run)

After an adoption, workspaces keep the build they were created on, so a check in an older workspace still passes,
against the older build. The gateway now adds `build_currency` to results from such a workspace and marks it in
workspace_list. Jobs are replaced by a stub here: what is tested is the notice, not Lean.
"""
import asyncio, json, os, shutil, sys, tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="currency-test-"))
SNAP = T / "src"
(SNAP / "scripts").mkdir(parents=True)
shutil.copy(REPO / "scripts/cascade_versions.py", SNAP / "scripts/cascade_versions.py")
(SNAP / "VERSIONS.json").write_text(json.dumps({
    "toolchains": {"lean4.35.0": {}, "lean4.36.0": {}},
    "foundations": {"S0": {"archive": "a", "archive_sha256": "x", "native_manifest_sha256": "y", "native_files": 1,
                           "runtime": {"build_key": "k"}},
                    "S1": {"archive": "b", "archive_sha256": "x", "native_manifest_sha256": "y", "native_files": 1,
                           "runtime": {"build_key": "k"}}},
    "cascade": {"active_release": "1.0.1",
                "releases": {"1.0.0": {"status": "adopted", "source": "S0", "builds": ["1.0.0+lean4.35.0"],
                                       "ordinary_build": "1.0.0+lean4.35.0"},
                             "1.0.1": {"status": "adopted", "source": "S1", "builds": ["1.0.1+lean4.36.0"],
                                       "ordinary_build": "1.0.1+lean4.36.0"}},
                "builds": {"1.0.0+lean4.35.0": {"release": "1.0.0", "toolchain": "lean4.35.0", "status": "verified"},
                           "1.0.1+lean4.36.0": {"release": "1.0.1", "toolchain": "lean4.36.0", "status": "verified"}}}}))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"), CASCADE_REPO_SNAPSHOT=str(SNAP))
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, core as C  # noqa: E402

P = F = 0


def check(c, n, x=""):
    global P, F
    P, F = P + bool(c), F + (not c); print(("PASS " if c else "FAIL ") + n + (f"  [{str(x)[:400]}]" if not c else ""))


def ws(name, build, release, kind=None, pinned=None):
    m = {"ws": name, "branch": f"lab/{name}", "release": release, "foundation": build, "build_id": build + "-x",
         "toolchain": "t", "created_by": "t", "created_at": "2026-12-01T00:00:00Z", "last_used_at": "x", "commission": "B1-A01"}
    if kind:
        m["kind"] = kind
    if pinned:
        m["pinned"] = pinned
    C.ws_meta_path(name).parent.mkdir(parents=True, exist_ok=True)
    C.ws_meta_path(name).write_text(json.dumps(m))


ws("fresh", "1.0.1+lean4.36.0", "1.0.1", pinned="ordinary")
ws("old", "1.0.0+lean4.35.0", "1.0.0")                     # made before `pinned` was recorded
ws("history", "1.0.0+lean4.35.0", "1.0.0", pinned="explicit")
ws("rel", "1.0.0+lean4.35.0", "1.0.0", kind="release")


async def fake_job(w, profile, args, stdin=None, timeout=3600, ticket=None):
    C.get_ws(w)
    return {"job": f"{w}-j", "exit": 0}, json.dumps({"ok": True, "modules": []}), ""

C.run_job = fake_job
A.PRINCIPAL.set(C.Principal("t1", "formalizer", ["lean", "experiment", "inspect"]))
tools = A.mcp._tool_manager._tools


def call(name, **k):
    return asyncio.run(tools[name].fn(**k)) if asyncio.iscoroutinefunction(tools[name].fn) else tools[name].fn(**k)


r = call("lean_check", workspace="fresh", files=["W/A.lean"])
check("build_currency" not in r, "a workspace on the ordinary build gets no notice", r)
r = call("lean_check", workspace="old", files=["W/A.lean"])
bc = r.get("build_currency") or {}
check(bc.get("workspace_build") == "1.0.0+lean4.35.0" and bc.get("ordinary_build") == "1.0.1+lean4.36.0"
      and bc.get("active_release") == "1.0.1", "lean_check in an older workspace names both builds", r)
check("migration assistant" in bc.get("notice", "") and "on purpose" not in bc.get("notice", ""),
      "the notice says not to port here and to report for migration", bc)
check(r["report"] == {"ok": True, "modules": []}, "the check's own report is unchanged", r)
for name, k in (("lean_snippet", {"code": "#check 1"}), ("lake", {"args": ["build"]}), ("lab", {"args": ["selftest"]}),
                ("evaluate_expression", {"expression": "1"})):
    r = call(name, workspace="old", **k)
    check("build_currency" in r, f"{name} in an older workspace carries the notice", r)
r = call("lean_check", workspace="history", files=["W/A.lean"])
check("on purpose" in r.get("build_currency", {}).get("notice", ""), "a deliberately pinned workspace is told so", r)
r = call("lean_check", workspace="rel", files=["W/A.lean"])
check("build_currency" not in r, "release workspaces (their branch's own toolchain) get no notice", r)

lst = {w["ws"]: w for w in call("workspace_list", commission="B1-A01", full=True)["workspaces"]}
check(lst["fresh"]["current_build"] is True and "build_currency" not in lst["fresh"], "workspace_list: current", lst["fresh"])
check(lst["old"]["current_build"] is False and lst["old"]["build_currency"]["workspace_build"] == "1.0.0+lean4.35.0",
      "workspace_list full=true carries the notice for the older workspace", lst["old"])
compact = {w["ws"]: w for w in call("workspace_list", commission="B1-A01")["workspaces"]}
check(compact["old"]["current_build"] is False and "build_currency" not in compact["old"],
      "compact workspace_list still marks current_build: false", compact["old"])
stale = call("workspace_list", commission="B1-A01", current_build=False)["workspaces"]
check({w["ws"] for w in stale} == {"old", "history", "rel"} or {w["ws"] for w in stale} == {"old", "history"},
      "current_build=false lists only the workspaces behind the ordinary build", stale)

# When the resolver can't answer (e.g. a registry mid-change), tools still work and say nothing.
real = C.ordinary_build_name
C.ordinary_build_name = lambda release=None: (_ for _ in ()).throw(RuntimeError("registry broken"))
r = call("lean_check", workspace="old", files=["W/A.lean"])
check("build_currency" not in r and r["report"]["ok"], "a resolver failure never blocks a tool", r)
C.ordinary_build_name = real

shutil.rmtree(T, ignore_errors=True)
print(f"\n{P} passed, {F} failed"); sys.exit(1 if F else 0)
