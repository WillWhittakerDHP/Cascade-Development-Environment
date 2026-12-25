"""workspace_list is compact, filtered and paged (#275); a known workspace is still found past page one.
    python3 CascadeServer/tests/workspace_list_test.py   (needs the gateway's requirements; no server, no jobs run)

On 7 Dec 2026 a fresh agent's workspace_list returned ~144k characters (one full block per workspace on the
server). The default is now a page of compact entries, most recently used first; full=true keeps every field.
"""
import asyncio, json, os, shutil, sys, tempfile
from pathlib import Path
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[2]
T = Path(tempfile.mkdtemp(prefix="wslist-test-"))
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


def ws(name, used, build="1.0.1+lean4.36.0", release="1.0.1", commission=None, retired=None):
    m = {"ws": name, "branch": f"lab/{name}", "release": release, "foundation": build, "build_id": build + "-x",
         "toolchain": "t", "created_by": "oauth:Claude", "created_at": "2026-12-01T00:00:00Z", "last_used_at": used,
         "purpose": "p" * 300, "pinned": "ordinary"}
    if commission:
        m["commission"] = commission
    if retired:
        m["retired_at"] = retired
    C.ws_meta_path(name).parent.mkdir(parents=True, exist_ok=True)
    C.ws_meta_path(name).write_text(json.dumps(m))


# 120 busy workspaces used recently, and the one an investigator wants to resume, used long ago
for i in range(120):
    ws(f"busy-{i:03d}", f"2026-12-08T{i // 60:02d}:{i % 60:02d}:00Z", commission="B1-A07" if i % 2 else None)
ws("formal-readings-factors", "2026-11-20T10:00:00Z", commission="B1-A09")
ws("old-pin", "2026-12-07T05:00:00Z", build="1.0.0+lean4.35.0", release="1.0.0")
ws("gone", "2026-12-07T00:00:00Z", retired="2026-12-07T01:00:00Z")

A.PRINCIPAL.set(C.Principal("t1", "formalizer", ["lean", "experiment", "inspect"]))
C.ENGINEERING.set(True)          # paging over everything; an investigator's own list is at the end
tools = A.mcp._tool_manager._tools


def call(name, **k):
    return tools[name].fn(**k)


d = call("workspace_list")
check(d["total"] == 123 and d["live"] == 122 and len(d["workspaces"]) == C.WS_LIST_LIMIT and d["next_offset"] == 50,
      "default: one page of 50 of 123, with next_offset", {k: v for k, v in d.items() if k != "workspaces"})
check(set(d["workspaces"][0]) <= set(C.COMPACT) | {"retired_at"} and "purpose" not in d["workspaces"][0],
      "default entries are compact", d["workspaces"][0])
size, full_size = len(json.dumps(d)), len(json.dumps(C.list_ws()))
check(size < 12000 and size * 2 < full_size, f"default page is small ({size} chars; the old full listing: {full_size})")
check(d["workspaces"][0]["ws"] == "busy-119", "most recently used first", d["workspaces"][0])
names = {w["ws"] for w in d["workspaces"]}
check("formal-readings-factors" not in names, "the workspace to resume is not on page one")

# the normal resume path: by name
r = call("workspace_list", name_prefix="formal-readings-factors")
check([w["ws"] for w in r["workspaces"]] == ["formal-readings-factors"] and r["next_offset"] is None,
      "resume: name_prefix finds the known workspace past page one", r)
check(r["workspaces"][0]["current_build"] is True and r["workspaces"][0]["branch"] == "lab/formal-readings-factors",
      "resume: the entry has what's needed to carry on", r)
# …and by paging to the end
seen, off = [], 0
while off is not None:
    p = call("workspace_list", offset=off)
    seen += [w["ws"] for w in p["workspaces"]]; off = p["next_offset"]
check(len(seen) == 123 == len(set(seen)) and "formal-readings-factors" in seen and seen[-1] == "gone",
      "paging with next_offset reaches every workspace once; retired ones come last", seen[-3:])

r = call("workspace_list", commission="B1-A09")
check([w["ws"] for w in r["workspaces"]] == ["formal-readings-factors"], "commission filter", r)
check(call("workspace_list", commission="B1-A07")["total"] == 60, "commission filter counts")
r = call("workspace_list", current_build=False)
check([w["ws"] for w in r["workspaces"]] == ["old-pin"], "current_build=false: live workspaces behind the build", r)
check(call("workspace_list", current_build=True)["total"] == 121, "current_build=true excludes retired and stale")
r = call("workspace_list", name_prefix="old-pin", full=True)["workspaces"][0]
check("purpose" not in r and r["build_currency"]["workspace_build"] == "1.0.0+lean4.35.0",
      "full=true gives every field but the purpose an older record holds, the build_currency notice included", r)
r = call("workspace_list", name_prefix="busy-", limit=5, offset=118)
check([w["ws"] for w in r["workspaces"]] == ["busy-001", "busy-000"] and r["next_offset"] is None, "last partial page", r)
for bad in ({"limit": 0}, {"limit": 501}, {"offset": -1}, {"limit": True}):
    try:
        call("workspace_list", **bad); check(False, f"refuses {bad}")
    except C.GatewayError:
        check(True, f"refuses {bad}")

# the REST route (what e2e uses) and the unchanged full ws_list
fn, _ = A.REST["workspace_list"]
r = fn(name_prefix="formal-")
check(r["workspaces"][0]["ws"] == "formal-readings-factors", "REST workspace_list takes the same arguments", r)
fn, _ = A.REST["ws_list"]
check(len(fn()) == 123, "REST ws_list (CLI) still lists everything in full")

C.ENGINEERING.set(False)
r = call("workspace_list", commission="B1-A07", limit=500)
check(r["total"] == 60 and {w["commission"] for w in r["workspaces"]} == {"B1-A07"}, "an investigator lists its commission's workspaces", r["total"])
check(call("workspace_list", limit=500)["total"] == 0, "and, naming none, none: one of no commission opens by its key alone")
check(len(fn()) == 0 and len(fn(commission="B1-A09")) == 1, "REST ws_list the same")
C.ENGINEERING.set(True)

published_tools = {t.name: t for t in asyncio.run(A.mcp.list_tools())}
status_tool = published_tools["workspace_status"]
check(status_tool.input_schema.get("required") == ["workspace"] and status_tool.annotations.read_only_hint,
      "MCP workspace_status requires one workspace and is marked read-only")
fn, writes = A.REST["workspace_status"]
with patch.object(C, "workspace_status", return_value={"head": "fixture"}) as status:
    check(call("workspace_status", workspace="old-pin") == fn(workspace="old-pin") == {"head": "fixture"}
          and not writes and status.call_count == 2,
          "MCP and read-only REST share the same workspace status operation")

print(f"== {P} passed, {F} failed"); shutil.rmtree(T, ignore_errors=True); sys.exit(1 if F else 0)
