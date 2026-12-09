"""Lab usage (CE-15): call records keep attribution and safe values only; stopped jobs are logged; the report counts
instruments, attributes by participant only when supplied, and lists advertised instruments with no run.
    python3 CascadeServer/tests/usage_test.py"""
import asyncio, json, os, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="usage-test-"))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "state/gateway"), CASCADE_REPO_SNAPSHOT=str(HERE.parents[1]))
(T / "state/jobs").mkdir(parents=True)
(T / "state/gateway/workspaces").mkdir(parents=True)
sys.path.insert(0, str(HERE.parent / "gateway"))
from cascade_gateway import core as C, usage as U  # noqa: E402

P = F = 0


def ok(c, what, extra=""):
    global P, F
    P, F = P + bool(c), F + (not c)
    print(("PASS " if c else "FAIL ") + what + ("" if c else f"  [{extra}]"))


who = C.Principal("tok1", "Claude", ["lean"])
U.record("mcp", "lab", {"workspace": "b007-critic", "args": ["sql", "run", "x.json"], "commission": "B007",
                        "participant_id": "critic-2"}, who, "ok", None, 1.5)
U.record("mcp", "research_get", {"id": "card-1", "section": "claim"}, who, "ok", None, 0.1)
U.record("rest", "file_write", {"workspace": "e2e-a-1", "path": "x.lean", "content": "SECRET TEXT"}, who, "ok", None, 0.1)
U.record("mcp", "bank_open", {"family": "F-12", "commission": "B007", "participant_id": "banker-1"}, who, "error", "boom", 0.2)
U.record("mcp", "lab", {"workspace": "eng-x", "args": ["selftest", "sql"]}, None, "cancelled", None, 9)
lines = [json.loads(l) for f in sorted((T / "state/usage").glob("*.jsonl")) for l in f.read_text().splitlines()]
ok(len(lines) == 5, "one record per call", len(lines))
a = lines[0]
ok((a["tool"], a["instrument"], a["commission"], a["participant"], a["class"]) == ("lab", "sql run", "B007", "critic-2", "research"),
   "a lab call keeps its instrument and attribution", a)
ok(lines[1]["participant"] is None and lines[1]["args"] == {"id": "card-1", "section": "claim"}, "an unattributed read")
ok("SECRET" not in json.dumps(lines[2]) and lines[2]["class"] == "test", "text is never kept; e2e is a test", lines[2])
ok(lines[3]["args"] == {"keys": ["commission", "family", "participant_id"]} and lines[3]["outcome"] == "error",
   "bank calls keep argument names only", lines[3])
ok(lines[4]["outcome"] == "cancelled" and lines[4]["class"] == "engineering" and lines[4]["connection"] is None,
   "a cancelled engineering call without a principal is still recorded")

# jobs: a completed sql run in a research workspace created by a participant, a timeout, an e2e run
C.atomic_json(C.ws_meta_path("b007-critic"), {"ws": "b007-critic", "commission": "B007", "created_by_participant": "critic-2",
                                              "created_by": "oauth:Claude"})
day = __import__("time").strftime("%Y-%m-%d", __import__("time").gmtime())
now = C.now()
jobs = [{"job": "j1", "ws": "b007-critic", "profile": "lab", "exit": 0, "secs": 2, "at": now, "args": ["sql", "run", "x.json"]},
        {"job": "j2", "ws": "b007-critic", "profile": "lab", "exit": None, "outcome": "timeout", "secs": 3600, "at": now, "args": ["history", "words"]},
        {"job": "j3", "ws": "e2e-a-1", "profile": "lab", "exit": 0, "secs": 1, "at": now, "args": ["relational", "x"]},
        {"job": "j4", "ws": "b007-critic", "profile": "python", "exit": 1, "secs": 1, "at": now, "args": ["s.py"]}]
(T / "state/jobs" / f"{day}.jsonl").write_text("".join(json.dumps(j) + "\n" for j in jobs))
r = U.report(days=1)
ok(r["calls"]["total"] == 5 and r["calls"]["by_participant"].get("B007/critic-2") == 1
   and r["calls"]["by_participant"].get("(unattributed)") == 3, "calls by participant, unattributed counted", r["calls"]["by_participant"])
ok(len(r["calls"]["recent_failures"]) == 2, "failures listed (error and cancelled)")
bi = r["lab_jobs"]["by_instrument"]
ok(bi["sql run"]["runs"] == 1 and bi["sql run"]["workspace_creators"] == ["B007/critic-2"], "jobs by instrument, with the workspace's creator", bi)
ok(bi["history words"]["stopped"] == 1 and bi["history words"]["failed"] == 1, "a timed-out job is counted as stopped")
ok(bi["python_script"]["runs"] == 1, "python jobs counted")
caps = dict(U.capability_index())
ok("sql" in caps and caps["sql-explore"] == ["sql", "explore"], "capability index read from the registry's syntax", list(caps)[:5])
ok("sql" not in r["instruments"]["not_run_in_period"],
   "a run instrument is not listed as unused")
ok("observability" in r["instruments"]["not_run_in_period"], "an instrument with no run is listed")
ok("relational" not in r["instruments"]["not_run_in_period"] and "relational" in r["instruments"]["not_run_in_research_in_period"],
   "a run only in tests is unused in research")

# the MCP recorder: one record per call, errors included
os.environ.setdefault("CASCADE_HOSTNAME", "localhost")
from cascade_gateway import app as A  # noqa: E402
srv = A.RecordedMCP("t")


@srv.tool()
def echo(x: int, commission: str | None = None, participant_id: str | None = None) -> dict:
    if x < 0:
        raise ValueError("negative")
    return {"x": x}


before = sum(1 for f in (T / "state/usage").glob("*.jsonl") for _ in f.read_text().splitlines())
tok = A.PRINCIPAL.set(who)
asyncio.run(srv.call_tool("echo", {"x": 1, "commission": "B007", "participant_id": "formalizer-1"}))
try:
    asyncio.run(srv.call_tool("echo", {"x": -1}))
except Exception:
    pass
A.PRINCIPAL.reset(tok)
recs = [json.loads(l) for f in sorted((T / "state/usage").glob("*.jsonl")) for l in f.read_text().splitlines()][before:]
ok([(r["tool"], r["outcome"], r["participant"]) for r in recs] == [("echo", "ok", "formalizer-1"), ("echo", "error", None)],
   "the MCP entry point records each call with its outcome", recs)
print(f"\n{P} passed, {F} failed")
sys.exit(1 if F else 0)
