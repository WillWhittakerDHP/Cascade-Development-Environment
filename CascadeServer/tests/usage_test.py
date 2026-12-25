"""Lab usage: call records keep attribution and safe values only; stopped jobs are logged; the report counts
instruments, attributes by participant only when supplied, and lists advertised instruments with no run.
    python3 CascadeServer/tests/usage_test.py"""
import asyncio, json, os, sys, tempfile
from collections import Counter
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
KEY = "vPZ5wcyB0lDW"
kept = [{k: v for k, v in U.summarize(t, a).items() if k in ("workspace", "args")} for t, a in (
    ("workspace_create", {"workspace": "cascade-research-4:" + KEY, "base": "main"}), ("search_theorems", {"population": f"workspace:cascade-research-4:{KEY}"}),
    ("search_theorems", {"population": "revision:" + "a" * 40}))]
ok(KEY not in json.dumps(kept) and kept[0]["workspace"] == "cascade-research-4" and kept[1]["args"] == {"population": "workspace:cascade-research-4"}
   and kept[2]["args"] == {"population": "revision:" + "a" * 40}, "the key of a workspace is left out of the record", kept)
ok(U.last_calls() == {"B007": U.last_calls()["B007"]} and set(U.last_calls(commission="B007")) == {"critic-2"}, "a call that was refused is not one that was made", U.last_calls(commission="B007"))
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

# CE-19: structural views. A fresh period of its own: records written straight to a dated file.
S = Path(tempfile.mkdtemp(prefix="usage-structural-"))
U.USAGE = S
recs = [
    # tool, commission, participant, class, args, outcome
    ("search_theorems", "B019", "lead", "research", {"match": "shape", "query": "X"}, "ok"),
    ("search_theorems", "B019", "formalizer-3", "research", {"match": "shape"}, "ok"),
    ("search_theorems", "B019", "formalizer-12", "research", {"query": "Y"}, "ok"),                 # match not given
    ("search_theorems", "B019", "critic-1", "research", {"match": "statement"}, "error"),
    ("compare_unfolded", "B019", "critic-1", "research", {"a": "A", "b": "B"}, "ok"),               # depth not given
    ("compare_unfolded", "B019", "critic-1", "research", {"a": "A", "b": "B"}, "ok"),               # its repeated poll
    ("compare_unfolded", "A020", "lexicographer-2", "research", {"a": "A", "b": "B", "depth": 3}, "ok"),
    ("trace_dependencies", "A020", None, "research", {"name": "N"}, "ok"),                          # unattributed
    ("trace_dependencies", "A020", "Critic One", "research", {"name": "x"}, "ok"),                  # unrecognized
    ("trace_dependencies", "CE-19", "lead", "engineering", {"name": "c"}, "ok"),
    ("find_related_mathlib_results", "CE-99", None, "test", {"query": "f"}, "ok"),
    ("find_related_mathlib_results", None, None, "research", {"query": "q"}, "ok"),
    ("search_theorems", None, None, "research", {"match": "name"}, "ok"),
    ("source_read", "B019", "archivist-1", "research", {"path": "c"}, "ok"),                         # not structural
]
day = __import__("time").strftime("%Y-%m-%d", __import__("time").gmtime())
stamp = C.now()
(S / f"{day}.jsonl").write_text("".join(json.dumps({"at": stamp, "via": "mcp", "tool": t, "commission": c,
    "participant": p_, "class": k, "args": a, "outcome": o, "connection": "x"}) + "\n" for t, c, p_, k, a, o in recs))
r = U.report(days=1)["calls"]
ok(r["total"] == len(recs), "structural fixture: every record counted", r["total"])
st = r["by_tool_match"]["search_theorems by match"]
ok(st == {"match=shape": 2, "match=(not given; default name)": 1, "match=statement": 1, "match=name": 1},
   "search_theorems by match: missing kept apart from an explicit name", st)
cu = r["by_tool_match"]["compare_unfolded by depth"]
ok(cu == {"depth=(not given; default 2)": 2, "depth=3": 1}, "compare_unfolded by depth; a repeated poll is a second call", cu)
ok(r["by_role"] == {"lead": 2, "formalizer": 2, "critic": 3, "lexicographer": 1, "(unattributed)": 4,
                    "(unrecognized)": 1, "archivist": 1}, "roles: numeric suffix dropped, lead kept, missing and "
   "unrecognized apart", r["by_role"])
ok(sum(r["by_role"].values()) == r["total"], "by_role sums to the total")
sbr = r["structural_by_role"]
ok(sbr["formalizer"] == {"search_theorems match=shape": 1, "search_theorems match=(not given; default name)": 1}
   and sbr["critic"] == {"search_theorems match=statement": 1, "compare_unfolded": 2}
   and sbr["(unrecognized)"] == {"trace_dependencies": 1} and "archivist" not in sbr,
   "structural_by_role: search by match, other tools whole, non-structural tools left out", sbr)
g = r["structural_grouped"]
rows = [dict(zip(g["columns"], row)) for row in g["rows"]]
ok(sum(x["calls"] for x in rows) == len(recs) - 1, "grouped rows sum to the structural calls", len(rows))
ok(any(x["commission"] == "B019" and x["role"] == "critic" and x["tool"] == "search_theorems" and x["outcome"] == "error"
       for x in rows), "grouped: an error stays distinguishable by outcome")
ok([x["calls"] for x in rows if x["commission"] == "B019" and x["tool"] == "compare_unfolded"] == [2],
   "grouped: repeated calls are counted, not deduplicated")
by_cls = Counter()
for x in rows:
    by_cls[x["class"]] += x["calls"]
ok(by_cls == {"research": 11, "engineering": 1, "test": 1}, "grouped: classes kept apart", by_cls)
ok({x["commission"] for x in rows} == {"B019", "A020", "CE-19", "CE-99", "(none given)"}, "grouped: per commission")
for t in ("search_theorems", "compare_unfolded"):
    ok(sum(x["calls"] for x in rows if x["tool"] == t) == sum(r["by_tool_match"][f"{t} by {U.MODE_ARG[t][0]}"].values()),
       f"grouped agrees with by_tool_match for {t}")
ok("not uses" in U.report(days=1)["reading_structural"] or "not searches or uses" in U.report(days=1)["reading_structural"],
   "the reading says calls are not uses")
U.USAGE = T / "state/usage"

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
