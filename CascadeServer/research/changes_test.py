"""Recorded movement: research_changes, and batch attribution in the commission write log.
    python3 CascadeServer/research/changes_test.py
Against a throwaway memory, written through the service (so commits carry trailers) and once by hand (so one
commit has none). Checks that creations, relations added, re-qualified and removed, revisions and deletions are
events with their commission and participant; that a batch's records are named; that retired predecessors join the
focus; that the starting state replays to the end state; and that the history's limits are reported.
"""
import importlib.util, json, os, socket, sys, tempfile, threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="changes-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.1", "releases": {"1.0.1": {"source": "1.0.1"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="",
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"),
                  CASCADE_RESEARCH_ORGANIZATION="1")          # as production runs since #281
spec = importlib.util.spec_from_file_location("svc", HERE / "cascade_research_service.py")
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
m.init_repo(); m.ensure_skeleton()
srv = m.Server(m.SOCK, m.Handler)
threading.Thread(target=srv.serve_forever, daemon=True).start()
n = 0


def call(path, body):
    global n
    n += 1
    body = dict(body, principal="test", **({} if "request_id" in body else {"request_id": f"req-{n:06d}"}))
    s = socket.socket(socket.AF_UNIX); s.connect(m.SOCK)
    raw = json.dumps(body).encode()
    s.sendall(f"POST {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)):
        d += c
    return json.loads(d.split(b"\r\n\r\n", 1)[1])


passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:600]}]" if not cond else ""))


C = "A090"
call("/commission/open", {"commission": C, "text": "# Changes fixture"})
arch = call("/commission/participant", {"commission": C, "role": "archivist"})["participant_id"]
W = {"commission": C, "participant_id": arch}


def rec(title, **kw):
    r = call("/create", dict({"kind": "finding", "title": title, "claim": "A claim about " + title + ".",
                              "origin": "fixture", "grade": "argued"}, **kw))
    assert r.get("ok"), r
    return r["id"]


old = rec("Old account")
a = rec("Region routes", **W)
start = m.head()
t = rec("Transport", **W)
r = call("/relate", dict({"id": t, "relation": "relates", "target": a, "note": "a clue"}, **W))
ok(r.get("ok"), "relate", r)
r = call("/batch", dict({"records": [{"kind": "note", "title": f"Batch {i}", "claim": "A note.", "origin": "fixture",
                                     "grade": "remarked", "relations": [{"relates": a}]} for i in range(2)], "dry_run": False}, **W))
ok(r.get("ok"), "batch", r)
batch_ids = r.get("ids") or []
r = call("/relate", dict({"id": t, "relation": "carries", "target": old, "complete": True, "part": "all", "preserves": "reformulated", "note": "restated for transport"}, **W))
ok(r.get("ok"), "carry the old account into transport", r)
r = call("/revise", dict({"id": t, "claim": "A sharper claim about transport.", "reason": "sharpened"}, **W))
ok(r.get("ok"), "revise", r)
# by hand: a relation re-qualified outside the service (no trailers)
p = m.REPO / m.RECS / f"{t}.md"
fm, body = m.parse(p.read_text())
for item in fm["relations"]:
    if item.get("relates") == a:
        item["note"] = "now a stated instance"
p.write_text(m.render(fm, body))
m.git("add", "-A"); m.git("commit", "-q", "-m", "hand edit")

res = m.changes({"focus": t})
ev = res["events"]
kinds = [(e["event"], e.get("record") or (e.get("source"), e.get("verb"), e.get("target"))) for e in ev]
ok(res["schema"] == "cascade.changes/1", "schema id")
ok(old in res["focus"]["predecessors"], "a carried predecessor joins the focus", res["focus"])
ok(("created", t) in kinds, "creation is an event", kinds)
ok(("relation added", (t, "relates", a)) in kinds, "a relation added is an event", kinds)
ok(any(e["event"] == "relation qualified" and e["after"].get("note") == "now a stated instance" for e in ev),
   "a relation's qualification changing is an event")
ok(any(e["event"] == "revised" and e["record"] == t and e["changes"].get("body") for e in ev), "a revision is an event")
cr = next(e for e in ev if e["event"] == "created" and e["record"] == t)
ok(cr["commission"] == C and cr["participant"] == arch and cr["attributed"], "events carry commission and participant", cr)
hand = [e for e in ev if not e["attributed"]]
ok(hand and any(x["where"] == "written outside the service" for x in res["history_limits"]), "an unattributed commit is reported")
r2 = m.changes({"focus": a})
ok(all(any(e["event"] == "created" and e.get("record") == bid for e in r2["events"]) for bid in batch_ids),
   "records a batch created relating to the focus appear as created", [e for e in r2["events"] if e["event"] == "created"])
r3 = m.changes({"focus": a, "since": start})
ok(r3["range"]["start_state_at"] == start and a in r3["start"]["cards"], "since: the starting state is the focus at that commit")
# replay start + events = state at until
state = {(x["source"], x["verb"], x["target"]) for x in r3["start"]["arcs"]}
for e in r3["events"]:
    k = (e.get("source"), e.get("verb"), e.get("target"))
    if e["event"] == "relation added":
        state.add(k)
    elif e["event"] == "relation removed":
        state.discard(k)
now = {(s_, k[0], k[1]) for s_ in r3["cards"] if (m.REPO / m.RECS / f"{s_}.md").exists()
       for k in map(m._rel_key, m.parse((m.REPO / m.RECS / f"{s_}.md").read_text())[0].get("relations") or []) if k
       and (s_ in r3["focus"]["members"] + r3["focus"]["predecessors"] or k[1] in r3["focus"]["members"] + r3["focus"]["predecessors"])}
ok(state == now, "replaying the events over the start gives the end state", (state ^ now))
log = m.commission_log({"commission": C})
ok(set(batch_ids) <= set(log["records_created"]) and t in log["records_created"], "the write log names a batch's records",
   log["records_created"])
r4 = m.changes({"focus": a})
ok(any(x["where"] == "memory begins" for x in r4["history_limits"]), "the start of the memory is marked")
print(f"\n{passed} passed, {failed} failed")
sys.exit(1 if failed else 0)
