"""Commission binding (design #79, step 3) in the research memory, against a throwaway memory (no remote).
    python3 CascadeServer/research/binding_test.py
Every write names an open commission and a participant issued in it; a stopped commission refuses its lead only;
a closed commission refuses everyone. The same check (/commission/check) guards the gateway's bank, library and
workspace writes.
"""
import importlib.util
import json
import os
import socket
import sys
import tempfile
import threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="binding-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="",
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"))
spec = importlib.util.spec_from_file_location("svc", HERE / "cascade_research_service.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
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
    print(("PASS " if cond else "FAIL ") + what + (f"  [{extra}]" if not cond and extra else ""))




def rec(title, **kw):
    return call("/create", dict({"kind": "note", "title": title, "claim": "A probe."}, **kw))


def chk(op, **kw):
    return call("/commission/check", dict({"op": op}, **kw))


ok(call("/commission/open", {"commission": "B3-A14", "text": "# Binding"})["ok"], "commission B3-A14 open")
ok(call("/commission/participant", {"commission": "B3-A14", "role": "critic"}).get("participant_id") == "critic-1",
   "critic-1 issued")

r = call("/commission/open", {"commission": "CE-01", "text": "# Engineering"})
ok(r.get("ok") and r["phase"] == "E" and r["phase_skill"] is None, "an engineering commission CE-01: no phase skill", r)
r = rec("Engineering note", commission="CE01", participant_id="lead")
ok(r["ok"] and "Cascade-Research-Commission: CE-01" in m.git("log", "-1", "--format=%B").stdout,
   "CE01 is CE-01", r)
ok(chk("file_write", commission="CE-01", participant_id="lead")["commission"] == "CE-01", "and binds for gateway writes")

# informal writes (the Owner, 4 Dec): recording an idea needs no commission; provenance is the connection
r = call("/create", {"kind": "note", "title": "An idea from a conversation", "claim": "A probe.", "context": "conversation with Will about state"})
log = m.git("log", "-1", "--format=%B").stdout
ok(r["ok"] and "Cascade-Research-Via: informal" in log and "Cascade-Research-Context: conversation with Will about state" in log
   and "Cascade-Research-Principal: test" in log, "an idea is recorded without a commission, stamped with the connection", r)
r = call("/create", {"kind": "note", "title": "Half bound", "claim": "x", "participant_id": "critic-1"})
ok(not r["ok"] and "belongs to a commission" in r["error"], "a participant without its commission is refused", r)
r = call("/review", {"id": "2026-12-04-an-idea-from-a-conversation", "verdict": "stands", "text": "x"})
ok(not r["ok"] and "commission: required" in r["error"], "a review still needs a commission", r)
ok(not chk("bank_draw")["ok"] and chk("bank_open")["ok"] and chk("library_register:source")["ok"]
   and not chk("library_register:review")["ok"] and not chk("workspace_publish")["ok"] and chk("file_write")["ok"] and chk("file_edit")["ok"],
   "the gateway's check: draws, library reviews and publishing need a commission; opening, sources and files don't")
r = rec("Unknown commission", commission="B3-A99", participant_id="lead")
ok(not r["ok"] and "not open in the lab" in r["error"], "a record under an unregistered commission is refused", r)
r = rec("Free-text commission", commission="LIB-P01", participant_id="lead")
ok(not r["ok"] and "commission number" in r["error"], "a free-text commission is refused", r)
r = rec("No participant", commission="B3-A14")
ok(not r["ok"] and r["error"].startswith("participant_id: required"), "a record without a participant is refused", r)
r = rec("Unissued", commission="B3-A14", participant_id="critic-7")
ok(not r["ok"] and "was not issued" in r["error"], "an unissued participant is refused", r)
r = rec("Self-declared", commission="B3-A14", participant_id="cascade-banker-examine")
ok(not r["ok"] and "issued participant id" in r["error"], "an old-style self-declared name is refused", r)
q = rec("Lead's question", commission="B3-A-14", participant_id="lead", kind="question")
ok(q["ok"], "the lead records under B3-A-14 (ChatGPT's form)", q)
msg = m.git("log", "-1", "--format=%B").stdout
ok("Cascade-Research-Commission: B3-A14" in msg and "Cascade-Research-Participant: lead" in msg,
   "the commit records the canonical commission and the participant", msg)
f = rec("Critic's finding", commission="B3-A14", participant_id="critic-1", kind="finding")
ok(f["ok"], "critic-1 records", f)

ok(call("/relate", {"id": f["id"], "relation": "relates", "target": q["id"]})["ok"], "relate without a commission: informal")
ok(call("/relate", {"id": f["id"], "relation": "answers", "target": q["id"], "commission": "B3-A14",
                    "participant_id": "critic-1"})["ok"], "relate with binding accepted")
ok(call("/maintain", {"id": f["id"], "reason": "tag", "set": {"concepts": ["informal"]}})["ok"],
   "maintain without a commission: informal")
ok(call("/maintain", {"id": f["id"], "reason": "tag", "set": {"concepts": ["probe"]}, "commission": "B3-A14",
                      "participant_id": "critic-1"})["ok"], "maintain with binding accepted")
r = call("/settle", {"id": q["id"], "state": "settled", "reason": "x", "settled_by": f["id"], "conclusion": True,
                     "claim_type": "formal", "scope": "x"})
ok(not r["ok"] and "commissioned research" in r["error"], "a conclusion without a commission is refused", r)

# role rules: specialists don't settle; mark_reviewed is the Owner's; the Owner writes as participant `owner`
r = call("/settle", {"id": q["id"], "state": "withdrawn", "reason": "x", "settled_by": f["id"], "commission": "B3-A14",
                     "participant_id": "critic-1"})
ok(not r["ok"] and "specialists don't settle" in r["error"], "a specialist can't settle", r)
r = call("/settle", {"id": q["id"], "state": "withdrawn", "reason": "answered elsewhere", "settled_by": f["id"],
                     "commission": "B3-A14", "participant_id": "lead"})
ok(r["ok"], "the lead changes the state (settling itself is gated: resolution_test.py)", r)
r = call("/settle", {"id": q["id"], "state": "open", "reason": "doubt", "commission": "B3-A14", "participant_id": "critic-1"})
ok(not r["ok"], "a specialist can't reopen either", r)
mg = rec("Migrated entry", commission="B3-A14", participant_id="lead", migrated=True)
ok(mg["ok"], "a migrated record", mg)
r = call("/maintain", {"id": mg["id"], "reason": "reviewed", "mark_reviewed": True, "commission": "B3-A14",
                       "participant_id": "lead"})
ok(not r["ok"] and "Owner's review" in r["error"], "the lead can't mark_reviewed", r)
r = call("/maintain", {"id": mg["id"], "reason": "reviewed", "mark_reviewed": True, "commission": "B3-A14",
                       "participant_id": "owner"})
ok(not r["ok"] and "Owner's own connection" in r["error"], "participant `owner` without an Owner connection is refused", r)
r = call("/maintain", {"id": mg["id"], "reason": "reviewed", "mark_reviewed": True, "commission": "B3-A14",
                       "participant_id": "lead", "owner": True})
ok(r["ok"], "an Owner connection marks reviewed (as lead or owner)", r)
mg2 = rec("Migrated entry two", commission="B3-A14", participant_id="lead", migrated=True)
r = call("/maintain", {"id": mg2["id"], "reason": "reviewed", "mark_reviewed": True, "commission": "B3-A14",
                       "participant_id": "owner", "owner": True})
ok(r["ok"] and "Cascade-Research-Participant: owner" in m.git("log", "-1", "--format=%B").stdout,
   "the Owner writes as participant `owner`, recorded in the commit", r)
r = call("/settle", {"id": f["id"], "state": "settled", "reason": "x", "settled_by": q["id"], "commission": "B3-A14",
                     "participant_id": "owner", "owner": True})
ok(not r["ok"] and "has no state" in r["error"], "(the Owner passes the role rule; a finding still has no state)", r)

r = chk("bank_draw", commission="B3-A14", participant_id="critic-1")
ok(r["ok"] and (r["commission"], r["participant_id"], r["role"], r["state"]) == ("B3-A14", "critic-1", "critic", "open"),
   "the gateway's check returns the binding", r)
ok(not chk("bank_draw", commission="B3-A14", participant_id="banker-1")["ok"], "the check refuses an unissued participant")
ok(not chk("bank_draw", commission="B3-A14")["ok"], "the check refuses a missing participant")

ok(call("/commission/state", {"commission": "B3-A14", "state": "stopped", "reason": "lead compacted"})["ok"], "stopped")
r = rec("Lead after stop", commission="B3-A14", participant_id="lead")
ok(not r["ok"] and "is stopped" in r["error"], "stopped: the lead's record is refused", r)
for op in ("bank_draw", "file_write", "workspace_publish", "library_register", "bank_close"):
    ok(not chk(op, commission="B3-A14", participant_id="lead")["ok"], f"stopped: the lead's {op} is refused")
    ok(chk(op, commission="B3-A14", participant_id="critic-1")["ok"], f"stopped: a running specialist's {op} passes")
ok(rec("Critic after stop", commission="B3-A14", participant_id="critic-1")["ok"],
   "stopped: a running specialist still records")
ok(not call("/commission/handoff", {"commission": "B3-A14", "participant_id": "lead", "text": "# H"})["ok"],
   "stopped Phase A: no lead handoff (the mathematics is in the cards)")
ok(not call("/commission/return", {"commission": "B3-A14", "participant_id": "lead", "report_request_id": "lead-transcript-1",
                                   "text": "lead's return"})["ok"], "stopped Phase A: no lead report")
ok(call("/commission/return", {"commission": "B3-A14", "participant_id": "critic-1", "report_request_id": "crit1-after-stop",
                               "text": "critic's return, filed by the lead"})["ok"], "stopped: the lead files a running specialist's return")
ok(not chk("handoff", commission="B3-A14", participant_id="lead")["ok"], "the check agrees: no handoff in Phase A")
ok(chk("return", commission="B3-A14", participant_id="lead")["ok"], "the check allows return filing after stop")
ok(not call("/commission/participant", {"commission": "B3-A14", "role": "critic"})["ok"],
   "stopped: no new participant is issued")

ok(call("/commission/open", {"commission": "B3-A15", "text": "# Continue", "continues": "B3-A14"})["ok"], "B3-A15 open")
r = chk("bank_draw", commission="B3-A15", participant_id="lead")
ok(r["ok"] and r.get("line") == ["B3-A15", "B3-A14"], "the binding names the line of work (the bank scopes draws to it)", r)
rid = [x["return_id"] for x in call("/commission/status", {"commission": "B3-A14"})["returns"]][0]
ok(not call("/commission/mark", {"commission": "B3-A14", "return_ids": [rid], "by_commission": "B3-A14"})["ok"],
   "stopped: its lead can't mark returns")
ok(call("/commission/mark", {"commission": "B3-A14", "return_ids": [rid], "by_commission": "B3-A15",
                              "taken_up": True})["ok"], "the continuing commission's lead takes them up")

ok(not call("/commission/state", {"commission": "B3-A14", "state": "closed", "reason": "not the Owner"})["ok"],
   "closing without the Owner flag is refused")
ok(call("/commission/state", {"commission": "B3-A14", "state": "closed", "reason": "Owner closed", "owner": True})["ok"],
   "closed (Owner)")
r = rec("Critic after close", commission="B3-A14", participant_id="critic-1")
ok(not r["ok"] and "is closed" in r["error"], "closed: a specialist's record is refused too", r)
ok(not chk("bank_close", commission="B3-A14", participant_id="critic-1")["ok"], "closed: the check refuses everyone")
srv.shutdown()
print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)
