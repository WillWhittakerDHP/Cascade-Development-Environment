"""Commissions in the research memory, against a throwaway memory (no remote).
    python3 CascadeServer/research/commissions_test.py
Covers the compaction commission's "done when" for item 1: a specialist files a return after the lead's commission
is stopped, and the continuing commission lists it as unread.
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
T = Path(tempfile.mkdtemp(prefix="commissions-test-"))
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


r = call("/commission/open", {"commission": "B3-a14", "text": "# x"})
ok(not r["ok"] and "B{index}" in r["error"], "malformed commission number refused")
r = call("/commission/open", {"commission": "B3-A14", "text": "# Placement and existence\n\nThe question."})
ok(r["ok"] and r["phase"] == "A" and r["phase_skill"] == "phase-a-investigator", "Phase A from the number", r)
r = call("/commission/status", {"commission": "B3-A-14"})
ok(r["ok"] and r["commission"]["id"] == "B3-A14", "ChatGPT's form B3-A-14 names the same commission, B3-A14", r)
ok("The question." in (r.get("brief") or ""), "status returns the registered brief", r.get("brief"))
r = call("/commission/open", {"commission": "B3-B02", "text": "# Assembly"})
ok(r["ok"] and r["phase_skill"] == "phase-b-synthesizer", "Phase B from the number", r)
ok(not call("/commission/open", {"commission": "B3-A14", "text": "# again"})["ok"], "opening twice refused")
c1 = call("/commission/participant", {"commission": "B3-A14", "role": "critic"})
c2 = call("/commission/participant", {"commission": "B3-A14", "role": "critic"})
b1 = call("/commission/participant", {"commission": "B3-A14", "role": "banker"})
ok((c1.get("participant_id"), c2.get("participant_id"), b1.get("participant_id")) == ("critic-1", "critic-2", "banker-1"),
   "participant ids are role plus creation order in the commission", (c1, c2, b1))
ok(not call("/commission/participant", {"commission": "B3-A14", "role": "lead"})["ok"], "lead is not issued again")
r = call("/commission/return", {"commission": "B3-A14", "participant_id": "critic-9", "report_request_id": "crit-0001", "text": "x"})
ok(not r["ok"] and "was not issued" in r["error"], "an unissued participant cannot file")
r = call("/commission/handoff", {"commission": "B3-A14", "participant_id": "lead", "text": "# Handoff v1\n\nState."})
ok(not r["ok"] and "no handoff" in r["error"] and "cards" in r["error"], "Phase A: the lead's handoff is refused", r)
r = call("/commission/return", {"commission": "B3-A14", "participant_id": "lead", "report_request_id": "lead-ret-001",
                                "text": "# Lead return\n\nWhat became intelligible."})
ok(not r["ok"] and "not a report from the lead" in r["error"], "Phase A: a lead report through return_file is refused", r)
r = call("/commission/state", {"commission": "B3-A14", "state": "stopped", "reason": "lead context compacted"})
ok(r["ok"] and r["state"] == "stopped", "commission stopped")
ok(not call("/commission/participant", {"commission": "B3-A14", "role": "formalizer"})["ok"], "stopped: no new dispatch")
r = call("/commission/return", {"commission": "B3-A14", "participant_id": "critic-2", "report_request_id": "crit-0002",
                                "text": "# Critic report\n\nThe claim narrows to bounded placements."})
ok(r["ok"] and r["return_id"] == "001-critic-2-crit-0002", "a specialist files its return after the stop", r)
r = call("/commission/return", {"commission": "B3-A14", "participant_id": "critic-2", "report_request_id": "crit-0002", "text": "changed"})
ok(not r["ok"] and "never edited" in r["error"], "a filed return cannot be replaced")
r = call("/commission/handoff", {"commission": "B3-A14", "participant_id": "lead", "text": "# Handoff v2"})
ok(not r["ok"] and "no handoff" in r["error"], "stopped Phase A: still no handoff (the compaction case)", r)
r = call("/commission/return", {"commission": "B3-A14", "participant_id": "lead", "report_request_id": "lead-ret-002", "text": "x"})
ok(not r["ok"] and "not a report from the lead" in r["error"], "stopped Phase A: still no lead report", r)
r = call("/commission/open", {"commission": "B3-A15", "text": "# Continue placement", "continues": "B3-A14"})
ok(r["ok"] and r["continues"] == "B3-A14", "a follow-on commission names the one it continues")
st = call("/commission/status", {"commission": "B3-A15"})
pred = st.get("predecessor", {})
ok("handoff" not in pred and "handoff" not in st and "current cards" in st.get("cards", ""),
   "the new Phase A session is handed no handoff, and told where the mathematics is", st)
ok([x["return_id"] for x in pred.get("unread_returns", [])] == ["001-critic-2-crit-0002"]
   and pred["unread_returns"][0]["unread"], "and the held return, unread", pred)
ok(call("/commission/mark", {"commission": "B3-A14", "return_ids": ["001-critic-2-crit-0002"], "by_commission": "B3-A15",
                              "taken_up": True})["ok"], "the continuing commission takes it up")
pred = call("/commission/status", {"commission": "B3-A15"})["predecessor"]
ok(pred["unread_returns"] == [], "taken-up returns no longer show as waiting")
st = call("/commission/status", {"commission": "B3-A14", "include_text": True})
r0 = st["returns"][0]
ok((r0["participant_id"], r0["report_request_id"]) == ("critic-2", "crit-0002") and r0["filed_at"] and r0.get("filed_by") is None
   or (r0["participant_id"], r0["report_request_id"]) == ("critic-2", "crit-0002") and r0["filed_at"],
   "a return's metadata (participant, request, filed_at) is kept", r0)
ok(st["returns"][0]["text"].startswith("# Critic report") and st["continued_by"] == ["B3-A15"],
   "the stopped commission keeps its return and knows who continued it")
log = m.git("log", "--format=%s", "--", m.COMS).stdout
ok("commission handoff: B3-A14" not in log, "no Phase A handoff was written")

# Outside Phase A and B (engineering), the lead's handoff is unchanged.
call("/commission/open", {"commission": "CE-90", "text": "# Engineering"})
ok(call("/commission/handoff", {"commission": "CE-90", "participant_id": "lead", "text": "# CE handoff v1"})["ok"], "CE: lead posts the handoff")
call("/commission/state", {"commission": "CE-90", "state": "stopped", "reason": "compacted"})
ok(call("/commission/handoff", {"commission": "CE-90", "participant_id": "lead", "text": "# CE handoff v2"})["ok"],
   "CE stopped: the handoff can still be updated")
ok(call("/commission/return", {"commission": "CE-90", "participant_id": "lead", "report_request_id": "ce-lead-001", "text": "CE lead report"})["ok"],
   "CE: a lead may still file a return")
call("/commission/open", {"commission": "CE-91", "text": "# Engineering, continued", "continues": "CE-90"})
st = call("/commission/status", {"commission": "CE-91"})
ok("CE handoff v2" in (st["predecessor"].get("handoff") or "") and len(st["predecessor"]["unread_returns"]) == 1
   and "cards" not in st, "CE continuation still sees the predecessor's handoff and lead return", st)
log = m.git("log", "--format=%s", "--", m.COMS).stdout
ok(log.count("commission handoff: CE-90") == 2, "every CE handoff version is in the history")

# An OLDER Phase B commission with a lead handoff, a lead report filed through return_file and specialist returns
# (the shape of B003-B007, A003), continued by a new Phase B commission. Written as history, as the server did then.
call("/commission/open", {"commission": "B097", "text": "# Older question\n\nYour handoff should say what you found."})
f1 = call("/commission/participant", {"commission": "B097", "role": "formalizer"})["participant_id"]
call("/commission/return", {"commission": "B097", "participant_id": f1, "report_request_id": "b097-form-001", "text": "# Formalizer\n\nLemma L proved."})
call("/commission/return", {"commission": "B097", "participant_id": f1, "report_request_id": "b097-form-002", "text": "# Formalizer 2"})
d = m._cdir("B097")
(d / "HANDOFF.md").write_text("<!-- handoff for B097 -->\nHANDOFF / RETURN: the predecessor's reading. See lead return 003.\n")
(d / "returns" / "003-lead-b097-lead-return-001.md").write_text(
    "---\ncommission: B097\nreturn_id: 003-lead-b097-lead-return-001\nparticipant_id: lead\nreport_request_id: "
    "b097-lead-return-001\nfiled_at: '2026-12-09T16:57:01Z'\n---\n\n# Lead return\n\nThe predecessor's interpretation.\n")
m._ccommit("B097", "handoff", "history", "test")
call("/commission/open", {"commission": "B098", "text": "# Newer question\n\nThis continues B097.", "continues": "B097"})
st = call("/commission/status", {"commission": "B098", "include_text": True})
blob = json.dumps(st)
p = st["predecessor"]
ok("handoff" not in p and "predecessor's reading" not in blob and "predecessor's interpretation" not in blob,
   "continuation of an older commission: neither its handoff nor its lead report is presented, even with text", st)
ok([r["return_id"] for r in p["unread_returns"]] == ["001-formalizer-1-b097-form-001", "002-formalizer-1-b097-form-002"]
   and "Lemma L proved." in p["unread_returns"][0]["text"], "its specialist returns are, with their text", p["unread_returns"])
ok("Older question" in p["brief"] and "no longer applies" in p["note"], "its brief stays, and a handoff instruction in it is void", p)
own = call("/commission/status", {"commission": "B097"})
ok(own["unread"] == 2 and "handoff" not in own and all(r["participant_id"] != "lead" for r in own["returns"]),
   "the older commission's own status lists specialists only", own)
ok(not any("lead" in o or "handoff" in o for o in own["preservation"]["outstanding"]),
   "an old lead return or handoff is not preservation outstanding", own["preservation"])
ok((d / "HANDOFF.md").exists() and (d / "returns" / "003-lead-b097-lead-return-001.md").exists()
   and "B097" in m.git("log", "--format=%s", "--", f"{m.COMS}/B097/HANDOFF.md").stdout, "both stay in the history")
ok(call("/commission/mark", {"commission": "B097", "return_ids": ["001-formalizer-1-b097-form-001"], "by_commission": "B098",
                              "taken_up": True})["ok"], "the successor takes up a specialist return")
ok(len(call("/commission/status", {"commission": "B098"})["predecessor"]["unread_returns"]) == 1, "and one remains")
import base64, gzip
tr = "\n".join(json.dumps({"type": "user", "message": {"content": f"line {i} with a reader packet"}}) for i in range(2000))
r = call("/commission/transcript", {"commission": "B3-A14", "session_id": "sess-1", "trigger": "auto",
                                    "transcript_gz_b64": base64.b64encode(gzip.compress(tr.encode())).decode()})
ok(r["ok"] and r["stored"].startswith("server only"), "a compacted transcript is kept (compressed transport)", r)
stored = list((T / "transcripts" / "B3-A14").glob("*.jsonl.gz"))
ok(len(stored) == 1 and gzip.decompress(stored[0].read_bytes()).decode() == tr, "stored intact on the server")
ok("transcript" not in m.git("log", "--name-only", "--format=").stdout and "reader packet" not in m.git("grep", "-c", "reader packet", "HEAD", check=False).stdout,
   "and never in the record repository")
# Openings (9 Dec 2026): a Phase A/B lead files questions it could not put in cards, for the archivist only.
call("/commission/open", {"commission": "A097", "text": "# A question\n\nWhat does it open?"})
r = call("/commission/return", {"commission": "A097", "participant_id": "lead", "report_request_id": "openings-1",
                                "text": "# Openings\n\n- Does the union of the restricted family serve as the updated case? "
                                        "It matters because ...; known: ...; connects to card X."})
ok(r["ok"] and r["return_id"].endswith("lead-openings-1"), "Phase A: the lead's openings return is accepted", r)
r = call("/commission/return", {"commission": "A097", "participant_id": "lead", "report_request_id": "lead-ret-097", "text": "x"})
ok(not r["ok"] and "openings" in r["error"], "any other lead return is still refused, naming the openings route", r)
st = call("/commission/status", {"commission": "A097", "include_text": True})
ok([x["return_id"] for x in st["returns"]] == ["001-lead-openings-1"] and st["returns"][0].get("openings")
   and "updated case" in st["returns"][0]["text"] and "openings_note" in st,
   "its own commission's status lists the openings return by default, marked for preservation (no new parameter needed)", st)
ok(any("never preserved" in o for o in st["preservation"]["outstanding"]),
   "an unpreserved openings return is outstanding in a commission that never stopped", st["preservation"])
sa = call("/commission/status", {"commission": "A097", "include_text": True, "include_openings": True})
ok([x["return_id"] for x in sa["returns"]] == [r0 := sa["returns"][0]["return_id"]] and "updated case" in r0 + sa["returns"][0]["text"]
   and "openings_note" in sa, "include_openings lists it with its text, for preservation", sa)
call("/commission/open", {"commission": "A098", "text": "# Continuing\n\nContinues A097.", "continues": "A097"})
sc = call("/commission/status", {"commission": "A098", "include_text": True, "include_openings": True})
sc2 = call("/commission/status", {"commission": "A098", "include_text": True})
ok("updated case" not in json.dumps(sc2), "nor by default", sc2)
ok("updated case" not in json.dumps(sc["predecessor"]), "a successor never sees the predecessor's openings", sc["predecessor"])
iss = call("/commission/participant", {"commission": "A097", "role": "archivist"})
aid = iss.get("participant_id") or iss.get("id")
r = call("/commission/return", {"commission": "A097", "participant_id": aid, "report_request_id": "preserve-A097-1",
                                "text": f"Preserved.\nCOVERS: returns 001-lead-openings-1; handoff none; research log through none"})
ok(r["ok"] and call("/commission/status", {"commission": "A097"})["preservation"]["outstanding"] == [],
   "a PRESERVE pass that covers the openings clears it", call("/commission/status", {"commission": "A097"})["preservation"])
call("/commission/state", {"commission": "A097", "state": "stopped", "reason": "lead compacted"})
r = call("/commission/return", {"commission": "A097", "participant_id": "lead", "report_request_id": "openings-2", "text": "- one more"})
ok(r["ok"], "a stopped lead can still file an openings return", r)
pv = call("/commission/status", {"commission": "A097"})["preservation"]
ok(any("not covered" in o for o in pv["outstanding"]), "and it is outstanding until covered", pv)

# Phase C (CE-23): live C001 and trials CT-01 are Phase C, cards-only, with the consolidator's skill; a successor
# continues one and a split opens two successors of the same predecessor.
r = call("/commission/open", {"commission": "C001", "text": "# Consolidate\n\nA subject."})
ok(not r["ok"] and "working edition" in r["error"], "production refuses to open a Phase C commission", r)
r = call("/commission/open", {"commission": "CT-09", "text": "# x"})
ok(not r["ok"] and "working edition" in r["error"], "production refuses to open a Phase C trial", r)
m.EDITION = "c-test"          # from here the service is a working edition
r = call("/commission/open", {"commission": "A555", "text": "# x"})
ok(not r["ok"] and "only Phase C" in r["error"], "an edition refuses to open a non-C commission", r)
r = call("/commission/open", {"commission": "C001", "text": "# Consolidate\n\nA subject."})
ok(r["ok"] and r["phase"] == "C" and r["phase_skill"] == "phase-c-consolidator", "Phase C from the number C001", r)
r = call("/commission/open", {"commission": "ct01", "text": "# x"})
ok(not r["ok"], "a lower-case trial number is refused", r)
r = call("/commission/open", {"commission": "CT01", "text": "# Trial\n\nA trial of the C route."})
ok(r["ok"] and r["commission"] == "CT-01" and r["phase"] == "C" and r["phase_skill"] == "phase-c-consolidator",
   "a Phase C trial CT01 is CT-01, Phase C", r)
st = call("/commission/status", {"commission": "CT-01"})
ok(st["ok"] and st["commission"].get("kind") == "trial" and st["commission"].get("edition") == "c-test",
   "a trial is marked kind trial, apart from live C, with its edition", st.get("commission"))
r = call("/commission/handoff", {"commission": "CT-01", "participant_id": "lead", "text": "# Handoff"})
ok(not r["ok"] and "no handoff" in r["error"], "Phase C: no lead handoff", r)
r = call("/commission/return", {"commission": "C001", "participant_id": "lead", "report_request_id": "lead-1", "text": "x"})
ok(not r["ok"], "Phase C: no lead report", r)
for k in ("CT-02", "CT-03"):
    r = call("/commission/open", {"commission": k, "text": "# Successor", "continues": "CT-01"})
    ok(r["ok"] and r["continues"] == "CT-01", f"{k} continues CT-01 (a subject may split into successors)", r)
srv.shutdown()
print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)
