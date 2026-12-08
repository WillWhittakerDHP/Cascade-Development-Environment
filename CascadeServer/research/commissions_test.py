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
ok(r["ok"], "lead posts the handoff")
r = call("/commission/state", {"commission": "B3-A14", "state": "stopped", "reason": "lead context compacted"})
ok(r["ok"] and r["state"] == "stopped", "commission stopped")
ok(not call("/commission/participant", {"commission": "B3-A14", "role": "formalizer"})["ok"], "stopped: no new dispatch")
r = call("/commission/return", {"commission": "B3-A14", "participant_id": "critic-2", "report_request_id": "crit-0002",
                                "text": "# Critic report\n\nThe claim narrows to bounded placements."})
ok(r["ok"] and r["return_id"] == "001-critic-2-crit-0002", "a specialist files its return after the stop", r)
r = call("/commission/return", {"commission": "B3-A14", "participant_id": "critic-2", "report_request_id": "crit-0002", "text": "changed"})
ok(not r["ok"] and "never edited" in r["error"], "a filed return cannot be replaced")
ok(call("/commission/handoff", {"commission": "B3-A14", "participant_id": "lead", "text": "# Handoff v2"})["ok"],
   "stopped: the handoff can still be updated")
r = call("/commission/open", {"commission": "B3-A15", "text": "# Continue placement", "continues": "B3-A14"})
ok(r["ok"] and r["continues"] == "B3-A14", "a follow-on commission names the one it continues")
st = call("/commission/status", {"commission": "B3-A15"})
pred = st.get("predecessor", {})
ok(pred.get("handoff", "").find("Handoff v2") >= 0, "the new session sees the predecessor's latest handoff")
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
ok("commission handoff: B3-A14" in log and log.count("commission handoff: B3-A14") == 2,
   "every handoff version is in the history")
import base64, gzip
tr = "\n".join(json.dumps({"type": "user", "message": {"content": f"line {i} with a reader packet"}}) for i in range(2000))
r = call("/commission/transcript", {"commission": "B3-A14", "session_id": "sess-1", "trigger": "auto",
                                    "transcript_gz_b64": base64.b64encode(gzip.compress(tr.encode())).decode()})
ok(r["ok"] and r["stored"].startswith("server only"), "a compacted transcript is kept (compressed transport)", r)
stored = list((T / "transcripts" / "B3-A14").glob("*.jsonl.gz"))
ok(len(stored) == 1 and gzip.decompress(stored[0].read_bytes()).decode() == tr, "stored intact on the server")
ok("transcript" not in m.git("log", "--name-only", "--format=").stdout and "reader packet" not in m.git("grep", "-c", "reader packet", "HEAD", check=False).stdout,
   "and never in the record repository")
srv.shutdown()
print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)
