"""Preservation state and the post-stop archivist (engineering revision §6).
    python3 CascadeServer/research/preservation_test.py
A commission with a return no pass covers is outstanding (stopped or not); a stopped commission is outstanding until a PRESERVE pass covers it; the pass's own writes don't make it outstanding
again; a later return, handoff or write does; an interrupted pass (no COVERS line) leaves it outstanding; a stopped
commission accepts one archivist but no other new participant.
"""
import importlib.util, json, os, socket, tempfile, threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="preservation-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="",
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"))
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
    print(("PASS " if cond else "FAIL ") + what + (f"  [{extra}]" if not cond and extra else ""))


C = "B1-A90"
st = lambda: call("/commission/status", {"commission": C})["preservation"]  # noqa: E731
call("/commission/open", {"commission": C, "text": "# Test"})
crit = call("/commission/participant", {"commission": C, "role": "critic"})["participant_id"]
call("/create", {"kind": "note", "title": "Lead finding", "claim": "x", "commission": C, "participant_id": "lead"})
ok(st()["outstanding"] == [], "an open commission with only its own writes is not outstanding", st())
call("/commission/return", {"commission": C, "participant_id": crit, "report_request_id": "crit-000001", "text": "R1"})
o0 = st()["outstanding"]
ok(len(o0) == 1 and o0[0].startswith("1 return(s) never preserved"),
   "an open commission whose return no pass covers is outstanding, stopped or not", o0)
call("/commission/state", {"commission": C, "state": "stopped", "reason": "lead compacted"})
ok(st()["outstanding"] == ["stopped and never preserved"], "a stopped commission is outstanding", st())
ok(C in call("/view", {"name": "preservation"})["markdown"], "it appears in the Preservation outstanding view")
ok(not call("/commission/participant", {"commission": C, "role": "formalizer"})["ok"], "stopped: no new formalizer")
a1 = call("/commission/participant", {"commission": C, "role": "archivist"})
ok(a1["ok"], "stopped: an archivist may still be issued for preservation", a1)
arch = a1["participant_id"]
ok(not call("/create", {"kind": "note", "title": "Lead again", "claim": "x", "commission": C,
                        "participant_id": "lead"})["ok"], "the stopped lead still can't write records")
# interrupted pass: a record written, return without COVERS
w = call("/create", {"kind": "note", "title": "Preserved finding", "claim": "y", "commission": C, "participant_id": arch})
ok(w["ok"], "the archivist writes under the stopped commission", w)
call("/commission/return", {"commission": C, "participant_id": arch, "report_request_id": "preserve-b1a90-1",
                            "text": "Interrupted.", "compacted": True})
ok(st()["outstanding"] and st()["interrupted_passes"] == 1, "an interrupted pass leaves it outstanding", st())
# completed pass
s0 = call("/commission/status", {"commission": C})
rets = [r["return_id"] for r in s0["returns"]]
log = call("/commission/log", {"commission": C})
cov = f"COVERS: returns {', '.join(rets)}; handoff none; research log through {log['events'][-1]['commit'][:12]}"
w2 = call("/create", {"kind": "note", "title": "Another preserved", "claim": "z", "commission": C, "participant_id": arch})
call("/commission/return", {"commission": C, "participant_id": arch, "report_request_id": "preserve-b1a90-2",
                            "text": "Done.\n\n" + cov})
ok(st()["outstanding"] == [], "a completed pass covers it; its own writes don't reopen it", st())
ok(C not in call("/view", {"name": "preservation"})["markdown"], "and it leaves the view")
# a late return arrives
call("/commission/return", {"commission": C, "participant_id": crit, "report_request_id": "crit-000002", "text": "Late."})
o = st()["outstanding"]
ok(len(o) == 1 and o[0].startswith("1 return(s) not covered"), "a later return makes it outstanding again", o)
# an incremental second pass covering only the late return: earlier passes still count (B011, 10 Dec)
late = [r["return_id"] for r in call("/commission/status", {"commission": C})["returns"] if "crit-000002" in r["return_id"]]
log2 = call("/commission/log", {"commission": C})
call("/commission/return", {"commission": C, "participant_id": arch, "report_request_id": "preserve-b1a90-3",
     "text": f"Incremental.\n\nCOVERS: returns {late[0]}; handoff none; research log through {log2['events'][-1]['commit'][:12]}"})
ok(st()["outstanding"] == [], "an incremental pass covering only the late return leaves nothing outstanding", st())
call("/commission/return", {"commission": C, "participant_id": crit, "report_request_id": "crit-000003", "text": "Later."})
# A lead report or handoff left from before (history) never makes a Phase A commission outstanding.
d = m._cdir(C)
(d / "HANDOFF.md").write_text("old narrative\n")
(d / "returns" / "099-lead-old-lead-return.md").write_text("---\nparticipant_id: lead\nreport_request_id: old-lead-return\n---\n\nold\n")
m._ccommit(C, "handoff", "history", "test")
o2 = st()["outstanding"]
ok(len(o2) == 1 and o2[0].startswith("1 return(s) not covered") and "lead" not in o2[0], "Phase A: old lead narrative is not outstanding", o2)

# Outside Phase A and B the handoff still counts.
E = "CE-90"
ste = lambda: call("/commission/status", {"commission": E})["preservation"]  # noqa: E731
call("/commission/open", {"commission": E, "text": "# Eng"})
call("/commission/handoff", {"commission": E, "participant_id": "lead", "text": "# Handoff"})
call("/commission/state", {"commission": E, "state": "stopped", "reason": "lead compacted"})
ae = call("/commission/participant", {"commission": E, "role": "archivist"})["participant_id"]
hand = m.git("log", "-1", "--format=%H", "--", f"{m.COMS}/{E}/HANDOFF.md").stdout.strip()
loge = call("/commission/log", {"commission": E})
call("/commission/return", {"commission": E, "participant_id": ae, "report_request_id": "preserve-ce90-1",
                            "text": f"Done.\n\nCOVERS: returns none; handoff {hand[:12]}; research log through {loge['events'][-1]['commit'][:12]}"})
ok(ste()["outstanding"] == [], "CE: a pass covering the handoff clears it", ste())
call("/commission/handoff", {"commission": E, "participant_id": "lead", "text": "# Handoff v2"})
ok(any("handoff changed" in x for x in ste()["outstanding"]), "CE: a changed handoff makes it outstanding", ste())
print(f"\n{passed} passed, {failed} failed  ({T})")
raise SystemExit(1 if failed else 0)
