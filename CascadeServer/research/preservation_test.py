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

# Outside Phase A and B (recovery commissions) the handoff still counts.
E = "RR-90"
ste = lambda: call("/commission/status", {"commission": E})["preservation"]  # noqa: E731
call("/commission/open", {"commission": E, "text": "# Eng"})
call("/commission/handoff", {"commission": E, "participant_id": "lead", "text": "# Handoff"})
call("/commission/state", {"commission": E, "state": "stopped", "reason": "lead compacted"})
ae = call("/commission/participant", {"commission": E, "role": "archivist"})["participant_id"]
hand = m.git("log", "-1", "--format=%H", "--", f"{m.COMS}/{E}/HANDOFF.md").stdout.strip()
loge = call("/commission/log", {"commission": E})
call("/commission/return", {"commission": E, "participant_id": ae, "report_request_id": "preserve-rr90-1",
                            "text": f"Done.\n\nCOVERS: returns none; handoff {hand[:12]}; research log through {loge['events'][-1]['commit'][:12]}"})
ok(ste()["outstanding"] == [], "RR: a pass covering the handoff clears it", ste())
call("/commission/handoff", {"commission": E, "participant_id": "lead", "text": "# Handoff v2"})
ok(any("handoff changed" in x for x in ste()["outstanding"]), "RR: a changed handoff makes it outstanding", ste())

# Engineering commissions owe no preservation (Owner, 19 Dec 2026), whatever they file.
call("/commission/open", {"commission": "CE-89", "text": "# Eng"})
call("/commission/return", {"commission": "CE-89", "participant_id": "lead", "report_request_id": "ce89-r1", "text": "report"})
call("/commission/state", {"commission": "CE-89", "state": "stopped", "reason": "done"})
p89 = call("/commission/status", {"commission": "CE-89"})["preservation"]
ok(p89["outstanding"] == [] and "not_applicable" in p89, "CE: a stopped engineering commission owes no preservation", p89)

# Successive passes, one at a time (CE-23 #423.2): a second archivist waits while the first pass is active; an
# interrupted pass (a return without COVERS, or a lease run out) lets the next one recover it; nothing outstanding
# means no new pass.
P = "B1-A91"
stp = lambda: call("/commission/status", {"commission": P})["preservation"]  # noqa: E731
call("/commission/open", {"commission": P, "text": "# Trial"})
cp = call("/commission/participant", {"commission": P, "role": "critic"})["participant_id"]
call("/commission/return", {"commission": P, "participant_id": cp, "report_request_id": "crit-p1", "text": "R"})
call("/commission/state", {"commission": P, "state": "stopped", "reason": "lead compacted"})
p1 = call("/commission/participant", {"commission": P, "role": "archivist"})
ok(p1["ok"], "stopped: a first preservation pass is issued", p1)
p2 = call("/commission/participant", {"commission": P, "role": "archivist"})
ok(not p2["ok"] and "active" in p2.get("error", ""), "a second pass is refused while the first is active", p2)
call("/commission/return", {"commission": P, "participant_id": p1["participant_id"],
                            "report_request_id": "preserve-b1a91-1", "text": "Interrupted.", "compacted": True})
p3 = call("/commission/participant", {"commission": P, "role": "archivist"})
ok(p3["ok"], "after an interrupted pass, the next pass recovers it", p3)
c3 = m._cload(P)                        # a lost session: its lease runs out without a return
for p in c3["participants"]:
    if p["id"] == p3["participant_id"]:
        p["issued_at"] = "2026-01-01T00:00:00Z"
m._csave(c3)
p4 = call("/commission/participant", {"commission": P, "role": "archivist"})
ok(p4["ok"], "a pass whose lease ran out without a return counts as interrupted", p4)
rets = [r["return_id"] for r in call("/commission/status", {"commission": P})["returns"]]
lg = call("/commission/log", {"commission": P})["events"][-1]["commit"][:12]
call("/commission/return", {"commission": P, "participant_id": p4["participant_id"], "report_request_id": "preserve-b1a91-2",
                            "text": f"Done.\n\nCOVERS: returns {', '.join(rets)}; handoff none; research log through {lg}"})
ok(stp()["outstanding"] == [], "the completed pass covers everything", stp())
p5 = call("/commission/participant", {"commission": P, "role": "archivist"})
ok(not p5["ok"] and "nothing is outstanding" in p5.get("error", ""), "no duplicate pass when nothing is outstanding", p5)
call("/commission/return", {"commission": P, "participant_id": cp, "report_request_id": "crit-p2", "text": "Late."})
p6 = call("/commission/participant", {"commission": P, "role": "archivist"})
ok(p6["ok"], "a late return makes room for a further pass", p6)

# Late returns reach a running successor through any ordinary call (CE-23 #423.3).
S = "B1-A92"
call("/commission/open", {"commission": S, "continues": P, "text": "# Successor"})
r0 = call("/search", {"query": "x", "commission": S, "participant_id": "lead"})
n0 = r0.get("predecessor_returns") or {}
ok(n0.get("commission") == P and n0.get("count", 0) >= 3, "an ordinary read names the predecessor's unread returns", n0)
ok(not any(x.split("-", 2)[1] == "lead" for x in n0.get("returns", [])), "Phase A: the predecessor's lead returns are not listed", n0)
mk = call("/commission/mark", {"commission": P, "by_commission": S, "return_ids": n0["returns"], "taken_up": True})
ok(mk["ok"] and not mk.get("predecessor_returns"), "once taken up, the notice clears (even on the marking call)", mk)
call("/commission/return", {"commission": P, "participant_id": p6["participant_id"], "report_request_id": "preserve-b1a91-3",
                            "text": "Late preservation."})
r1 = call("/search", {"query": "x", "commission": S, "participant_id": "lead"})
ok((r1.get("predecessor_returns") or {}).get("returns", [None])[0].endswith("preserve-b1a91-3"),
   "a return filed after the successor opened is announced on its next call", r1.get("predecessor_returns"))
ok("predecessor_returns" not in call("/search", {"query": "x", "commission": P, "participant_id": "lead"}),
   "a commission that continues nothing gets no notice")

# CE-37: a preservation marker with no log base, and one whose base cannot be found, never establish coverage of writes.
def one_pass(cid, log_clause, rq):
    call("/commission/state", {"commission": cid, "state": "stopped", "reason": "lead compacted"})
    a = call("/commission/participant", {"commission": cid, "role": "archivist"})["participant_id"]
    rets = [r["return_id"] for r in call("/commission/status", {"commission": cid})["returns"]
            if "-preserve-" not in r["return_id"]]
    call("/commission/return", {"commission": cid, "participant_id": a, "report_request_id": rq,
         "text": f"Pass.\n\nCOVERS: returns {', '.join(rets) or 'none'}; handoff none; research log through {log_clause}"})
    return a


# an empty pass ("none": no commissioned write existed) leaves nothing outstanding, and a later write is detected
Q = "B1-A93"
stq = lambda: call("/commission/status", {"commission": Q})["preservation"]  # noqa: E731
call("/commission/open", {"commission": Q, "text": "# Empty"})
one_pass(Q, "none", "preserve-b1a93-1")
ok(stq()["outstanding"] == [], "an empty pass (log base none, no writes) leaves nothing outstanding", stq())
call("/commission/state", {"commission": Q, "state": "open", "reason": "reopened", "owner": True})
call("/create", {"kind": "note", "title": "After empty pass", "claim": "q", "commission": Q, "participant_id": "lead"})
ok(any("write(s) since the last pass" in x for x in stq()["outstanding"]),
   "a commissioned write after an empty pass is detected", stq())

# a pass that says "none" although writes existed does not cover them
R = "B1-A94"
str_ = lambda: call("/commission/status", {"commission": R})["preservation"]  # noqa: E731
call("/commission/open", {"commission": R, "text": "# Base none"})
call("/create", {"kind": "note", "title": "Written first", "claim": "r", "commission": R, "participant_id": "lead"})
one_pass(R, "none", "preserve-b1a94-1")
ok(any("write(s) since the last pass" in x for x in str_()["outstanding"]),
   "a pass naming no log base does not cover earlier writes", str_())

# a base that cannot be found is unavailable, explicitly, and never reads as complete coverage
U = "B1-A95"
stu = lambda: call("/commission/status", {"commission": U})["preservation"]  # noqa: E731
call("/commission/open", {"commission": U, "text": "# Missing base"})
call("/create", {"kind": "note", "title": "Written", "claim": "u", "commission": U, "participant_id": "lead"})
one_pass(U, "deadbeefcafe", "preserve-b1a95-1")
su = stu()
ok(any("unavailable" in x for x in su["outstanding"]) and su.get("unavailable") == ["research log through deadbeefcafe"],
   "a log base that cannot be found is reported unavailable and is outstanding", su)

# CE-37 checkpoint two: compact ordinary answers, full ids on demand, coverage generated from what was examined,
# correction by retraction (no invented pass), and a revision stamp on what is recorded
V = "B1-A96"
stv = lambda full=False: call("/commission/preservation", {"commission": V, "full": full})  # noqa: E731
call("/commission/open", {"commission": V, "text": "# Evidence"})
cv = call("/commission/participant", {"commission": V, "role": "critic"})["participant_id"]
ids = [call("/commission/return", {"commission": V, "participant_id": cv, "report_request_id": f"crit-v{i:05d}",
                                   "text": f"R{i}"})["return_id"] for i in range(7)]
sv = stv()
ok(len(sv["outstanding"]) == 1 and "(+2 more" in sv["outstanding"][0] and sv["counts"]["returns"] == 7
   and "returns_outstanding" not in sv and "boundary" not in sv, "an ordinary answer is compact and says how many more", sv)
fv = stv(True)
ok(fv["returns_outstanding"] == ids and fv["boundary"]["returns"] == ids, "the full state lists every outstanding id and the boundary")
ok(set(fv["boundary"]["revision"]) >= {"release", "repository", "commit", "tree_sha256", "build"}
   and fv["boundary"]["revision"].get("unavailable"), "the boundary carries the revision, with what could not be read named")
import yaml
cy = yaml.safe_load((m.CREPO / m.COMS / V / "commission.yaml").read_text())
ok(set(cy["revision"]) >= {"release", "repository", "commit", "tree_sha256", "build"}, "a new commission records its revision", cy.get("revision"))
ry = yaml.safe_load((m.CREPO / m.COMS / V / "returns" / f"{ids[0]}.md").read_text().split("---\n")[1])
ok("revision" in ry, "a new return records its revision")
call("/commission/state", {"commission": V, "state": "stopped", "reason": "lead compacted"})
av = call("/commission/participant", {"commission": V, "role": "archivist"})["participant_id"]
boundary_log = fv["boundary"]["log"]
cov = call("/commission/covers", {"commission": V, "examined": {"returns": ids[:3], "handoff": False, "log": boundary_log}})
ok(cov["ok"] if "ok" in cov else "covers" in cov, "coverage is generated from the items examined", cov)
line = cov["covers"]
ok(line == f"COVERS: returns {', '.join(ids[:3])}; handoff none; research log through {boundary_log[:12]}", "the line names exactly them", line)
ok(not call("/commission/covers", {"commission": V, "examined": {"returns": ["999-nobody-x"], "log": "none"}}).get("ok", True),
   "a return that does not exist is refused")
ok(not call("/commission/covers", {"commission": V, "examined": {"returns": ids[:1], "log": "deadbeefcafe"}}).get("ok", True),
   "a log commit that is not in the log is refused")
ok(not call("/commission/covers", {"commission": V, "examined": {"returns": ids[:1], "handoff": True, "log": "none"}}).get("ok", True),
   "a handoff that does not exist is refused")
r1 = call("/commission/return", {"commission": V, "participant_id": av, "report_request_id": "preserve-b1a96-1", "text": "Pass.\n\n" + line})
sv2 = stv(True)
ok(sv2["returns_outstanding"] == ids[3:] and sv2["passes"] == 1, "only what was examined is covered; the rest is listed in full", sv2)
# correction: the pass over-claimed; a later archivist retracts it, claiming nothing in its place
av2 = call("/commission/participant", {"commission": V, "role": "archivist"})
ok(av2["ok"], "a second pass may be issued while evidence is outstanding", av2)
call("/commission/return", {"commission": V, "participant_id": av2["participant_id"], "report_request_id": "preserve-b1a96-2",
                            "text": f"Pass 1 named returns it had not read.\n\nRETRACTS: {r1['return_id']}"})
sv3 = stv(True)
ok(sv3["passes"] == 0 and sv3["returns_outstanding"] == ids and sv3.get("retracted_passes") == [r1["return_id"]]
   and sv3["interrupted_passes"] == 0, "a retraction returns what the pass covered to outstanding, with no invented pass", sv3)
print(f"\n{passed} passed, {failed} failed  ({T})")
raise SystemExit(1 if failed else 0)
