"""The commission registry, over a throwaway store: what a commission is, who may write under it, what its status
serves, and that nothing else is kept or answered.
    python3 CascadeServer/research/commissions_test.py
"""
import importlib.util, json, os, re, socket, subprocess, sys, tempfile, threading
from pathlib import Path

import yaml

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="commissions-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T / "r"), CASCADE_COMMISSIONS_ROOT=str(T / "c"), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"),
                  CASCADE_VERSIONS_JSON=str(vj))
(T / "r").mkdir()
spec = importlib.util.spec_from_file_location("svc", HERE / "cascade_research_service.py")
m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
m.init_commissions()
srv = m.Server(m.SOCK, m.Handler)
threading.Thread(target=srv.serve_forever, daemon=True).start()
n = passed = failed = 0


def call(path, body=None, method="POST"):
    global n
    n += 1
    body = {"principal": "test", "request_id": f"req-{n:06d}", **(body or {})}
    s = socket.socket(socket.AF_UNIX); s.connect(m.SOCK)
    raw = json.dumps(body).encode()
    s.sendall(f"{method} {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)):
        d += c
    return json.loads(d.split(b"\r\n\r\n", 1)[1])


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{extra}]" if not cond and extra else ""))


def opened(cid, text="# A question\n\nThe question.", **k): return call("/commission/open", {"commission": cid, "text": text, **k})
def status(cid): return call("/commission/status", {"commission": cid})
def issue(cid, role="critic", **k): return call("/commission/participant", {"commission": cid, "role": role, **k})
def state(cid, to, **k): return call("/commission/state", {"commission": cid, "state": to, **k})
def chk(op, **k): return call("/commission/check", {"op": op, **k})
def amend(cid, text, **k): return call("/commission/amend", {"commission": cid, "text": text, "commissioner": True, **k})
def reopen(cid, **k): return state(cid, "open", commissioner=True, **k)


# ------------------------------------------------------------------------------------------------ numbers and phases
r = opened("B3-a14"); ok(not r["ok"] and "B{index}" in r["error"], "a malformed number is refused", r)
for given, cid, phase, skill in (("B3-A14", "B3-A14", "A", "phase-a-investigator"), ("B001", "B001", "B", "phase-b-synthesizer"), ("CE01", "CE-01", "E", None)):
    r = opened(given); ok(r["ok"] and (r["commission"], r["phase"], r["phase_skill"]) == (cid, phase, skill), f"{given} is {cid}, phase {phase}", r)
r = status("B3-A-14"); ok(r["ok"] and r["commission"]["id"] == "B3-A14" and "The question." in r["brief"], "ChatGPT's form B3-A-14 names the same one, and the brief is served", r)
ok(not opened("B3-A14")["ok"], "opening twice is refused")
r = [opened(x) for x in ("C001", "CT-01")]
ok(all(not x["ok"] and "corpus revision" in x["error"] for x in r) and not opened("CE-02", corpus_revision="a" * 40)["ok"], "Phase C opens on a corpus revision, and nothing else does", r)
r = opened("CT01", corpus_revision="a" * 40); c = status("CT-01")["commission"]
ok(r["ok"] and c["kind"] == "trial" and c["corpus_revision"] == "a" * 40 and c["phase_skill"] == "phase-c-consolidator", "a trial, with its revision", c)
r = call("/commission/list")
ok({x["id"] for x in r["open"]} == {"B3-A14", "B001", "CE-01", "CT-01"} and r["next"] == {"A": "A001", "B": "B002", "C": "C001", "CE": "CE-02", "CT": "CT-02", "RR": "RR-01"},
   "the open commissions, and the next free number of each series", r)

# ------------------------------------------------------------------------------------------------------ participants
A = "B3-A14"
ok([issue(A).get("participant_id"), issue(A).get("participant_id"), issue(A, "banker").get("participant_id")] == ["critic-1", "critic-2", "banker-1"], "ids are role plus order")
ok(not any(issue(A, x)["ok"] for x in ("lead", "owner", "informal")), "a role with authority of its own is never issued")
r = issue(A, issuer_participant="lead", requested_by="critic-1", purpose="PURPOSE-TEXT")
p = yaml.safe_load((m.CREPO / m.COMS / A / "commission.yaml").read_text())["participants"][-1]
ok(r["participant_id"] == "critic-3" and p["requested_by"] == "critic-1" and "PURPOSE-TEXT" not in m.cgit("log", "-p", "--format=%B").stdout, "who asked and who issued is kept, and no prose", p)
ok(not issue(A, issuer_participant="critic-1")["ok"] and not issue(A, requested_by="critic-9")["ok"] and not issue(A, issuer_participant="owner")["ok"],
   "a specialist issues nobody, and a stranger asked for nothing")
r = [chk("bank_draw", commission=A, participant_id=x) for x in ("critic-1", "critic-2")]
ok([x["participant_id"] for x in r] == ["critic-1", "critic-2"] and r[0]["line"] == r[1]["line"], "each writes as itself, on one line of work", r)

# ----------------------------------------------------------------------------------------------------------- binding
r = chk("bank_draw", commission=A, participant_id="critic-1")
ok((r["commission"], r["participant_id"], r["role"], r["state"]) == (A, "critic-1", "critic", "open"), "the check returns the binding", r)
for what, k, says in (("without a commission", {}, "commission: required"), ("without a participant", {"commission": A}, "participant_id: required"),
                      ("under an unregistered commission", {"commission": "B3-A99", "participant_id": "lead"}, "not open in the commission registry"),
                      ("under a free-text one", {"commission": "LIB-P01", "participant_id": "lead"}, "commission number"),
                      ("by an unissued participant", {"commission": A, "participant_id": "critic-7"}, "was not issued"),
                      ("under a name of the caller's own", {"commission": A, "participant_id": "cascade-banker-examine"}, "issued participant id"),
                      ("as the owner, from another connection", {"commission": A, "participant_id": "owner"}, "Owner's own connection")):
    r = chk("bank_draw", **k); ok(not r["ok"] and says in r["error"], f"a draw {what} is refused", r)
ok(chk("bank_draw", commission=A, participant_id="owner", owner=True)["role"] == "owner", "the Owner's own connection writes as owner")
ok(not any(chk(x)["ok"] for x in ("review", "library_register:delivery", "workspace_publish", "bank_seal"))
   and all(chk(x)["ok"] for x in ("bank_open", "library_register:source", "file_write", "file_edit")), "evidence and publishing need a commission; opening, sources and files do not")
r = chk("file_write", participant_id="critic-1"); ok(not r["ok"] and "belongs to a commission" in r["error"], "a participant without its commission is refused", r)

# ----------------------------------------------------------------------------------------------------------- the brief
crit = issue("B001")["participant_id"]
r = amend("B001", "# Second\n\nSECOND-WORDING.", request_id="amend-0001"); b = status("B001")["brief"]
ok(r["ok"] and r["committed"] and "SECOND-WORDING" in b and "The question." not in b, "the commissioner amends the brief, and the status gives the new one", (r, b))
h = m.cgit("rev-parse", "HEAD").stdout; again = amend("B001", "# Second\n\nSECOND-WORDING.", request_id="amend-0001")
ok(again["ok"] and again["commit"] == r["commit"] and m.cgit("rev-parse", "HEAD").stdout == h, "a repeated request writes nothing", again)
ok(not amend("B001", "# Another", request_id="amend-0001")["ok"] and not amend("B001", " ")["ok"], "the same id with another text, and an empty text, are refused")
r = [call("/commission/amend", {"commission": "B001", "text": "# PLANTED", **k}) for k in ({}, {"participant_id": "lead"}, {"participant_id": crit}, {"participant_id": "owner"}, {"owner": True})]
ok(all(not x["ok"] and "commissioner" in x["error"] for x in r) and "PLANTED" not in status("B001")["brief"], "nobody else does, the lead included", r)
ok(call("/commission/amend", {"commission": "CE-01", "participant_id": "lead", "text": "# Repairs"})["ok"] and not call("/commission/amend", {"commission": "CE-01", "participant_id": "critic-1", "text": "# x"})["ok"],
   "the lead of an engineering commission restates its own")
ok("SECOND-WORDING" not in "".join(p.read_text() for p in m.REQ.iterdir()), "the request journal keeps no text of a brief")

# ------------------------------------------------------------------------------------------- open, stopped, closed
r = status(A)
ok(set(r) == {"ok", "commission", "brief", "participants"} and set(r["commission"]) <= set(m.SHOWN) and all(set(x) == {"id", "role", "issued_at"} for x in r["participants"]),
   "an open commission is its record, its brief and its participants", r)
D = {"name": "Cascade.A", "statement": "a" * 64, "closure": "b" * 64, "gloss": None}
ok(call("/decl/reading/open", {"commission": A, "participant_id": "lead", "reader": "critic-2", "declaration": D, "claim": "CLAIM-TEXT"})["ok"], "a first reading is opened for a reader")
r = status(A)
ok([x["id"] for x in r["participants"] if x.get("first_reading_open")] == ["critic-2"] and "CLAIM-TEXT" not in json.dumps(r), "a replacement lead sees whose reading is still open, and not the claim", r)
ok(state(A, "stopped", reason="REASON-TEXT")["ok"] and status(A) == {"ok": True, "commission": {"id": A, "state": "stopped"}}, "stopped: its number and state, and nothing else", status(A))
ok("REASON-TEXT" not in m.cgit("log", "-p", "--format=%B").stdout + "".join(p.read_text() for p in m.REQ.iterdir()), "and no reason is kept")
for op in ("bank_draw", "file_write", "workspace_publish", "bank_close", "read_own"):
    ok(not chk(op, commission=A, participant_id="lead")["ok"] and chk(op, commission=A, participant_id="critic-1")["ok"], f"stopped: {op} refuses the lead and passes a running specialist")
yml = m.CREPO / m.COMS / A / "commission.yaml"; kept = yml.read_text(); at = yaml.safe_load(kept)["stopped_at"]
ok(chk("read_own", commission=A, participant_id="critic-1")["stopped_at"] == at, "with when it stopped")
yml.write_text(kept.replace(at, "2026-01-02T03:04:05Z"))
r = [chk(op, commission=A, participant_id="critic-1") for op in ("bank_draw", "file_write", "workspace_publish", "bank_close", "read_own")]
ok(all(not x["ok"] and "is stopped" in x["error"] for x in r), "a day after the stop nobody's id opens its work", r)
yml.write_text(kept)
yml.write_text(kept.replace(at, "2026-01-02T03:04:05Z"))
r = state(A, "stopped"); ok(r["ok"] and r["state"] == "stopped" and yaml.safe_load(yml.read_text())["stopped_at"] == "2026-01-02T03:04:05Z", "stopped again, it keeps the time it was stopped", r)
yml.write_text(kept)
r = [issue(A), amend(A, "# Late")]
ok(all(not x["ok"] and "stopped" in x["error"] for x in r), "stopped: nobody is issued, and nobody amends", r)
r = opened("B3-A15", continues=A); s = status("B3-A15")
ok(r["ok"] and s["commission"]["continues"] == A and set(s) == {"ok", "commission", "brief", "participants"}, "what it continues is a number", s)
ok(chk("bank_draw", commission="B3-A15", participant_id="lead")["line"] == ["B3-A15", A], "and the line of work, which the bank scopes draws to")
ok(state(A, "closed")["ok"] and not chk("bank_close", commission=A, participant_id="critic-1")["ok"] and status(A)["commission"] == {"id": A, "state": "closed"}, "closed: nobody writes")
r = state(A, "stopped"); ok(not r["ok"] and "only by being reopened" in r["error"] and status(A)["commission"]["state"] == "closed", "closed: it is not stopped", r)
r = [state(A, "open"), state(A, "open", participant_id="lead", text="# PLANTED"), state(A, "open", owner=True)]
ok(all(not x["ok"] and "commissioner" in x["error"] for x in r) and status(A)["commission"]["state"] == "closed", "only the commissioner reopens", r)
r = reopen(A, request_id="reopen-0001")
ok(r["ok"] and "The question." in r["brief"] and r["brief"] == status(A)["brief"], "opened again, the answer is its brief", r)
ok("The question." not in "".join(p.read_text() for p in m.REQ.iterdir()), "which the request journal does not keep")
ok(state(A, "stopped")["ok"] and "brief" not in reopen(A, request_id="reopen-0001"), "nor does the same request give it again once it is stopped")
r = reopen(A, text="# Another"); ok(not r["ok"] and "leave text out" in r["error"], "a brief that is held is not replaced by reopening", r)
(m.CREPO / m.COMS / A / "COMMISSION.md").unlink(); m.cgit("commit", "-qam", "as a stopped commission after the renewal")
r = reopen(A); ok(not r["ok"] and "not held" in r["error"] and "text=" in r["error"] and status(A)["commission"]["state"] == "stopped", "with none held, reopening asks for one and changes nothing", r)
ok(not state(A, "closed", text="# x")["ok"], "and only reopening takes one")
r = reopen(A, text="# A question\n\nThe question."); ok(r["ok"] and "The question." in r["brief"] == status(A)["brief"], "given one, it opens", r)
amend("B001", "# From `" + "cd" * 20 + "`")
r = chk("read_own", commission="B001", participant_id=crit); ok(r["ok"] and r["revisions"] == [], "a commit written in the brief's text is no revision it may read", r)
ok(not any(amend("B001", "# x", revisions=x)["ok"] or opened("B002", revisions=x)["ok"] for x in (["ab" * 5], "ab" * 20, ["main"], [1])), "a revision is a full commit")
ok(amend("B001", "# Third", revisions=["ab" * 20])["ok"] and amend("B001", "# Fourth")["ok"] and status("B001")["commission"]["revisions"] == ["ab" * 20], "those given with the brief are kept until others are given, and shown")
state("B001", "stopped")
ok(chk("read_own", commission="B001", participant_id=crit)["revisions"] == ["ab" * 20] and "revisions" not in chk("file_write", commission="B001", participant_id=crit) and reopen("B001")["ok"],
   "also for a running specialist of a stopped one")
ok(state(A, "closed", owner=True)["ok"] and state(A, "closed")["ok"] and not reopen(A)["ok"] and reopen(A, owner=True)["ok"], "what the Owner closed the Owner opens")

# ------------------------------------------------------------------------------------------- recovery, maintenance
ok(opened("RR-13")["ok"] and not chk("file_write", commission="RR-13", participant_id="lead", principal="another")["ok"], "a recovery participant belongs to one connection")
ok(not call("/commission/pause", {"on": True})["ok"] and call("/commission/pause", {"on": True, "principal": "cutover:test"})["paused"], "only a deploy step pauses writes")
r = opened("A001"); ok(not r["ok"] and "paused" in r["error"] and status("B001")["ok"], "paused: writes wait, reads go on", r)
call("/commission/pause", {"on": False, "principal": "cutover:test"})

# ----------------------------------------------------------------------------------------------- former identifiers
r = call("/keys/former", {"id": "abcd1234"}); ok(not r["ok"], "with no map every former id is unknown", r)
(m.CREPO / "legacy").mkdir()
(m.CREPO / m.FORMER).write_text(json.dumps({"keys": {"2026-12-01-a-name": "abcd1234"}, "cards": ["abcd1234", "wxyz9876"], "declarations": {"abcd1234": ["Cascade.A@" + "a" * 64]}}))
want = {"ok": True, "id": "abcd1234", "former_ids": ["2026-12-01-a-name"], "declarations": ["Cascade.A@" + "a" * 64]}
ok(all(call("/keys/former", {"id": x}) == want for x in ("abcd1234", "2026-12-01-a-name")) and not call("/keys/former", {"id": "../x"})["ok"], "either name of a claim gives all of them, and names alone")

# ------------------------------------------------------------------------------------------------------- the whole
s = call("/status", method="GET"); ok(s["valid"] and s["commissions"]["count"] == 6, "the status of the registry", s)
ok(re.fullmatch(r"(\.gitkeep|REGISTRY\.json|legacy|first-readings|commissions|\.git)( (\.gitkeep|REGISTRY\.json|legacy|first-readings|commissions|\.git))*", " ".join(sorted(p.name for p in m.CREPO.iterdir())))
   and {p.name for p in (m.CREPO / m.COMS).glob("*/*")} == {"commission.yaml", "COMMISSION.md"}, "a commission is two files")

# ---------------------------------------------------------------------------------------------------- deletion
def delete(cid, digest=None, elsewhere=(), **k): return call("/commission/delete", {"commission": cid, "digest": digest, "elsewhere": list(elsewhere), "owner": True, **k})
def preview(cid): return delete(cid)
def journal(rid): return json.loads((m.REQ / f"{rid}.json").read_text())
def clean(): return m.cgit("status", "--porcelain", m.COMS).stdout == ""
def store(): return "\n".join(p.read_text(errors="replace") for r in (T / "r", T / "c") for p in r.rglob("*") if p.is_file() and ".git" not in p.parts)


def mistaken(cid, tag):
    """A commission opened, amended, given a specialist and closed, each by a request id of its own; the calls to repeat."""
    calls = [("/commission/open", {"commission": cid, "text": "# A mistake", "title": "A mistake", "request_id": f"{tag}-open"}),
             ("/commission/amend", {"commission": cid, "text": "# Amended", "commissioner": True, "request_id": f"{tag}-amend"}),
             ("/commission/participant", {"commission": cid, "role": "critic", "request_id": f"{tag}-issue"}),
             ("/commission/state", {"commission": cid, "state": "stopped", "request_id": f"{tag}-stop"}),
             ("/commission/state", {"commission": cid, "state": "closed", "request_id": f"{tag}-close"})]
    assert all(call(*x)["ok"] for x in calls), cid
    return calls


def gone(cid):
    """Every way the service has of answering about a commission answers as for a number never used."""
    never = lambda r: json.dumps(r).replace("CE-88", cid)  # noqa: E731
    ask = [("/commission/status", {}), ("/commission/check", {"op": "file_write", "participant_id": "lead"}), ("/commission/check", {"op": "read_own", "participant_id": "critic-1"}),
           ("/commission/amend", {"text": "# x", "commissioner": True}), ("/commission/participant", {"role": "critic"}), ("/commission/state", {"state": "open", "commissioner": True}), ("/commission/delete", {"owner": True, "elsewhere": []})]
    return all(json.dumps(call(p, {"commission": cid, **k})) == never(call(p, {"commission": "CE-88", **k})) for p, k in ask) \
        and cid not in json.dumps(call("/commission/list")["open"]) and not m._cdir(cid).exists() and not m.DELETING.exists() and clean() \
        and cid not in m.cgit("ls-tree", "-r", "--name-only", "HEAD").stdout


count = lambda: call("/status", method="GET")["commissions"]["count"]  # noqa: E731
had, following = count(), call("/commission/list")["next"]
said = mistaken("CE-49", "mis49")
state("CE-49", "stopped"); reopen("CE-49")
r = preview("CE-49"); ok(r["ok"] and not r["deletable"] and "is open" in r["refused_because"][0], "open: the preview says it is refused", r)
r = delete("CE-49", r["digest"]); ok(not r["ok"] and "is open" in r["error"] and status("CE-49")["ok"], "and the deletion is refused", r)
state("CE-49", "stopped"); r = preview("CE-49")
ok(not r["deletable"] and "less than a day" in r["refused_because"][0] and not delete("CE-49", r["digest"])["ok"], "nor while a specialist may still be writing", r)
state("CE-49", "closed"); head = m.cgit("rev-parse", "HEAD").stdout; r = P = preview("CE-49")
ok(r["deletable"] and r["dependents"] == [] and {k: r["commission"][k] for k in ("id", "title", "state", "opened_by", "participants")} ==
   {"id": "CE-49", "title": "A mistake", "state": "closed", "opened_by": "test", "participants": ["lead", "critic-1"]} and r["commission"]["opened_at"] and re.fullmatch("[0-9a-f]{64}", r["digest"]),
   "the preview is the exact record, its digest and what depends on it", r)
ok(m.cgit("rev-parse", "HEAD").stdout == head and clean() and preview("CE-49")["digest"] == r["digest"], "and changes nothing")
r = [call("/commission/delete", {"commission": "CE-49", "elsewhere": [], **k}) for k in ({}, {"digest": P["digest"]}, {"digest": P["digest"], "owner": "true"}, {"digest": P["digest"], "commissioner": True})]
ok(all(not x["ok"] and "Owner's authority" in x["error"] for x in r), "without the gateway's assertion nothing is shown or deleted", r)
r = call("/commission/delete", {"commission": "CE-49", "owner": True, "digest": P["digest"]}); ok(not r["ok"] and "elsewhere" in r["error"], "nor by a caller that has not looked at the other stores", r)
r = delete("CE-49", P["digest"], [{"kind": "workspace", "id": "eng-x"}]); ok(not r["ok"] and "workspace eng-x" in r["error"], "what depends on it elsewhere is listed, and refuses it", r)
r = [delete("CE-49", x) for x in ("0" * 64, "", 7)]; ok(all(not x["ok"] and "Preview it again" in x["error"] for x in r), "another digest refuses it", r)
reopen("CE-49"); amend("CE-49", "# Changed since"); state("CE-49", "closed")
r = delete("CE-49", P["digest"]); ok(not r["ok"] and "Preview it again" in r["error"], "so does a record changed since the preview", r)
opened("CE-50", continues="CE-49"); r = delete("CE-49", preview("CE-49")["digest"])
ok(not r["ok"] and "continues it CE-50" in r["error"] and status("CE-50")["ok"], "one that another continues is refused, naming it", r)
state("CE-50", "closed"); r = delete("CE-50", preview("CE-50")["digest"]); ok(r["ok"] and gone("CE-50") and call("/commission/list")["next"]["CE"] == "CE-50", "the later one can go first; the highest number of all is offered again", r)

opened("CE-51"); call("/decl/reading/open", {"commission": "CE-51", "participant_id": "lead", "declaration": D}); state("CE-51", "closed")
r = delete("CE-51", preview("CE-51")["digest"]); ok(not r["ok"] and "first reading CE-51-lead-01" in r["error"], "a first reading refuses it", r)
opened("CE-52"); f = call("/decl/review", {"commission": "CE-52", "participant_id": "lead", "verdict": "stands", "declarations": [D]}); state("CE-52", "closed")
r = delete("CE-52", preview("CE-52")["digest"]); ok(f["ok"] and not r["ok"] and f"review {f['review_id']}" in r["error"] and m._store(m.DECL_REVIEWS), "a review refuses it, and stays", (f, r))
call("/commission/pause", {"on": True, "principal": "cutover:test"}); r = delete("CE-49", preview("CE-49")["digest"])
ok(not r["ok"] and "paused" in r["error"], "maintenance holds a deletion too", r); call("/commission/pause", {"on": False, "principal": "cutover:test"})

# requests that did not finish: one refused under this number, one whose process died, and one that does not name its commission
opened("CE-49", request_id="mis49-again")
(m.REQ / "mis49-died.json").write_text(json.dumps({k: v for k, v in journal("mis49-open").items() if k != "result"} | {"request_id": "mis49-died", "stage": "accepted"}))
(m.REQ / "mis49-mute.json").write_text(json.dumps({"request_id": "mis49-mute", "op": "commission_open", "fingerprint": "0", "stage": "refused"}))
(m.REQ / "broken-0001.json").write_text("{")
# as a journal holds them whose entries do not name their commission: three writes cut off, and one finished; and a named one of another commission
bare = {f"mute-{k}": {x: v for x, v in journal(f"mis49-{k}").items() if x not in ("result", "commission", "completed_at")} | {"request_id": f"mute-{k}", "stage": "accepted"} for k in ("issue", "amend", "stop")}
others = {"mute-done": {x: v for x, v in journal("amend-0001").items() if x != "commission"}, "cut-named": bare["mute-issue"] | {"commission": "CE-52"}}
for k, v in (bare | others).items():
    (m.REQ / f"{k}.json").write_text(json.dumps(v))
ok(preview("CE-49")["unnamed_requests_voided"] == 4, "the preview counts the unfinished requests of no stated commission", preview("CE-49"))
m.HELD.mkdir(exist_ok=True); (m.HELD / "CE-49-critic-1-01").write_text("HELD-CLAIM")
r = delete("CE-49", preview("CE-49")["digest"], principal="Will's phone"); left = store()
ok(r["ok"] and r["deleted"] and r["committed"] and r["was"]["title"] == "A mistake" and gone("CE-49"), "deleted: every answer is that of a number never used", r)
ok(not (m.HELD / "CE-49-critic-1-01").exists() and not re.search(r"CE-49|HELD-CLAIM|A mistake", left), "and no file of the stores names it")
log = m.cgit("log", "-p", "--format=%an%n%B").stdout
ok("# Changed since" in log and "commission delete: CE-49" in log and "Cascade-Research-Principal: Will's phone" in log and m.cgit("merge-base", "--is-ancestor", head.strip(), "HEAD", check=False).returncode == 0,
   "the history is not rewritten, and says who deleted it")
r = [call(p, b) for p, b in said] + [call("/commission/open", dict(said[0][1], request_id=x)) for x in ("mis49-again", "mis49-died", "mis49-mute")] + [call("/commission/open", dict(said[0][1], text="# Other"))]
ok(all(not x["ok"] and "void" in x["error"] for x in r) and gone("CE-49"), "no request made before brings it back", r)
r = delete("CE-49", P["digest"]); ok(not r["ok"] and "not open in the commission registry" in r["error"] and gone("CE-49"), "deleting it again changes nothing", r)
ok(all(journal(k) == v for k, v in others.items()), "a finished request, and an unfinished one that names another commission, stay as they were")
ok(call("/commission/amend", {"commission": "B001", "text": "# Second\n\nSECOND-WORDING.", "commissioner": True, "request_id": "amend-0001"}).get("replayed") is True, "another commission's requests are answered as before")
r = opened("CE-49", "# Another matter"); ok(r["ok"] and status("CE-49")["brief"] == "# Another matter\n" and [p["id"] for p in status("CE-49")["participants"]] == ["lead"], "the number is free, for a commission with nothing of the other", r)
r = [call(p, dict(b, request_id=b["request_id"].replace("mis49", "mute"))) for p, b in said[1:4]]
ok(all("void" in x.get("error", "") for x in r) and status("CE-49")["brief"] == "# Another matter\n" and [p["id"] for p in status("CE-49")["participants"]] == ["lead"], "nothing left unfinished under the old one writes into it", r)
state("CE-49", "stopped"); r = delete("CE-49", preview("CE-49")["digest"]); ok(r["ok"] and gone("CE-49"), "one that had its lead alone goes as soon as it is stopped", r)


# -------------------------------------------------------------------------------------- interrupted at every step
class Died(Exception): pass


def process(*a):
    """The service's own program over the same store, as a deploy step (`init`) or systemd starts it."""
    p = subprocess.Popen([sys.executable, "-I", "-B", str(HERE / "cascade_research_service.py"), *a], env={**os.environ, "CASCADE_RESEARCH_SOCKET": str(T / "other.sock")}, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if a:
        return p.communicate(timeout=60)[0]
    line = p.stdout.readline(); p.terminate(); p.wait()
    return line


def dies(at, after):
    """Make one step of a deletion fail, before or after it has done its work. Returns what puts it back."""
    where, name = {"files": (m.shutil, "rmtree"), "journal": (m, "_void"), "commit": (m, "_ccommit"), "end": (Path, "unlink")}[at]
    real = getattr(where, name)

    def fake(*a, **k):
        if at == "end" and a[0] != m.DELETING:
            return real(*a, **k)
        if after:
            real(*a, **k)
        raise Died(at)
    setattr(where, name, fake)
    return lambda: setattr(where, name, real)


steps = [(at, after) for at in ("files", "journal", "commit", "end") for after in (False, True)]
for i, (at, after) in enumerate(steps):
    for how in ("the next call", "a restart"):
        cid, tag = f"CE-{60 + i}", f"cut{i}{how[2]}"
        said = mistaken(cid, tag); d = preview(cid)["digest"]; back = dies(at, after)
        r = delete(cid, d)
        w = issue("B001")                    # refused while the step still fails; two of them are done once they have run
        back()
        cut = not r["ok"] and "has begun" in r["error"] and (w["ok"] if after and at in ("files", "end") else "has begun" in w["error"])
        if how == "a restart":
            was = m.DELETING.exists(); (m.CREPO / ".git/index.lock").write_text("") if was else None
            process("init"); cut &= m.DELETING.exists() == was
            cut &= "listening" in process()
        ok(cut and gone(cid) and all("void" in call(p, b).get("error", "") for p, b in said) and gone(cid) and call("/status", method="GET")["valid"],
           f"interrupted {'after' if after else 'before'} the step `{at}`, it is finished by {how}", (r, w))
said = mistaken("CE-70", "cut-reads"); d = preview("CE-70")["digest"]; back = dies("commit", False); delete("CE-70", d)
ok(status("B001")["ok"] and chk("file_write", commission="B001", participant_id="lead")["ok"] and not issue("B001")["ok"], "while one cannot finish, reads and bindings go on and writes wait"); back()
ok(issue("B001")["ok"] and gone("CE-70"), "and then both are done")
mistaken("CE-71", "cut-pause"); d = preview("CE-71")["digest"]; back = dies("commit", False); delete("CE-71", d); m.PAUSE.write_text("maintenance"); back()
head = m.cgit("rev-parse", "HEAD").stdout; (m.CREPO / ".git/index.lock").write_text("")
r = [status("B001")["ok"], issue("B001")["ok"], "listening" in process(), m.DELETING.exists(), (m.CREPO / ".git/index.lock").exists(), m.cgit("rev-parse", "HEAD").stdout == head]
ok(r == [True, False, True, True, True, True], "maintenance holds one that was interrupted: no call and no restart touches the registry", r)
call("/commission/pause", {"on": False, "principal": "cutover:test"}); ok(issue("B001")["ok"] and gone("CE-71"), "and it is finished once that is over")
ok(count() == had + 2 and call("/commission/list")["next"] == following | {"CE": "CE-53"}, "the other commissions are as they were", (count(), had, call("/commission/list")["next"]))
srv.shutdown()
print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)
