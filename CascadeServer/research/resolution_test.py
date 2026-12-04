"""The resolution gate (design #79 §3) in the research memory, against a throwaway memory (no remote).
    python3 CascadeServer/research/resolution_test.py
Settling keeps its grounds (scope, ledger-verified draws, independent reviews) and needs nothing more; only a
settlement marked conclusion=true is held to the firm rule: a stated scope, a completed draw or concluded sealed
examination under the commission (the gateway verifies it in the ledger and passes it as _evidence), and a review
from another commission at the current revision. A later revision withdraws a conclusion and marks an ordinary
settlement as revised since.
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
T = Path(tempfile.mkdtemp(prefix="resolution-test-"))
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




def rec(title, com="B3-A14", part="lead", **kw):
    return call("/create", dict({"kind": "note", "title": title, "claim": "A probe.", "origin": "resolution test",
                                 "commission": com, "participant_id": part}, **kw))


def settle(rid, by, com="B3-A14", part="lead", **kw):
    if kw.get("conclusion"):
        kw.setdefault("claim_type", "interpretive")
    return call("/settle", dict({"id": rid, "state": "settled", "reason": "accepted", "settled_by": by,
                                 "commission": com, "participant_id": part}, **kw))


def review(rid, verdict, com, part="critic-1", **kw):
    return call("/review", dict({"id": rid, "verdict": verdict, "text": "Checked the Lean and the cases.",
                                 "commission": com, "participant_id": part}, **kw))


for c, cont in (("B3-A13", None), ("B3-A14", "B3-A13"), ("B3-A20", None), ("B3-A21", None)):
    ok(call("/commission/open", {"commission": c, "text": f"# {c}", **({"continues": cont} if cont else {})})["ok"],
       f"setup: {c} open")
    call("/commission/participant", {"commission": c, "role": "critic"})

h = rec("A hypothesis about placement", kind="hypothesis")
d = rec("Decision record", kind="decision")
ok(h["ok"] and d["ok"], "setup: a hypothesis (created under B3-A14) and a decision")
EV = [{"request_id": "b3a14-draw-0001", "kind": "closed-draw", "commission": "B3-A14"}]


def fm_of(rid):
    return call("/get", {"id": rid})["record"]["frontmatter"]


# --- ordinary settlement: no gate, grounds kept
q1 = rec("Is the placement unique?", kind="question")
r = settle(q1["id"], d["id"])
ok(r["ok"], "an ordinary settlement needs only its reason and settling record", r)
res = fm_of(q1["id"]).get("resolution", {})
ok(res.get("as") == "settled" and res.get("examined") is False and "scope" not in res,
   "it records how it was settled: answered, not independently examined", res)
g = call("/search", {"query": "placement unique"})
ok(any(x.get("settlement", "").startswith("answered") and "not independently examined" in x["settlement"]
       for x in g["results"]), "search results say how it was settled", g["results"][:1])
reg = call("/view", {"name": "register"})["markdown"]
ok("settled (answered, not independently examined)" in reg, "and so does the register view")

# --- conclusion: the firm rule
r = settle(h["id"], d["id"], conclusion=True)
ok(not r["ok"] and "scope" in r["error"] and "evidence" in r["error"] and "review" in r["error"]
   and "without conclusion=true" in r["error"], "a conclusion with nothing is refused, saying what's missing", r)
r = settle(h["id"], d["id"], scope="bounded placements", _evidence=EV, conclusion=True)
ok(not r["ok"] and "review" in r["error"], "scope and evidence alone don't make a conclusion", r)
r = settle(h["id"], d["id"], scope="bounded", _evidence=[dict(EV[0], commission="B3-A20")], conclusion=True)
ok(not r["ok"] and "evidence" in r["error"], "evidence from an unrelated commission doesn't count", r)
g = call("/get", {"id": h["id"]})
rev0 = g["record"]["revision"]
ok(len(rev0) == 16 and g["record"]["reviews"] == [], "research_get shows the current revision, no reviews yet")
ok(review(h["id"], "stands", "B3-A14")["ok"], "a review from the same commission is filed")
ok(review(h["id"], "stands", "B3-A13")["ok"], "and one from the commission it continues")
r = settle(h["id"], d["id"], scope="bounded", _evidence=EV, conclusion=True)
ok(not r["ok"] and "review" in r["error"], "neither counts: same line of work", r)
r = review(h["id"], "narrowed", "B3-A20")
ok(not r["ok"] and "scope" in r["error"], "a narrowed verdict must give its scope", r)
r = review(h["id"], "maybe", "B3-A20")
ok(not r["ok"] and "verdict" in r["error"], "verdicts are stands, narrowed or fails", r)
ok(review(h["id"], "stands", "B3-A20")["ok"], "a review from another commission")
r = settle(h["id"], d["id"], scope="bounded", _evidence=EV, participant_id="critic-1", conclusion=True)
ok(not r["ok"] and "specialists don't settle" in r["error"], "(a specialist still can't settle)", r)
r = settle(h["id"], d["id"], scope="bounded placements", conclusion=True,
           _evidence=EV + [dict(EV[0], request_id="b3a13-seal-0001", kind="sealed-examination", commission="B3-A13")])
ok(r["ok"], "a conclusion: scope, evidence under its own line, independent review", r)
res = fm_of(h["id"]).get("resolution", {})
ok(res.get("as") == "conclusion" and res.get("examined") and res.get("scope") == "bounded placements"
   and res.get("revision") == rev0 and len(res.get("evidence", [])) == 2 and res.get("reviews") == ["003-B3-A20-critic-1"],
   "the record keeps its grounds: scope, revision, evidence, reviews", res)

r = call("/relate", {"id": h["id"], "relation": "depends_on", "target": d["id"], "commission": "B3-A14",
                     "participant_id": "lead"})
ok(r["ok"] and "conclusion withdrawn" in (r.get("acceptance_withdrawn") or ""), "a later revision withdraws a conclusion", r)
fm = fm_of(h["id"])
ok(fm["state"] == "open" and fm["resolution"].get("withdrawn") and "settled_by" not in fm, "reopened, saying why", fm)
ok("Conclusion withdrawn" in m.git("log", "-1", "--format=%B").stdout, "and the commit says so too")
r = settle(h["id"], d["id"], scope="bounded", _evidence=EV, conclusion=True)
ok(not r["ok"] and "earlier revision" in r["error"], "the old reviews no longer count", r)
ok(review(h["id"], "fails", "B3-A21")["ok"], "a review at the new revision that fails")
ok(review(h["id"], "stands", "B3-A20")["ok"], "and one that stands")
r = settle(h["id"], d["id"], scope="bounded", _evidence=EV, conclusion=True)
ok(not r["ok"] and "fails" in r["error"], "a failing independent review blocks a conclusion", r)
r = settle(h["id"], d["id"], scope="bounded", _evidence=EV)
res = fm_of(h["id"]).get("resolution", {}) if r["ok"] else {}
ok(r["ok"] and res.get("examined") is False and res.get("reviews_failing") == ["004-B3-A21-critic-1"],
   "settled without claiming a conclusion: allowed, and the failing review is on the record", r)

# --- claim types: a theorem needs proof and review, not draws; an interpretation needs draws and review
fq = rec("A formal statement", kind="hypothesis")
r = settle(fq["id"], d["id"], scope="as stated", conclusion=True, claim_type="maybe")
ok(not r["ok"] and "claim_type" in r["error"], "a conclusion states its claim type", r)
ok(review(fq["id"], "stands", "B3-A20")["ok"], "an independent review of it")
r = settle(fq["id"], d["id"], scope="as stated", conclusion=True, claim_type="formal")
ok(not r["ok"] and "graded formal" in r["error"] and "evidence" not in r["error"],
   "a formal conclusion needs the record's Lean, not draws (this record has none)", r)
fl = rec("A proved statement", kind="hypothesis", grade="formal", lean=[{"decl": "Cascade.agree_refl", "build": "1.0.0"}])
ok(fl["ok"] and review(fl["id"], "stands", "B3-A20")["ok"], "a formal record with Lean, independently reviewed", fl)
r = settle(fl["id"], d["id"], scope="as stated", conclusion=True, claim_type="formal")
res = fm_of(fl["id"]).get("resolution", {}) if r["ok"] else {}
ok(r["ok"] and res.get("claim_type") == "formal" and res.get("examined") and "evidence" not in res,
   "a formal conclusion: proof plus independent review, no draws needed", r)
fl2 = rec("Proved and interpreted", kind="hypothesis", grade="formal", lean=[{"decl": "Cascade.agree_symm", "build": "1.0.0"}])
review(fl2["id"], "stands", "B3-A20")
r = settle(fl2["id"], d["id"], scope="as stated", conclusion=True, claim_type="both")
ok(not r["ok"] and "evidence" in r["error"] and "graded formal" not in r["error"], "`both` needs the draws as well", r)
ok(settle(fl2["id"], d["id"], scope="as stated", conclusion=True, claim_type="both", _evidence=EV)["ok"],
   "and passes with them")

# --- harmless links don't revise: what a record supports, answers or relates to isn't what it claims
x = rec("Another decision", kind="decision")
for rel in ("relates", "supports", "answers", "refines"):
    r = call("/relate", {"id": q1["id"], "relation": rel, "target": x["id"], "commission": "B3-A14",
                         "participant_id": "lead"})
    fm = fm_of(q1["id"])
    ok(r["ok"] and fm["state"] == "settled" and not fm["resolution"].get("revised_since"), f"adding `{rel}` is harmless", fm)
# --- an ordinary settlement whose dependencies change stays settled, marked
r = call("/relate", {"id": q1["id"], "relation": "depends_on", "target": d["id"], "commission": "B3-A14",
                     "participant_id": "lead"})
fm = fm_of(q1["id"])
ok(r["ok"] and fm["state"] == "settled" and fm["resolution"].get("revised_since"),
   "an ordinary settlement revised later stays settled, marked revised since", fm)
ok("revised since" in call("/get", {"id": q1["id"]})["record"]["settlement"], "and says so")
ok(call("/settle", {"id": h["id"], "state": "withdrawn", "reason": "refuted", "settled_by": d["id"],
                    "commission": "B3-A14", "participant_id": "lead"})["ok"], "withdrawing is never gated")
ok(call("/validate", {})["valid"], "the record set stays valid")
q = rec("A question from B3-A20", com="B3-A20", kind="question")
ok(review(q["id"], "stands", "B3-A20")["ok"], "a review from the commission that created the record")
r = settle(q["id"], d["id"], scope="x", _evidence=EV, conclusion=True)
ok(not r["ok"] and "B3-A20" in r["error"], "doesn't count either: the record's own commission", r)
srv.shutdown()
print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)
