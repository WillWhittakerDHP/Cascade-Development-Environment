# Local test of the CascadeLibrary service (no root needed): python3 library_service_test.py ../library/cascade_library_service.py
import json, os, socket, subprocess, sys, time, tempfile
root = tempfile.mkdtemp(); sock = root + "/l.sock"
env = dict(os.environ, CASCADE_LIBRARY_ROOT=root, CASCADE_LIBRARY_SOCKET=sock)
svc = subprocess.Popen([sys.executable, "-I", "-B", sys.argv[1]], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
for _ in range(50):
    if os.path.exists(sock): break
    time.sleep(0.1)
OWNER = {"principal": "admin:will", "scopes": ["admin"], "owner": True}
INV = {"principal": "oauth:Claude", "scopes": ["library", "inspect"], "owner": False}
OTHER = {"principal": "x", "scopes": ["inspect"], "owner": False}
def call(path, body=None, who=INV, method="POST"):
    b = dict(body or {}, _caller=who); raw = json.dumps(b).encode()
    s = socket.socket(socket.AF_UNIX); s.connect(sock)
    s.sendall(f"{method} {path} HTTP/1.1\r\nHost: l\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)): d += c
    head, _, payload = d.partition(b"\r\n\r\n"); return int(head.split()[1]), json.loads(payload)
P = F = 0
def check(cond, name, extra=""):
    global P, F
    if cond: P += 1; print("PASS", name)
    else: F += 1; print("FAIL", name, extra)
def cr(bid):
    return call("/query", {"ids": [bid]})[1]["records"][0]["derived"]["claim_revision"]
def reg(t, rec, part="lead", who=INV, id=None, rid=None, com="B3-A14", binding=True):
    # the gateway passes the commission binding it checked (design #79 step 3): commission, participant, role
    role = part if part in ("lead", "owner") else part.rsplit("-", 1)[0]
    b = {"record_type": t, "record": rec, "participant_id": part, "id": id, "request_id": rid}
    if binding:
        b["_binding"] = {"commission": com, "participant_id": part, "role": role}
    return call("/register", b, who)

src = {"kind": "paper", "title": "Universal coalgebra: a theory of systems", "authors": ["J.J.M.M. Rutten"], "year": 2000,
       "traditions": ["coalgebra-bisimulation"], "stance": "foundational", "bears_on": ["Book III state"],
       "access": {"provenance": "CWI institutional repository, final version", "license": "publisher copyright; author-deposited final version",
                  "license_source": "https://ir.cwi.nl/pub/48"}}
c, r = reg("source", src); check(c == 200 and r["id"] == "SRC-0001", "register source", r)
check(r["record"]["access"]["delivery"]["passages"] == "owner" and r["record"]["access"]["holding"] == "record-only", "defaults: owner-only passages, record-only")
c, r = reg("source", dict(src, access=dict(src["access"], delivery={"passages": "any-authenticated"}))); check(c == 400, "investigator cannot set delivery inside a source", r)
c, r = reg("source", src, rid="req-abcdef1"); c2, r2 = reg("source", src, rid="req-abcdef1")
check(r2.get("replayed") and r2["id"] == r["id"], "idempotent request id")
c, r = reg("source", dict(src, title="other"), rid="req-abcdef1"); check(c == 409, "reused request id with different params refused")

# hold a text (owner ingest) -- text file with distinctive sentences
txt = ("Page one. A bisimulation between two systems is a relation that is itself the carrier of a system such that both projections are homomorphisms of systems.\f"
       "Page two. Every system has a largest bisimulation which is an equivalence relation called bisimilarity on its states.")
open(root + "/inbox/f.bin", "w").write(txt)
c, r = call("/ingest", {"source": "SRC-0001", "filename": "f.bin"}, INV); check(c == 403, "investigator cannot ingest")
c, r = call("/ingest", {"source": "SRC-0001", "filename": "f.bin"}, OWNER); check(c == 200 and r["pages"] == 2, "owner ingests text", r)
c, r = call("/read", {"source": "SRC-0001", "first_page": 1}, INV); check(c == 403, "owner-only delivery: investigator cannot read", r)
c, r = call("/read", {"source": "SRC-0001", "first_page": 1}, OWNER); check(c == 200 and "bisimulation" in r["pages"][0]["text"], "owner can read")
c, r = call("/search", {"query": "largest bisimulation"}, INV)
check(c == 200 and r["texts"] and r["texts"][0]["snippets"] is None and r["texts"][0]["pages"] == [2], "search shows matching pages but no snippet text", r)
c, r = reg("delivery", {"source": "SRC-0001", "passages": "commissioned-investigators", "snippets": "none", "basis": "test"}); check(c == 403, "investigator cannot set delivery")
c, r = reg("delivery", {"source": "SRC-0001", "passages": "commissioned-investigators", "snippets": "none", "basis": "author-deposited version; consultation only"}, part="owner", who=OWNER)
check(c == 200, "owner sets delivery", r)
c, r = call("/read", {"source": "SRC-0001", "first_page": 2}, INV); check(c == 200, "investigator reads after owner widens passages")
c, r = call("/read", {"source": "SRC-0001", "first_page": 2}, OTHER); check(c == 403, "token without library scope cannot read commissioned-investigators text")
c, r = call("/search", {"query": "largest bisimulation"}, INV); check(r["texts"][0]["snippets"] is None, "snippets still withheld (snippets=none)")
reg("delivery", {"source": "SRC-0001", "passages": "commissioned-investigators", "snippets": "same-as-passages", "basis": "b"}, part="owner", who=OWNER)
c, r = call("/search", {"query": "largest bisimulation"}, INV); check(r["texts"][0]["snippets"] and "largest" in r["texts"][0]["snippets"][0]["text"], "snippets once allowed")

# cards: reproduction check
card = {"source": "SRC-0001", "locator": "§5, Def. 5.1, p. 31", "item": "definition", "name": "bisimulation",
        "statement": "A bisimulation between two systems is a relation that is itself the carrier of a system such that both projections are homomorphisms of systems."}
c, r = reg("card", card); check(c == 400 and "verbatim" in r["error"], "verbatim card refused (R3)", r)
c, r = reg("card", dict(card, quotations=[{"text": card["statement"], "locator": "p. 31", "justification": "the exact formulation matters"}]))
check(c == 200, "same text accepted as a justified quotation", r)
card2 = dict(card, statement="R ⊆ S×T is a bisimulation when R carries a coalgebra structure making both projections coalgebra homomorphisms.")
c, r = reg("card", card2); check(c == 200 and r["id"] == "CARD-0002", "restated card accepted")
c, r = reg("card", dict(card2, name="bisimilarity", item="theorem", locator="Thm 5.7", statement="Bisimilarity, the union of all bisimulations, is the greatest bisimulation and an equivalence."))
# formalization + review rules
frm = {"renders": ["CARD-0002", "CARD-0003"], "lean": {"path": "companion/Coalgebra/Bisim.lean", "revision": "aaa111", "namespace": "CascadeCompanion.Coalgebra"},
       "fidelity": {"headline_results": ["CARD-0003"], "deviations": "Sets-only functors."}}
c, r = reg("formalization", frm, part="formalizer-1"); check(c == 200 and r["id"] == "FRM-0001", "register formalization", r)
rv = {"formalization": "FRM-0001", "revision": "aaa111", "scope": ["CARD-0002"], "verdict": "faithful",
      "declarations_compared": ["CascadeCompanion.Coalgebra.IsBisimulation"], "method": "compared Def 5.1 with the Lean definition", "findings": "none"}
c, r = reg("review", rv, part="formalizer-1"); check(c == 403, "author cannot review own formalization")
c, r = reg("review", dict(rv, scope=["CARD-0001"]), part="critic-1"); check(c == 400, "review scope must be rendered cards")
c, r = reg("review", dict(rv, revision="old"), part="critic-1"); check(c == 409, "review of a non-current revision refused")
c, r = reg("review", rv, part="critic-1"); check(c == 200, "scoped review accepted", r)
c, r = call("/query", {"ids": ["FRM-0001"]}); d = r["records"][0]["derived"]
check(d["cards_reviewed_at_current_revision"] == ["CARD-0002"] and d["cards_not_reviewed"] == ["CARD-0003"], "derived: scope honoured", d)
c, r = reg("formalization", dict(frm, lean=dict(frm["lean"], revision="bbb222")), part="formalizer-1", id="FRM-0001")
c, r = call("/query", {"ids": ["FRM-0001"]}); d = r["records"][0]["derived"]
check(d["valid_reviews"] == 0 and d["void_reviews"] == 1, "review void once revision moves", d)
c, r = call("/query", {"lacking_review": True}); check(r["count"] == 1, "lacking_review query")
# role rules (design #79): authorship is commission + participant; anyone who wrote the formalization is its author
c, r = reg("review", dict(rv, revision="bbb222"), part="formalizer-1", com="B3-A15")
check(c == 200, "formalizer-1 of another commission is another participant and may review", r)
c, r = reg("formalization", dict(frm, lean=dict(frm["lean"], revision="ccc333")), part="critic-3", id="FRM-0001")
c, r = reg("review", dict(rv, revision="ccc333"), part="critic-3")
check(c == 403 and "critic-3 of B3-A14" in r.get("error", ""), "a critic who updated the formalization can't review it", r)
c, r = reg("review", dict(rv, revision="ccc333"), part="critic-3", com="B3-A16")
check(c == 200, "the same label from another commission may", r)
c, r = reg("question", {"question": "unbound?"}, binding=False)
check(c == 403 and "binding" in r.get("error", ""), "a write without the gateway's commission binding is refused", r)
# bridges
br = {"kind": "obstruction", "endpoints": [{"ref": "FRM-0001", "revision": "bbb222"}, {"ref": "CASCADE", "revision": {"math_version": "1.0.0", "commit": "v1.0.0"}}],
      "statement": "No inquiry-preserving map of shape S", "lean": {"path": "bridges/X.lean"}}
c, r = reg("bridge", br); check(c == 400 and "translation_class" in r["error"], "obstruction needs S", r)
c, r = reg("bridge", dict(br, obstruction={"translation_class": "maps commuting with refinement", "property": "preserves bisimilarity"})); check(c == 200, "obstruction with S and P", r)
c, r = reg("bridge", dict(br, kind="correspondence", endpoints=[br["endpoints"][0]])); check(c == 400, "two pinned endpoints required")
c, r = reg("bridge", dict(br, kind="correspondence", endpoints=[{"ref": "FRM-0001", "revision": "bbb222"}, {"ref": "FRM-0001", "revision": "ccc"}], obstruction=None, status="reviewed")); check(c == 403, "investigator cannot self-promote to reviewed")
c, r = reg("bridge", dict(br, kind="correspondence", endpoints=[{"ref": "FRM-0001", "revision": "bbb222"}, {"ref": "FRM-0001", "revision": "ccc"}], obstruction=None)); check(c == 200 and r["id"] == "BRG-0002", "external-external bridge, both pinned")
c, r = reg("assessment", {"bridge": "BRG-0001", "endpoint_revisions": ["bbb222", "v1.0.0"], "claim_revision": cr("BRG-0001"), "judgment": "survived", "evidence": "x"}); check(c == 400, "survived needs Lean evidence")
c, r = reg("assessment", {"bridge": "BRG-0001", "endpoint_revisions": ["bbb222", "v1.0.0"], "claim_revision": cr("BRG-0001"), "judgment": "narrowed", "evidence": "x", "evidence_lean": ["bridges/X.lean:t"]}); check(c == 400, "narrowed needs scope_change")
c, r = reg("assessment", {"bridge": "BRG-0001", "endpoint_revisions": ["bbb222", "v1.0.0"], "claim_revision": cr("BRG-0001"), "judgment": "survived", "evidence": "proof", "evidence_lean": ["bridges/X.lean:main"]}, part="librarian-1")
check(c == 403 and "librarian" in r.get("error", ""), "a librarian can't assess a bridge", r)
c, r = reg("assessment", {"bridge": "BRG-0001", "endpoint_revisions": ["bbb222", "v1.0.0"], "claim_revision": cr("BRG-0001"), "judgment": "survived", "evidence": "proof", "evidence_lean": ["bridges/X.lean:main"]}); check(c == 200 and r["event"]["commission"] == "B3-A14", "assessment recorded, with its commission", r)

c, r = call("/record_build", {"record": "BRG-0001", "environment": {"commit": "ddd", "build_id": "1.0.0+lean4.35.0"}, "result": "failed", "participant_id": "t"})
check(c == 200 and r["event"]["result"] == "failed", "build event recorded")
c, r = call("/query", {"record_type": "bridge", "unassessed": True}); check(r["count"] == 1 and r["records"][0]["id"] == "BRG-0001", "no verdict on the current pins (its assessment names the CASCADE pin differently) -> unassessed", r["records"][0]["status"] if r["records"] else r)
check(r["records"][0]["status"] == "conjectured", "build did not change status")
# assessment of an OLD revision must not clear 'unassessed' for a newer pinned revision
c, r = reg("bridge", dict(br, kind="correspondence", obstruction=None,
                          endpoints=[{"ref": "FRM-0001", "revision": "rev-B"}, {"ref": "CASCADE", "revision": {"math_version": "1.0.0", "commit": "v1.0.0", "tag": "v1.0.0"}}]))
nb = r["id"]
call("/record_build", {"record": nb, "environment": {"commit": "eee", "build_id": "1.0.0+lean4.35.0"}, "result": "compiled", "participant_id": "t"})
c, r = reg("assessment", {"bridge": nb, "claim_revision": cr(nb), "endpoint_revisions": ["rev-A", {"math_version": "1.0.0", "commit": "v1.0.0"}], "judgment": "survived", "evidence": "about A", "evidence_lean": ["bridges/X.lean:main"]})
check(c == 200 and r["event"]["about_current_revisions"] is False, "assessment of an old revision is accepted but marked not current", r)
c, r = call("/query", {"ids": [nb]}); d = r["records"][0]["derived"]
check(d["unassessed_at_current_revisions"] is True and d["stale_assessments"] == 1 and d["latest_assessment_at_current_revisions"] is None,
      "old-revision assessment does not clear 'unassessed' for the current revision", d)
c, r = reg("assessment", {"bridge": nb, "claim_revision": cr(nb), "endpoint_revisions": ["rev-B", {"math_version": "1.0.0", "commit": "v1.0.0"}], "judgment": "survived", "evidence": "about B", "evidence_lean": ["bridges/X.lean:main"]})
c, r = call("/query", {"ids": [nb]}); d = r["records"][0]["derived"]
check(r["records"][0]["events"][-1]["about_current_revisions"] is True and d["unassessed_at_current_revisions"] is False,
      "assessment of the current revisions (descriptive keys ignored) clears 'unassessed'", d)
c, r = reg("bridge", dict(br, kind="correspondence", obstruction=None,
                          endpoints=[{"ref": "FRM-0001", "revision": "rev-C"}, {"ref": "CASCADE", "revision": {"math_version": "1.0.0", "commit": "v1.0.0"}}]), id=nb)
c, r = call("/query", {"ids": [nb]}); d = r["records"][0]["derived"]
check(d["unassessed_at_current_revisions"] is True, "re-pinning an endpoint makes the bridge unassessed again", d)
# a verdict belongs to the claim and code examined, not only to the endpoint pins (handoff after #102)
EP = [{"ref": "FRM-0001", "revision": "rev-K"}, {"ref": "CASCADE", "revision": {"math_version": "1.0.0", "commit": "v1.0.0"}}]
EPR = ["rev-K", {"math_version": "1.0.0", "commit": "v1.0.0"}]
B1 = {"kind": "correspondence", "endpoints": EP, "statement": "Agreement is preserved on finite systems.",
      "lean": {"path": "bridges/Agree.lean", "revision": "bridge-v1", "main_theorems": ["agree_finite"]}}
def st(bid):
    c, r = call("/query", {"ids": [bid]}); return r["records"][0]["derived"]
def assess(bid, claim, judgment="survived"):
    return reg("assessment", {"bridge": bid, "endpoint_revisions": EPR, "claim_revision": claim, "judgment": judgment,
                              "evidence": "checked", "evidence_lean": ["bridges/Agree.lean:agree_finite"]})
def unassessed_ids():
    c, q = call("/query", {"record_type": "bridge", "unassessed": True})
    c, stt = call("/status", method="GET")
    return {x["id"] for x in q["records"]}, stt["unassessed_bridges"], q["count"]
c, r = reg("bridge", B1); bk = r["id"]
call("/record_build", {"record": bk, "environment": {"commit": "bridge-v1", "build_id": "1.0.0+lean4.35.0"}, "result": "compiled", "participant_id": "t"})
k1 = cr(bk)
c, r = reg("assessment", {"bridge": bk, "endpoint_revisions": EPR, "judgment": "survived", "evidence": "x", "evidence_lean": ["a:b"]})
check(c == 400 and "claim_revision" in r["error"] and k1 in r["error"], "an assessment must name the claim revision it examined", r)
c, r = assess(bk, "c-000000000000"); check(c == 400 and "not a revision" in r["error"], "an unknown claim revision is refused", r)
c, r = assess(bk, k1); d = st(bk)
check(c == 200 and r["event"]["about_current_revisions"] and not d["unassessed_at_current_revisions"]
      and d["latest_assessment_at_current_revisions"]["claim_revision"] == k1, "assessed at claim v1: current", d)
before = unassessed_ids()
# metadata-only edit: the verdict stands
c, r = reg("bridge", dict(B1, status="kernel-checked", lean=dict(B1["lean"], branch="lab/agree", namespace="Agree")), id=bk)
d = st(bk); check(cr(bk) == k1 and not d["unassessed_at_current_revisions"], "a metadata-only edit keeps the verdict current", d)
check(unassessed_ids() == before and bk not in before[0], "library_query and library_status agree (verdict current)")
# 1. strengthen the statement, endpoints fixed
c, r = reg("bridge", dict(B1, statement="Agreement is preserved on all systems."), id=bk)
d = st(bk); k2 = cr(bk)
check(k2 != k1 and d["unassessed_at_current_revisions"] and d["latest_assessment_at_current_revisions"] is None
      and d["latest_assessment"]["claim_revision"] == k1, "a stronger statement leaves the bridge awaiting assessment; v1's verdict stays in history", d)
u = unassessed_ids(); check(bk in u[0] and u[1] == u[2], "library_query and library_status agree (awaiting)", u)
# late submission: read v2, v3 is published, then the v2 verdict arrives
c, r = reg("bridge", dict(B1, statement="Agreement is preserved on all systems.",
                          lean=dict(B1["lean"], revision="bridge-v2")), id=bk)
k3 = cr(bk)
d = st(bk); check(k3 != k2 and d["unassessed_at_current_revisions"] and d["latest_build"]["claim_revision"] == k1,
                  "2. a new Lean revision leaves it awaiting; the latest build is of the old claim", d)
c, r = assess(bk, k2)
d = st(bk)
check(c == 200 and r["event"]["claim_revision"] == k2 and r["event"]["about_current_revisions"] is False
      and d["unassessed_at_current_revisions"] and d["latest_assessment"]["claim_revision"] == k2,
      "3. a late verdict on the version read is kept as that version's, and v3 still awaits assessment", d)
# a rebuild records compilation only
call("/record_build", {"record": bk, "environment": {"commit": "bridge-v2", "build_id": "1.0.0+lean4.35.0"}, "result": "compiled", "participant_id": "t"})
d = st(bk); check(d["unassessed_at_current_revisions"] and d["latest_build"]["claim_revision"] == k3,
                  "a successful rebuild of v3 does not establish a verdict", d)
c, r = assess(bk, k3)
d = st(bk); u = unassessed_ids()
check(c == 200 and not d["unassessed_at_current_revisions"] and d["latest_assessment_at_current_revisions"]["claim_revision"] == k3,
      "a fresh judgment of v3 establishes the verdict", d)
check(bk not in u[0] and u[1] == u[2], "library_query and library_status agree after reassessment", u)
# a rebuild of the same claim never unseats the verdict (Owner, 4 Dec 2026); a failed one is a warning
call("/record_build", {"record": bk, "environment": {"commit": "bridge-v2", "build_id": "1.0.0+lean4.35.0"}, "result": "failed", "participant_id": "t"})
d = st(bk)
check(not d["unassessed_at_current_revisions"] and d["build_failed_since_assessment"] and d["rebuilt_since_assessment"]["result"] == "failed",
      "a failed rebuild of the same claim keeps the verdict and shows as a warning", d)
check(bk not in unassessed_ids()[0], "library_query does not list it as awaiting assessment")
call("/record_build", {"record": bk, "environment": {"commit": "bridge-v2", "build_id": "1.0.0+lean4.35.0"}, "result": "compiled", "participant_id": "t"})
d = st(bk); check(not d["unassessed_at_current_revisions"] and not d["build_failed_since_assessment"], "a later successful rebuild clears the warning", d)
# obstructions: the translation class and the property are part of the claim
OB = dict(B1, kind="obstruction", statement="No translation preserves agreement.",
          obstruction={"translation_class": "maps commuting with refinement", "property": "preserves bisimilarity"})
c, r = reg("bridge", OB); ob = r["id"]; ko = cr(ob); assess(ob, ko)
c, r = reg("bridge", dict(OB, obstruction=dict(OB["obstruction"], translation_class="all maps")), id=ob)
check(cr(ob) != ko and st(ob)["unassessed_at_current_revisions"], "widening an obstruction's translation class needs a new verdict")
# existing records: a verdict carries forward only where the history establishes the claim and code it covered
import json as _j
def legacy(bid, edit_after):
    p = root + f"/records/bridge/{bid}.json"; x = _j.load(open(p))
    for e in x["events"]:
        if e["type"] == "assessment":
            e.pop("claim_revision", None); e["at"] = "2026-12-01T00:00:00Z"
    for h in x["history"]:
        h.pop("claim_revision", None); h["at"] = "2026-11-30T00:00:00Z"
    if edit_after:
        x["history"].append({"at": "2026-12-02T00:00:00Z", "by": "x", "principal": "x", "action": "update"})
    open(p, "w").write(_j.dumps(x))
c, r = reg("bridge", dict(B1, statement="Legacy A.")); la = r["id"]; assess(la, cr(la)); legacy(la, False)
c, r = reg("bridge", dict(B1, statement="Legacy B.")); lb_ = r["id"]; assess(lb_, cr(lb_)); legacy(lb_, True)
check(not st(la)["unassessed_at_current_revisions"], "legacy verdict, no edit since: carried forward")
check(st(lb_)["unassessed_at_current_revisions"] and st(lb_)["latest_assessment"]["claim_revision"] is None,
      "legacy verdict with an edit after it: not carried forward (unknown which claim it covered)")
c, r = reg("question", {"question": "Is the observation map an attribution?", "concerns": ["FRM-0001"]}); check(c == 200, "question")
c, r = call("/export", {}); check(c == 200 and not any("bisimulation between two systems is a relation that is itself" in f["content"] and "CARD-0001" not in f["path"] for f in r["files"]), "export carries no source text (except the declared quotation's card)")
check(any(f["path"] == "library/registry/index.json" for f in r["files"]), "export index")
# record numbers are never reused: remove the newest card's file (as an admin cleanup would), then register another
os.remove(root + "/records/card/CARD-0003.json")
c, r = reg("question", {"question": "spacer"}); c, r = reg("card", dict(card2, name="after removal"))
check(c == 200 and r["id"] == "CARD-0004", "removed CARD-0003 is not reissued", r.get("id"))
os.remove(root + "/ids.json")   # lost counter file: re-seeded from the journal, still no reuse
os.remove(root + "/records/card/CARD-0004.json")
c, r = reg("card", dict(card2, name="after counter loss")); check(c == 200 and r["id"] == "CARD-0005", "high-water re-seeded from journal", r.get("id"))
c, r = call("/status", method="GET"); check(r["counts"]["card"] == 3 and r["texts_held"] == 1, "status", r)
c, r = call("/withdraw", {"source": "SRC-0001", "reason": "test"}, OWNER); c2, r2 = call("/read", {"source": "SRC-0001"}, OWNER); check(c2 == 404, "withdrawn text no longer readable")
# progressive retrieval: listings are brief by default, named records full
c, r = call("/query", {"record_type": "bridge"})
check(c == 200 and r["view"] == "brief" and all("statement" in x and "events" not in x and "claim_revision" in x
                                                 for x in r["records"]), "bridge listings are brief, with claim revision and verdict", r["records"][:1])
c, r2 = call("/query", {"record_type": "bridge", "view": "full"})
check(len(json.dumps(r)) * 2 < len(json.dumps(r2)), f"brief is much smaller ({len(json.dumps(r))} vs {len(json.dumps(r2))} chars)")
c, r3 = call("/query", {"ids": [r["records"][0]["id"]]})
check(r3["view"] == "full" and "events" in r3["records"][0], "naming ids returns the full record")
c, r4 = call("/query", {"record_type": "source"})
check(all("passages" in x and "held" in x for x in r4["records"]), "source briefs keep the delivery restriction")
c, r5 = call("/query", {"record_type": "bridge", "view": "summary"}); check(c == 400, "view is brief or full")
print(f"\n{P} passed, {F} failed")
svc.terminate(); sys.exit(1 if F else 0)
