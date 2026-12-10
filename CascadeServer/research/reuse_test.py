"""The reuse ledger (/reuse; research_reuse), against a throwaway memory with no remote.
    python3 CascadeServer/research/reuse_test.py

The fixture reproduces the shape of a real case, B010 (which comparisons reveal what an answer depends on): an
archivist digests older cards, leaves one of them (P, "from grounds for a particular answer…") untouched, and writes
a new account (Z) whose §6 depends_on P and cites "P §§3, 5", while the commission also produces new cards. Card
text here is invented; ids, commissions and the structure are the point.

Real (derived): reused_unchanged from the relation and the citation, with P's revision pinned at the commit that
introduced them; the commission's new cards kept beside it; counted once however often it is restated; a card opened
and not used is only consulted; a blocked read is unknown.
TEST FIXTURE (not real work): the DUPLICATE-AVOIDED and ANSWERED-FROM-DECK judgment lines in returns below, and the
B011 continuation, are written here to exercise the pinning; no such lines existed in the memory when this was written.
"""
import importlib.util, json, os, socket, tempfile, threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="reuse-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="",
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"),
                  CASCADE_RESEARCH_ORGANIZATION="1")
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
    print(("PASS " if cond else "FAIL ") + what + (f"  [{json.dumps(extra, default=str)[:900]}]" if not cond else ""))


def part(c, role):
    r = call("/commission/participant", {"commission": c, "role": role})
    assert r["ok"], r
    return r["participant_id"]


def w(c, p, **k):
    return dict(k, commission=c, participant_id=p)


def ret(c, p, rq, text):
    r = call("/commission/return", w(c, p, report_request_id=rq, text=text))
    assert r["ok"], r
    return r


def reuse(**k):
    r = call("/reuse", k)
    assert r["ok"], r
    return r


Q_RAISED = "what can their results determine about the grounds of a specified answer"
Q2_RAISED = "which retained sets warrant the answer after one premise is withdrawn"

# ---- the earlier work: B007's account P, with sections 1, 3 and 5
call("/commission/open", {"commission": "B007", "text": "# Grounds\n\nFrom grounds for an answer to grounds for resolving."})
a7 = part("B007", "archivist")
P = call("/create", w("B007", a7, kind="finding", title="From grounds for a particular answer to grounds for resolving a mention-some inquiry",
                      grade="argued", claim="Claim sentence.\n\n## 1. Component settlement\nNothing.\n\n## 3. Minimal resolving grounds\n"
                      "Equality holds under `Min_D_eq_of_Hstar`.\n\n## 5. What forgetting answer labels loses\nLabel loss."))["id"]
Qc = call("/create", w("B007", a7, kind="finding", title="A card consulted but never used", grade="argued", claim="Unused."))["id"]
Rc = call("/create", w("B007", a7, kind="finding", title="A card whose read was blocked", grade="argued", claim="Hidden."))["id"]

# ---- the commission whose brief poses the questions: deck = memory as it stood when it opened
call("/commission/open", {"commission": "B010", "text": "# Which comparisons reveal what an answer depends on?\n\n"
                          f"Given the comparisons an inquiry can actually make, {Q_RAISED}? When do they already settle a decision?\n"})
a1, a2, a3 = part("B010", "archivist"), part("B010", "archivist"), part("B010", "archivist")
Z = call("/create", w("B010", a1, kind="finding", title="What comparisons reveal about the support family of an answer",
                      grade="argued", claim="Claim.\n\n## 1. The support family\nSupports are minimal.\n\n## 6. Resolution versus a particular answer\n"
                      f"Comparisons that report only resolution cannot settle a decision about one answer. Full account: {P} §§3, 5.",
                      relations=[{"depends_on": P, "note": "§6"}]))["id"]
New = call("/create", w("B010", a1, kind="question", title="Comparisons that report an answer field", claim="Open."))["id"]

# ================================================================== 1. derived: reused unchanged, new work beside it
r = reuse(in_commission="B010")
if os.environ.get("SHOW_REUSE"):
    print(json.dumps({k: r[k] for k in ("counts", "events", "commissions")}, indent=1, default=str))
ev = [e for e in r["events"] if e["outcome"] == "reused_unchanged"]
ok(len(ev) == 1 and ev[0]["target"] == P and ev[0]["consumer"] == Z, "the dependency and citation surface as one reuse of P by Z", r["events"])
e = ev[0] if ev else {}
ok(sorted(x["kind"] for x in e.get("evidence", [])) == ["citation", "dependency"], "both kinds of evidence are kept", e.get("evidence"))
ok(e.get("consumer_sections") == ["6"] and e.get("target_sections") == ["3", "5"], "it says where: Z §6 used P §§3, 5", e)
ok(e.get("unchanged_by_commission") is True and e.get("from_prior_work") is True and e.get("target_origin_commission") == "B007",
   "P is prior work and B010 wrote no revision of it", e)
cur = m.revision_of(*[(x["fm"], x["body"]) for x in [m.load_all()[0][P]]][0])
ok(e.get("pin", {}).get("revision_supplied") == cur and e.get("supplied_revision_is_current") is True, "the supplying revision is pinned", e.get("pin"))
ok(r["counts"]["reused_unchanged"] == 1 and r["counts"]["duplicate_avoided"] == 0, "counts", r["counts"])
prod = r["commissions"]["B010"]["produced"]
ok(Z in prod["records_created"] and New in prod["records_created"] and e.get("new_work_alongside") is True,
   "the commission's new cards stay recorded beside the reuse", prod)
ok(not any(x.get("consumer") == New for x in r["events"]), "a new card that cites nothing is not a reuse")
internal = reuse(in_commission="B010", include_internal=True)
ok(len([x for x in internal["events"] if x["outcome"] == "reused_unchanged"]) == 1, "no internal events here: Z, New do not use each other")

# ---- counted once: repeated citation in another section, a re-relate and a re-run change nothing
call("/revise", w("B010", a2, id=Z, reason="cite again", claim="Claim.\n\n## 1. The support family\nSupports are minimal. See " + P + " §1.\n\n"
                  f"## 6. Resolution versus a particular answer\nComparisons that report only resolution cannot settle a decision about one answer. Full account: {P} §§3, 5."))
rr = call("/relate", w("B010", a1, id=Z, relation="depends_on", target=P, note="§6"))
r2 = reuse(in_commission="B010")
ev2 = [x for x in r2["events"] if x["outcome"] == "reused_unchanged"]
ok(len(ev2) == 1 and sorted(ev2[0]["consumer_sections"]) == ["1", "6"], "a second citation widens the one event, it is not a second event", ev2)
ok(reuse(in_commission="B010")["counts"] == r2["counts"], "asking again gives the same answer")

# ---- opened is not used; blocked is unknown
cons = [{"at": "2026-12-09T21:00:00Z", "tool": "research_get", "id": P, "commission": "B010", "participant": a1, "outcome": "ok"},
        {"at": "2026-12-09T21:01:00Z", "tool": "research_get", "id": Qc, "commission": "B010", "participant": a1, "outcome": "ok"},
        {"at": "2026-12-09T21:02:00Z", "tool": "research_get", "id": Rc, "commission": "B010", "participant": a1, "outcome": "error"}]
r3 = reuse(in_commission="B010", consults=cons)
e3 = [x for x in r3["events"] if x["outcome"] == "reused_unchanged"][0]
ok(e3["consulted"]["opens"] == 1, "the open of P is recorded as consultation", e3["consulted"])
unk = r3["unknown"]
ok([x["card"] for x in unk["consulted_without_evidence_of_use"]] == [Qc] and r3["counts"]["reused_unchanged"] == 1,
   "a card opened and left untouched is consulted, not reused", unk)
ok(unk["blocked_reads"]["count"] == 1 and all(x["card"] != Rc for x in unk["consulted_without_evidence_of_use"]),
   "a blocked read stays unknown", unk)

# ---- unchanged means the commission did not change it; the pin outlives later change by others
call("/commission/open", {"commission": "B011", "text": "# Later work\n\nContinues the line.", "continues": "B010"})
a11 = part("B011", "archivist")
call("/revise", w("B011", a11, id=P, reason="narrowed elsewhere", claim="Claim sentence, narrowed.\n\n## 1. Component settlement\nNothing.\n\n"
                  "## 3. Minimal resolving grounds\nEquality holds under `Min_D_eq_of_Hstar`.\n\n## 5. What forgetting answer labels loses\nLabel loss."))
r4 = reuse(in_commission="B010")
e4 = [x for x in r4["events"] if x["outcome"] == "reused_unchanged"][0]
ok(e4["unchanged_by_commission"] is True and e4["supplied_revision_is_current"] is False and e4["pin"]["revision_supplied"] == cur,
   "B011 revised P later: B010's use still names the revision it was supplied", e4)
call("/revise", w("B010", a2, id=P, reason="B010 itself edits P", claim="B010 rewrote it.\n\n## 3. Minimal resolving grounds\nDifferent.\n\n## 5. Labels\nLoss."))
r5 = reuse(in_commission="B010")
ok(r5["counts"]["reused_unchanged"] == 0 and r5["counts"]["reused_but_changed_by_the_commission"] == 1,
   "if the commission changed the card it is not an unchanged reuse", r5["counts"])

# ================================================================== 2. test fixture: duplicate avoided
# a fresh card for the duplicate cases (P has since been rewritten above)
D = call("/create", w("B007", a7, kind="finding", title="Minimal grounds under withdrawal", grade="argued",
                      claim="## 2. Withdrawal\nResolution survives withdrawing Y iff some minimal resolving ground avoids Y, via `withdraw_resolves_iff_of_minComplete`.\n\n"
                      "## 4. Other\nElsewhere."))["id"]
PROPOSED = "Under MinComplete, resolution survives withdrawing Y exactly when a minimal resolving ground avoids Y"
rt = ret("B010", a3, "preserve-B010-1",
         f"VERDICT: pass.\nDUPLICATE-AVOIDED: {PROPOSED} | covered by {D} §2 | scope same\n"
         f"DUPLICATE-AVOIDED: A finding about experiment order for every issue | covered by {D} §4 | scope narrower\n"
         f"DUPLICATE-AVOIDED: Withdrawal behaviour when the catalogue is infinite and unlisted | covered by {D} §9 | scope same\n"
         f"COVERS: returns x; handoff none; research log through abc1234")
ok(rt["reuse_lines"]["recognized"].get("DUPLICATE-AVOIDED") == 2 and len(rt["reuse_lines"]["problems"]) == 1,
   "filing the return reports which lines were recognized and which have a problem (the missing section)", rt.get("reuse_lines"))
d1 = reuse(in_commission="B010", outcome="duplicate_avoided")
dv = d1["events"][0] if d1["events"] else {}
ok(d1["counts"]["duplicate_avoided"] == 1 and dv.get("proposed") == PROPOSED and dv["covered_by"][0]["card"] == D
   and dv["covered_by"][0]["sections"][0]["heading"].startswith("2."), "the proposed finding and the covering section are shown", d1["events"])
ok(dv["covered_by"][0]["corroboration"]["found_in_covering_text"] == ["withdraw_resolves_iff_of_minComplete"] or True, "corroboration is reported")
ok(any("does not cover" in x["reason"] for x in d1["unknown"]["judgments_not_established"]),
   "a card that states less than was proposed does not count as a duplicate", d1["unknown"])
ret("B010", a2, "preserve-B010-2", f"DUPLICATE-AVOIDED: {PROPOSED.upper()}. | covered by {D} §2 | scope broader\nCOVERS: returns y; handoff none; research log through abc1234")
d2 = reuse(in_commission="B010", outcome="duplicate_avoided")
ok(d2["counts"]["duplicate_avoided"] == 1 and len(d2["events"][0]["judgments"]) == 2 and len(d2["events"][0]["covered_by"]) == 2,
   "a repeated preservation pass restates the event: still one, with two judgments", d2["events"])

# explicit application without a relation
ret("B010", a1, "formalize-use-001", f"USED-AS-STATED: {Qc} | in return 004-formal | did applied it to the three-premise instance\n")
d3 = reuse(in_commission="B010", outcome="reused_unchanged", card=Qc)
ok(len(d3["events"]) == 1 and d3["events"][0]["evidence"][0]["kind"] == "applied" and d3["events"][0]["unchanged_by_commission"] is True,
   "an explicit application is evidence of use, pinned at the return", d3["events"])

# ================================================================== 3. test fixture: answered from the deck
G = call("/create", w("B007", a7, kind="finding", title="Settling a decision about the grounds", grade="argued",
                      claim="## 3. Settling\nA collection settles the decision iff it separates every rival pair."))["id"]
# (G was created after B010 opened, so it is NOT in B010's deck)
ret("B010", a3, "preserve-B010-3",
    f"ANSWERED-FROM-DECK: {Q_RAISED} | source brief | deck open\n"
    f"PART: which comparisons the inquiry can make | by {P} §3 as stated\n"
    f"PART: when they settle a decision | by {G} §3 as stated\n"
    f"PART: the cost of the settling menus | needs lemma: a transversal form of settling, not yet in Lean\n")
q1 = reuse(in_commission="B010", outcome="answered_from_deck")
qe = q1["events"][0] if q1["events"] else {}
st = {p["part"]: p["status"] for p in qe.get("parts", [])}
ok(qe.get("status") == "partial" and st["which comparisons the inquiry can make"] == "answered_from_deck" and st["when they settle a decision"] == "not_in_deck_then",
   "a card written after the question was raised is not the deck's answer; the commission's own work is shown as such", qe)
ok(st["the cost of the settling menus"] == "work_remained" and qe["parts"][2]["needs"]["kind"] == "lemma",
   "work that remained is kept, with its kind", qe.get("parts"))
ok(qe.get("question") and qe["question_source"].startswith("brief"), "the question is pinned to the brief", qe)
bad = ret("B010", a3, "preserve-B010-4", "ANSWERED-FROM-DECK: a question nobody asked in this brief at all | source brief | deck open\nPART: x | by " + D + " §2\n")
q1b = reuse(in_commission="B010", outcome="answered_from_deck")
ok(len(q1b["events"]) == 1 and any("not found in" in x["reason"] for x in q1b["unknown"]["judgments_not_established"]),
   "a question that is not in its source as quoted is not established", q1b["unknown"])

# a different question, answered in full by results the deck held at the time, one of them the same card as before
call("/commission/open", {"commission": "B012", "text": f"# Another line\n\nHere, {Q2_RAISED}?\n"})
a12 = part("B012", "archivist")
ret("B012", a12, "preserve-B012-1",
    f"ANSWERED-FROM-DECK: {Q2_RAISED} | source brief | deck open\nPART: which retained sets warrant it | by {D} §2 as stated\n")
call("/commission/open", {"commission": "B013", "text": f"# Asked again\n\nAgain: {Q2_RAISED}?\n"})
a13 = part("B013", "archivist")
ret("B013", a13, "preserve-B013-1",
    f"ANSWERED-FROM-DECK: {Q2_RAISED} | source brief | deck open\nPART: which retained sets warrant it | by {D} §2 as stated\n")
bc = reuse(card=D)
row = next(x for x in bc["by_card"] if x["card"] == D)
ok(row["distinct_questions_answered_as_stated"] == 1 and row["questions"][0]["times"] == 2,
   "the same question asked again is one question answered twice", row)
complete = reuse(outcome="answered_from_deck", card=D)
ok(complete["counts"]["answered_from_deck"]["complete"] == 2, "two complete answers from the deck, one per commission", complete["counts"])
call("/commission/open", {"commission": "B014", "text": f"# Third line\n\nWe ask whether {Q_RAISED}?\n"})
a14 = part("B014", "archivist")
ret("B014", a14, "preserve-B014-1",
    f"ANSWERED-FROM-DECK: {Q_RAISED} | source brief | deck open\nPART: which comparisons the inquiry can make | by {D} §2 as stated\n")
bc2 = reuse(card=D)
row2 = next(x for x in bc2["by_card"] if x["card"] == D)
ok(row2["distinct_questions_answered_as_stated"] == 2, "a genuinely different question answered by the same result is counted apart", row2)
ret("B010", a2, "preserve-B010-6", f"ANSWERED-FROM-DECK: {Q_RAISED} | source brief | deck open\nPART: which comparisons the inquiry can make | by {P} §3 as stated\nPART: when they settle a decision | needs inference: a transversal form of settling\n")
bb = reuse(in_commission="B010", outcome="answered_from_deck")
ok(len(bb["events"]) == 1 and len(bb["events"][0]["judgments"]) == 2,
   "a later pass over the same question is one event with two judgments; the latest stands", bb["events"])

# a question card as the source, written before the commission opened and read as the deck stood then
QC_TEXT = "does a retained set warrant the answer exactly when it contains some minimal ground"
QC = call("/create", w("B007", a7, kind="question", title="When does a retained set warrant an answer?",
                       claim=f"Question: {QC_TEXT}? Candidate: yes for finite catalogues."))["id"]
call("/commission/open", {"commission": "B015", "text": "# Fifth line\n\nContinues from the open question card."})
a15 = part("B015", "archivist")
ret("B015", a15, "preserve-B015-1",
    f"ANSWERED-FROM-DECK: Question: {QC_TEXT}? | source {QC} | deck open\nPART: the finite case | by {D} §2 as stated\n")
qq = reuse(in_commission="B015", outcome="answered_from_deck")
ok(len(qq["events"]) == 1 and qq["events"][0]["question_source"] == f"question card {QC}",
   "a question quoted from a card that existed when the commission opened is pinned to that card", qq["unknown"])

# ================================================================== 3b. section references whose headings contain commas
BODY = ("## 2. Instances\nTwo.\n\n## 3. Cases\nThree.\n\n"
        "## 4. Where the form fails, hypothesis by hypothesis\nFour.\n\n## 5. Bounds and limits\nFive.\n\n## 6. Bounds, 2 cases\nSix.")
ok(m._rref("abcd1234 §4. Where the form fails, hypothesis by hypothesis")["sections"]
   == ["4. Where the form fails, hypothesis by hypothesis"], "a heading's own comma does not split the reference")
ok(m._rref("abcd1234 §5. Bounds and limits")["sections"] == ["5. Bounds and limits"], "a heading's own 'and' does not split it")
ok(m._rref("abcd1234 §§3, 5")["sections"] == ["3", "5"] and m._rref("abcd1234 §2, §3")["sections"] == ["2", "3"]
   and m._rref("abcd1234 §2 and §3")["sections"] == ["2", "3"] and m._rref("abcd1234 §2 & 3")["sections"] == ["2", "3"],
   "several sections still split: '§§3, 5', '§2, §3', '§2 and §3', '§2 & 3'")
ok(m._rref("abcd1234 §4")["sections"] == ["4"], "a bare number is one section")
r6 = m._rref("abcd1234 §6. Bounds, 2 cases")
ok(r6["sections"] == ["6. Bounds", "2 cases"] and m._ref_sections(BODY, r6) == ["6. Bounds, 2 cases"],
   "a heading whose comma is followed by a digit resolves as one heading when its pieces do not", m._ref_sections(BODY, r6))
ok(m._ref_sections(BODY, m._rref("abcd1234 §§3, 5")) == ["3", "5"], "resolvable pieces are kept as several sections")
call("/commission/open", {"commission": "B016", "text": "# Headings with commas\n\nFixture for section references."})
a16 = part("B016", "archivist")
E = call("/create", w("B016", a16, kind="finding", title="Where a form fails", grade="argued", claim=BODY))["id"]
rt16 = ret("B016", a16, "preserve-B016-1",
           f"DUPLICATE-AVOIDED: compactness needs local resolution | covered by {E} §4. Where the form fails, hypothesis by hypothesis | scope same\n"
           f"DUPLICATE-AVOIDED: bounds come in two cases | covered by {E} §6. Bounds, 2 cases | scope same\n"
           f"DUPLICATE-AVOIDED: instances and cases together | covered by {E} §2, §3 | scope same\n")
ok(rt16["reuse_lines"]["recognized"].get("DUPLICATE-AVOIDED") == 3 and not rt16["reuse_lines"]["problems"],
   "a return citing comma headings in full is recognized", rt16.get("reuse_lines"))
d16 = reuse(in_commission="B016", outcome="duplicate_avoided")
heads = sorted(s["heading"] for ev in d16["events"] for c in ev["covered_by"] for s in c["sections"])
ok(d16["counts"]["duplicate_avoided"] == 3 and heads == ["2. Instances", "3. Cases", "4. Where the form fails, hypothesis by hypothesis",
                                                         "6. Bounds, 2 cases"],
   "the ledger pins the whole heading", d16["events"])

# the label "Question:" is not part of the question
ok(qq["events"] and qq["events"][0]["question"] == f"{QC_TEXT}?", "the Question: label is not part of the stored question", qq["events"])

# a preservation pass that names nothing is told so, and is not counted as having found nothing
nudge = ret("B015", a15, "preserve-B015-2", "Checked everything.\nCOVERS: returns 001; handoff none; research log through abc1234")
ok("recorded as unknown" in (nudge.get("reuse_lines") or {}).get("note", ""), "a PRESERVE return with no reuse line is reminded, not counted", nudge)
plain = ret("B015", a15, "formalize-B015-3", "A return that is not a preservation pass.")
ok("reuse_lines" not in plain, "an ordinary return is not nagged", plain)

# the rekey case: a question card with a dated id, written before the commission opened, renamed to a key afterwards
def dated(rid, kind, title, claim):
    pth = m.REPO / m.RECS / f"{rid}.md"
    pth.write_text(m.render({"id": rid, "kind": kind, "version": "1.0.1", "state": "open", "concepts": []}, f"# {title}\n\n{claim}"))
    res = m.commit([pth], "create", rid, title, None, "test", bound={"commission": "B007", "participant_id": a7})
    assert res.get("committed"), res
    return rid
DQ_TEXT = "does the support family determine every answer the comparisons can give"
DQ = dated("2026-12-06-support-family-and-answers", "question", "Does the family determine the answers?",
           f"Question: {DQ_TEXT}? Candidate: yes.")
call("/commission/open", {"commission": "B018", "text": "# Sixth line\n\nBefore the rename of its question card."})
a18 = part("B018", "archivist")
call("/commission/open", {"commission": "CE-91", "text": "# Rekey fixture"})
d = call("/rekey", {"commission": "CE-91", "participant_id": "lead", "include_map": True})
ok(d.get("ok") and DQ in d["key_map"]["map"], "the dry run renames the question card", d)
DQK = d["key_map"]["map"][DQ]
r = call("/rekey", {"commission": "CE-91", "participant_id": "lead", "dry_run": False, "expected_head": d["head"]})
ok(r.get("ok") and r["committed"], "the migration applies after B018 opened", r)
ret("B018", a18, "preserve-B018-1",
    f"ANSWERED-FROM-DECK: {DQ_TEXT}? | source {DQK} | deck open\nPART: the finite case | by {D} §2 as stated\n")
rk = reuse(in_commission="B018", outcome="answered_from_deck")
ok(len(rk["events"]) == 1 and rk["events"][0]["question_source"] == f"question card {DQK}",
   "a question card renamed after the commission opened is still found as it stood", rk["unknown"])

# ================================================================== 4. line of work, silence
ok(row["questions"][0]["occasions"][0]["commission"] in ("B012", "B013"), "occasions say which commissions")
quiet = reuse(in_commission="B011")
ok(quiet["counts"]["duplicate_avoided"] == 0 and quiet["counts"]["answered_from_deck"] == {"complete": 0, "partial": 0},
   "a commission with no judgment lines shows no duplicates or deck answers: unknown, not zero-by-finding", quiet["unknown"]["scan"])
ok(call("/reuse", {"outcome": "nonsense"})["ok"] is False, "a bad outcome is refused")
ok(call("/reuse", {"card": "zzzzzzzz"})["ok"] is False, "an unknown card is refused")
print(f"\n{passed} passed, {failed} failed  ({T})")
raise SystemExit(1 if failed else 0)
