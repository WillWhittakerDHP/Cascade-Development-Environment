"""In-place revision and deletion are recognised as service operations; the same changes by hand are not (#263).
    python3 CascadeServer/research/revision_test.py    (throwaway memory; production's mechanisms switched on)

On fixtures: a revision and a deletion made through the service, and the equivalent hand edits, all after one
baseline commit; research_validate(since=baseline) reports only the hand edits under changed_outside_rules, apart
from overall validity. A researcher can recover the earlier text, the reason and who revised it; a review stays with
the revision it read; a grade can fall and cannot rise.
"""
import hashlib, importlib.util, json, os, socket, tempfile, threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="revision-test-"))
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


C, R = "B1-A90", "B1-A91"
call("/commission/open", {"commission": C, "text": "# Revision fixture"})
call("/commission/open", {"commission": R, "text": "# Review fixture"})
arch = call("/commission/participant", {"commission": C, "role": "archivist"})["participant_id"]
critic = call("/commission/participant", {"commission": R, "role": "critic"})["participant_id"]
W, V = {"commission": C, "participant_id": arch}, {"commission": R, "participant_id": critic}


def rec(title, claim, grade="argued"):
    r = call("/create", dict({"kind": "finding", "title": title, "claim": claim, "grade": grade}, **W))
    assert r.get("ok"), r
    return r["id"]


SVC_REV, HAND_REV = rec("Service revised", "Every bounded chain stabilizes."), rec("Hand revised", "Every chain stabilizes.")
SVC_DEL, HAND_DEL = rec("Service deleted", "A redundant claim."), rec("Hand deleted", "Another redundant claim.")
r = call("/review", dict({"id": SVC_REV, "verdict": "stands", "text": "Checked the bounded case."}, **V))
ok(r.get("ok"), "setup: a review of the first wording", r)
first_rev = r["revision"]
base = m.head()

# through the service: a correction of the claim's scope with a lower grade, and a deletion
r = call("/revise", dict({"id": SVC_REV, "claim": "Every bounded chain of length at least two stabilizes.",
                          "grade": "conjectured", "reason": "the length-one case was never argued"}, **W))
ok(r.get("ok") and r["kind"] == "substantive", "service revision accepted (scope corrected, grade lowered)", r)
ok(not call("/revise", dict({"id": SVC_REV, "grade": "formal", "reason": "raise"}, **W))["ok"], "a grade never rises in a revision")
r = call("/maintain", dict({"id": SVC_DEL, "delete": "redundant with an earlier finding", "reason": "fixture"}, **W))
ok(r.get("ok") and r.get("deleted"), "service deletion accepted", r)

# by hand: the same kinds of change, committed directly to the record repository
p = m.REPO / m.RECS / f"{HAND_REV}.md"
fm, body = m.parse(p.read_text())
fm["grade"] = "conjectured"
p.write_text(m.render(fm, body.replace("Every chain stabilizes.", "Every finite chain stabilizes.")))
m.git("rm", "-q", f"{m.RECS}/{HAND_DEL}.md")
m.regenerate_views()
m.git("add", "-A", "research")
m.git("-c", "user.name=someone", "-c", "user.email=someone@example.org", "commit", "-qm", "hand edits")
# a hand edit dressed as the service's operation, but made under another identity
p2 = m.REPO / m.RECS / f"{SVC_REV}.md"
fm2, body2 = m.parse(p2.read_text())
p2.write_text(m.render(fm2, body2 + "\nAn added sentence.\n"))
m.git("add", "-A", "research")
m.git("-c", "user.name=someone", "-c", "user.email=someone@example.org", "commit", "-qm",
      "looks like a revision\n\nCascade-Research-Op: revise")

v = call("/validate", {"since": base})
out = [x["change"] for x in v["changed_outside_rules"]]
svc = [x["change"] for x in v["changed_by_service"]]
ok(v["ok"] and v["valid"] and "changed_outside_rules" in v, "validity is reported apart from the since report", v)
ok(any(HAND_REV in x and "claim body changed" in x for x in out) and any(HAND_REV in x and "grade" in x for x in out),
   "the hand revision appears (body and grade)", out)
ok(any(HAND_DEL in x and "deleted" in x for x in out), "the hand deletion appears", out)
ok(any(SVC_REV in x and "claim body changed" in x for x in out)
   and [x for x in v["changed_outside_rules"] if SVC_REV in x["change"]][0]["op"] == "hand edit",
   "a hand edit carrying a revise trailer under another identity still appears", out)
ok(sum(SVC_REV in x for x in out) == 1, "the service revision itself is not reported outside the rules", out)
ok(not any(SVC_DEL in x for x in out), "the service deletion is not reported outside the rules", out)
ok(any(SVC_REV in x and "claim body" in x for x in svc) and any(SVC_REV in x and "grade" in x for x in svc)
   and any(SVC_DEL in x and "deleted" in x for x in svc), "both are listed as changed by the service", svc)
ok(all(x.get("commit") and x.get("op") for x in v["changed_outside_rules"] + v["changed_by_service"]),
   "each entry names its commit and operation")

# recover the earlier text, the reason and who revised it; reviews stay with the revision they read
g = call("/get", {"id": SVC_REV, "section": "revisions"})
revs = g["revisions"]
ok(g.get("ok") and len(revs) == 2 and revs[0]["revision"] == first_rev, "revisions listed oldest first", g)
ok(revs[0]["text"]["body"].endswith("Every bounded chain stabilizes.") and revs[0]["text"]["grade"] == "argued",
   "the earlier text and grade are recovered", revs[0])
ok(revs[0]["then"]["reason"] == "the length-one case was never argued" and revs[0]["then"]["by"] == arch
   and revs[0]["then"]["commission"] == C, "with the reason, the reviser and the commission", revs[0]["then"])
ok("author" not in g, "and no author: Git keeps who wrote it", g)
ok([x["verdict"] for x in revs[0]["reviews"]] == ["stands"] and revs[-1]["current"] and revs[-1]["reviews"] == [],
   "the review stays attached to the revision it read; none counts for the current one", revs)
ok(revs[-1]["text"]["grade"] == "conjectured", "the grade fell", revs[-1])
full = call("/get", {"id": SVC_REV})
ok(full.get("ok"), "the ordinary read still works", full)

# A body split over an unsupported field must not turn into a successful partial write.
old = {"decl": "Example.win", "build": "b", "source": "exp:" + "a"*40, "path": "Wrong.lean"}
good = {**old, "path": "Proof.lean", "source": "exp:" + "b"*40}
short = {"decl": "Check.win", "build": "b"}
qualified = {**short, "decl": "Example.Check.win"}
data = dict(W, kind="finding", title="Proof", claim="∃ a.\n\n## Examples\nA.\n\n## Open\nB.", grade="formal",
            lean=[old, short, good])
start = m.head()
ok(not call("/create", dict(data, sections="lost"))["ok"] and m.head() == start, "unknown create field refused")
created = call("/create", dict(data, context="commission context", reason="fixture"))
ok(created["outside_body"] == ["context", "reason"], "attribution and reason explicitly outside body")
key, saved = created["id"], created["stored"]
actual = call("/get", {"id": key})["record"]
ok(saved["sections"] == ["claim", "Examples", "Open"] and saved["body_chars"] == len(actual["body"])
   and saved["body_sha256"] == hashlib.sha256(actual["body"].encode()).hexdigest()
   and saved["revision"] == actual["revision"], "write receipt describes the complete saved body", saved)
call("/review", dict(V, id=key, verdict="stands", text="Read this revision."))
fixes = [{"old": old, "new": good}, {"old": short, "new": qualified}]
edit = dict(W, id=key, reason="repair paths and names", expected_revision=saved["revision"], lean_correct=fixes)
start = m.head()
for bad in ({"sections": "lost"}, {"claim": " "}, {"substantive": False}, {"lean_add": [old]},
            {"expected_revision": None}, {"expected_revision": "stale"}, {"lean_correct": []},
            {"lean_correct": fixes + [fixes[0]]}, {"lean_correct": [fixes[0], {"old": good, "new": old}]},
            {"lean_correct": [fixes[0], {"old": qualified, "new": short}]},
            {"lean_correct": [{"old": old, "new": {**good, "path": "../bad.lean"}}]}):
    r = call("/revise", {**edit, **bad})
    ok(not r["ok"] and m.head() == start, "invalid correction refused atomically: " + str(bad)[:45], r)
edit["request_id"] = "correction-test"
r = call("/revise", edit)
ok(r.get("ok") and r["lean_corrected"] == 2 and r["stored"]["lean_count"] == 2
   and r["stored"]["revision"] != saved["revision"] and r["stored"]["body_sha256"] == saved["body_sha256"],
   "correct and coalesce the existing target without rewriting the body", r)
ok(call("/revise", edit).get("replayed") and not call("/revise", dict(edit, request_id="stale-retry"))["ok"],
   "same request replays and a new stale write fails")
history = call("/get", {"id": key, "section": "revisions"})["revisions"]
ok(history[0]["text"]["lean"] == data["lean"] and history[0]["reviews"] and not history[-1]["reviews"]
   and history[-1]["text"]["lean"] == [qualified, good], "preserve original citations and reviews in history", history)
audit = call("/validate", {"since": start})
ok(audit["valid"] and audit["changed_by_service"] and not audit["changed_outside_rules"],
   "the audit recognizes the precise correction", audit)
after = call("/get", {"id": key})["record"]["frontmatter"]
ok(not m._authorized("lean", "revise", actual["frontmatter"], {**after, "lean": [qualified]}),
   "correction does not authorize an unrelated deletion")

# the schema now says how a claim is corrected
sch = json.dumps(call("/schema", {}) if False else m.schema())
ok("is a new record.\"" not in sch and "research_revise" in sch and "section=\\\"revisions\\\"" in sch,
   "research_schema describes revision, not 'any substantive change is a new record'")
print(f"\n{passed} passed, {failed} failed  ({T})")
raise SystemExit(1 if failed else 0)
