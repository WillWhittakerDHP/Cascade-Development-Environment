"""Progressive retrieval from the research memory: orientation, dossier, full, and section expansion.
    python3 CascadeServer/research/retrieval_test.py
Against a throwaway memory filled with records shaped like the migrated ones (long accounts with sections, short
claims, relations). Checks sizes, ranking, coverage reporting and that nothing is silently dropped.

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
T = Path(tempfile.mkdtemp(prefix="retrieval-test-"))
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




import random
random.seed(7)
words = ("bearer attribution state placement location role organization identification partition handle merge "
         "refinement observation agreement local global revision designation anchor").split()
ids = []
for i in range(150):
    topic = random.sample(words, 3)
    long = i % 10 == 0
    claim = (f"The {topic[0]} of a {topic[1]} is determined by its {topic[2]}. " +
             " ".join(f"Sentence {j} about {random.choice(words)} and {random.choice(words)}." for j in range(8)))
    if long:
        claim += "".join(f"\n\n## Development {k}\n\n" + " ".join(f"Step {j} of {random.choice(words)}." for j in range(60))
                         for k in range(6))
    kind = random.choice(["finding", "objection", "question", "hypothesis", "note", "opportunity"])
    rel = [{"relates": random.choice(ids)}] if ids and i % 3 == 0 else []
    r = call("/create", {"kind": kind, "title": f"{topic[0].title()} and {topic[1]} ({i})", "claim": claim,
                         "concepts": topic[:2], "relations": rel,
                         **({"grade": "conjectured"} if kind in ("finding", "objection", "hypothesis", "note") else {})})
    assert r["ok"], r
    ids.append(r["id"])
size = lambda x: len(json.dumps(x, ensure_ascii=False))

full = call("/on", {"concept": "state", "depth": "full"})
o = call("/on", {"concept": "state"})
ok(o["ok"] and o["depth"] == "orient" and size(o) < 9000, f"orientation is the default and compact ({size(o)} chars; full: {size(full)})")
ok(o["matched"] == full["matched"] and o["matched"] > o["shown"] and o["complete"] is False and "offset=" in o["next"],
   "it says how many records matched, how many it shows, and how to get the rest", {k: o[k] for k in ("matched", "shown", "complete")})
ok(sum(o["counts_by_kind"].values()) == o["matched"], "counts by kind cover every match, shown or not")
lines = [ln for g in o["records"].values() for ln in g]
ok(all(" · " in ln and " — " in ln for ln in lines) and all(len(ln) < 600 for ln in lines),
   "each line: id, kind, title and the claim's first sentence")
o2 = call("/on", {"concept": "state", "offset": o["shown"]})
seen1 = {ln.split(" · ")[0] for ln in lines}
seen2 = {ln.split(" · ")[0] for g in o2["records"].values() for ln in g}
ok(not (seen1 & seen2) and o2["offset"] == o["shown"], "the next page continues without repeats")
ok(o["related_concepts"] and "state" not in o["related_concepts"], "related concepts for navigation")
d = call("/on", {"concept": "state", "depth": "dossier"})
ok(d["ok"] and d["shown"] <= 8 and size(d) < 30000, f"the dossier: the top records' substance within budget ({size(d)} chars)")
long_e = [e for e in d["records"] if e.get("sections")]
ok(all("claim" in e and e["claim"] for e in d["records"]), "every dossier entry carries the claim's own text")
cut = [e for e in d["records"] if e.get("claim_cut")]
ok(all("not shown" in e["claim_cut"] for e in cut), "a cut claim says how much was left out")
lid = next(i for n, i in enumerate(ids) if n % 10 == 0)
t = call("/get", {"id": lid, "section": "toc"})
ok(t["ok"] and len(t["sections"]) == 7 and t["sections"][0]["section"] == "claim", "a record's table of sections", t)
s3 = call("/get", {"id": lid, "section": "Development 3"})
ok(s3["ok"] and s3["text"].startswith("## Development 3") and "Development 4" not in s3["text"], "one section on demand")
ok(not call("/get", {"id": lid, "section": "nonsense"})["ok"], "an unknown section is refused, listing the real ones")
ok(len(json.dumps(call("/get", {"id": lid}))) > len(json.dumps(s3)) * 3, "the whole record stays available")
ok(not call("/on", {"concept": "state", "depth": "summary"})["ok"], "depth is orient, dossier or full")
# ranking: tags, title and text on one scale; no recency or grade preference
r = call("/on", {"concept": "merge refinement", "depth": "full", "limit": 200})
ok(r["matched"] > 0, "multiword queries match")
# A declaration cited only in formal metadata must remain independently discoverable.
# The declaration/build strings below are synthetic retrieval fixtures, not proof claims.
decl = "Fixture.Retention.summary_suffices_iff"
fixture = call("/create", {"kind": "finding", "title": "An operational instrument",
                           "claim": "A synthetic theorem citation for retrieval testing.",
                           "grade": "formal",
                           "lean": [{"decl": decl, "build": "fixture-build"}]})
assert fixture["ok"], fixture
fid = fixture["id"]
for query in ("summary_suffices_iff", decl, "SUFFICES_IFF"):
    found = call("/search", {"query": query, "kind": "finding"})
    ok(found["ok"] and bool(found["results"]) and found["results"][0]["id"] == fid
       and found["results"][0]["matched_lean"] == [decl],
       f"search retrieves and identifies cited declaration for {query}")
    oriented = call("/on", {"concept": query, "depth": "full"})
    ok(oriented["ok"] and any(x["id"] == fid for x in oriented["by_kind"].get("finding", [])),
       f"concept retrieval includes attached declaration for {query}")
ok(not call("/search", {"query": "summary_suffices_iff", "kind": "obligation"})["results"],
   "declaration matching respects kind filters")
ok(not call("/search", {"query": "fixture-build"})["results"],
   "build identifiers are not accidentally indexed as declarations")
# Origin commissions come from Git, never from the card: the creating commit's commission trailer, or, for a
# record written before the provenance ruling without one, the origin its first committed text gave.
call("/commission/open", {"commission": "B3-A09", "text": "# Test commission"})
origin_record = call("/create", {"kind": "finding", "title": "A recovery result",
    "claim": "A mathematical result about continuity.", "commission": "B3-A09", "participant_id": "lead",
    "concepts": ["Hölder continuity"], "grade": "argued"})
assert origin_record["ok"], origin_record
oid = origin_record["id"]
cited_record = call("/create", {"kind": "question", "title": "A related issue",
    "claim": "See https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa/COMMISSIONS/B3-A09/REVIEW.md"})
assert cited_record["ok"], cited_record
cid = cited_record["id"]
other = call("/create", {"kind": "question", "title": "An unrelated issue", "claim": "A different result."})
assert other["ok"], other
# a card migrated from the earlier register by hand, with no commission trailer: its origin is only in the text of
# its first commit, and the provenance migration later removed that field from the card
legacy = "2026-12-01-legacy-recovery"
(m.REPO / m.RECS / f"{legacy}.md").write_text(
    "---\nid: 2026-12-01-legacy-recovery\nkind: note\ngrade: remarked\nversion: 1.0.1\nauthor: Will\n"
    "origin: B3-A-09 retrospective recovery\nbooks: [III]\n---\n\n# A legacy recovery\n\nA claim.\n")
m.git("add", "-A", m.RECS); m.git("commit", "-q", "-m", "hand-migrated card")
(m.REPO / m.RECS / f"{legacy}.md").write_text(m.render(
    {"id": legacy, "kind": "note", "grade": "remarked", "version": "1.0.1"}, "# A legacy recovery\n\nA claim."))
m.git("add", "-A", m.RECS); m.git("commit", "-q", "-m", "provenance removed from the card")
for query in ("B3-A09", "b3-a-09"):
    found = call("/search", {"query": query})
    ok(found["ok"] and {oid, cid, legacy} <= {x["id"] for x in found["results"]},
       f"bare commission query finds created-under and cited results: {query}")
    direct = call("/search", {"origin_commission": query})
    ok(direct["ok"] and {x["id"] for x in direct["results"]} == {oid, legacy},
       "origin filter: the creating commit's commission, or the first text's origin; not citations or longer IDs")
    assoc = call("/search", {"source_commission": query})
    ok(assoc["ok"] and {x["id"] for x in assoc["results"]} == {oid, cid, legacy}, "association filter includes source citations")
    ok(all(x.get("origin_commissions") or x.get("source_commissions") for x in found["results"] + direct["results"]
           if x["id"] in (oid, legacy)), "a commission search shows each card's commissions")
# CE-10: an ordinary lookup shows the mathematics without a commission badge; history and sources keep them
plain = call("/search", {"query": "continuity"})
ok(plain["ok"] and oid in {x["id"] for x in plain["results"]}
   and not any("origin_commissions" in x or "source_commissions" in x for x in plain["results"]),
   "an ordinary search adds no commission badge")
got = call("/get", {"id": oid})
ok(got["ok"] and "origin_commissions" not in got["record"] and "source_commissions" not in got["record"],
   "research_get shows no commission badge")
ok(call("/get", {"id": oid, "section": "sources"}).get("origin_commissions") == ["B3-A09"],
   "the sources section keeps the origin commission")
v = call("/validate", {})
ok(v["valid"] and "awaiting_provenance_migration" not in v, "the corpus is valid and has no migration state", v)
ok("awaiting_provenance_migration" not in call("/status", {}), "status has no migration state")
ok(call("/migrate_provenance", {"commission": "B3-A09", "participant_id": "lead", "principal": "t"}).get("ok") is not True,
   "the migration operation is gone")
for query in ("hölder continuity", "holder continuity"):
    found = call("/search", {"query": query, "concept": query})
    ok(found["ok"] and oid in {x["id"] for x in found["results"]}, f"accented concept retrieval: {query}")
    oriented = call("/on", {"concept": query, "depth": "full"})
    ok(oriented["ok"] and any(x["id"] == oid for x in oriented["by_kind"].get("finding", [])),
       f"accented concept ranking: {query}")
source = call("/get", {"id": cid, "section": "sources"})
ok(source["ok"] and source["source_commissions"] == ["B3-A09"] and len(source["source_links"]) == 1,
   "compact sources dossier retains pinned citation")
# Openings: open=true finds open cards and accounts' Open sections, which a kind filter cannot see.
acct = call("/create", {"kind": "finding", "title": "Pooling theorem for zebra excursions", "grade": "argued",
    "claim": "Pooling zebra excursions is exact at budget one.\n\n## 1. Proof\n\nBy splicing.\n\n## Open\n\n"
             "- Whether the restricted zebra family commutes with pooling; it matters because updates need it.\n"
             "- A sharper bank test of the budget."})
assert acct["ok"], acct
q_open = call("/create", {"kind": "question", "title": "Do zebra pools commute with restriction?",
    "claim": "For which zebra families does pooling commute with restriction?"})
assert q_open["ok"], q_open
plain = call("/create", {"kind": "finding", "title": "A zebra lemma with nothing open", "grade": "argued",
    "claim": "Zebras commute with restriction trivially here."})
assert plain["ok"], plain
ok(acct["id"] not in {x["id"] for x in call("/search", {"query": "zebra restricted commutes", "kind": "question"})["results"]},
   "a kind filter cannot see an account's Open section (the gap)")
found = call("/search", {"query": "zebra restricted commutes", "open": True})
ids = {x["id"]: x for x in found["results"]}
ok(found["ok"] and acct["id"] in ids and q_open["id"] in ids and plain["id"] not in ids,
   "open=true finds the open question and the account's Open section, not a finding with nothing open", found)
ok(ids.get(acct["id"], {}).get("matched_section") == "Open" and ids[acct["id"]].get("open_items") == 2
   and "restricted zebra" in ids[acct["id"]].get("excerpt", ""), "with the section, its item count and an excerpt from it", ids.get(acct["id"]))
ok(acct["id"] not in {x["id"] for x in call("/search", {"query": "splicing", "open": True})["results"]},
   "an account matches open=true only through its Open section")
ok(acct["id"] in {x["id"] for x in call("/search", {"query": "", "open": True, "limit": 200})["results"]},
   "an empty query with open=true lists accounts with Open sections")
orient = json.dumps(call("/on", {"concept": "zebra excursions"}))
ok("[open: 2 in section 'Open']" in orient, "research_on marks an account's Open section", orient[:400])
srv.shutdown()
print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)
