"""Maintained treatments in retrieval (#444): research_get and research_on add a generated `maintained` field for
cards a maintained subject (CascadeMemory) has taken up, and change nothing else.
    python3 CascadeServer/tests/maintained_test.py
Runs without a server. Three parts:
  1. the committed index (CascadeMemory/subjects/cards.json) as the gateway reads it: every card readable, every
     pointer resolves, a card that was only pointed to or set aside never reads as carried;
  2. the reader on its own: a missing, malformed or foreign index, malformed entries, the cache, odd results;
  3. the gateway's own research_get and research_on against a throwaway instance of the real research service, so
     the shapes annotated are the service's (plain and section reads, orient, dossier, full, a former id, an edition).
"""
import asyncio
import copy
import importlib.util
import json
import os
import re
import sys
import tempfile
import threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
T = Path(tempfile.mkdtemp(prefix="maintained-test-"))
SNAP = T / "snapshot"
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "state/gateway"), CASCADE_REPO_SNAPSHOT=str(SNAP),
                  CASCADE_RESEARCH_ROOT=str(T / "memory"), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"),
                  CASCADE_RESEARCH_REMOTE="", CASCADE_VERSIONS_JSON=str(vj),
                  CASCADE_RESEARCH_FORMAT=str(REPO / "CascadeServer/research/FORMAT.md"),
                  CASCADE_RESEARCH_EDITIONS_RUN=str(T / "edition"), CASCADE_SHAPE_LEADS="0")
(T / "state/gateway").mkdir(parents=True)
sys.path.insert(0, str(HERE.parent / "gateway"))
from cascade_gateway import app as A, core as C, maintained as MT, research as R  # noqa: E402

passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:400]}]" if not cond and extra != "" else ""))


IDX = SNAP / MT.INDEX
_tick = [0]


def put(obj, raw=None):
    """Write the snapshot's index (a new mtime each time, as a checkout gives)."""
    IDX.parent.mkdir(parents=True, exist_ok=True)
    IDX.write_text(raw if raw is not None else json.dumps(obj))
    _tick[0] += 1
    os.utime(IDX, ns=(10**18 + _tick[0] * 10**9,) * 2)


def entry(disposition, sections=(), note="n", subject="matching", title="Lifts and matching", revision="r0"):
    return {"title": "a card", "card_revision": revision,
            "treated": [{"subject": subject, "title": title, "disposition": disposition, "note": note,
                         "sections": [{"id": s, "title": s.title()} for s in sections]}]}


def index_of(cards):
    return {"format": MT.FORMAT, "subjects": {"matching": "Lifts and matching"}, "cards": cards}


# ------------------------------------------------------------------ 1. the committed index, as the gateway reads it
committed = json.loads((REPO / MT.INDEX).read_text())
C.REPO_SNAPSHOT = REPO
cards = MT.index()
ok(committed["format"] == MT.FORMAT and cards and set(cards) == set(committed["cards"]),
   "the committed index is the format the gateway reads, and every card in it is read", committed.get("format"))
details = {cid: MT.detail(cid) for cid in cards}
ok(all(d and d["treated"] for d in details.values()), "every committed card gives a research_get entry",
   [c for c, d in details.items() if not d])
ok(all(len(d["treated"]) == len(committed["cards"][c]["treated"]) for c, d in details.items()),
   "no committed treatment is dropped as malformed")
missing = []
for cid, d in details.items():
    for t in d["treated"]:
        view = REPO / f"CascadeMemory/subjects/{t['subject']}/views/mathematics.md"
        text = view.read_text() if view.exists() else ""
        missing += [(cid, p["id"]) for p in t["passages"] if f'<a id="{p["id"]}"></a>' not in text]
        if t["passages"] and not t.get("read", "").startswith(f"CascadeMemory/subjects/{t['subject']}/views/mathematics.md#{t['passages'][0]['id']}"):
            missing.append((cid, "read"))
ok(not missing, "every passage and `read` pointer names an anchor in the subject's committed view", missing[:5])
ok(not any("not shown" in t["stays_with_the_card"] for d in details.values() for t in d["treated"]),
   "no committed note is cut (what stays with the card is shown whole)")
ok(all(t["stays_with_the_card"] == " ".join(s["note"].split())
       for c, d in details.items() for t, s in zip(d["treated"], committed["cards"][c]["treated"])),
   "what stays with the card is the subject's own note")
not_carried = {c for c, e in committed["cards"].items() for t in e["treated"] if t["disposition"] in ("referenced", "outside")}
ok(not_carried and all("not carried" in ln and "incorporated" not in ln and "partly" not in ln
                       for c in not_carried for ln in MT.lines(cards[c])),
   "a referenced or set-aside card says `not carried` in its line and never `incorporated`")
ok(all("not carried" not in ln for c in set(cards) - not_carried for ln in MT.lines(cards[c])),
   "an incorporated or partly carried card does not say `not carried`")
ok(all("card remains the account" in t["means"] for c in not_carried for t in details[c]["treated"]),
   "research_get spells out that a referenced or set-aside card remains the account")
ok("sh79jsfg" in cards and details["sh79jsfg"]["treated"][0]["subject"] == "matching",
   "the card the e2e reads (sh79jsfg) is in the committed index")
ok("zzzzzzzz" not in cards, "an id this test uses as unlisted (zzzzzzzz) is not in the index")

# ------------------------------------------------------------------ 2. the reader on its own
C.REPO_SNAPSHOT = SNAP
plain = lambda cid, rev="r0": {"record": {"id": cid, "title": "t", "revision": rev, "body": "b"}, "active_release": "1.0.0", "note": "n"}
toc = lambda cid: {"id": cid, "title": "t", "flags": [], "sections": [{"section": "claim", "chars": 9}], "relations": [], "inbound": 0}


def same_without(res, before):
    after = copy.deepcopy(res)
    after.pop("maintained", None)
    return after == before


ok(not IDX.exists() and MT.index() == {}, "no index: nothing is read")
for name, res in (("research_get", plain("aaaa2222")), ("a section read", toc("aaaa2222"))):
    before = copy.deepcopy(res)
    ok(MT.annotate_get(res, "aaaa2222") is res and res == before, f"no index: {name} is returned exactly as it was")
on_orient = {"depth": "orient", "records": {"finding": ["aaaa2222 · finding/formal · T — lead", "bbbb3333 · finding · U — lead"],
                                             "question": ["cccc4444 · question · V — lead (N unchecked)"]}}
before = copy.deepcopy(on_orient)
ok(MT.annotate_on(on_orient) is on_orient and on_orient == before, "no index: research_on is returned exactly as it was")

put(None, raw="{not json")
ok(MT.index() == {} and "maintained" not in MT.annotate_get(plain("aaaa2222")), "a malformed index adds nothing")
put(None, raw="\xff\xfe".encode("latin-1").decode("latin-1"))
ok(MT.index() == {}, "an index that is not JSON text adds nothing")
put({"format": "MEMORY-CARDS-2", "cards": {"aaaa2222": entry("incorporated", ["one"])}})
ok(MT.index() == {} and "maintained" not in MT.annotate_get(plain("aaaa2222")), "an index of another format adds nothing")
for odd in ([], "x", 3, None, {"format": MT.FORMAT}, {"format": MT.FORMAT, "cards": []}, {"format": MT.FORMAT, "cards": "x"}):
    put(odd)
    res = MT.annotate_on(copy.deepcopy(on_orient))
    if MT.index() != {} or "maintained" in res or "maintained" in MT.annotate_get(plain("aaaa2222")):
        ok(False, "an index of the wrong shape adds nothing", odd)
        break
else:
    ok(True, "an index of the wrong shape adds nothing")

long_note = "Carried. " + "A sentence of the residue that is fairly long. " * 60
put(index_of({
    "aaaa2222": entry("incorporated", ["one", "two"], note="  stays\n here  "),
    "bbbb3333": entry("outside"),
    "cccc4444": entry("referenced", ["three"]),
    "dddd5555": entry("partly", ["one"], note=long_note),
    "eeee6666": "not an entry",
    "ffff7777": {"treated": "not a list"},
    "gggg8888": {"card_revision": 7, "treated": [
        {"subject": "matching", "disposition": "absorbed"}, "x", None, {"disposition": "partly"},
        {"subject": 3, "disposition": "partly"}, {"subject": "", "disposition": "partly"},
        {"subject": "matching", "disposition": ["partly"]},
        {"subject": "withdrawal", "disposition": "partly", "sections": 5, "note": 9, "title": None},
        {"subject": "matching", "title": "Lifts and matching", "disposition": "referenced",
         "sections": [{"id": 4}, "s", {"title": "no id"}, {"id": "kept"}]}]},
}))
d = MT.detail("aaaa2222")
ok(d and d["treated"] == [{"subject": "matching", "title": "Lifts and matching", "disposition": "incorporated",
                           "means": MT.DISPOSITIONS["incorporated"],
                           "passages": [{"id": "one", "title": "One"}, {"id": "two", "title": "Two"}],
                           "stays_with_the_card": "stays here",
                           "read": "CascadeMemory/subjects/matching/views/mathematics.md#one; or python3 "
                                   "CascadeMemory/memory.py show matching --section one --view investigation"}]
   and d["card_revision_read"] == "r0" and "card_revision_differs" not in d and "index_commit" not in d,
   "a listed card: subject, disposition, what it means, passages, what stays with the card, where to read", d)
ok(MT.detail("zzzz9999") is None and "maintained" not in MT.annotate_get(plain("zzzz9999")), "an unlisted card gets no field")
ok("revision the subject read" in MT.annotate_get(toc("aaaa2222"))["maintained"]["note"]
   and "revision the subject read" in MT.annotate_on({"records": {"finding": ["aaaa2222 · x"]}})["maintained"]["note"],
   "a section read and an orientation say their lines are as of the revision the subject read")
ok(MT.detail("eeee6666") is None and MT.detail("ffff7777") is None, "a malformed entry gives no field")
g = MT.detail("gggg8888")
ok(g and [(t["subject"], t["title"], t["disposition"], t["passages"], t["stays_with_the_card"]) for t in g["treated"]]
   == [("withdrawal", "withdrawal", "partly", [], ""), ("matching", "Lifts and matching", "referenced", [{"id": "kept", "title": "kept"}], "")]
   and "card_revision_read" not in g, "malformed rows and passages are left out without hiding the good ones", g)
ok(MT.lines(MT.index()["gggg8888"]) == ["withdrawal: partly", "matching: referenced, not carried (kept)"],
   "one line per subject: subject, disposition, passage ids", MT.lines(MT.index()["gggg8888"]))
cut = MT.detail("dddd5555")["treated"][0]["stays_with_the_card"]
whole = " ".join(long_note.split())
m = re.search(r" … \[(\d+) more characters not shown: the whole note is in CascadeMemory/subjects/cards\.md\]$", cut)
kept = cut[:m.start()] if m else ""
ok(m and len(kept) <= MT.NOTE_MAX and kept.endswith(".") and whole.startswith(kept) and len(kept) + int(m[1]) == len(whole),
   "an over-long note is cut at a sentence end, and the cut says how much is left out and where it is", cut[-200:])

res = plain("aaaa2222")
before = copy.deepcopy(res)
out = MT.annotate_get(res, "aaaa2222")
ok(out is res and same_without(res, before) and res["maintained"] == d and list(res)[-1] == "maintained",
   "research_get: the field is added last and every other field is as it was")
ok(MT.annotate_get(plain("aaaa2222", rev="r1"))["maintained"].get("card_revision_differs", "").startswith("this copy of the card is at revision r1; the subject read r0"),
   "a copy at another revision than the subject read says so")
res = toc("cccc4444")
before = copy.deepcopy(res)
MT.annotate_get(res)
ok(same_without(res, before) and set(res["maintained"]) == {"summary", "note"}
   and res["maintained"]["summary"] == ["matching: referenced, not carried (three)"],
   "a section read gets the lines only", res.get("maintained"))
ok(MT.annotate_get(toc("bbbb3333"))["maintained"]["summary"] == ["matching: outside, not carried"],
   "a card set aside reads `outside, not carried`")
ok(len(json.dumps(MT.annotate_get(toc("dddd5555"))["maintained"])) < 600, "a section read stays small whatever the note's length")
ok(MT.annotate_get({"record": {"id": "aaaa2222"}, "resolved_from": {"former_id": "2026-12-01-old", "id": "aaaa2222"}}, "2026-12-01-old")["maintained"]["treated"],
   "a former id: the card is looked up by the key the service resolved")
ok(MT.annotate_get({"revisions": [], "resolved_from": {"former_id": "2026-12-01-old", "id": "cccc4444"}}, "2026-12-01-old")["maintained"]["summary"],
   "a result that names its card only in resolved_from is still found")
ok(MT.annotate_get({"note": "n"}, "bbbb3333")["maintained"]["summary"] and "maintained" not in MT.annotate_get({"note": "n"}, "A title, not a key"),
   "the requested id is the last resort, and a request that is no key adds nothing")
own = {"record": {"id": "aaaa2222"}, "maintained": "the service's own"}
ok(MT.annotate_get(own) is own and own["maintained"] == "the service's own" and
   MT.annotate_on({"records": {"finding": ["aaaa2222 · x"]}, "maintained": 1})["maintained"] == 1,
   "a result that already has `maintained` is left alone")
for odd in (None, [], "text", 5, {"record": None}, {"record": "x"}, {"record": {"id": ["aaaa2222"]}}, {"id": {"a": 1}},
            {"record": {"id": None}, "id": 7, "resolved_from": "x"}, {"records": 5}, {"records": {"finding": [None, 3, {"id": []}, ["x"]]}},
            {"records": [None, {"id": 3}, "aaaa2222"], "by_kind": "x"}, {"by_kind": {"finding": {"id": "aaaa2222"}}}):
    before = copy.deepcopy(odd)
    try:
        a, b = MT.annotate_get(odd, {"not": "a string"}), MT.annotate_on(odd)
        fine = a is odd and b is odd and (not isinstance(odd, dict) or same_without(odd, before))
    except Exception as e:  # noqa: BLE001
        fine = False
        before = e
    if not fine:
        ok(False, "an unexpected result is returned as it came, without raising", (odd, before))
        break
else:
    ok(True, "an unexpected result is returned as it came, without raising")

# research_on, in the three shapes the service gives
res = copy.deepcopy(on_orient)
MT.annotate_on(res)
ok(same_without(res, on_orient) and res["maintained"]["cards"] == {
    "aaaa2222": "matching: incorporated (one, two)", "bbbb3333": "matching: outside, not carried",
    "cccc4444": "matching: referenced, not carried (three)"} and res["maintained"]["subjects"] == {"matching": "Lifts and matching"}
   and "more" not in res["maintained"], "orient lines ('id · …' grouped by kind): one line per listed card", res.get("maintained"))
dossier = {"depth": "dossier", "records": [{"id": "zzzz9999", "claim": "c"}, {"id": "gggg8888", "claim": "c"}, {"id": "eeee6666"}]}
res = copy.deepcopy(dossier)
MT.annotate_on(res)
ok(same_without(res, dossier) and res["maintained"]["cards"] == {"gggg8888": "withdrawal: partly; matching: referenced, not carried (kept)"}
   and res["maintained"]["subjects"] == {"withdrawal": "withdrawal", "matching": "Lifts and matching"},
   "dossier entries (dicts with id): listed cards only, two subjects on one line", res.get("maintained"))
full = {"depth": "full", "by_kind": {"finding": [{"id": "dddd5555", "title": "t"}], "note": [{"id": "zzzz9999"}]}}
res = copy.deepcopy(full)
MT.annotate_on(res)
ok(same_without(res, full) and res["maintained"]["cards"] == {"dddd5555": "matching: partly (one)"},
   "depth=full (`by_kind`, summaries with id): annotated too", res.get("maintained"))
none = {"depth": "orient", "records": {"finding": ["zzzz9999 · finding · T — lead"]}}
ok(MT.annotate_on(copy.deepcopy(none)) == none, "research_on showing no listed card gets no field")
many = {f"k{i:07d}": entry("partly", ["hall-equal-size", "pairs-family", "pairs-tests", "laws"]) for i in range(MT.LIST_MAX + 7)}
put(index_of(many))
res = MT.annotate_on({"records": {"finding": [f"{k} · finding · T — lead" for k in many]}})
ok(len(res["maintained"]["cards"]) == MT.LIST_MAX and res["maintained"]["more"].startswith("7 more")
   and list(res["maintained"]["cards"]) == list(many)[:MT.LIST_MAX] and len(json.dumps(res["maintained"])) < 4500,
   "a long list is bounded: the first LIST_MAX in the order shown, and how many more", len(json.dumps(res["maintained"])))

# the cache follows the file
put(index_of({"aaaa2222": entry("incorporated", ["one"])}))
first = MT.index()
reads = []
real = Path.read_text
Path.read_text = lambda self, *a, **k: (reads.append(self), real(self, *a, **k))[1]
try:
    again = MT.index()
    MT.annotate_get(plain("aaaa2222")); MT.annotate_on(copy.deepcopy(on_orient))
    ok(again is first and IDX not in reads, "an unchanged index is read once")
    put(index_of({"aaaa2222": entry("referenced", ["one"])}))
    ok(MT.detail("aaaa2222")["treated"][0]["disposition"] == "referenced" and reads.count(IDX) == 1,
       "a changed index (a new checkout) is read again, once")
    IDX.unlink()
    ok(MT.detail("aaaa2222") is None and MT.index() == {}, "an index that goes away takes the field with it")
    put(index_of({"aaaa2222": entry("partly", ["one"])}))
    ok(MT.detail("aaaa2222")["treated"][0]["disposition"] == "partly", "and one that comes back is read")
finally:
    Path.read_text = real
(SNAP / ".git").mkdir()
(SNAP / ".git/HEAD").write_text("ab" * 20 + "\n")
ok(MT.detail("aaaa2222")["index_commit"] == "ab" * 20, "the checkout's commit is named when it is detached at one")
(SNAP / ".git/HEAD").write_text("ref: refs/heads/main\n")
ok("index_commit" not in MT.detail("aaaa2222"), "and left out when the checkout is on a branch")

# An index edited by hand can parse and still hold text no JSON response can carry (a lone surrogate). The field is
# then left out; the card read itself is what must survive.
put(None, raw=json.dumps(index_of({"aaaa2222": entry("incorporated", ["one"], note="x SURROGATE"),
                                   "bbbb3333": entry("outside")})).replace("SURROGATE", "\\ud800"))
ok(MT.index().get("aaaa2222", {}).get("treated", [{}])[0].get("note") == "x \ud800", "the fixture holds a lone surrogate")
for name, res in (("research_get", plain("aaaa2222")), ("a section read", toc("aaaa2222")),
                  ("research_on", {"records": {"finding": ["aaaa2222 · x", "bbbb3333 · y"]}})):
    out = MT.annotate_on(res) if name == "research_on" else MT.annotate_get(res)
    try:
        json.dumps(out, ensure_ascii=False).encode("utf-8")
        fine = True
    except Exception:  # noqa: BLE001
        fine = False
    ok(fine, f"an index holding text that cannot be encoded: the {name} answer can still be sent")
ok("maintained" in MT.annotate_get(plain("bbbb3333")), "and a card whose own entry is sound keeps its field")

# ------------------------------------------------------------------ 3. the gateway's tools over the real service
spec = importlib.util.spec_from_file_location("svc", REPO / "CascadeServer/research/cascade_research_service.py")
svc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(svc)
svc.init_repo(); svc.ensure_skeleton()
srv = svc.Server(svc.SOCK, svc.Handler)
threading.Thread(target=srv.serve_forever, daemon=True).start()
(T / "edition-trial").mkdir()
os.symlink(svc.SOCK, T / "edition-trial/research.sock")     # an edition is the same service on its own socket
who = C.Principal("tok1", "Claude", ["memory"])
n = [0]


def raw(path, body, write=False):
    """The service's own answer, as the gateway's client returns it (no annotation)."""
    n[0] += 1
    code, res = asyncio.run(R._request("POST", path, dict(body, **({"principal": "test", "request_id": f"req-{n[0]:06d}"} if write else {}))))
    assert code == 200, (path, res)
    res.pop("ok", None)
    return res


def tool(fn, **kw):
    tok = A.PRINCIPAL.set(who)
    try:
        return asyncio.run(fn(**kw))
    finally:
        A.PRINCIPAL.reset(tok)


made = {}
for name, kind, grade, body in (
        ("carried", "finding", "argued", "Hall's condition characterizes assignments.\n\n## Proof\n\nBy induction on the selection.\n\n## Discussion\n\nA remark on matching."),
        ("pointed", "finding", "argued", "A matching result that a subject only points to."),
        ("aside", "question", None, "Is this matching question part of the subject?"),
        ("unlisted", "note", "remarked", "A matching note no subject took up.")):
    r = raw("/create", {"kind": kind, "title": f"Matching {name}", "claim": body, "concepts": ["matching"],
                        **({"grade": grade} if grade else {})}, write=True)
    made[name] = r["id"]
rev = raw("/get", {"id": made["carried"]})["record"]["revision"]
put(index_of({made["carried"]: entry("partly", ["two-readings", "composition"], note="The objection stays.", revision=rev),
              made["pointed"]: entry("referenced", ["beyond"]),
              made["aside"]: entry("outside")}))

for label, kw in (("plain", {}), ("toc", {"section": "toc"}), ("one heading", {"section": "Proof"}),
                  ("sources", {"section": "sources"}), ("revisions", {"section": "revisions"})):
    want = raw("/get", {"id": made["carried"], **kw})
    got = tool(A.research_get, id=made["carried"], **kw)
    mt = got.get("maintained") or {}
    shape = ("treated" in mt and mt["treated"][0]["disposition"] == "partly" and mt["card_revision_read"] == rev
             and "card_revision_differs" not in mt) if label == "plain" else \
        mt.get("summary") == ["matching: partly (two-readings, composition)"]
    ok(same_without(got, want) and shape, f"research_get ({label}) of a listed card: the service's answer plus the field", mt)
    kw = {"section": "claim"} if label == "one heading" else kw
    want = raw("/get", {"id": made["unlisted"], **kw})
    ok(tool(A.research_get, id=made["unlisted"], **kw) == want, f"research_get ({label}) of an unlisted card: the service's answer")
ok(len(json.dumps(tool(A.research_get, id=made["carried"], section="toc")["maintained"])) < 600,
   "the field on a table of contents is a few hundred characters")
got = tool(A.research_get, id=made["aside"])
ok(got["maintained"]["treated"][0]["disposition"] == "outside" and "set aside" in got["maintained"]["treated"][0]["means"]
   and got["maintained"]["treated"][0]["passages"] == [] and "read" not in got["maintained"]["treated"][0],
   "research_get of a card set aside says so, with no passage to read")
try:
    tool(A.research_get, id="Matching carried")
    ok(False, "a title is not an id")
except C.GatewayError as e:
    ok("no record" in str(e), "research_get by anything but an id is still refused by the service (404)", e)

keys = svc.REPO / svc.KEYS_FILE
keys.parent.mkdir(parents=True, exist_ok=True)
keys.write_text(json.dumps({"keys": {"2026-12-01-matching-carried": made["carried"]}}))
got = tool(A.research_get, id="2026-12-01-matching-carried")
ok(got.get("resolved_from", {}).get("id") == made["carried"] and got["record"]["id"] == made["carried"]
   and got["maintained"]["treated"][0]["disposition"] == "partly", "a former dated id reads its card, with the field", got.get("resolved_from"))
got = tool(A.research_get, id="2026-12-01-matching-carried", section="toc")
ok(got.get("resolved_from") and got["maintained"]["summary"], "and so does a section read by a former id")
keys.unlink()

ed = tool(A.research_get, id=made["pointed"], store="edition:trial")
ok(ed.get("store") == "edition:trial" and ed["maintained"]["treated"][0]["disposition"] == "referenced",
   "an edition read carries the field (the same checked-out index)", {k: ed.get(k) for k in ("store", "maintained")})
listed = index_of({made["carried"]: entry("partly", ["two-readings", "composition"], note="The objection stays.", revision="0" * 16),
                   made["pointed"]: entry("referenced", ["beyond"]), made["aside"]: entry("outside")})
put(listed)
got = tool(A.research_get, id=made["carried"], store="edition:trial")
ok(rev in got["maintained"].get("card_revision_differs", "") and "0" * 16 in got["maintained"]["card_revision_differs"]
   and got["maintained"]["card_revision_read"] == "0" * 16 and same_without(got, dict(raw("/get", {"id": made["carried"]}), store="edition:trial")),
   "a copy at another revision than the subject read (as an edition's copy may be) names both revisions", got["maintained"])

expect = {made["carried"]: "matching: partly (two-readings, composition)", made["pointed"]: "matching: referenced, not carried (beyond)",
          made["aside"]: "matching: outside, not carried"}
for depth in ("orient", "dossier", "full"):
    want = raw("/on", {"concept": "matching", "depth": depth})
    shown = MT._ids(want)
    got = tool(A.research_on, concept="matching", depth=depth)
    lead = {k: got.pop(k) for k in ("structural_leads", "shape_leads") if k in got}   # the gateway's own, as before
    ok(set(shown) == set(made.values()) and same_without(got, want) and got.get("maintained", {}).get("cards") == expect
       and list(got["maintained"]["cards"]) == [i for i in shown if i in expect],
       f"research_on depth={depth}: the service's answer plus one line per listed card, in the order shown",
       (shown, got.get("maintained"), lead))
got = tool(A.research_on, concept="matching", store="edition:trial")
ok(got.get("store") == "edition:trial" and got["maintained"]["cards"] == expect, "research_on in an edition carries the field")
want = raw("/on", {"concept": "matching", "depth": "dossier"})
A.I.SHAPE_LEADS, seen = True, []
real_leads, A.I.shape_leads = A.I.shape_leads, lambda cards: (seen.append(cards), {"leads": []})[1]
try:
    got = tool(A.research_on, concept="matching", depth="dossier")
finally:
    A.I.SHAPE_LEADS, A.I.shape_leads = False, real_leads
ok(seen and set(seen[0]) == set(made.values()) and got["shape_leads"] == {"leads": []} and got["maintained"]["cards"] == expect,
   "the dossier's shape leads still read the records after the field is added", seen)

IDX.unlink()
ok(tool(A.research_get, id=made["carried"]) == raw("/get", {"id": made["carried"]}) and
   "maintained" not in tool(A.research_on, concept="matching"),
   "with no index the tools answer exactly as the service does")
put(listed)
tok = A.PRINCIPAL.set(who)
try:
    out = asyncio.run(A.mcp.call_tool("research_get", {"id": made["carried"], "commission": "CE-32", "participant_id": "engineer-1"}))
finally:
    A.PRINCIPAL.reset(tok)
text = json.dumps(out, default=lambda o: getattr(o, "text", None) or getattr(o, "__dict__", str(o)))
ok('"maintained"' in text.replace('\\"', '"') and "two-readings" in text,
   "the MCP entry point returns the field (its result model accepts the added key)", text[:300])
srv.shutdown()
print(f"\n{passed} passed, {failed} failed")
sys.exit(1 if failed else 0)
