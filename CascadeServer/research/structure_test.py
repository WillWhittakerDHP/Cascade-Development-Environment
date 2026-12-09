"""Structural search: research_between and research_partners.
    python3 CascadeServer/research/structure_test.py
Against a throwaway memory whose records are written directly (read paths only). Checks the four defects found in
review of the prototype (overlapping subjects, 3-step witnesses, relation direction, order-independent discovery),
the two views, retired records, subject kinds, determinism and that the result carries every arc its steps cite.
Set STRUCT_SNAPSHOT=<atlas snapshot.json> to also load a full register and report the A001/A003 counts.
"""
import importlib.util
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="structure-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.1", "releases": {"1.0.1": {"source": "1.0.1"}}}}))
os.environ.update(CASCADE_RESEARCH_ROOT=str(T), CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="",
                  CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"),
                  CASCADE_RESEARCH_ORGANIZATION="1")
spec = importlib.util.spec_from_file_location("svc", HERE / "cascade_research_service.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
m.init_repo(); m.ensure_skeleton()

passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{extra}]" if not cond and extra else ""))


def write(records):
    """records: {id: dict(title, kind, origin, concepts, relations, lean)}; replaces the record set and commits.
    Cards carry no provenance: an origin naming a commission becomes the creating commit's commission trailer, as
    the service writes it; any other origin is kept only in the card's first text, as a card from before the
    provenance ruling."""
    d = m.REPO / m.RECS
    for p in d.glob("*.md"):
        p.unlink()
    groups = {}
    for rid, r in records.items():
        groups.setdefault(r.get("origin", "test"), []).append(rid)
    for origin, rids in groups.items():
        named = m.source_commissions(origin)
        for rid in rids:
            r = records[rid]
            fm = {"id": rid, "kind": r.get("kind", "finding"), "version": "1.0.1",
                  **({} if named else {"origin": origin}),
                  "concepts": r.get("concepts", []), "relations": r.get("relations", [])}
            if fm["kind"] in ("finding", "note", "hypothesis", "objection"):
                fm["grade"] = "argued"
            if fm["kind"] in ("question", "obligation", "hypothesis"):
                fm["state"] = "open"
            if r.get("lean"):
                fm["lean"] = [{"decl": x, "build": "b"} for x in r["lean"]]
            (d / f"{rid}.md").write_text(m.render(fm, f"# {r.get('title', rid)}\n\n{r.get('body', 'A claim.')}\n"))
        m.git("add", "-A")
        m.git("commit", "-q", "-m", "fixture" + (f"\n\nCascade-Research-Commission: {named[0]}" if named else ""),
              "--allow-empty")
    m.git("add", "-A")
    m.git("commit", "-q", "-m", "fixture deletions", "--allow-empty")


def R(rid, **kw):
    return {rid: kw}


def rel(verb, target, **meta):
    return {verb: target, **meta}


# 1 · overlap has one meaning: a card in both subjects is never an endpoint, interior or middle evidence
write({"a": {}, "b": {}, "s": {}, "w": {"relations": [rel("relates", "s")]}})
r = m.between({"a": ["a", "s"], "b": ["b", "s"]})
ok(r["subjects"]["both"]["members"] == ["s"], "a card in both subjects is listed as such")
ok(all(r["views"][v]["middles"] == [] and r["views"][v]["counts"]["paths"] == 0 for v in m.STRUCT_VIEWS),
   "a neighbour of the shared card is no middle", r["views"]["all"]["middles"])

# 2 · three-step connections come with witnesses and their cards
write({"a": {"relations": [rel("supports", "x")]}, "x": {"relations": [rel("supports", "y")]},
       "y": {"relations": [rel("supports", "b")]}, "b": {}})
r = m.between({"a": "a", "b": "b"})
w = r["views"]["all"]["witnesses"]["paths"]
ok(r["views"]["all"]["counts"]["by_length"]["3"] == 1 and len(w) == 1 and w[0]["path"] == ["a", "x", "y", "b"],
   "a 3-step connection has a witness", w)
ok(set(r["cards"]) == {"a", "x", "y", "b"}, "the witness's cards travel with the result")

# 3 · direction is data: a middle that carries both ends is co-cited (it points at both)
write({"seed": {}, "p": {}, "m1": {"relations": [rel("supports", "seed"), rel("supports", "p")]},
       "m2": {"relations": [rel("relates", "seed"), rel("relates", "p")]}})
r = m.partners({"seed": "seed"})
pa = r["views"]["all"]["partners"]
ok(pa and pa[0]["partner"] == "p" and {v["shape"] for v in pa[0]["via"]} == {"co-cited"}, "shape read from arc direction", pa)
st = pa[0]["via"][0]["seed_steps"][0]
ok(r["arcs"][st]["source"] in ("m1", "m2") and r["arcs"][st]["target"] == "seed", "steps index the arcs they cite")

# 4 · discovery does not depend on which id sorts first
write({"z": {"relations": [rel("relates", "m1"), rel("relates", "m2")]},
       "a": {"relations": [rel("relates", "m1"), rel("relates", "m2")]}, "m1": {}, "m2": {}})
ok([p["partner"] for p in m.partners({"seed": "z"})["views"]["all"]["partners"]] == ["a"]
   and [p["partner"] for p in m.partners({"seed": "a"})["views"]["all"]["partners"]] == ["z"], "partners are symmetric")

# 5 · an empty result says why, and where to go: a card with no relations is not a connected card without partners
write({"lone": {}, "c": {"relations": [rel("relates", "h")]}, "h": {}, "q": {"relations": [rel("supports", "h2")]},
       "h2": {}})
r = m.partners({"seed": "lone"})
nx = r.get("next", {})
call = (nx.get("all") or {}).get("calls", [{}])[0]
ok(nx.get("all", {}).get("why") == "no recorded relations" and call.get("tool") == "research_view"
   and call["args"] == {"name": "unlinked", "id": "lone", "at": r["query"]["at"], "release": r["query"]["release"]},
   "a card with no relations points to its unlinked dossier, at the same commit and release", nx)
r = m.partners({"seed": "c"})
nx = r.get("next", {})
ok(nx.get("all", {}).get("why") == "no shared neighbours" and "calls" not in nx["all"]
   and nx.get("specific", {}).get("why") == "only relates links", "a connected card without partners is told otherwise", nx)
ok("next" not in m.partners({"seed": "q"}) or m.partners({"seed": "q"})["next"].get("all", {}).get("why") == "no shared neighbours",
   "next appears only for views with no partners")

# views: relates links vanish in the specific view; metadata survives; retired cards are not cards
write({"a1": {"origin": "A001 work", "relations": [rel("relates", "b1", note="a clue"), rel("refines", "b2", part="Closure")]},
       "a2": {"origin": "A001 work", "relations": [rel("depends_on", "hub")]},
       "b1": {"origin": "A003 work", "relations": [rel("depends_on", "hub")]},
       "b2": {"origin": "A003 work", "relations": [rel("carries", "old", complete=True)]},
       "old": {"origin": "earlier", "relations": [rel("supports", "a2")]},
       "hub": {}, "lone": {"concepts": ["grain"], "lean": ["X.y"]}})
r = m.between({"a": "commission:A001", "b": "commission:A003"})
va, vs = r["views"]["all"], r["views"]["specific"]
ok(r["subjects"]["a"]["members"] == ["a1", "a2"] and r["subjects"]["b"]["members"] == ["b1", "b2"], "commission subjects by origin")
ok(va["counts"]["by_length"]["1"] == 2 and vs["counts"]["by_length"]["1"] == 1, "relates counted in all, not in specific")
d = [r["arcs"][i] for st in vs["witnesses"]["direct"][0]["steps"] for i in st]
ok(d and d[0]["verb"] == "refines" and d[0].get("part") == "Closure", "the surviving link keeps its verb and section", d)
ok(any(a.get("note") == "a clue" for a in r["arcs"]), "relation notes travel with the result")
ok("old" not in r["cards"] and all(a["target"] != "old" for a in r["arcs"]), "a retired record is not a card")
ok(m.between({"a": "old", "b": "a1"})["subjects"]["a"]["resolved"][0]["members"] == ["b2"], "a retired subject resolves to its head")
ok(m.between({"a": "decl:X.y", "b": "a1"})["subjects"]["a"]["members"] == ["lone"], "decl subject by exact citation")
ok(m.between({"a": "concept:grain", "b": "a1"})["subjects"]["a"]["members"] == ["lone"], "concept subject by tag")
ok(va["middles"] and va["middles"][0]["card"] == "hub", "a card adjacent to both is a middle")
j1 = json.dumps(m.between({"a": "commission:A001", "b": "commission:A003"}), sort_keys=True)
ok(j1 == json.dumps(r, sort_keys=True), "deterministic at one head")
ok(r["schema"] == "cascade.structure/1" and "computed_at" not in r, "schema id, no timestamps")
for bad, why in (({"a": "nothing-here", "b": "a1"}, "unknown subject"), ({"a": "a1", "b": "a1"}, "coinciding subjects"),
                 ({"a": "a1", "b": "b1", "max_len": 5}, "max_len bound")):
    try:
        m.between(bad); ok(False, f"refuses {why}")
    except m.Bad:
        ok(True, f"refuses {why}")

# at=<commit>: memory as it stood then, byte-identical to the result computed at that head
h0 = r["head"]
write({"a1": {"origin": "A001 work"}, "b1": {"origin": "A003 work"}})
ok(m.between({"a": "commission:A001", "b": "commission:A003"})["views"]["all"]["counts"]["paths"] == 0, "the head moved")
ok(json.dumps(m.between({"a": "commission:A001", "b": "commission:A003", "at": h0}), sort_keys=True) == j1,
   "at=<earlier head> reproduces the earlier result exactly")
for bad in ("zzz", "0" * 40):
    try:
        m.between({"a": "a1", "b": "b1", "at": bad}); ok(False, f"refuses at={bad[:6]}")
    except m.Bad:
        ok(True, f"refuses at={bad[:6]}")


# the handoff's witness case: two 2-step paths and one 3-step path through the same first interior card
write({"a": {"relations": [rel("supports", "w")]}, "w": {"relations": [rel("supports", "b1"), rel("supports", "b2"), rel("supports", "x")]},
       "x": {"relations": [rel("supports", "b3")]}, "b1": {}, "b2": {}, "b3": {}})
r = m.between({"a": "a", "b": ["b1", "b2", "b3"]})
w = r["views"]["all"]["witnesses"]["paths"]
ok({x["length"] for x in w} == {2, 3} and r["views"]["all"]["counts"]["by_length"] == {"1": 0, "2": 2, "3": 1},
   "one witness reserved for each nonempty length before the diversity limit", [x["path"] for x in w])

# release pinning: same memory commit, different active release → same JSON when the query's release is repeated
write({"a": {"relations": [rel("supports", "b")]}, "b": {}})
r1 = m.between({"a": "a", "b": "b"})
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.2", "releases": {"1.0.1": {"source": "1.0.1"}, "1.0.2": {"source": "1.0.2"}}}}))
r2 = m.between({"a": "a", "b": "b", "at": r1["query"]["at"]})
r3 = m.between(r1["query"])
ok(r2["cards"]["a"]["version_flag"] != r1["cards"]["a"]["version_flag"], "the active release changes a card's flag", r2["cards"]["a"])
ok(json.dumps(r3, sort_keys=True) == json.dumps(r1, sort_keys=True), "repeating the recorded query (at + release) reproduces the JSON")
try:
    m.between({"a": "a", "b": "b", "release": "9.9.9"}); ok(False, "refuses an unregistered release")
except m.Bad:
    ok(True, "refuses an unregistered release")
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.1", "releases": {"1.0.1": {"source": "1.0.1"}}}}))

# discovery views: unlinked and outrun
GH = "https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/"
write({"iso": {"title": "Preservation of directness under changes of grain", "concepts": ["directness", "grain"],
               "origin": "earlier register 698ba9569117: RESEARCH/records/R-x.md",
               "body": "A question.\n\n- Gen 9 recovery " + "c" * 40 + ", RESEARCH/gen9/G9R-C-09.md\nSee `Org.Coarsening.ans_coarsen`.",
               "lean": ["Org.Own.lemma"]},
       "coarse": {"title": "Coarsening of presentations preserves old-grain route questions", "concepts": ["coarsening", "grain"],
                  "lean": ["Org.Coarsening.ans_coarsen", "Org.Own.lemma"]},
       "acct": {"title": "An account", "body": "Claim.\n\n## Closure\n\nText.\n\n## Zoom\n\nMore."},
       "r1": {"relations": [rel("refines", "acct", part="Closure", note="sharper closure")]},
       "r2": {"relations": [rel("refines", "acct", part="Nowhere")]},
       "r3": {"relations": [rel("refines", "acct")]}})
u = m.discover({"name": "unlinked"})
ok(u["mode"] == "unlinked" and [e["card"] for e in u["entries"]] == ["coarse", "iso"], "unlinked lists cards with no relation",
   [e["card"] for e in u["entries"]])
d = m.discover({"name": "unlinked", "id": "iso"})["entries"][0]
ok(any(x["commit"] == "c" * 40 and "source_read(" in x.get("read_with", "") for x in d["origin_sources"]),
   "the reachable origin comes with the call that reads it", d["origin_sources"])
ok(any(x["decl"] == "Org.Own.lemma" and x["also_cited_by"] == ["coarse"] for x in d["declarations"]) and
   any(x["decl"] == "Org.Coarsening.ans_coarsen" and x["cited_by"] == ["coarse"] for x in d["declarations"]),
   "exact declaration citations shared with other cards, cited or named", d["declarations"])
ok(d["text_leads"] and d["text_leads"][0]["card"] == "coarse", "text leads ranked as research_on ranks", d["text_leads"])
ok(all("dossier" in e and "text_leads" not in e for e in u["entries"]), "the list points to each card's dossier")
ok("subsequent_links" in d and "history_limits" in d, "a single-card dossier reads links gained or lost from Git")
write({**{k: v for k, v in {}.items()}, "iso": {"title": "Preservation of directness", "relations": [rel("relates", "coarse", note="later lead")]},
       "coarse": {"title": "Coarsening"}})
d2 = m.discover({"name": "unlinked", "id": "iso"})["entries"][0]
ok(any(e["event"] == "relation added" and e["target"] == "coarse" for e in d2["subsequent_links"]), "a link gained after creation is shown",
   d2["subsequent_links"])
# replay: a single-card dossier read at commit A stays A's after later commits (Owner's reproduction, 9 Dec 2026)
write({"ra": {"title": "Card a"}, "rb": {"title": "Card b"}})
first = m.discover({"name": "unlinked", "id": "ra"})
q = dict(first["query"])
write({"ra": {"title": "Card a", "relations": [rel("supports", "rb")]}, "rb": {"title": "Card b"}})
again = m.discover(dict(q, name="unlinked"))
ok(json.dumps(again, sort_keys=True) == json.dumps(first, sort_keys=True),
   "the returned query replays a single-card dossier exactly after a later commit adds a link",
   again["entries"][0].get("subsequent_links"))
ok(not again["entries"][0]["subsequent_links"], "a dossier's history stops at its own memory commit")
write({"acct": {"title": "An account", "body": "Claim.\n\n## Closure\n\nText.\n\n## Zoom\n\nMore."},
       "r1": {"relations": [rel("refines", "acct", part="Closure", note="sharper closure")]},
       "r2": {"relations": [rel("refines", "acct", part="Nowhere")]},
       "r3": {"relations": [rel("refines", "acct")]}, "lone": {}})
o = m.discover({"name": "outrun"})
e = o["entries"][0] if o["entries"] else {}
ok(e.get("account") == "acct" and len(e["refiners"]) == 3, "outrun lists an account refined by several later cards", o["entries"])
ok(e.get("by_section", {}).get("Closure") == ["r1"] and any(r["part"] == "Nowhere" and r["section_found"] is False for r in e["refiners"]),
   "refiners are grouped by section, and a missing section is flagged", e.get("by_section"))
ok(m.discover({"name": "outrun", "min_refiners": 4})["entries"] == [], "min_refiners bounds the list")
oq = dict(o["query"])
import time as _time; _time.sleep(1.1)
d_ = m.REPO / m.RECS
(d_ / "r1.md").unlink(); m.git("add", "-A"); m.git("commit", "-q", "-m", "delete r1")
_time.sleep(1.1)
(d_ / "r1.md").write_text(m.render({"id": "r1", "kind": "finding", "grade": "argued", "version": "1.0.1", "origin": "test",
                                     "relations": [{"refines": "acct", "part": "Closure", "note": "sharper closure"}]}, "# r1\n\nA claim.\n"))
m.git("add", "-A"); m.git("commit", "-q", "-m", "re-create r1")
m._READ.clear()                     # as after a service restart: no cached creation dates
ok(json.dumps(m.discover(dict(oq, name="outrun")), sort_keys=True) == json.dumps(o, sort_keys=True),
   "outrun replays exactly after a refiner is deleted and re-created later")
md = m._discover_view({"name": "outrun"})["markdown"]
ok("refines § Closure" in md and "no such section now" in md, "the view's Markdown reads the same evidence")

snap = os.environ.get("STRUCT_SNAPSHOT")
if snap:
    s = json.load(open(snap))
    recs = {}
    for x in s["records"]:
        recs[x["id"]] = {"title": x["title"], "kind": x["kind"], "concepts": x["concepts"],
                         "origin": " ".join(x["origins"]) or "migrated",
                         "relations": [dict({e[0]: e[1]}, **({"note": e[2]} if len(e) > 2 and e[2] else {}),
                                            **({"part": e[3]} if len(e) > 3 and e[3] else {}))
                                       for e in x["edges"] if e[1] != x["id"]]}
    ids = set(recs)
    for x in recs.values():
        x["relations"] = [q for q in x["relations"] if next(iter(q.values())) in ids]
    write(recs)
    r = m.between({"a": "commission:A001", "b": "commission:A003"})
    print("snapshot A001/A003:", {v: r["views"][v]["counts"] for v in m.STRUCT_VIEWS})
    p = m.partners({"seed": "2026-12-02-b3-pa-a01-subject-claim-candidate-referents"})
    print("snapshot partners:", p["views"]["all"]["counts"], p["views"]["all"]["partners"][0]["partner"])

print(f"\n{passed} passed, {failed} failed")
sys.exit(1 if failed else 0)
