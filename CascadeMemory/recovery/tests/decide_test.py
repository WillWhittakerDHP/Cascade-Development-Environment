"""The decision queue (CascadeMemory/recovery/decide.py) on synthetic findings only.
    python3 CascadeMemory/recovery/tests/decide_test.py
Nothing outside a temporary directory is written; no server is contacted.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import common as C  # noqa: E402
import decide  # noqa: E402

FIX = HERE / "fixtures"
COMMIT = "synthetic0001"
T = Path(tempfile.mkdtemp(prefix="recovery-decide-test-"))
passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{extra}]" if not cond and extra else ""))


def fixture(name):
    """A private copy of the fixture data directory."""
    root = T / name
    shutil.copytree(FIX / "data", root)
    root.chmod(0o700)
    return root, root / "map" / COMMIT, root / "snapshot" / COMMIT


def cli(root, *args):
    env = {**os.environ, "CASCADE_RECOVERY_DATA": str(root)}
    return subprocess.run([sys.executable, "-I", "-B", str(HERE.parent / "decide.py"), "--subjects",
                           str(FIX / "subjects"), *args], env=env, capture_output=True, text=True)


def world(name, findings, records=()):
    """A map and snapshot holding exactly these findings and records."""
    root = T / name
    mp, snap = root / "map" / "w", root / "snapshot" / "w"
    C.write_jsonl(mp / "findings" / "test.jsonl", findings)
    C.write_jsonl(snap / "records.jsonl", list(records))
    return mp, snap


def run(mp, snap, first=8, subjects=None):
    res = decide.build(mp, snap, subjects or T / "no-subjects", first=first, snapshot="w")
    return res, {d["group"]: d for d in res["decisions"]}


def decl(k):
    return C.member("decl", k, pin="pin:t")


def f(group, cls="identity", work="owner", members=None, **kw):
    members = members or [decl(group + ".a"), decl(group + ".b")]
    return C.finding("test", kw.pop("kind", "k-" + cls), cls, members, kw.pop("grounds", {"g": group}),
                     f"Synthetic finding for {group}.", work=work, group=group, **kw)


def rec(rid, **kw):
    return {"id": rid, "kind": "finding", "title": "Synthetic " + rid, "body": "Synthetic.", "revision": "r-" + rid,
            "current": True, "read": "ok", **kw}


# ---- unchanged rerun: the same bytes, and nothing else written
root, mp, snap = fixture("rerun")
before = sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file())
r1 = cli(root)
one = (mp / "decisions.json").read_bytes()
r2 = cli(root)
two = (mp / "decisions.json").read_bytes()
ok(r1.returncode == 0 and r2.returncode == 0, "decide.py exits 0 on the fixture", r1.stderr + r2.stderr)
ok(one == two, "an unchanged rerun gives byte-identical decisions.json")
after = sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file())
ok(after == sorted(before + [f"map/{COMMIT}/decisions.json"]), "only decisions.json is written", str(set(after) - set(before)))
ok("findings read: 21" in r1.stdout and "decisions: 16" in r1.stdout, "counts are printed one to a line", r1.stdout)
res = json.loads(one)
D = {d["group"]: d for d in res["decisions"]}

# ---- grouping
ok(len(D["historical-residue"]["cases"]) == 5, "findings with one group key are one decision with its cases")
ok(all(d["id"] == "d-" + C.digest(g, 12) for g, d in D.items()), "a decision's id comes from its group key")
ok(D["historical-residue"]["grounds"] == C.digest(sorted(c["grounds_digest"] for c in D["historical-residue"]["cases"])),
   "a decision's grounds are the digest of its findings' sorted grounds digests")
ok(D["historical-residue"]["question"].startswith("5 cases ask the same choice: “A historical marker stands in the body.”")
   and D["historical-residue"]["title"] == "Historical residue: historical-residue",
   "repeated cases get one question", D["historical-residue"]["question"])
ok([r["key"] for r in D["same:Syn.glue"]["readings"]] == ["same", "different", "bridge", "unresolved"],
   "an identity question offers same, different, bridge, unresolved")
ok([r["key"] for r in D["env:lab"]["readings"]] == ["name:Old_Lab", "name:Workbench", "keep-distinct", "defer"],
   "a naming question offers each name, keeping them apart, or deferring", str(D["env:lab"]["options"]))
ok([r["key"] for r in D["place:syn00007"]["readings"]] == ["incorporate", "keep-separate", "rewrite", "redirect",
                                                           "remove", "defer"], "a placement question offers the six treatments")
ok([r["key"] for r in D["evidence:syn00008"]["readings"]] == ["decide-now", "ask-specialist", "wait"],
   "an evidence question offers decide now, ask a specialist, wait")
ok(D["same:Syn.glue"]["question"] == "The two statements have the same elaborated type. Are Syn.Alpha.glue and Syn.Beta.glue "
   "the same object?" and D["place:syn00007"]["question"].startswith("The record asks a question no account takes up. Incorporate"),
   "a question is the finding's own statement and the choice its class puts", D["same:Syn.glue"]["question"])
ok(D["alike:Syn.cover"]["examples"] and D["alike:Syn.cover"]["recommendation"]["option"] == "different",
   "a distinguishing example is carried and is the basis of the recommendation")
ok(not D["same:Syn.glue"]["examples"] and any("no distinguishing example" in u for u in D["same:Syn.glue"]["uncertainty"]),
   "where no example was found, the decision says so")
ok(D["place:syn00007"]["recommendation"]["option"] is None
   and D["place:syn00007"]["recommendation"]["text"].startswith("no recommendation"),
   "no recommendation where the findings give no basis")
ok(D["alike:unexamined"]["recommendation"]["text"] == "no recommendation: unexamined",
   "an unexamined decision gets no recommendation")
ok(D["alike:Syn.cover"]["lost"] and D["alike:Syn.cover"]["urgent"], "at_risk is carried as what could be lost")
ok(all(e["source"] for d in res["decisions"] for r in d["readings"] for e in r["evidence"])
   and all(e["source"] for d in res["decisions"] for e in d["evidence_unassigned"]), "every piece of evidence names its source")
ok(all("grounds=" + d["grounds"] in d["record_line"] and d["id"] in d["record_line"] for d in res["decisions"]),
   "each decision shows the line a decision record would carry")

# ---- who acts
ok(D["same:Syn.glue"]["work"] == "mechanical" and "without saying what the machine would do" in D["same:Syn.glue"]["work_reason"],
   "all-mechanical findings with every member read are mechanical work; a missing treatment is said")
ok(decide._pattern(["The index did not compile A at x; 1 record cites it.", "The index did not compile B at y; 7 record cites it."])
   == "The index did not compile … at … record cites it." and decide._pattern(["One thing.", "Another."]) is None
   and decide._pattern(["Card a1 has 2 book references used as provenance: Book II.",
                        "Card b2 has 13 book references used as provenance: Book I, Book IV."])
   == "Card … has … book references used as provenance: Book …",
   "what the cases' summaries share, word for word, is their common statement")
ok(D["same:Syn.copy"]["work"] == "specialist" and "could not be read" in D["same:Syn.copy"]["work_reason"]
   and any("syn00006 was not read" in u for u in D["same:Syn.copy"]["uncertainty"]),
   "an unread member blocks mechanical and is named as uncertainty", str(D["same:Syn.copy"].get("work_reason")))
mp2, snap2 = world("absent", [f("g1", work="mechanical", members=[C.member("card", "nosuchcard"), decl("x")])])
_, W = run(mp2, snap2)
ok(W["g1"]["work"] != "mechanical" and W["g1"]["members"][0]["unread"], "a member absent from the snapshot also blocks mechanical")
mp2, snap2 = world("strict", [f("g1", work="mechanical", members=[decl("a"), decl("b")]),
                             f("g1", work="owner", members=[decl("a"), decl("c")]),
                             f("g1", work="unexamined", members=[decl("a"), decl("d")])])
_, W = run(mp2, snap2)
ok(W["g1"]["work"] == "owner", "the strictest finding decides who acts (owner > specialist > mechanical)")
ok(any("1 of 3 cases unexamined" in u for u in W["g1"]["uncertainty"]), "unexamined cases in an examined decision are counted as uncertainty")
ok(D["alike:unexamined"]["work"] == "unexamined" and D["alike:unexamined"]["examine"],
   "a decision with only unexamined findings is unexamined, with what examining it would take")
ok(D["evidence:syn00008"]["specialist"]["role"] and D["evidence:syn00008"]["specialist"]["question"],
   "a specialist question names the role and the question")

# ---- first group
ok(len(res["first"]) == 8, "the first group has eight by default", str(len(res["first"])))
by_id = {d["id"]: d for d in res["decisions"]}
ok(all(by_id[i]["work"] != "unexamined" for i in res["first"]), "unexamined never enters the first group")
ok(set(res["queue"]["unexamined"]) == {D["alike:unexamined"]["id"], D["account:syn00011"]["id"]},
   "unexamined decisions are listed as not yet examined")
ok(not set(res["first"]) & set(res["decided"]) and not set(res["order"]) & set(res["decided"]),
   "a decided decision is not queued again")
ok(json.loads(cli(root, "--first", "2").stdout.split("first group: ")[1].split()[0]) == 2, "--first N sets the size")
many = [f(f"i{n}", reach={"decls": n}) for n in range(6)] + [f("n1", cls="naming"), f("n2", cls="naming")]
mp2, snap2 = world("caps", many)
r, W = run(mp2, snap2)
classes = [next(d["class"] for d in r["decisions"] if d["id"] == i) for i in r["first"]]
ok(classes.count("identity") == 3 and classes.count("naming") == 2 and len(r["first"]) == 5,
   "at most three of one class in the first group", str(classes))

# ---- order: risk, prerequisites, reach, cycles
mp2, snap2 = world("order", [
    f("big", reach={"decls": 100}), f("small", reach={"decls": 5}),
    f("risky", reach={"decls": 1}, at_risk="Synthetic loss."),
    f("missing", cls="evidence", reach={"decls": 1}),
    f("consequence", reach={"decls": 1}, at_risk="Synthetic loss.", needs=["prerequisite"]),
    f("prerequisite", reach={"decls": 1}),
    f("hub", reach={"decls": 1}), f("spoke1", needs=["hub"]), f("spoke2", needs=["hub"])])
r, W = run(mp2, snap2, first=20)
pos = {g: d["position"] for g, d in W.items()}
ok(max(pos["risky"], pos["missing"], pos["consequence"]) < min(pos["big"], pos["small"], pos["hub"]),
   "material at risk and missing evidence come first", str(pos))
ok(pos["prerequisite"] < pos["consequence"] and pos["hub"] < pos["spoke1"] and pos["hub"] < pos["spoke2"],
   "a prerequisite comes before what depends on it", str(pos))
ok(pos["prerequisite"] < pos["big"] and W["prerequisite"].get("urgent_via") == [W["consequence"]["id"]],
   "the prerequisite of an at-risk decision takes its place in the order")
ok(pos["hub"] < pos["big"] and W["hub"]["unblocks"] == 2, "what unblocks the most comes before larger reach", str(pos))
ok(pos["big"] < pos["small"], "then larger reach first")
mp3, snap3 = world("words", [f("wordy", reach={"cards": 1, "words": 90000}), f("wide", reach={"cards": 40})])
ok(run(mp3, snap3)[1]["wide"]["position"] == 1, "reach orders by what is touched (records, declarations, callers, subjects), not by word counts")
ok(W["consequence"]["waits_for"] == [W["prerequisite"]["id"]], "a decision names what to take first")
ok(res["cycles"] == [sorted([D["cycle:a"]["id"], D["cycle:b"]["id"]])], "a prerequisite cycle is reported")
ok(D["cycle:a"].get("in_cycle") and "position" in D["cycle:a"] and "position" in D["cycle:b"]
   and any("cycle" in u for u in D["cycle:a"]["uncertainty"]), "decisions in a cycle stay in the order and say so")
ok(D["release:lab"]["waits_for"] == [D["env:lab"]["id"]] and D["env:lab"]["position"] < D["release:lab"]["position"],
   "`needs` may name a finding id; it resolves to that finding's decision")
mp2, snap2 = world("needs", [f("a", needs=["nothing-like-this"])])
_, W = run(mp2, snap2)
ok(W["a"]["needs_unknown"] == ["nothing-like-this"] and any("prerequisite" in u for u in W["a"]["uncertainty"]),
   "a prerequisite nothing answers to is shown, not dropped")
mp2, snap2 = world("blocked", [f("u", work="unexamined"), f("v", needs=["u"]), f("w")])
r, W = run(mp2, snap2)
ok(r["first"] == [W["w"]["id"]], "a decision whose prerequisite is not in the first group does not enter it")

# ---- reach
mp2, snap2 = world("reach", [f("g", kind="k1", reach={"callers": 7, "cards": 2}), f("g", kind="k2", reach={"callers": 7}),
                            f("g", kind="k1", members=[decl("p"), decl("q")], reach={"callers": 1})])
_, W = run(mp2, snap2)
ok(W["g"]["affected"]["reach"] == {"callers": 8, "cards": 2} and "upper bound" in W["g"]["affected"]["reach_basis"],
   "reach is summed without counting the same members twice, and a sum says it is an upper bound",
   str(W["g"]["affected"]))
ok(W["g"]["affected"]["members"] == {"decl": 4}, "members are counted once each")

mp2, snap2 = world("nested", [f("g", reach={"cards": 2, "kinds": {"question": 1, "finding": 1}}), f("h", reach={"cards": 3})])
r, W = run(mp2, snap2)
ok(W["g"]["affected"]["reach"] == {"cards": 2, "kinds:finding": 1, "kinds:question": 1}
   and W["h"]["position"] < W["g"]["position"] and any("table of counts" in d["problem"] for d in r["deviations"]),
   "a reach value that is a table of counts is shown, kept out of the ordering, and reported", str(W["g"]["affected"]))
shared = C.member("name", "family/one")
mp2, snap2 = world("shared", [f("g", cls="residue", members=[C.member("card", c), shared]) for c in ("c1", "c2", "c3")],
                   [rec("c1"), rec("c2"), rec("c3")])
_, W = run(mp2, snap2)
ok("all about family/one," in W["g"]["question"] and W["g"]["members_shared"] == [["name", "family/one"]],
   "what every case of a decision shares is named in its question", W["g"]["question"])

# ---- retained choices
ok(D["bridge:Syn.limit"]["status"] == "decided" and D["bridge:Syn.limit"]["retained"]["choice"] == "bridge"
   and D["bridge:Syn.limit"]["id"] in res["decided"], "a recorded choice whose grounds match stays decided")
ok(D["name:anchor"]["status"] == "reopened" and D["name:anchor"]["retained"]["choice"] == "name:anchor"
   and D["name:anchor"]["id"] in res["order"], "a recorded choice on other grounds is reopened, with the old choice")
ok(D["same:Syn.swept"]["status"] == "decided" and D["same:Syn.swept"]["retained"]["home"] == "sweep",
   "a sweep mark on the finding's candidate is read as its retained choice")
ok(D["place:syn00009"]["status"] == "decided" and D["place:syn00009"]["retained"]["home"] == "legacy",
   "a subject's legacy.json disposition is read as the retained placement of a card")
ok(D["historical-residue"]["status"] == "open" and any(
    h["choice"] == "partly" for c in D["historical-residue"]["cases"] for h in c.get("retained", [])),
   "a partial disposition is shown on its case and settles nothing")

root, mp, snap = fixture("reopen")
cli(root)
a = {d["id"]: d for d in json.loads((mp / "decisions.json").read_text())["decisions"]}
rows = C.read_jsonl(mp / "findings" / "objects.jsonl")
target = next(r for r in rows if r["group"] == "bridge:Syn.limit")
target["grounds"] = {"hyps": ["h-a", "h-a+countable"]}
target["grounds_digest"] = C.grounds_digest(target["grounds"])
C.write_jsonl(mp / "findings" / "objects.jsonl", rows)
cli(root)
third = (mp / "decisions.json").read_bytes()
b = {d["id"]: d for d in json.loads(third)["decisions"]}
changed = [i for i in a if (a[i]["status"], a[i]["grounds"]) != (b[i]["status"], b[i]["grounds"])]
bid = "d-" + C.digest("bridge:Syn.limit", 12)
ok(changed == [bid] and b[bid]["status"] == "reopened", "a changed member finding reopens exactly that decision and no other",
   str(changed))
ok(b[bid]["retained"]["changed"] == {"changed": [target["id"]], "added": [], "removed": []}
   and b[bid]["retained"]["choice"] == "bridge", "the reopened decision names exactly the finding that changed",
   str(b[bid]["retained"].get("changed")))
cli(root)
ok((mp / "decisions.json").read_bytes() == third, "a rerun after the reopening is byte-identical again")
recs = C.read_jsonl(snap / "records.jsonl")
recs.append(rec("syn00099", kind="decision", body=f"recovery-decision: {bid} grounds={b[bid]['grounds']} choice=different\n"))
C.write_jsonl(snap / "records.jsonl", recs)
cli(root)
c = {d["id"]: d for d in json.loads((mp / "decisions.json").read_text())["decisions"]}
ok(c[bid]["status"] == "decided" and c[bid]["retained"]["choice"] == "different",
   "a new record on the new grounds decides it again")

g = f("g")
line = f"recovery-decision: d-{C.digest('g', 12)} grounds={C.digest([g['grounds_digest']])} choice=same\n"
mp2, snap2 = world("notdecision", [g], [rec("r1", body=line)])
r, W = run(mp2, snap2)
ok(W["g"]["status"] == "open" and any("not of kind decision" in d["problem"] for d in r["deviations"]),
   "the line in a record that is not a decision record is not a choice, and is reported")
mp2, snap2 = world("retired", [g], [rec("r1", kind="decision", body=line, current=False)])
ok(run(mp2, snap2)[1]["g"]["status"] == "open", "a decision record that is no longer current is not a choice")
mp2, snap2 = world("conflict", [g], [rec("r1", kind="decision", body=line),
                                    rec("r2", kind="decision", body=line.replace("choice=same", "choice=different"))])
ok(run(mp2, snap2)[1]["g"]["status"] == "reopened", "two records that disagree on the same grounds reopen the decision")
mp2, snap2 = world("orphan", [g], [rec("r1", kind="decision", body="recovery-decision: d-000000000000 grounds=00 choice=x")])
r, W = run(mp2, snap2)
ok(r["orphan_choices"] and r["orphan_choices"][0]["record"] == "r1", "a recorded choice for a decision the map lacks is reported")

mp2, snap2 = world("legacy", [f("p1", cls="placement", members=[C.member("card", "c1")]),
                             f("p2", cls="placement", members=[C.member("card", "c2")])],
                   [rec("c1", maintained={"card_revision_read": "r-c1"}), rec("c2", maintained={"card_revision_read": "older"})])
C.write_json(T / "subj" / "s" / "legacy.json", {"cards": {"c1": {"disposition": "incorporated"}, "c2": {"disposition": "incorporated"}}})
_, W = run(mp2, snap2, subjects=T / "subj")
ok(W["p1"]["status"] == "decided" and W["p2"]["status"] == "open" and W["p2"]["cases"][0]["retained"][0]["card"] == "revised since",
   "a legacy disposition stops counting once the card is revised after the subject read it")

# ---- stage output that departs from the contract is read as far as it goes, and reported
mp2, snap2 = world("deviant", [g])
with open(mp2 / "findings" / "odd.jsonl", "w", encoding="utf-8") as fh:
    fh.write(json.dumps({"kind": "odd", "class": "bogus", "work": "soon", "members": [{"type": "card", "key": "c1"}],
                         "summary": "Synthetic.", "reach": {"cards": "many"}}) + "\n")
    fh.write("not json\n")
    fh.write(json.dumps(g) + "\n")
r, W = run(mp2, snap2)
problems = " | ".join(d["problem"] for d in r["deviations"])
ok(len(r["decisions"]) == 2 and W["odd"]["work"] == "unexamined" and W["odd"]["class"] == "accounting",
   "a finding outside the contract is kept and read conservatively")
ok(all(s in problems for s in ("class 'bogus'", "work 'soon'", "without grounds", "not JSON", "already reported",
                               "not a number")), "every departure is reported", problems)

print(f"\n{passed} passed, {failed} failed")
shutil.rmtree(T, ignore_errors=True)
sys.exit(1 if failed else 0)
