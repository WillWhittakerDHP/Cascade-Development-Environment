"""Writes the synthetic map directory and snapshot the recovery tests use (CE-35). Everything here is invented:
no record, declaration, name or sentence comes from the research memory.

    python3 CascadeMemory/recovery/tests/fixtures/make.py        rewrites tests/fixtures/{data,subjects}

`data/` is laid out as $CASCADE_RECOVERY_DATA (snapshot/synthetic0001, map/synthetic0001). Tests copy it to a
temporary directory before running a stage, so nothing generated lands here.
"""
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
import common as C  # noqa: E402

COMMIT = "synthetic0001"
card, decl, name, file_ = (lambda k, **kw: C.member("card", k, **kw)), (lambda k, **kw: C.member("decl", k, **kw)), \
    (lambda k, **kw: C.member("name", k, **kw)), (lambda k, **kw: C.member("file", k, **kw))


def decision_id(group):
    return "d-" + C.digest(group, 12)


def record(i, title, kind="finding", current=True, read="ok", body=None, citations=(), **extra):
    rid = f"syn{i:05d}"
    r = {"id": rid, "kind": kind, "grade": "argued", "state": "open" if current else "retired", "version": "0.0.1",
         "concepts": ["synthetic"], "title": title, "body": body or f"Synthetic body of {rid}.\n",
         "frontmatter": {}, "relations_out": [], "inbound": [], "citations": list(citations),
         "revision": f"rev-{rid}-1", "revisions": [{"id": f"rev-{rid}-1"}], "reviews": [], "former_ids": [],
         "origin_commissions": ["SYN-1"], "source_commissions": [], "file": f"records/{rid}.md",
         "current": current, "read": read}
    r.update(extra)
    return r


def findings():
    P = "pin:synthetic"
    objects = [
        C.finding("objects", "identical-statement", "identity",
                  [decl("Syn.Alpha.glue", pin=P), decl("Syn.Beta.glue", pin=P)],
                  {"types": ["t-1111", "t-1111"]}, "The two statements have the same elaborated type.",
                  evidence=[{"what": "elaborated type of Syn.Alpha.glue", "source": "Syn/Alpha.lean@pin:synthetic#L10",
                             "excerpt": "theorem glue : P → Q"},
                            {"what": "elaborated type of Syn.Beta.glue", "source": "Syn/Beta.lean@pin:synthetic#L22",
                             "excerpt": "theorem glue : P → Q"}],
                  work="mechanical", group="same:Syn.glue", reach={"decls": 2, "callers": 5, "cards": 2}),
        C.finding("objects", "identical-statement", "similarity",
                  [decl("Syn.Gamma.cover", pin=P), decl("Syn.Delta.cover", pin=P)],
                  {"shapes": ["s-2", "s-2"]}, "The two statements have the same shape; their domains differ.",
                  evidence=[{"what": "shape of both statements", "source": "Syn/Gamma.lean@pin:synthetic#L4",
                             "excerpt": "cover (X) : ..."}],
                  work="owner", group="alike:Syn.cover", reach={"decls": 2, "callers": 9},
                  example="On the two-point space the first holds and the second fails.",
                  at_risk="The second statement's weaker hypothesis would be lost in a merger."),
        C.finding("objects", "differing-hypotheses", "conditional",
                  [decl("Syn.Eps.limit", pin=P), decl("Syn.Zeta.limit", pin=P)],
                  {"hyps": ["h-a", "h-a+finite"]}, "The second adds a finiteness hypothesis to the first.",
                  evidence=[{"what": "hypotheses compared", "source": "Syn/Zeta.lean@pin:synthetic#L30",
                             "excerpt": "[Finite X]"}],
                  work="specialist", group="bridge:Syn.limit", reach={"decls": 2, "callers": 3}),
        C.finding("objects", "copied-definition", "identity",
                  [card("syn00006", pin="rev-syn00006-1"), decl("Syn.Eta.copy", pin=P), decl("Syn.Theta.copy", pin=P)],
                  {"text": ["x-3", "x-3"]}, "The definition is repeated word for word.",
                  evidence=[{"what": "normalized text of both", "source": "Syn/Eta.lean@pin:synthetic#L8",
                             "excerpt": "def copy := ..."}],
                  work="mechanical", group="same:Syn.copy", reach={"decls": 2, "callers": 1}),
        C.finding("objects", "identical-statement", "identity",
                  [decl("Syn.Iota.swept", pin=P), decl("Syn.Kappa.swept", pin=P)],
                  {"types": ["t-5", "t-5"], "sweep": "fp-rejected-1"}, "The two statements have the same type.",
                  evidence=[{"what": "sweep candidate", "source": "sweep:fp-rejected-1", "excerpt": ""}],
                  work="owner", group="same:Syn.swept", reach={"decls": 2}),
        C.finding("objects", "identical-statement", "similarity",
                  [decl("Syn.Lam.one", pin=P), decl("Syn.Mu.one", pin=P)],
                  {"shapes": ["s-7", "s-7"]}, "Same shape; nobody has compared them.", group="alike:unexamined",
                  reach={"decls": 2}),
        C.finding("objects", "identical-statement", "similarity",
                  [decl("Syn.Lam.two", pin=P), decl("Syn.Mu.two", pin=P)],
                  {"shapes": ["s-8", "s-8"]}, "Same shape; nobody has compared them.", group="alike:unexamined",
                  reach={"decls": 2}),
        # two decisions that each name the other as a prerequisite: the cycle has to be reported
        C.finding("objects", "identical-statement", "identity",
                  [decl("Syn.Nu.a", pin=P), decl("Syn.Xi.a", pin=P)], {"types": ["t-9", "t-9"]},
                  "The two statements have the same elaborated type.", work="owner", group="cycle:a",
                  needs=["cycle:b"], reach={"decls": 2}),
        C.finding("objects", "identical-statement", "identity",
                  [decl("Syn.Nu.b", pin=P), decl("Syn.Xi.b", pin=P)], {"types": ["t-10", "t-10"]},
                  "The two statements have the same elaborated type.", work="owner", group="cycle:b",
                  needs=["cycle:a"], reach={"decls": 2}),
    ]
    text = [C.finding("text", "historical-residue", "residue", [card(f"syn{i:05d}", pin=f"rev-syn{i:05d}-1")],
                      {"revision": f"rev-syn{i:05d}-1", "markers": ["Book II"]},
                      "A historical marker stands in the body.",
                      evidence=[{"what": "marker", "source": f"syn{i:05d}@rev-syn{i:05d}-1", "excerpt": "…Book II…"}],
                      work="mechanical", reach={"cards": 1}) for i in (1, 2, 3, 4, 5)]
    text += [
        C.finding("text", "unplaced-inquiry", "placement", [card("syn00007", pin="rev-syn00007-1")],
                  {"revision": "rev-syn00007-1"}, "The record asks a question no account takes up.",
                  evidence=[{"what": "the question", "source": "syn00007@rev-syn00007-1", "excerpt": "Does it …?"}],
                  work="owner", group="place:syn00007", reach={"cards": 1, "subjects": 0},
                  at_risk="The question would vanish if the record were retired with its neighbours."),
        C.finding("text", "missing-evidence", "evidence", [card("syn00008", pin="rev-syn00008-1")],
                  {"revision": "rev-syn00008-1", "cites": ["Syn.Gone.lemma"]},
                  "The record cites a declaration that no build contains.",
                  evidence=[{"what": "citation", "source": "syn00008@rev-syn00008-1", "excerpt": "Syn.Gone.lemma"}],
                  work="specialist", group="evidence:syn00008", reach={"cards": 1}),
        C.finding("text", "unplaced-material", "placement", [card("syn00009", pin="rev-syn00009-1")],
                  {"revision": "rev-syn00009-1"}, "Material without Lean that a subject has taken up.",
                  work="owner", group="place:syn00009", reach={"cards": 1}),
    ]
    env = C.finding("names", "env-name", "naming", [name("Old Lab"), name("Workbench")],
                    {"uses": {"Old Lab": 4, "Workbench": 1}}, "Two names are in use for the same environment part.",
                    evidence=[{"what": "use of the older name", "source": "GUIDE.md@pin:synthetic#L3",
                               "excerpt": "the Old Lab"}],
                    work="owner", group="env:lab", reach={"files": 5, "callers": 2})
    names = [
        C.finding("names", "synonym-candidates", "naming", [name("anchor"), name("mooring"), name("tether")],
                  {"defs": ["n-1", "n-2", "n-3"]}, "Three words are defined alike.",
                  evidence=[{"what": "definition of anchor", "source": "syn00010@rev-syn00010-1",
                             "excerpt": "an anchor is …"}],
                  work="owner", group="name:anchor", reach={"cards": 6, "decls": 2}),
        env,
        C.finding("names", "release-effect", "release", [name("Old Lab"), file_("GUIDE.md", pin=P)],
                  {"consumers": 2}, "Renaming the part changes two consumers at the next release.",
                  work="specialist", group="release:lab", needs=[env["id"]], reach={"callers": 2}),
    ]
    account = [C.finding("account", "account-boundary", "accounting", [card("syn00011", pin="rev-syn00011-1")],
                         {"revision": "rev-syn00011-1"}, "The record is neither current nor marked historical.",
                         group="account:syn00011", reach={"cards": 1})]
    return {"objects": objects, "text": text, "names": names, "account": account}


def main():
    data = HERE / "data"
    snap, mp = data / "snapshot" / COMMIT, data / "map" / COMMIT
    fs = findings()
    groups = {}
    for rows in fs.values():
        for f in rows:
            groups.setdefault(f["group"], []).append(f["grounds_digest"])
    grounds = {g: C.digest(sorted(v)) for g, v in groups.items()}

    recs = [record(i, f"Synthetic record {i}") for i in range(1, 12)]
    recs[5]["read"] = "unread:synthetic read failure"          # syn00006
    recs[9]["citations"] = [{"decl": "Syn.Alpha.glue", "source": "Syn", "build": "0.0.1", "path": "Syn/Alpha.lean"}]
    recs[0]["citations"] = [{"decl": "Syn.Beta.glue", "source": "Syn", "build": "0.0.1", "path": "Syn/Beta.lean"}]
    recs.append(record(12, "Synthetic historical record", current=False))
    recs.append(record(13, "Synthetic decision: the limit bridge", kind="decision",
                       body="Decided at a sitting.\n\nrecovery-decision: " + decision_id("bridge:Syn.limit")
                            + f" grounds={grounds['bridge:Syn.limit']} choice=bridge\n"))
    recs.append(record(14, "Synthetic decision: anchor (older grounds)", kind="decision",
                       body="recovery-decision: " + decision_id("name:anchor")
                            + " grounds=0000000000000000 choice=name:anchor\n"))
    C.write_jsonl(snap / "records.jsonl", recs)
    C.write_json(snap / "pins.json", {
        "memory_commit": COMMIT, "repository_commit": "synthetic-repo-0001", "release": "v0.0.1-synthetic",
        "subjects_revision": "synthetic-subjects-0001", "pulled_at": "2000-01-01T00:00:00Z",
        "inputs": {"records.jsonl": "synthetic"}})
    C.write_jsonl(snap / "sweep.jsonl", [
        {"fingerprint": "fp-rejected-1", "kind": "duplicate", "state": "rejected",
         "members": [{"name": "Syn.Iota.swept"}, {"name": "Syn.Kappa.swept"}],
         "marks": [{"state": "rejected", "note": "Synthetic note: different universes.", "by": "synthetic"}]},
        {"fingerprint": "fp-new-2", "kind": "duplicate", "state": "new", "members": [], "marks": []}],
        key="fingerprint")
    for stage, rows in fs.items():
        C.write_jsonl(mp / "findings" / f"{stage}.jsonl", rows)

    def stage(name, measures, tables, unknowns=()):
        C.write_json(mp / f"{name}.json", {"stage": name, "snapshot": COMMIT, "inputs": {"records.jsonl": "synthetic"},
                                           "measures": measures, "tables": tables, "unknowns": list(unknowns)})

    def m(name_, value, status="measured", unit="records", note=""):
        return {"name": name_, "value": value, "unit": unit, "status": status, "note": note}

    stage("account", [m("records in the snapshot", 14), m("current records", 13), m("historical records", 1),
                      m("records that could not be read", 1), m("unpublished evidence", None, "unknown", "items",
                                                                "the workspace listing was not readable")],
          [{"id": "totals", "title": "Reconciliation of totals", "columns": ["category", "count"],
            "rows": [["current", 13], ["historical", 1], ["total", 14]], "note": "current + historical = total"},
           {"id": "unread", "title": "Records that could not be read", "columns": ["record", "reason"],
            "rows": [[{"card": "syn00006"}, "unread:synthetic read failure"]], "note": ""}],
          [{"what": "workspace evidence", "why": "listing not readable", "count": 1}])
    stage("objects", [m("declarations indexed", 16, unit="declarations"),
                      m("duplicate candidates", 4, "estimate", "pairs", "by statement shape")],
          [{"id": "decls", "title": "Declarations", "columns": ["declaration", "kind", "file", "uses", "cited by"],
            "rows": [[{"decl": "Syn.Alpha.glue"}, "theorem", {"file": "Syn/Alpha.lean", "pin": "pin:synthetic"}, 3,
                      {"card": "syn00010"}],
                     [{"decl": "Syn.Beta.glue"}, "theorem", {"file": "Syn/Beta.lean", "pin": "pin:synthetic"}, 2,
                      {"card": "syn00001"}]], "note": "two of sixteen shown in this fixture"}])
    stage("text", [m("records with residue markers", 5), m("authored words", 1234, "estimate", "words", "bodies only")],
          [{"id": "residue", "title": "Residue markers", "columns": ["record", "marker", "where"],
            "rows": [[{"card": f"syn{i:05d}"}, "Book II", "body"] for i in (1, 2, 3, 4, 5)], "note": ""},
           {"id": "items", "title": "Items within records", "columns": ["record", "item", "count"],
            "rows": [[{"card": "syn00007"}, "question", 1], [{"card": "syn00010"}, "definition", 2]], "note": ""}])
    stage("names", [m("environment names", 2, unit="names"), m("vocabulary candidates", 3, unit="names")],
          [{"id": "vocabulary", "title": "Vocabulary", "columns": ["name", "defined in", "uses"],
            "rows": [["anchor", {"card": "syn00010"}, 6], ["mooring", {"card": "syn00002"}, 1],
                     ["tether", {"card": "syn00003"}, 1]], "note": ""},
           {"id": "environment", "title": "Environment names", "columns": ["name", "consumers"],
            "rows": [["Old Lab", 4], ["Workbench", 1]], "note": ""}])
    stage("baseline", [m("independently maintained accounts", 13, unit="accounts"),
                       m("authored words", 1234, "estimate", "words"),
                       m("repeated definitions", None, "unknown", "definitions", "needs the objects stage")],
          [{"id": "baseline", "title": "Fixed-population measures",
            "columns": ["measure", "before", "candidate", "validated", "realized"],
            "rows": [["authored words", 1234, 1100, None, None], ["independently maintained accounts", 13, 9, 11,
                                                                 None], ["repeated definitions", None, None, None,
                                                                         None]],
            "note": "after-columns are separate: candidate (estimate), validated, realized"}])
    subj = HERE / "subjects" / "demo"
    C.write_json(subj / "legacy.json", {"cards": {
        "syn00009": {"disposition": "incorporated", "sections": ["synthetic-section"], "note": "Synthetic."},
        "syn00001": {"disposition": "partly", "sections": ["synthetic-section"], "note": "Synthetic."}},
        "declarations": {}})
    print("wrote", data, "and", subj)


if __name__ == "__main__":
    main()
