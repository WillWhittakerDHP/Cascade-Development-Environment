#!/usr/bin/env python3
"""assess.py: what stops an integration, what is only shown, and the residual questions' keys.  No Lean.

    python3 CascadeMemory/consolidation/tests/assess_test.py
"""
import copy
import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]
import assess as A  # noqa: E402
import compare as C  # noqa: E402
from compare_test import NAT, base_rows, facts, rename, row  # noqa: E402

ADOPTED = "Adopted"


def dump(rows, d):
    """A dump directory holding these rows, one unit to a module."""
    units = {}
    mods = sorted({r["module"] for r in rows})
    for m in mods:
        (d / f"{m}.jsonl").write_text("".join(json.dumps(dict(r, doc="text", hyps=[])) + "\n" for r in rows if r["module"] == m))
        units[f"{'foundation' if m == ADOPTED else 'research'}:{m}"] = {
            "state": "ok", "dump": f"{m}.jsonl", "module": m, "file": f"{m}.lean", "tier": "foundation" if m == ADOPTED else "research", "key": m,
            "imports": [f"{'foundation' if x == ADOPTED else 'research'}:{x}" for x in mods if x != m]}
    (d / "externals.jsonl").write_text("".join(json.dumps(r) + "\n" for r in NAT))
    (d / "INDEX.json").write_text(json.dumps({"schema": "S", "tool": "t", "units": units}))
    return d


def closures(rows):
    """name -> the closure digest the facts would give it."""
    with tempfile.TemporaryDirectory() as t:
        return {n: c for (_, n), c in C.closures(dump(rows, pathlib.Path(t))).items()}


def side(rows, failures=(), adopted=True):
    dig = closures(rows)
    f = C.Facts([dict(r, closure=dig[r["name"]]) for r in copy.deepcopy(rows)], externals=copy.deepcopy(NAT), failures=list(failures))
    f.adopted = {ADOPTED} if adopted else set()
    return f


def without(rows, *names):
    return [r for r in rows if r["name"] not in names]


def judged(a, b, evidence=(), cites=(), instruments=(), unknown=None, **kw):
    """`cites`: the server's citations, as names of `a` at the digests they have there, or as (name, closure digest)."""
    dig = closures(a)
    cites = [dict(zip(("name", "closure"), c if isinstance(c, tuple) else (c, dig[c]))) for c in cites]

    def cited(names, digests):
        return set(instruments) & set(names), [c for c in cites if c["name"] in names or c["closure"] in digests] if not unknown else [], unknown
    return A.judge(side(a, kw.pop("fa", ())), side(b, kw.pop("fb", ())), evidence, cited, **kw)[0]


def why(doc):
    return [x["why"] for x in doc["refused"]]


ROWS = base_rows()


class Assess(unittest.TestCase):
    def test_additions_and_nothing_else(self):
        d = judged(ROWS, ROWS + [row("new")])
        self.assertEqual((d["verdict"], d["additions"], d["shown"], d["questions"]), ("may be integrated", 1, [], []))

    def test_a_removal_is_shown_and_a_cited_one_refused(self):
        b = without(ROWS, "h")
        d = judged(ROWS, b)
        self.assertEqual(d["verdict"], "may be integrated")
        self.assertEqual([(x["what"], x["names"]) for x in d["shown"]], [("gone, and cited by nothing outside the corpus", ["h"])])
        d = judged(ROWS, b, cites=["h"])
        self.assertEqual(d["verdict"], "refused")
        self.assertEqual(d["refused"][0]["cited_as"], {"h": ["h"]})
        self.assertIn("not known", why(judged(ROWS, b, unknown="no answer"))[0])
        d = judged(ROWS, b, A.said("Drop h\n\nRemoved: h\n"), cites=["h"], unknown="nor asked")
        self.assertEqual((d["verdict"], d["shown"][0]["what"]), ("may be integrated", "removed, as the change says"))

    def test_a_cited_rename_is_followed_and_an_instruments_is_refused(self):
        b = [dict(r, name="theorem_h") if r["name"] == "h" else r for r in ROWS]
        d = judged(ROWS, b, cites=["h"])
        self.assertEqual((d["verdict"], d["shown"][0]["what"], d["shown"][0]["names"]),
                         ("may be integrated", "renamed or merged, the same declaration", ["h"]))
        self.assertEqual(judged(ROWS, b, unknown="no answer")["verdict"], "may be integrated")
        d = judged(ROWS, b, instruments=["h"])
        self.assertIn("a Laboratory instrument names it", why(d)[0])
        self.assertIn("registry.py", d["refused"][0]["remedy"])

    def test_a_citation_survives_new_names_for_all_it_is_stated_with(self):
        new = {"thm": "New.thm", "g": "New.g", "f": "New.f"}
        d = judged(ROWS, rename(ROWS, new), cites=["thm", "g", "f"])
        self.assertEqual(d["verdict"], "may be integrated", d["refused"])
        self.assertEqual(closures(ROWS)["thm"], closures(rename(ROWS, new))["New.thm"])

    def test_a_citation_never_passes_to_a_twin(self):
        """Another declaration with the cited content is not the cited one, and no commit message makes it so."""
        cost = ROWS + [dict(ROWS[3], name="Weight")]
        gone, restated = without(cost, "h"), [dict(r, value={"d": "V9", "c": ["Nat"]}) if r["name"] == "h" else r for r in cost]
        for b, said in ((gone, "Removed: h\n"), (gone, "Moved: h=Weight\n"), (gone, ""), (restated, "")):
            d = judged(cost, b, A.said(said), cites=["h"])
            self.assertEqual((d["verdict"], d["refused"][0].get("beside")), ("refused", {"h": ["Weight"]}), said)
        self.assertEqual(judged(cost, gone, cites=["Weight"])["verdict"], "may be integrated")     # the uncited one may go
        self.assertEqual(judged(cost, gone)["verdict"], "may be integrated")

    def test_a_name_given_to_something_else(self):
        """The declaration that had the name is found under its new one."""
        b = rename(ROWS, {"h": "h_old"}) + [row("h", "definition", ("D1", ["Nat"]), ("V9", ["Nat"]))]
        for said in ("Moved: h=h_old\n", ""):
            self.assertEqual(judged(ROWS, b, A.said(said), cites=["h"])["verdict"], "may be integrated")

    def test_a_citation_under_an_earlier_name_still_counts(self):
        """The record names `before`; what it cites is `h` now."""
        was = [("before", closures(ROWS)["h"])]
        restated = [dict(r, value={"d": "V9", "c": ["Nat"]}) if r["name"] == "h" else r for r in ROWS]
        copied = ROWS + [dict(ROWS[3], name="h2")]
        for b in (without(ROWS, "h"), restated, copied):
            d = judged(ROWS, b, cites=was)
            self.assertEqual((d["verdict"], d["refused"][0].get("cited_as")), ("refused", {"h": ["before"]}))
        self.assertEqual(judged(ROWS, without(ROWS, "h"), A.said("Removed: h\n"), cites=was)["verdict"], "may be integrated")
        self.assertEqual(judged(ROWS, rename(ROWS, {"h": "after"}), cites=was)["verdict"], "may be integrated")
        self.assertEqual(judged(ROWS, restated, cites=["h"])["verdict"], "may be integrated")      # its own name still finds it
        self.assertIn("not known", why(judged(ROWS, restated, unknown="no answer"))[0])

    def test_every_theorem_that_goes_is_named(self):
        many = ROWS + [row(f"t{i:02}", v=(f"P{i}", [])) for i in range(40)]
        d = judged(many, ROWS)
        self.assertEqual([x["name"] for x in d["leaves"]], [f"t{i:02}" for i in range(40)])
        self.assertTrue(all(f"leaves: t{i:02}: gone" in A.text(d) for i in range(40)))

    def test_a_second_proof_of_the_same_statement(self):
        """It is not the same declaration under another name: a proof goes, and that is said."""
        two = ROWS + [row("one", t=("S7", ["Nat"]), v=("P7", ["rfl"])), row("two", t=("S7", ["Nat"]), v=("P8", ["Eq"]))]
        for said in ("", "Moved: one=two\n"):
            d = judged(two, without(two, "one"), A.said(said))
            self.assertEqual(d["leaves"], [{"name": "one", "how": "two says the same, with another proof: this proof goes"}], said)
            self.assertNotIn("renamed or merged, the same declaration", [x["what"] for x in d["shown"]])
        same = ROWS + [row("one", t=("S7", ["Nat"]), v=("P7", ["rfl"])), row("two", t=("S7", ["Nat"]), v=("P7", ["rfl"]))]
        d = judged(same, without(same, "one"))
        self.assertEqual((d["leaves"], d["shown"][0]["what"]), ([], "renamed or merged, the same declaration"))

    def test_what_is_asked_of_the_server(self):
        """Names and closure digests, five hundred at a time; an answer in any other shape is no answer."""
        asked = []

        class Answer:
            def __init__(self, body):
                self.body = body

            def __enter__(self):
                return self

            __exit__ = lambda self, *a: None

            def read(self, *_):
                return json.dumps(self.body).encode()

        def open_(req, timeout=0):
            asked.append(json.loads(req.data))
            return Answer({"cited": reply})
        with mock.patch.object(A.urllib.request, "urlopen", open_):
            reply = [{"name": "before", "closure": "c1"}]
            got = A.cited_by([f"n{i}" for i in range(501)], ["c1"], url="https://x")
            self.assertEqual((got[1], got[2], [(len(x["names"]), len(x["closures"])) for x in asked]), (reply, None, [(500, 1), (1, 0)]))
            reply = ["n1"]
            self.assertIn("could not say", A.cited_by(["n1"], [], url="https://x")[2])

    def test_a_caller_that_no_longer_compiles(self):
        b = [r for r in ROWS if r["name"] != "thm"] + [row("other", module="N")]
        moved = [dict(r, module="N") if r["name"] == "thm" else r for r in ROWS]
        d = judged(moved, [r for r in moved if r["name"] != "thm"], fb=[{"module": "N", "reason": "build_failed", "diagnostic": "type mismatch"}])
        self.assertIn("compiled before and does not now", why(d))
        q = d["questions"][0]
        self.assertEqual((q["kind"], q["asks"], q["declarations"]), ("build_failed", "Migration Assistant", ["thm"]))
        # a new file that does not compile is the corpus check's to report, not a broken caller
        d = judged(ROWS, ROWS, fb=[{"module": "Fresh", "reason": "build_failed", "diagnostic": "x"}])
        self.assertEqual(d["verdict"], "may be integrated")
        self.assertTrue(b)

    def test_adopted_mathematics_waits_for_a_candidate(self):
        a = ROWS + [row("core", "definition", ("D1", ["Nat"]), ("V9", ["Nat"]), module=ADOPTED)]
        b = [dict(r, value={"d": "V10", "c": ["Nat"]}) if r["name"] == "core" else r for r in a]
        self.assertIn("adopted mathematics", why(judged(a, b))[0])
        self.assertEqual(judged(a, b, activated=True)["verdict"], "may be integrated")
        c = [dict(r, value={"d": "V10", "c": ["Nat"]}) if r["name"] == "h" else r for r in a]
        d = judged(a, c)                        # the corpus's own changes are shown
        self.assertEqual((d["verdict"], d["shown"][0]["what"], d["shown"][0]["names"]), ("may be integrated", "changed (M3)", ["h"]))

    def test_a_question_keeps_its_key_while_its_evidence_stands(self):
        b = without(ROWS, "h") + [dict(ROWS[3], name="h1"), dict(ROWS[3], name="h2")]
        d = judged(ROWS, b)
        q = d["questions"][0]
        self.assertEqual((q["kind"], q["asks"], q["declarations"]), ("migration_evidence_missing", "Lexicographer", ["h"]))
        self.assertIn("unresolved", why(d)[0])
        self.assertEqual(q["key"], judged(ROWS, b + [row("unrelated")])["questions"][0]["key"])
        self.assertNotEqual(q["key"], judged(ROWS, b + [dict(ROWS[3], name="h3")])["questions"][0]["key"])

    def test_an_axiom(self):
        b = [dict(r, axioms=["sorryAx"]) if r["name"] == "thm" else r for r in ROWS]
        self.assertIn("an axiom the corpus does not accept", why(judged(ROWS, b)))

    def test_history_that_compiles_on_neither_side(self):
        old = [{"module": "Old.B", "reason": "build_failed", "diagnostic": "x"}]
        self.assertEqual(judged(ROWS, ROWS + [row("n")], fa=old, fb=old)["version"]["status"], "lower_bound")
        self.assertEqual(judged(ROWS, ROWS + [row("n")], fa=old, fb=old, historical=lambda m: True)["version"],
                         {"status": "proposed", "level": "minor", "because": ["1 additions"]})

    def test_a_comparison_that_did_not_run_is_not_a_pass(self):
        d, _ = A.judge(side(ROWS), side(ROWS), [{"bound_to": {"a": {"facts_digest": "other"}}, "kind": "rename"}])
        self.assertEqual(d["verdict"], "could not run")

    def test_what_a_commit_message_says(self):
        """It settles which of two a declaration became, and the comparison still decides whether it is the same."""
        b = without(ROWS, "h") + [dict(ROWS[3], name="h1"), dict(ROWS[3], name="h2")]
        d = judged(ROWS, b)
        self.assertIn("Moved: OLD=NEW", d["refused"][0]["remedy"])
        told = A.said("Rename h\n\nMoved: h=h1\nMoved: nonsense\nWe Removed: thm\n")
        self.assertEqual([(e["kind"], e["mapping"]) for e in told], [("move", {"declarations": [{"old": "h", "new": "h1"}], "modules": {}})])
        self.assertEqual(judged(ROWS, b, told)["verdict"], "may be integrated")
        other = [dict(r, value={"d": "V10", "c": ["Nat"]}) if r["name"] == "h1" else r for r in b]
        self.assertIn("(M3)", json.dumps(judged(ROWS, other, told)))
        self.assertEqual(A.said("nothing about any declaration"), [])

    def test_a_packed_file_is_the_dump(self):
        with tempfile.TemporaryDirectory() as t:
            d = pathlib.Path(t)
            index = json.loads((dump(ROWS, d) / "INDEX.json").read_text())
            index["units"]["research:F"] = {"state": "failed", "module": "F", "tier": "research", "first_error": {"text": "bad"}}
            (d / "INDEX.json").write_text(json.dumps(index))
            C.pack(d, d / "p.json.gz")
            x, y = C.load_facts(d), C.load_facts(d / "p.json.gz")
            self.assertEqual((x.facts_digest, x.failures, x.adopted), (y.facts_digest, y.failures, y.adopted))
            self.assertEqual({r["name"]: r.pop("closure") for r in y.decls}, closures(ROWS))
            self.assertEqual([{k: v for k, v in r.items() if v is not None} for r in x.decls], [{k: v for k, v in r.items() if v is not None} for r in y.decls])


if __name__ == "__main__":
    unittest.main()
