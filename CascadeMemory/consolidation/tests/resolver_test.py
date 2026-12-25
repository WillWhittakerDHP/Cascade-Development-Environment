#!/usr/bin/env python3
"""The shared resolver: a citation is answered from the present declarations alone.

    python3 CascadeMemory/consolidation/tests/resolver_test.py        (no Lean)
"""
import contextlib
import io
import json
import pathlib
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import resolver as R  # noqa: E402

ROW = lambda m, n: [m, m.replace(".", "/") + ".lean", f"s-{n}", f"c-{n}", None]  # noqa: E731
TABLE = {"schema": R.SCHEMA, "present": {
    "A.kept": [ROW("A.M", "kept")], "A.other": [ROW("A.N", "other")],
    "A.copy": [ROW("A.M", "twin")], "A.twin": [ROW("A.M", "twin")],
    "A.two": [ROW("A.M", "two"), ROW("A.N", "too")]}}


class TableTest(unittest.TestCase):
    def setUp(self):
        self.r = R.Resolver(TABLE)

    def test_a_name_is_its_present_declaration_and_the_cited_digest_is_compared(self):
        got = self.r.resolve("A.kept", digests="s-kept")
        self.assertEqual((got["status"], got["now"]["name"], got["now"]["statement"]), ("identity", "A.kept", "same"))
        self.assertEqual(self.r.resolve("A.kept", digests="x")["now"]["statement"], "changed")
        self.assertEqual(self.r.resolve("A.kept")["now"]["statement"], "unknown")

    def test_a_name_that_is_gone_is_found_by_its_closure_digest_and_nothing_else(self):
        # the constants its statement names have other names too, so its statement digest is no longer there
        got = self.r.resolve("B.moved", digests=["s-then", "c-kept"])
        self.assertEqual((got["status"], got["now"]["name"], got["now"]["statement"]), ("identity", "A.kept", "same"))
        self.assertEqual(self.r.resolve("B.moved", digests="s-kept")["status"], "unresolved")
        self.assertEqual(self.r.resolve("B.moved", digests="c-twin")["candidates"], ["A.copy", "A.twin"])
        self.assertEqual(self.r.resolve("B.moved")["status"], "unresolved")
        self.assertEqual(self.r.resolve("B.moved", digests="x")["status"], "unresolved")
        for name in ("A.{a,b}", "A.*", "", "one or two"):
            self.assertEqual(self.r.resolve(name)["status"], "unresolved", name)

    def test_the_closure_digest_wins_over_the_name(self):
        """The name was given to something else, and what was cited has another one now."""
        got = self.r.resolve("A.other", digests=["s-kept", "c-kept"])
        self.assertEqual((got["now"]["name"], got["now"]["statement"]), ("A.kept", "same"))
        self.assertEqual(self.r.resolve("A.other", digests=["s", "c-twin"])["status"], "unresolved")
        self.assertEqual(self.r.resolve("A.twin", digests=["s-twin", "c-twin"])["now"]["name"], "A.twin")
        got = self.r.resolve("A.kept", digests=["s-kept", "c-then"])         # a definition under it changed
        self.assertEqual((got["now"]["name"], got["now"]["statement"]), ("A.kept", "changed"))

    def test_a_citation_names_one_declaration(self):
        self.assertEqual(self.r.cite("A.kept"), "A.kept@s-kept")
        self.assertIsNone(self.r.known("A.kept", ["x"]))
        self.assertIsNone(self.r.known("B.moved", ["s-then", "c-kept"]))
        for f, a in ((self.r.cite, ("A.two",)), (self.r.cite, ("B.moved",)), (self.r.known, ("B.moved",)),
                     (self.r.known, ("B.moved", ["s-kept"])), (self.r.known, ("B.moved", ["c-twin"]))):
            with self.assertRaises(ValueError):
                f(*a)

    def test_same_is_settled_or_says_it_is_not(self):
        cited = lambda n, d: {"name": n, "digests": [d]}  # noqa: E731
        self.assertIs(self.r.same("A.kept", cited("B.moved", "c-kept")), True)
        self.assertIs(self.r.same("A.kept", "A.other"), False)
        self.assertIs(self.r.same(cited("A.kept", "s-kept"), cited("A.other", "s-other")), False)
        self.assertIs(self.r.same(cited("A.kept", "x"), cited("A.kept", "s-kept")), True)
        # the caller fails closed: a name that said something else then, and one that cannot be followed
        self.assertIs(self.r.same(cited("A.kept", "x"), cited("A.other", "s-other")), None)
        self.assertIs(self.r.same("B.moved", "A.kept"), None)
        self.assertIs(self.r.same("B.moved", "B.moved"), True)

    def test_the_table_is_made_from_the_facts(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = pathlib.Path(tmp)
            (tmp / "facts.jsonl").write_text(json.dumps({"name": "A.kept", "module": "A.M", "file": "A/M.lean", "digests": {
                "statement": "s-kept", "closure": "c-kept", "gloss": None}}) + "\n")
            with contextlib.redirect_stdout(io.StringIO()):
                R.build(tmp, tmp / "table.json")
            self.assertEqual(json.loads((tmp / "table.json").read_text()),
                             {"schema": R.SCHEMA, "present": {"A.kept": TABLE["present"]["A.kept"]}})
            served = R.Served(tmp / "table.json")
            self.assertEqual(served.get().cite("A.kept"), "A.kept@s-kept")
            (tmp / "table.json").write_text('{"schema": "other"}')
            self.assertIsNone(served.get())


if __name__ == "__main__":
    unittest.main()
