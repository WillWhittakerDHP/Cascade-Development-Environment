"""refresh.py without Lean: which failures are the sources' own and which mean the build itself was not whole, and
that every file an edition is made by exists.  A full run is made where Lean is (README, Refresh)."""
import pathlib
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import refresh as R  # noqa: E402
import tree as T  # noqa: E402


def failed(text, code=1):
    return {"ok": False, "state": "failed", "exit": code, "errors": [{"data": text}]}


class NotTheSources(unittest.TestCase):
    def setUp(self):
        self.graph = T.graph
        T.graph = lambda root=None: ({}, {"A.lean": ["Mathlib.Order.Basic"], "B.lean": ["Mathlib.Order.Basic"]}, {})

    def tearDown(self):
        T.graph = self.graph

    def test_a_missing_library_is_not_a_broken_file(self):
        gone = failed("object file '/x/Mathlib/Order/Basic.olean' of module Mathlib.Order.Basic does not exist")
        bad = R.not_the_sources({"A.lean": gone, "B.lean": failed("unknown identifier 'foo'")})
        self.assertEqual(bad, {"A.lean": "Mathlib.Order.Basic is not installed"})

    def test_an_import_nobody_wrote_down_is_the_files_own_error(self):
        wrong = failed("object file '/x/Cascade/Nope.olean' of module Cascade.Nope does not exist")
        self.assertEqual(R.not_the_sources({"A.lean": wrong}), {})

    def test_a_stopped_compiler_is_not_a_verdict(self):
        rows = {"A.lean": failed("", -9), "B.lean": failed("timeout after 3600s", 124)}
        self.assertEqual(set(R.not_the_sources(rows)), {"A.lean", "B.lean"})

    def test_ordinary_outcomes_pass(self):
        rows = {"A.lean": {"ok": True}, "B.lean": {"ok": False, "state": "blocked", "blocked_by": ["C.lean"]}}
        self.assertEqual(R.not_the_sources(rows), {})


class Outputs(unittest.TestCase):
    def test_when_it_was_made_is_not_part_of_what_was_made(self):
        with tempfile.TemporaryDirectory() as d:
            got = []
            for name, at, count in (("a", "09:00", 1), ("b", "10:00", 1), ("c", "10:00", 2)):
                index = pathlib.Path(d) / name / "index"
                index.mkdir(parents=True)
                T.write_json(index / "META.json", {"generated_at": at, "count": count})
                T.write_json(index / "families.json", {})
                T.write_json(index.parent / "POPULATION.json", {"generated_at": at, "count": count})
                got.append(R.output_digest("index", [index, index.parent / "POPULATION.json"]))
            self.assertEqual(got[0], got[1])
            self.assertNotEqual(got[1], got[2])


class Headers(unittest.TestCase):
    def test_a_files_first_module_comment_is_its_header(self):
        import facts
        with tempfile.TemporaryDirectory() as d:
            for n, t in (("a", "import X\n/-! # Merging\nTwo runs. -/\n/-! later -/"), ("b", "/-- a docstring -/\ntheorem t : True := trivial")):
                (pathlib.Path(d) / f"{n}.lean").write_text(t)
            self.assertEqual(facts.headers({"a.lean", "b.lean", "Elsewhere:c.lean"}, d), {"a.lean": "# Merging\nTwo runs."})


class Provenance(unittest.TestCase):
    def test_every_recorded_input_exists(self):
        for stage, (code, config, reads) in R.STAGES.items():
            for name in code + config:
                self.assertIsNotNone(R.digest_path(R.path_of(name)), f"{stage}: {name}")
            self.assertTrue(set(reads) <= set(R.STAGES))

    def test_the_key_names_every_stage(self):
        self.assertEqual(set(R.key()["stages"]), set(R.STAGES))


if __name__ == "__main__":
    unittest.main()
