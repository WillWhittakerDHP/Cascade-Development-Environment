#!/usr/bin/env python3
"""The stored index and its reader on the finder's synthetic population.

    python3 CascadeMemory/consolidation/tests/existing_test.py

`PartsTest` needs no Lean.  `IndexAndInquiryTest` compiles the tiny population of finder_test.py, reads it with
the real dump tool, builds an index from it with one unit left out, and asks about a new file: it runs where
the tools run (a Lab workspace's `python_script`) and is skipped elsewhere.
"""
import contextlib
import io
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
import existing  # noqa: E402
import families  # noqa: E402
import finder  # noqa: E402
import index  # noqa: E402
import tree  # noqa: E402

NEW = """
namespace Fresh
def twice (n : Nat) : Nat := n + n
def fourfold (n : Nat) : Nat := twice (twice n)
def EvenNumber (n : Nat) : Prop := ∃ k, n = k + k
theorem twice_even (n : Nat) : EvenNumber (twice n) := ⟨n, rfl⟩
def unheard (n : Nat) : Nat := n * n * n + 7
end Fresh
"""


def run(module, argv):
    out = io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
        try:
            code = module.main(argv)
        except SystemExit as e:
            code = e.code
    text = out.getvalue()
    try:
        return code, json.loads(text)
    except ValueError:
        return code, text


class PartsTest(unittest.TestCase):
    def test_withhold_lists(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = pathlib.Path(tmp)
            (tmp / "a.json").write_text(json.dumps({"files": [{"successor": "X/A.lean"}, {"successor": None}]}))
            (tmp / "b.json").write_text(json.dumps({"workspace_versions": {"X/B.lean": [{"successor": "X/B__ws.lean"}]}}))
            (tmp / "c.json").write_text(json.dumps(["Y/C.lean"]))
            paths, sources = index.withheld_paths([tmp / "a.json", tmp / "b.json", tmp / "c.json", tmp / "absent.json"])
        self.assertEqual(paths, {"X/A.lean", "X/B__ws.lean", "Y/C.lean"})
        self.assertEqual([s["paths"] for s in sources], [1, 1, 1])

    def test_whole_names_only(self):
        pat = index.mention({"A.b", "Held.thing"})
        self.assertTrue(pat.search('"Held.thing"'))
        self.assertTrue(pat.search("uses A.b, and more"))
        self.assertFalse(pat.search("XA.b"))
        self.assertFalse(pat.search("A.bc"))
        self.assertFalse(pat.search("A.b.c"))
        self.assertFalse(pat.search("NotHeld.thing'"))

    def test_settings_default_and_earlier_directory(self):
        self.assertEqual(tree.settings()["tree_root"], "CascadeMemory/Successor")
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            with unittest.mock.patch.object(tree, "REPO", repo):
                self.assertEqual(tree._data_dir({"data": ".work/consolidation"}), (repo / ".work/consolidation").resolve())
                (repo / ".work/ce36").mkdir(parents=True)
                self.assertEqual(tree._data_dir({"data": ".work/consolidation"}), (repo / ".work/ce36").resolve())
                (repo / ".work/consolidation").mkdir()
                self.assertEqual(tree._data_dir({"data": ".work/consolidation"}), (repo / ".work/consolidation").resolve())

    def test_a_deleted_declaration_keeps_its_last_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            ix = pathlib.Path(tmp)
            tools, source = {"Dump.lean": "t"}, {"foundation": "F", "lean": "L", "reader": "R"}
            (ix / "META.json").write_text(json.dumps({
                "schema": index.SCHEMA, "tools": tools, "source": source,
                "files": {"declarations.000.json": {}, "survivors.json": {}}}))
            (ix / "units.json").write_text(json.dumps({"units": [
                {"id": "u", "tier": "research", "file": "A.lean"}, {"id": "f", "tier": "foundation", "file": "F.lean"}]}))
            (ix / "declarations.000.json").write_text(json.dumps({
                "A.gone": [[0, "definition", 1, 2, "d1", "l1", 1]],      # written, research: carried
                "A.aux": [[0, "definition", 1, 2, "d2", "", 0]],        # generated: not carried
                "F.kept": [[1, "definition", 1, 2, "d3", "", 1]]}))     # foundation: not carried
            (ix / "survivors.json").write_text(json.dumps([
                {"old": "A.older", "survivor": "A.kept", "old_digests": [["d0", ""]]}]))
            self.assertEqual(index.earlier_digests(ix, source, tools),
                             {"A.gone": [["d1", "l1"]], "A.older": [["d0", ""]]})
            # digests of another foundation or another digest tool are not comparable: nothing is carried
            self.assertEqual(index.earlier_digests(ix, dict(source, foundation="G"), tools), {})
            self.assertEqual(index.earlier_digests(ix, source, {"Dump.lean": "other"}), {})

    def test_no_index_is_said_plainly(self):
        with tempfile.TemporaryDirectory() as tmp:
            code, text = run(existing, ["--index", tmp, "coverage"])
        self.assertIn("built by index.py build", str(code))

    def test_the_readme_examples_are_answered_by_the_committed_index(self):
        # a family that is merged whole leaves the index, so an example id goes stale silently
        import re
        readme = (HERE.parent / "README.md").read_text()
        ids = sorted(set(re.findall(r'\["family", "([A-Z]-[0-9a-f]{16})"\]', readme)))
        names = sorted(set(re.findall(r'\["name", "([A-Za-z0-9_.]+\.[A-Za-z0-9_.]+)"\]', readme)))
        self.assertTrue(ids and names)
        for fid in ids:
            code, out = run(existing, ["family", fid])
            self.assertEqual(code, 0, fid)
        for name in names:
            code, out = run(existing, ["name", name])
            self.assertEqual((code, out["matched"]), (0, "exact"), name)

    def test_a_tree_that_changed_since_the_index_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, ix = pathlib.Path(tmp) / "Tree", pathlib.Path(tmp) / "index"
            (root / "A").mkdir(parents=True)
            ix.mkdir()
            (root / "A/X.lean").write_text("def x := 1\n")
            self.assertIsNone(index.tree_sources(root / "absent"))
            then = index.tree_sources(root)
            self.assertEqual(then["files"], 1)
            (ix / "META.json").write_text(json.dumps({
                "schema": index.SCHEMA, "generated_at": "t", "files": {}, "tools": index.tool_hashes(),
                "source": {"revision": "0" * 40, "foundation": "b", "tree_sources": then}}))
            with unittest.mock.patch.object(tree, "ROOT", root), unittest.mock.patch.object(tree, "DATA", root / "none"), \
                    unittest.mock.patch.dict(os.environ, {}, clear=False):
                os.environ.pop("CASCADE_BUILD_ID", None)
                code, brief = run(index, ["check", "--index", str(ix)])
                self.assertEqual(code, 0, brief)
                self.assertIn("the tree's 1 Lean files", brief["compared"])
                (root / "A/X.lean").write_text("def x := 2\n")
                code, brief = run(index, ["check", "--index", str(ix)])
                self.assertEqual(code, 1)
                self.assertIn("is not what the index was built from", " ".join(brief["problems"]))
                code, brief = run(index, ["check", "--index", str(ix), "--index-only"])
                self.assertEqual(code, 0, brief)


class IndexAndInquiryTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            env, paths, foundation, project = finder.lean_setup()
        except SystemExit as e:
            raise unittest.SkipTest(f"no Lab foundation here: {e}")
        import finder_test
        cls.scratch = tree.REPO / ".work" / "existing-test"
        shutil.rmtree(cls.scratch, ignore_errors=True)
        cls.scratch.mkdir(parents=True)
        root = cls.scratch
        src, out, cls.data = root / "src", root / "olean", root / "data"
        exe, key = finder.build_tool(env, foundation)
        env["LEAN_PATH"] = os.pathsep.join([str(out), paths[-1]])
        units = []
        for rel in ["F/Base.lean", "T/A.lean", "T/B.lean", "T/N.lean", "T/A2.lean", "T/B2.lean", "T/E.lean"]:
            (src / rel).parent.mkdir(parents=True, exist_ok=True)
            (src / rel).write_text(finder_test.FILES[rel].lstrip("\n"), encoding="utf-8")
            olean = out / (rel[:-5] + ".olean")
            olean.parent.mkdir(parents=True, exist_ok=True)
            p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=env,
                               capture_output=True, text=True)
            if p.returncode or ": error" in p.stdout:
                raise AssertionError(f"{rel} does not elaborate:\n{p.stdout}{p.stderr}")
            tier = "foundation" if rel.startswith("F/") else "research"
            units.append({"id": f"{tier}:{rel[:-5]}", "tier": tier, "modpath": rel[:-5], "module": rel[:-5].replace("/", "."),
                          "olean": str(olean), "state": "ok",
                          "file": rel if tier == "foundation" else tree.TREE_PREFIX + rel})
        finder.read_units(units, env, exe, key, {"lean": foundation["lean"], "foundation": foundation["build_id"],
                                                 "foundation_kind": "server-ordinary"},
                          dump=cls.data / "dump", jobs=2, say=lambda m: None)
        cls.saved = (finder.DUMP, finder.FAMILIES)
        finder.DUMP, finder.FAMILIES = cls.data / "dump", cls.data / "families"
        with contextlib.redirect_stdout(io.StringIO()):
            families.cmd_families(None)
        (cls.data / "account").mkdir()
        fams = json.loads((cls.data / "families" / "families.json").read_text())["families"]
        (cls.data / "account" / "residuals.json").write_text(json.dumps(
            [{"id": f["id"], "class": f["class"], "status": "untouched", "why": "test"} for f in fams]))
        (cls.data / "account" / "mapping.json").write_text(json.dumps(
            [{"old": "Gone.double", "survivor": "F.double", "survivor_file": "F/Base.lean", "file": tree.TREE_PREFIX + "T/A.lean",
              "family": "x", "ledger": "test", "bridge": False},
             {"old": "Gone.other", "survivor": "B2.quad", "survivor_file": tree.TREE_PREFIX + "T/B2.lean",
              "file": tree.TREE_PREFIX + "T/B2.lean", "family": "y", "ledger": "test", "bridge": False}]))
        (root / "held.json").write_text(json.dumps(["T/B2.lean"]))
        cls.index = root / "index"
        cls.build_args = ["build", "--source-revision", "0" * 40, "--data", str(cls.data), "--out", str(cls.index),
                          "--withhold", str(root / "held.json")]
        cls.built = run(index, cls.build_args)
        (root / "New.lean").write_text(NEW.lstrip("\n"), encoding="utf-8")
        cls.new = (root / "New.lean").relative_to(tree.REPO).as_posix()

    @classmethod
    def tearDownClass(cls):
        finder.DUMP, finder.FAMILIES = cls.saved
        shutil.rmtree(cls.scratch, ignore_errors=True)

    def ask(self, *argv):
        return run(existing, ["--index", str(self.index), *argv])

    def test_build_counts_what_it_left_out(self):
        code, brief = self.built
        self.assertIn(code, (0, None), brief)
        meta = json.loads((self.index / "META.json").read_text())
        self.assertEqual(meta["left_out"]["units"], 1)
        self.assertGreaterEqual(meta["left_out"]["written_declarations"], 2)
        self.assertEqual(meta["left_out"]["survivor_records_dropped"], 1)
        whole = "".join(p.read_text() for p in self.index.iterdir())
        self.assertNotIn("B2.quad", whole)
        self.assertNotIn("T/B2.lean", whole)
        self.assertIn("A2.quad", whole)

    def test_check_passes_then_refuses_an_edit_and_a_changed_dump(self):
        code, brief = run(index, ["check", "--index", str(self.index), "--data", str(self.data)])
        self.assertEqual(code, 0, brief)
        target = self.index / "survivors.json"
        saved = target.read_text()
        try:
            target.write_text(saved + " ")
            code, brief = run(index, ["check", "--index", str(self.index), "--index-only"])
            self.assertEqual(code, 1)
            self.assertIn("survivors.json", " ".join(brief["problems"]))
        finally:
            target.write_text(saved)
        fam = self.data / "families" / "families.json"
        saved = fam.read_text()
        try:
            fam.write_text(saved + "\n")
            code, brief = run(index, ["check", "--index", str(self.index), "--data", str(self.data)])
            self.assertEqual(code, 1)
            self.assertIn("rerun index.py build", " ".join(brief["problems"]))
        finally:
            fam.write_text(saved)

    def test_name_gives_copies_families_and_the_note(self):
        code, got = self.ask("name", "A.double")
        self.assertEqual(code, 0)
        self.assertIn("not_indexed", got["index"])
        row = got["declarations"][0]
        self.assertEqual({c["name"] for c in row["copies"]}, {"F.double", "B.double"})
        fam = [f for f in row["families"] if f["class"] == "definitional_copy"][0]
        self.assertEqual(fam["survivor"]["name"], "F.double")
        self.assertEqual(fam["standing"]["status"], "untouched")
        # a family nobody has settled, with a member in the tree: the answer says what to run after a change
        self.assertIn("consolidate.py plan " + tree.TREE_PREFIX + "T/", got["after_a_change"])
        self.assertIn("README.md#the-consolidation-routine", got["after_a_change"])
        code, got = self.ask("name", "Gone.double")
        self.assertEqual(got["deleted"][0]["survivor"], "F.double")
        code, got = self.ask("name", "B2.quad")
        self.assertEqual(got["matched"], "none")
        code, got = self.ask("family", fam["id"][:8])
        self.assertEqual(got["family"]["id"], fam["id"])

    def test_residuals_and_coverage(self):
        code, got = self.ask("residuals", "--class", "definitional_copy", "--limit", "2")
        self.assertEqual(code, 0)
        self.assertLessEqual(len(got["families"]), 2)
        self.assertTrue(all(f["class"] == "definitional_copy" for f in got["families"]))
        code, got = self.ask("coverage")
        self.assertEqual(got["source"]["revision"], "0" * 40)
        self.assertEqual(got["left_out"]["units"], 1)

    def test_a_new_file_is_compared_without_the_population(self):
        code, got = self.ask("file", self.new, "--all")
        self.assertEqual(code, 0, got)
        by = {d["name"]: d for d in got["declarations"]}
        self.assertEqual({m["name"] for m in by["Fresh.twice"]["already_exists_as"]}, {"F.double", "A.double", "B.double"})
        # a copy built on a copy: the left-out B2.quad is not reported, A2.quad is
        self.assertEqual({m["name"] for m in by["Fresh.fourfold"]["already_exists_as"]}, {"A2.quad"})
        self.assertEqual({m["name"] for m in by["Fresh.EvenNumber"]["already_exists_as"]}, {"A.IsEven", "B.IsEven"})
        self.assertEqual({m["name"] for m in by["Fresh.twice_even"]["already_exists_as"]}, {"A.double_even", "B.double_even"})
        self.assertEqual(by["Fresh.unheard"]["already_exists_as"], [])
        self.assertTrue(any(f["class"] == "definitional_copy" for f in by["Fresh.twice"]["families_of_those"]))
        # the Lab shows the end of the output: the totals are said again there, then what to run after a change
        self.assertEqual(list(got)[-2:], ["totals", "after_a_change"])
        self.assertEqual(got["totals"]["declarations_read"], got["declarations_read"])
        self.assertEqual(got["totals"]["with_an_existing_copy"], 4)
        self.assertEqual(got["totals"]["index"]["revision"], "0" * 40)
        self.assertEqual(got["after_a_change"].split(" — ")[0], "consolidate.py plan " + self.new)

    def test_the_summary_form_is_one_line_a_declaration_and_ends_with_the_totals(self):
        code, got = self.ask("file", self.new, "--summary", "--limit", "2")
        self.assertEqual(code, 0, got)
        self.assertEqual(len(got["declarations"]), 3, got["declarations"])
        self.assertTrue(all(isinstance(line, str) for line in got["declarations"]))
        self.assertIn("same digest as ", got["declarations"][0])
        self.assertIn(" more (--limit N, or without --summary for all)", got["declarations"][-1])
        self.assertEqual(list(got)[-2:], ["totals", "after_a_change"])
        self.assertEqual(got["totals"]["with_an_existing_copy"], 4)

    def test_other_tools_or_build_are_refused(self):
        meta_path = self.index / "META.json"
        saved = meta_path.read_text()
        try:
            meta = json.loads(saved)
            meta["tools"]["families.py"] = "0" * 64
            meta_path.write_text(json.dumps(meta))
            code, got = self.ask("file", self.new)
            self.assertEqual(code, 3)
            self.assertIn("digest tools changed", " ".join(got["problems"]))
        finally:
            meta_path.write_text(saved)


if __name__ == "__main__":
    unittest.main(verbosity=1)
