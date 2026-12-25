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
import zipfile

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
abbrev lit (b : Bool) : Prop := b = true
def everyDial (r : Nat → Bool) : Prop := ∀ n, lit (r n)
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


class OrganizationTest(unittest.TestCase):
    """`existing.py organization`: the prospective organization of all of Cascade from the stored
    index, the foundation under its σ plan and the corpus under its final module root.  Lean-free: it reads the
    checked-in index."""

    class FakeIndex:
        def __init__(self, decls, units):
            self.decls, self.units = decls, units

        def header(self):
            return {"tree": "CascadeMemory", "revision": "test"}

    def fake(self):
        units = [{"id": "foundation:Form/Joint", "file": "Cascade:NATIVE/LEAN/Form/Joint.lean", "tier": "foundation"},
                 {"id": "foundation:Cascade/Answer", "file": "Cascade:NATIVE/LEAN/Cascade/Answer.lean",
                  "tier": "foundation"},
                 {"id": "research:Support/Relevance", "file": "CascadeMemory/Support/Relevance.lean",
                  "tier": "research"}]
        row = lambda u: [u, "theorem", 1, 2, "d", "l", 1]
        decls = {"Form.Joint.SF.inst": [row(0)], "Form.Joint.helper": [row(0)], "Cascade.Answer.x": [row(1)],
                 "Cascade.Support.Relevance.keep": [row(2)]}
        return self.FakeIndex(decls, units)

    def test_final_names_and_modules(self):
        _, rows = existing.planned(self.fake())
        got = {r["name"]: (r["final"], r["final_module"], r["planned"]) for r in rows}
        self.assertEqual(got["Form.Joint.SF.inst"], ("Cascade.Form.Joint.SF.inst", "Cascade.Form.Joint", True))
        self.assertEqual(got["Cascade.Answer.x"], ("Cascade.Answer.x", "Cascade.Answer", True))
        self.assertEqual(got["Cascade.Support.Relevance.keep"],
                         ("Cascade.Support.Relevance.keep", "Cascade.Support.Relevance", False))

    def test_answers(self):
        ix = self.fake()
        for argv, check in ((["organization", "--depth", "2"],
                             lambda d: {a["area"] for a in d["areas"]} == {"Cascade.Form", "Cascade.Answer",
                                                                            "Cascade.Support"}),
                            (["organization", "Cascade.Form"],
                             lambda d: [m["final_module"] for m in d["modules"]] == ["Cascade.Form.Joint"]),
                            (["organization", "--name", "Form.Joint.helper"],
                             lambda d: d["declaration"][0]["final"] == "Cascade.Form.Joint.helper")):
            with unittest.mock.patch.object(existing, "Index", lambda path=None: ix):
                code, doc = run(existing, argv)
            self.assertEqual(code, 0, doc)
            self.assertTrue(check(doc), doc)

    def test_checked_in_index(self):
        """On the real index every foundation area the plan names lands under `Cascade`, and no planned final name
        of the foundation is also a corpus declaration's name."""
        if not (tree.INDEX / "META.json").is_file():
            self.skipTest("no checked-in index")
        _, rows = existing.planned(existing.Index())
        for r in rows:
            if r["planned"] and r["name"].split(".")[0] in ("Form", "Organization", "Combined", "Inquiry", "Ops",
                                                             "Prep", "Reduce"):
                self.assertTrue(r["final"].startswith("Cascade."), r)
        found = {r["final"] for r in rows if r["planned"] and r["written"]}
        corpus = {r["final"] for r in rows if not r["planned"] and r["written"]}
        self.assertFalse(found & corpus, sorted(found & corpus)[:5])


class PartsTest(unittest.TestCase):
    def test_reuse_guidance_is_for_standing_research_families(self):
        f = {"members": [{"tier": "research"}], "rank": "family", "standing": {"status": "not consolidated"}}
        self.assertIn("callers=true", existing.reuse_hint([f])["reuse"])
        self.assertFalse(existing.reuse_hint([dict(f, rank="lead")]))
        self.assertFalse(existing.reuse_hint([dict(f, standing={"status": "foundation"})]))
        self.assertFalse(existing.reuse_hint([dict(f, members=[{"tier": "foundation"}])]))

    def test_the_servers_name_for_the_build_read_is_that_build(self):
        """The refresh reads a build by its content and is told the server's name for it: a workspace on that build
        is answered, and one on any other is refused."""
        source = {"foundation": "portable-aa", "foundation_build": "1.0.1-bb"}
        with tempfile.TemporaryDirectory() as tmp:
            ix = pathlib.Path(tmp)
            (ix / "META.json").write_text(json.dumps({"schema": index.SCHEMA, "files": {}, "source": source,
                                                      "tools": index.tool_hashes()}))
            for build, refused in ((None, 0), ("portable-aa", 0), ("1.0.1-bb", 0), ("1.0.1-cc", 1)):
                with unittest.mock.patch.object(tree, "selected_build", lambda build=build: build):
                    self.assertEqual(len(index.problems(ix, index_only=True)[1]), refused, build)

    def test_the_committed_index_answers_in_a_server_workspace_on_the_adopted_build(self):
        """An index made on a portable build of the same pinned foundation is compared with, and with no other."""
        cascade = json.loads((tree.REPO / "VERSIONS.json").read_text())["cascade"]
        release = cascade["releases"][cascade["active_release"]]
        build = release["ordinary_build"] + "-0123456789abcdef"
        archive = tree.REPO / json.loads((tree.REPO / "VERSIONS.json").read_text())["foundations"][release["source"]]["archive"]
        with tempfile.TemporaryDirectory() as tmp, zipfile.ZipFile(archive) as z:
            for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml"):
                (pathlib.Path(tmp) / name).write_bytes(z.read(f"NATIVE/LEAN/{name}"))
            made = json.loads((tree.INDEX / "META.json").read_text())["source"]["foundation"]

            def bad(build_id):
                with unittest.mock.patch.dict(os.environ, CASCADE_BUILD_ID=build_id, CASCADE_FOUNDATION=tmp):
                    return " ".join(index.problems(tree.INDEX, index_only=True)[1])
            if made.startswith("portable-"):
                self.assertEqual(bad(build), "")
                self.assertIn("foundation build", bad("9.9.9+lean4.36.0-0123456789abcdef"))
                (pathlib.Path(tmp) / "lake-manifest.json").write_text("{}")
            self.assertIn("foundation build", bad(build))

    def test_a_familys_standing_follows_from_its_members(self):
        ix = existing.Index()
        stood = {}
        for f in ix.families.values():
            inside = {m["tier"] for m in f["members"]} == {"foundation"}
            stood.setdefault(inside, set()).add(existing.brief_family(f)["standing"]["status"])
            self.assertEqual(f["standing"], {"status": index.standing(f["members"])})
        self.assertEqual(stood, {True: {"foundation"}, False: {"not consolidated"}})

    def test_withhold_lists(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = pathlib.Path(tmp)
            (tmp / "a.json").write_text(json.dumps(["X/A.lean"]))
            (tmp / "b.json").write_text(json.dumps(["X/A.lean", "X/B__ws.lean"]))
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
        stored = json.loads((tree.REPO / "CascadeMemory/consolidation/settings.json").read_text())
        self.assertEqual(tree.settings(environment=False)["tree_root"], stored["tree_root"])   # the stored setting
        self.assertEqual((stored["tree_root"], stored["module_root"]), ("CascadeMemory", "."))
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            with unittest.mock.patch.object(tree, "REPO", repo):
                self.assertEqual(tree._data_dir({"data": ".work/consolidation"}), (repo / ".work/consolidation").resolve())
                (repo / ".work/ce36").mkdir(parents=True)
                self.assertEqual(tree._data_dir({"data": ".work/consolidation"}), (repo / ".work/ce36").resolve())
                (repo / ".work/consolidation").mkdir()
                self.assertEqual(tree._data_dir({"data": ".work/consolidation"}), (repo / ".work/consolidation").resolve())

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
        for rel in ["F/Base.lean", "T/A.lean", "T/B.lean", "T/N.lean", "T/A2.lean", "T/B2.lean", "T/E.lean", "T/W.lean"]:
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
        whole = "".join(p.read_text() for p in self.index.iterdir())
        self.assertNotIn("B2.quad", whole)
        self.assertNotIn("T/B2.lean", whole)
        self.assertIn("A2.quad", whole)

    def test_check_passes_then_refuses_an_edit_and_a_changed_dump(self):
        code, brief = run(index, ["check", "--index", str(self.index), "--data", str(self.data)])
        self.assertEqual(code, 0, brief)
        target = self.index / "units.json"
        saved = target.read_text()
        try:
            target.write_text(saved + " ")
            code, brief = run(index, ["check", "--index", str(self.index), "--index-only"])
            self.assertEqual(code, 1)
            self.assertIn("units.json", " ".join(brief["problems"]))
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

    def test_an_absent_name_is_not_called_new(self):
        code, got = self.ask("name", "Nothing.here")
        self.assertEqual(got["not_searched"]["unpublished_units_left_out"], 1)
        self.assertIn("says nothing about whether the mathematics", got["not_searched"]["meaning"])

    def test_name_gives_copies_families_and_the_note(self):
        code, got = self.ask("name", "A.double")
        self.assertEqual(code, 0)
        self.assertIn("not_indexed", got["index"])
        row = got["declarations"][0]
        self.assertEqual({c["name"] for c in row["copies"]}, {"F.double", "B.double"})
        fam = [f for f in row["families"] if f["class"] == "definitional_copy"][0]
        self.assertEqual(fam["survivor"]["name"], "F.double")
        self.assertEqual(fam["standing"]["status"], "not consolidated")
        # a family with a member in the tree: the answer says what to run after a change
        self.assertIn("consolidate.py plan " + tree.TREE_PREFIX + "T/", got["after_a_change"])
        self.assertIn("EXISTING_MATHEMATICS.md#changing-mathematics-is-separate", got["after_a_change"])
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
        # a lead, kept apart from the copies: the same once the abbreviations of both sides are written out
        dial = by["Fresh.everyDial"]
        self.assertEqual({m["name"] for m in dial["same_after_unfolding"]}, {"W.allOn", "W.onAll"})
        self.assertEqual(dial["already_exists_as"] + dial.get("loose_copies", []), [])
        self.assertNotIn("same_after_unfolding", by["Fresh.twice"])
        self.assertEqual(got["totals"]["same_after_unfolding_only"], 1)
        self.assertTrue(any(f["class"] == "definitional_copy" for f in by["Fresh.twice"]["families_of_those"]))
        # the Lab shows the end of the output: the totals are said again there, then what to run after a change
        self.assertEqual(list(got)[-3:], ["totals", "reuse", "after_a_change"])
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
        self.assertEqual(list(got)[-3:], ["totals", "reuse", "after_a_change"])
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
