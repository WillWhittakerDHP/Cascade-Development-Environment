"""check_tree.py on small made-up trees."""
import contextlib
import importlib.util
import io
import json
import pathlib
import subprocess
import tempfile
import unittest

spec = importlib.util.spec_from_file_location("check_tree", pathlib.Path(__file__).resolve().parents[1] / "check_tree.py")
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)

FILES = {"README.md": "see docs/", "run.py": "open('data/a.json')", "docs/one.md": "x", "data/a.json": "{}",
         "lib/A.lean": "", "lib/deep/B.lean": "", "lib/notes/README.md": "lib/ and deep"}


def entry(path, kind="engineering", readers=("README.md",), **more):
    return {"path": path, "class": kind, "readers": list(readers), **more}


BASE = [entry(".", readers=()), entry("docs/", "guidance"), entry("data/", "evidence", ["run.py"]),
        entry("lib/", "current mathematics", ["run.py"], suffixes=[".lean"]), entry("lib/notes/", "guidance", ["run.py"])]


class CheckTreeTest(unittest.TestCase):
    def ask(self, entries, named=None, **files):
        tree = {**FILES, "run.py": FILES["run.py"] + " lib notes", **{k: v for k, v in files.items()}}
        named = [p for p in tree if not p.endswith(C.CODE)] if named is None else named
        return C.problems({"schema": C.SCHEMA, "served": True, "named": named, "entries": entries}, sorted(tree), tree.__getitem__)

    def replaced(self, path, **change):
        return [dict(e, **change) if e["path"] == path else e for e in BASE]

    def test_a_registered_tree_passes(self):
        self.assertEqual(self.ask(BASE), [])

    def test_a_path_no_entry_covers(self):
        self.assertEqual(self.ask(BASE, **{"old/story.md": ""}), ["old/story.md: no entry covers it"])

    def test_the_nearest_entry_decides_and_a_wider_one_does_not_rescue(self):
        self.assertEqual(self.ask(BASE, **{"lib/deep/story.md": ""}),
                         ["lib/deep/story.md: no entry covers it (lib/ does not take it)"])
        only = self.replaced("docs/", files_only=True)
        self.assertEqual(self.ask(only, **{"docs/more/two.md": ""}),
                         ["docs/more/two.md: no entry covers it (docs/ does not take it)"])

    def test_a_text_or_an_archive_is_named_itself(self):
        named = [p for p in FILES if not p.endswith(C.CODE)]
        for name in ("docs/WHAT_WE_LEARNED.md", "data/notes.txt", "data/deep/NOTES", "docs/a.html", "data/a.zip", "docs/a.MD", "docs/a.rst",
                     "data/a.json.bak", "NOTES.org"):
            self.assertEqual(self.ask(BASE, named, **{name: "we first tried"}), [f"{name}: neither code nor data, and named nowhere"])
            self.assertEqual(self.ask(BASE, [*named, name], **{name: ""}), [])
        for name in ("data/two.yml", "data/two.jsonl", "data/two.toml", ".github/notes.yml"):
            self.assertIn(f"{name}: neither code nor data, and named nowhere", self.ask(BASE, named, **{name: "a: b"}))
        self.assertEqual(self.ask(BASE + [entry(".github/", readers=["run.py"])], named, **{".github/workflows/a.yml": "", "run.py": "data lib notes .github"}), [])
        self.assertEqual(self.ask(BASE, [*named, "docs/gone.md"]), ["docs/gone.md: named in the register, not tracked"])
        guide = {"GUIDANCE/reachable.json": '["GUIDANCE/a.md"]', "GUIDANCE/a.md": "", "run.py": "data lib notes GUIDANCE"}
        self.assertEqual(self.ask(BASE + [entry("GUIDANCE/", "guidance", ["run.py"])], [*named, "GUIDANCE/reachable.json"], **guide), [])

    def test_whatever_stands_among_the_guidance_is_named(self):
        named = [p for p in FILES if not p.endswith(C.CODE)]
        for name in ("docs/leads.json", "docs/notes.py", "docs/deep/a.sha256", "lib/notes/A.sh"):
            self.assertEqual(self.ask(BASE, named, **{name: "{}"}), [f"{name}: stands among the guidance, and named nowhere"])
            self.assertEqual(self.ask(BASE, [*named, name], **{name: "{}"}), [])

    def test_a_json_file_holds_data(self):
        named = [p for p in FILES if not p.endswith(C.CODE)]
        for text in ("we first tried this", '"we first tried this"', "", "{} and then this"):
            self.assertEqual(self.ask(BASE, named, **{"data/two.json": text}), ["data/two.json: not the data its ending says, and named nowhere"])
        self.assertEqual(self.ask(BASE, named, **{"data/two.json": "[1]"}), [])

    def test_one_file_can_be_an_entry(self):
        one = BASE + [entry("lib/guide.md", "guidance", ["run.py"])]
        self.assertEqual(self.ask(one, **{"lib/guide.md": "", "run.py": "data lib notes guide.md"}), [])
        self.assertIn("lib/other.md: no entry covers it (lib/ does not take it)",
                      self.ask(one, **{"lib/other.md": "", "lib/guide.md": "", "run.py": "data lib notes guide.md"}))

    def test_an_entry_with_no_reader(self):
        self.assertEqual(self.ask(self.replaced("data/", readers=[])), ["data/: no reader"])
        self.assertEqual(self.ask([{k: v for k, v in e.items() if e["path"] != "data/" or k != "readers"} for e in BASE]),
                         ["data/: no reader"])

    def test_a_reader_is_tracked_outside_and_names_the_directory(self):
        for reader, said in (("gone.py", "is not a tracked file"), ("docs/one.md", "does not name it"),
                             ("data/a.json", "stands inside it")):
            got = self.ask(self.replaced("data/", readers=[reader]))
            self.assertEqual(len(got), 1, got)
            self.assertIn(said, got[0])

    def test_a_class_the_live_tree_may_not_hold(self):
        for kind in ("historical research material", "mixed", "", None):
            got = self.ask(self.replaced("docs/", **{"class": kind}))
            self.assertEqual(len(got), 1, got)
            self.assertIn("is not allowed", got[0])

    def test_stale_repeated_and_malformed_entries(self):
        self.assertIn("covers no tracked path", " ".join(self.ask(BASE + [entry("gone/", readers=["run.py"])])))
        self.assertIn("registered twice", " ".join(self.ask(BASE + [entry("docs/")])))
        self.assertIn("covers no tracked path", " ".join(self.ask(BASE + [entry("docs")])))
        for path in ("", "/docs/", None):
            self.assertIn("must be", " ".join(self.ask(BASE + [entry(path)])))
        self.assertEqual(len(C.problems({"entries": []}, [], str)), 1)

    def test_a_register_that_does_not_say_served(self):
        tree = dict(FILES)
        got = C.problems({"schema": C.SCHEMA, "named": [], "entries": []}, sorted(tree), tree.__getitem__)
        self.assertIn("does not say `served`", got[0])

    def test_the_command_reads_what_git_tracks(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            (repo / "ci").mkdir()
            (repo / "ci/tree.json").write_text(json.dumps({"schema": C.SCHEMA, "served": True, "named": ["README.md"], "entries": [
                entry("."), entry("ci/", readers=["README.md"])]}))
            (repo / "README.md").write_text("ci/")
            (repo / "stray").mkdir()
            (repo / "stray/note.md").write_text("")
            git = lambda *a: subprocess.run(["git", "-C", tmp, *a], check=True, capture_output=True)  # noqa: E731
            git("init", "-q")
            git("add", "README.md", "ci")
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                self.assertEqual(C.main(["--repo", tmp, "--table"]), 0)          # untracked files are not judged
                git("add", "stray")
                self.assertEqual(C.main(["--repo", tmp]), 1)
            self.assertIn("REFUSED stray/note.md: no entry covers it", out.getvalue())


if __name__ == "__main__":
    unittest.main()
