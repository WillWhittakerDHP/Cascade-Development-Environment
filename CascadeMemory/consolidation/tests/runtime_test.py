"""Test CE-36 input and cache receipts without a Lean installation or a Lab job."""
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import tree


class RuntimeTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = pathlib.Path(temp.name)
        self.root = self.work / "Successor"
        self.root.mkdir()
        self.out = self.work / "build"
        self.foundation = {"build_id": "ordinary-" + "a" * 16, "kind": "server-ordinary", "lean": "test"}
        self.env = {}

    def fake_compile(self, args, **kwargs):
        out = pathlib.Path(args[args.index("-o") + 1])
        src = pathlib.Path(kwargs["cwd"]) / args[-1]
        if "bad" in src.read_text():
            return subprocess.CompletedProcess(args, 1, "", f"error: {self.out}/D.olean, {self.work}/lib")
        out.write_bytes(src.read_bytes())
        if "-i" in args:                      # the reference data a compiled row leaves beside its .olean
            pathlib.Path(args[args.index("-i") + 1]).write_text("{}")
        return subprocess.CompletedProcess(args, 0, "", "")

    def build(self, only=(), dependents=False):
        with (patch.object(tree, "lean_env", return_value=(self.env, [], self.foundation, self.work)),
              patch.object(tree, "checkout_id", return_value="checkout"),
              patch.object(tree.subprocess, "run", side_effect=self.fake_compile) as compile):
            tree.build(self.root, self.out, jobs=1, only=only, dependents=dependents, quiet=True)
        return [pathlib.Path(c.args[0][-1]).name for c in compile.call_args_list]

    def test_no_ambient_fallback(self):
        with patch.dict(os.environ, {"CASCADE_FOUNDATION": str(self.work)}, clear=True):
            with self.assertRaisesRegex(SystemExit, "Lab python_script"):
                tree.lean_env()

    def test_server_build_kind_and_explicit_pin(self):
        project = self.work / "foundation"
        (project / ".lake/build/lib/lean").mkdir(parents=True)
        (project / "lean-toolchain").write_text("test toolchain")
        (project / "lake-manifest.json").write_text("{}")
        versions = {"cascade": {"active_release": "test", "releases": {"test": {"ordinary_build": "ordinary"}}}}
        (self.work / "VERSIONS.json").write_text(json.dumps(versions))
        original_resolve = pathlib.Path.resolve

        def resolve(path, *args, **kwargs):
            return project if str(path) == "/lab/foundation" else original_resolve(path, *args, **kwargs)

        build_id = "ordinary-" + "b" * 16
        env = {"CASCADE_WORK": "/work", "CASCADE_FOUNDATION": "/lab/foundation", "CASCADE_BUILD_ID": build_id}
        with (patch.dict(os.environ, env, clear=True),
              patch.object(tree, "REPO", self.work),
              patch.object(pathlib.Path, "resolve", resolve),
              patch.object(tree.shutil, "which", return_value="/lean/bin/lean"),
              patch.object(tree.subprocess, "check_output", side_effect=[str(self.work), "Lean test"] * 3)):
            self.assertEqual(tree.lean_env()[2]["kind"], "server-ordinary")
            with self.assertRaisesRegex(SystemExit, "expected foundation build"):
                tree.lean_env(expect_build="different")
            alt = "alternate-" + "b" * 16
            os.environ["CASCADE_BUILD_ID"] = alt
            with self.assertRaisesRegex(SystemExit, "pass --expect-build"):
                tree.lean_env()
            self.assertEqual(tree.lean_env(expect_build=alt)[2]["kind"], "server-alternate")

    def test_cache_uses_actual_build_and_source_dependencies(self):
        (self.root / "A.lean").write_text("def a := 1\n")
        (self.root / "B.lean").write_text("import A\ndef b := a\n")
        (self.root / "C.lean").write_text("def c := 2\n")
        self.assertCountEqual(self.build(), ["A.lean", "B.lean", "C.lean"])
        self.assertEqual(self.build(), [])
        (self.root / "A.lean").write_text("def a := 3\n")
        with self.assertRaisesRegex(SystemExit, "stale"):
            tree.checked_build(root=self.root, out=self.out)
        self.assertEqual(self.build(only=["A"], dependents=True), ["A.lean", "B.lean"])
        receipt, rows = tree.checked_build(root=self.root, out=self.out, foundation=self.foundation)
        self.assertEqual(receipt["selected"], ["A.lean", "B.lean"])
        self.assertTrue(all(row["ok"] for row in rows.values()))
        self.foundation = {**self.foundation, "build_id": "ordinary-" + "c" * 16}
        with self.assertRaisesRegex(SystemExit, "stale"):
            tree.checked_build(root=self.root, out=self.out, foundation=self.foundation)
        self.assertEqual(self.build(only=["A"]), ["A.lean"])
        _, rows = tree.checked_build(root=self.root, out=self.out, foundation=self.foundation)
        self.assertEqual(set(rows), {"A.lean"})
        self.assertFalse((self.out / "B.olean").exists())

    def test_cycles_block_consumers_and_failed_compiles_retry(self):
        (self.root / "A.lean").write_text("import B\n")
        (self.root / "B.lean").write_text("import A\n")
        (self.root / "C.lean").write_text("import B\n")
        (self.root / "D.lean").write_text("bad\n")
        self.assertEqual(self.build(), ["D.lean"])
        self.assertEqual(self.build(), ["D.lean"])
        _, rows = tree.checked_build(root=self.root, out=self.out)
        self.assertEqual([rows[f"{n}.lean"]["state"] for n in "ABCD"], ["cycle", "cycle", "blocked", "failed"])

    def test_two_checkouts_of_one_source_leave_the_same_records(self):
        """The receipt of a build says nothing of where the checkout is or how long it took (CE-40)."""
        receipts, home = [], self.work
        for name in ("one", "a-longer/two"):
            self.work = home / name
            self.root, self.out = self.work / "Successor", self.work / "build"
            self.root.mkdir(parents=True)
            (self.root / "A.lean").write_text("def a := 1\n")
            (self.root / "D.lean").write_text("bad\n")
            self.build()
            rows = json.loads((self.out / "STATUS.json").read_text())
            for i, row in enumerate(rows.values()):
                row["secs"] = i + len(name)                                  # as if it had taken another time
            (self.out / "STATUS.json").write_text(json.dumps(rows))
            receipts.append(tree.checked_build(root=self.root, out=self.out)[0])
            self.assertEqual(rows["D.lean"]["errors"][0]["data"], "error: <build>/D.olean, <foundation>/lib")
        self.assertEqual(*receipts)
        self.assertNotIn(str(home), json.dumps(receipts))
        rows["A.lean"]["warnings"] = 7                                       # what was found is still held to
        (self.out / "STATUS.json").write_text(json.dumps(rows))
        with self.assertRaisesRegex(SystemExit, "stale"):
            tree.checked_build(root=self.root, out=self.out)

    def test_a_directory_is_named_only_whole(self):
        said = tree.plain(f"in {tree.REPO}/X.lean, {tree.REPO}-old/X.lean, /b/c/d and /b/cd", ("/b", "<b>"), ("/b/c", "<c>"))
        self.assertEqual(said, f"in <repository>/X.lean, {tree.REPO}-old/X.lean, <c>/d and <b>/cd")


if __name__ == "__main__":
    unittest.main()
