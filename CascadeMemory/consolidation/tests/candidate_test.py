"""Test the candidate-foundation route (candidate.py, tree.lean_env's `server-candidate`) on synthetic projects,
without a Lean installation or a Lab job."""
import hashlib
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
import candidate

LAKEFILE = '''name = "cascade"
defaultTargets = ["Books", "Cascade", "Audit", "cascade"]

[[lean_lib]]
name = "Books"
roots = ["BookI"]
globs = ["BookI", "BookI.+"]

[[lean_lib]]
name = "Cascade"
globs = ["Cascade.+", "Form.*"]

[[lean_lib]]
name = "Audit"

[[lean_exe]]
name = "cascade"
root = "Main"
'''
SOURCES = {"lean-toolchain": "test toolchain\n", "lake-manifest.json": '{"packages": []}\n', "lakefile.toml": LAKEFILE,
           "BookI.lean": "import Cascade.Core\n", "BookI/Families.lean": "import BookI\n",
           "Cascade/Core.lean": "def core := 1\n", "Form.lean": "import Form.Check\n",
           "Form/Check.lean": "import Cascade.Core\n", "Audit.lean": "import BookI\nimport Form\n",
           "Main.lean": "import BookI\n", "tests/Control.lean": "bad on purpose\n", "scripts/check.py": "pass\n"}


class CandidateTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = pathlib.Path(temp.name).resolve()
        self.repo = self.work / "checkout"                   # the research workspace's checkout
        self.repo.mkdir()
        versions = {"cascade": {"active_release": "test", "releases": {"test": {"ordinary_build": "ordinary"}}}}
        (self.repo / "VERSIONS.json").write_text(json.dumps(versions))
        self.base = self.work / "foundation"                 # the workspace's adopted build
        (self.base / ".lake/build/lib/lean").mkdir(parents=True)
        (self.base / ".lake/build/lib/lean/Adopted.olean").write_text("adopted")
        (self.base / ".lake/packages/mathlib/.lake/build/lib/lean").mkdir(parents=True)
        for name in ("lean-toolchain", "lake-manifest.json"):
            (self.base / name).write_text(SOURCES[name])
        self.cascade = self.work / "Cascade"                 # a checkout of Cascade holding the candidate commit
        for rel, text in SOURCES.items():
            path = self.cascade / "NATIVE/LEAN" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        (self.cascade / "README.md").write_text("not part of the Lean project\n")
        self.git("init", "-q")
        self.git("config", "user.email", "ce36@example.test")
        self.git("config", "user.name", "CE-36")
        self.git("add", "-A")
        self.git("commit", "-qm", "candidate")
        self.commit = self.git("rev-parse", "HEAD")
        self.cand = self.repo / ".work/candidate" / self.commit[:12]
        self.base_build = "ordinary-" + "b" * 16
        original_resolve = pathlib.Path.resolve

        def resolve(path, *args, **kwargs):
            return self.base if str(path) == "/lab/foundation" else original_resolve(path, *args, **kwargs)

        server = {"CASCADE_WORK": "/work", "CASCADE_FOUNDATION": "/lab/foundation", "CASCADE_BUILD_ID": self.base_build}
        for p in (patch.dict(os.environ, server, clear=True), patch.object(tree, "REPO", self.repo),
                  patch.object(pathlib.Path, "resolve", resolve),
                  patch.object(tree.shutil, "which", return_value="/lean/bin/lean"),
                  patch.object(tree.subprocess, "check_output", side_effect=self.toolchain),
                  patch.object(tree, "checkout_id", return_value=None)):
            p.start()
            self.addCleanup(p.stop)

    def git(self, *args):
        return subprocess.run(["git", "-C", str(self.cascade), *args], check=True, capture_output=True,
                              text=True).stdout.strip()             # check_output is the patched toolchain

    def toolchain(self, argv, **kwargs):
        return str(self.work) if "--print-prefix" in argv else "Lean test"

    def fake_compile(self, args, **kwargs):
        out = pathlib.Path(args[args.index("-o") + 1])
        src = pathlib.Path(kwargs["cwd"]) / args[-1]
        if "bad" in src.read_text():
            return subprocess.CompletedProcess(args, 1, "", "error")
        out.write_bytes(src.read_bytes())
        return subprocess.CompletedProcess(args, 0, "", "")

    def run_tool(self, *argv):
        with patch("builtins.print") as said:
            code = candidate.main([argv[0], "--commit", self.commit, *argv[1:]])
        return code, [json.loads(c.args[0]) for c in said.call_args_list if str(c.args[0]).startswith("{")]

    def stage(self, digest=None):
        packed, _ = self.run_tool("pack", "--cascade", str(self.cascade), "--out", str(self.cand / "upload"))
        manifest = json.loads((self.cand / "upload/MANIFEST.json").read_text())
        self.run_tool("stage", "--tree-sha256", digest or manifest["lean_tree_sha256"])
        return manifest

    def build(self):
        with patch.object(tree.subprocess, "run", side_effect=self.fake_compile) as compiled:
            code, said = self.run_tool("build", "-j", "1")
        return code, said[-1], sorted((c.kwargs["cwd"] / c.args[0][-1]).relative_to(self.cand / "project").as_posix()
                                      for c in compiled.call_args_list)

    def use(self, expect=None, data=None):
        """lean_env as a tool started by `candidate.py run` sees it."""
        with (patch.dict(os.environ, {tree.CANDIDATE_ENV: str(self.cand)}),
              patch.object(tree, "DATA", data or self.cand / "data"),
              patch.object(tree, "INDEX", self.cand / "index"),
              patch.object(tree, "OUT", (data or self.cand / "data") / "build")):
            return tree.lean_env(expect)

    def test_source_digest_is_the_release_check_digest(self):
        project = self.cascade / "NATIVE/LEAN"
        (project / ".lake/packages/x").mkdir(parents=True)
        (project / ".lake/packages/x/Hidden.lean").write_text("never counted\n")
        rows = sorted(f"{hashlib.sha256((project / rel).read_bytes()).hexdigest()}  {rel}"
                      for rel in SOURCES if rel.endswith(".lean"))
        expected = hashlib.sha256("\n".join(rows).encode()).hexdigest()         # gateway release.lean_tree_digest
        self.assertEqual(tree.lean_tree_digest(project), (expected, 8))
        manifest, parts = candidate.pack(self.cascade, self.commit)
        self.assertEqual((manifest["lean_tree_sha256"], manifest["lean_files"]), (expected, 8))
        with self.assertRaisesRegex(SystemExit, "not a commit"):
            candidate.pack(self.cascade, "0" * 40)

    def test_stage_refuses_other_sources(self):
        with self.assertRaisesRegex(SystemExit, "no uploaded archive"):
            self.run_tool("stage", "--tree-sha256", "0" * 64)
        with self.assertRaisesRegex(SystemExit, "not 0000.*nothing was staged"):
            self.stage("0" * 64)
        part = self.cand / "upload/part-00.b64"
        kept = part.read_text()
        part.write_text(kept[:-8] + "AAAAAAAA")
        with self.assertRaisesRegex(SystemExit, "not the ones its manifest lists"):
            self.run_tool("stage", "--tree-sha256", "0" * 64)
        part.write_text(kept)
        self.assertFalse((self.cand / "project").exists())
        manifest = self.stage()
        self.assertEqual(tree.lean_tree_digest(self.cand / "project")[0], manifest["lean_tree_sha256"])
        self.assertFalse((self.cand / "project/README.md").exists())
        (self.repo / "note.lean").write_text("a research file, not a foundation source\n")
        self.assertEqual((self.cand / "project/W/note.lean").read_text(), (self.repo / "note.lean").read_text())
        self.assertEqual(tree.lean_tree_digest(self.cand / "project")[0], manifest["lean_tree_sha256"])
        self.assertNotIn("W/note.lean", tree.files(self.cand / "project"))
        self.assertEqual(self.run_tool("stage", "--tree-sha256", manifest["lean_tree_sha256"])[1][-1]["already"], True)
        (self.cand / "project/Cascade/Core.lean").write_text("def core := 2\n")
        with self.assertRaisesRegex(SystemExit, "already holds other sources"):
            self.run_tool("stage", "--tree-sha256", manifest["lean_tree_sha256"])
        with self.assertRaisesRegex(SystemExit, "not the ones staged"):
            self.build()

    def test_libraries_come_from_the_lakefile(self):
        self.stage()
        libraries, skipped, prefixes = candidate.library_prefixes(self.cand / "project")
        self.assertEqual((libraries, skipped), (["Books", "Cascade", "Audit"], ["cascade"]))
        self.assertEqual(prefixes, ["BookI.lean", "BookI/", "Cascade/", "Form.lean", "Form/", "Audit.lean"])
        self.assertEqual(candidate.library_prefixes(self.cand / "project", ["Audit"])[1], ["Audit", "cascade"])

    def test_build_and_explicit_pinned_use(self):
        manifest = self.stage()
        with self.assertRaisesRegex(SystemExit, "no completed candidate"):
            self.use("candidate-anything")
        code, said, compiled = self.build()
        self.assertEqual(code, 0)
        self.assertEqual(compiled, ["Audit.lean", "BookI.lean", "BookI/Families.lean", "Cascade/Core.lean",
                                    "Form.lean", "Form/Check.lean"])           # no executable, no test file
        build_id = said["build_id"]
        self.assertRegex(build_id, rf"^candidate-{self.commit[:12]}-[0-9a-f]{{16}}$")
        self.assertEqual((said["kind"], said["not_built"], said["base_build"]),
                         ("server-candidate", ["cascade"], self.base_build))
        again = self.build()                                                   # checked and reported, not recompiled
        self.assertEqual((again[1]["already"], again[1]["build_id"], again[2]), (True, build_id, []))
        self.assertEqual(self.run_tool("id")[1][-1]["build_id"], build_id)
        self.assertEqual(tree.selected_build(), self.base_build)
        with patch.dict(os.environ, {tree.CANDIDATE_ENV: str(self.cand)}):
            self.assertEqual(tree.selected_build(), build_id)

        # never by default: the workspace's ordinary build is what an unnamed call gets
        self.assertEqual(tree.lean_env()[2]["kind"], "server-ordinary")
        with self.assertRaisesRegex(SystemExit, "pass --expect-build with its build ID"):
            self.use()
        with self.assertRaisesRegex(SystemExit, "expected foundation build"):
            self.use(self.base_build)
        env, paths, identity, project = self.use(build_id)
        self.assertEqual((identity["kind"], identity["build_id"]), ("server-candidate", build_id))
        self.assertEqual(identity["candidate"], {"commit": self.commit, "base_build": self.base_build,
                                                 "lean_tree_sha256": manifest["lean_tree_sha256"],
                                                 "artifacts": identity["candidate"]["artifacts"]})
        self.assertEqual(project, self.cand / "project")
        self.assertEqual(paths, [str(self.cand / "project/.lake/build/lib/lean"),
                                 str(self.base / ".lake/packages/mathlib/.lake/build/lib/lean")])
        self.assertNotIn(str(self.base / ".lake/build/lib/lean"), paths)        # the adopted Cascade is not on the path

        # results under a candidate never go to the ordinary scratch directory or the committed index
        with self.assertRaisesRegex(SystemExit, "need their own directory"):
            self.use(build_id, data=self.repo / ".work/consolidation")
        with (patch.dict(os.environ, {tree.CANDIDATE_ENV: str(self.cand)}),
              patch.object(tree, "DATA", self.cand / "data"), patch.object(tree, "OUT", self.cand / "data/build"),
              patch.object(tree, "INDEX", self.repo / "CascadeMemory/consolidation/index")):
            with self.assertRaisesRegex(SystemExit, "need their own directory"):
                tree.lean_env(build_id)
            with patch.object(tree, "INDEX", self.cand / "index"):
                root = self.work / "Successor"
                root.mkdir()
                (root / "A.lean").write_text("def a := 1\n")
                with self.assertRaisesRegex(SystemExit, "need their own directory"):
                    tree.build(root, self.repo / ".work/ce36/build", expect_build=build_id)
        with patch.dict(os.environ, {tree.CANDIDATE_ENV: str(self.cand)}):
            cfg = tree.settings()
            self.assertEqual((cfg["data"], cfg["index"]), (str(self.cand / "data"), str(self.cand / "index")))
        self.assertEqual(tree.settings()["data"], ".work/consolidation")

        # refused unless everything matches
        olean = self.cand / "project/.lake/build/lib/lean/Cascade/Core.olean"
        kept = olean.read_bytes()
        olean.write_bytes(b"another compilation")
        with self.assertRaisesRegex(SystemExit, "artifacts differ"):
            self.use(build_id)
        olean.write_bytes(kept)
        self.assertEqual(self.use(build_id)[2]["build_id"], build_id)
        source = self.cand / "project/Cascade/Core.lean"
        source.write_text("def core := 2\n")
        with self.assertRaisesRegex(SystemExit, "lean_tree_sha256 differ"):
            self.use(build_id)
        source.write_text(SOURCES["Cascade/Core.lean"])
        with patch.dict(os.environ, {"CASCADE_BUILD_ID": "ordinary-" + "c" * 16}):
            with self.assertRaisesRegex(SystemExit, "base_build differ"):
                self.use(build_id)
        (self.base / "lake-manifest.json").write_text('{"packages": ["another mathlib"]}\n')
        with self.assertRaisesRegex(SystemExit, "lake-manifest.json is not this workspace's"):
            self.use(build_id)
        with self.assertRaisesRegex(SystemExit, "cannot be built in this workspace"):
            self.build()
        (self.base / "lake-manifest.json").write_text(SOURCES["lake-manifest.json"])
        receipt = json.loads((self.cand / "CANDIDATE.json").read_text())
        (self.cand / "CANDIDATE.json").write_text(json.dumps({**receipt, "commit": "f" * 40}))
        with self.assertRaisesRegex(SystemExit, "build_id differ"):
            self.use(build_id)

    def test_a_failed_module_leaves_no_usable_candidate(self):
        (self.cascade / "NATIVE/LEAN/Form/Check.lean").write_text("import Cascade.Core\nbad\n")
        self.git("commit", "-qam", "broken candidate")
        self.commit = self.git("rev-parse", "HEAD")
        self.cand = self.repo / ".work/candidate" / self.commit[:12]
        self.stage()
        code, said, _ = self.build()
        self.assertEqual((code, said["state"]), (1, "failed"))
        self.assertEqual(sorted(said["failed"]), ["Audit.lean", "Form.lean", "Form/Check.lean"])
        self.assertEqual(json.loads((self.cand / "CANDIDATE.json").read_text())["state"], "failed")
        with self.assertRaisesRegex(SystemExit, "no completed candidate foundation build"):
            self.use("candidate-anything")

    def test_only_a_server_workspace_uses_a_candidate(self):
        with patch.dict(os.environ, {tree.CANDIDATE_ENV: str(self.cand), "CASCADE_CONSOLIDATION_PORTABLE": "1",
                                     "CASCADE_FOUNDATION": str(self.base)}, clear=True):
            with self.assertRaisesRegex(SystemExit, "Lab research workspace"):
                tree.lean_env("candidate-anything")

    def test_prepare_asks_again_until_the_build_answers(self):
        """The local driver against a Lab that stores files, runs the staged tool, cuts one request and reports a
        build still running once."""
        stored, events = {}, ["cut", "in use"]

        def lab(tool, body, timeout=330):
            self.assertEqual((body["workspace"], body["commission"], body["participant_id"]), ("ws", "CE-00", "e"))
            if tool == "file_write":
                path = self.repo / body["path"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(body["content"])
                stored[body["path"]] = True
                return {"sha256": hashlib.sha256(body["content"].encode()).hexdigest()}
            self.assertEqual((tool, body["script"]), ("python", candidate.TOOL))
            if body["args"][0] == "build" and events:
                if events.pop(0) == "cut":
                    raise candidate.Cut("upstream request failed")
                return {"job": {"exit": 1}, "stdout": "", "stderr_tail": "the build directory is in use: /work/x\n"}
            with (patch.object(tree.subprocess, "run", side_effect=self.fake_compile),
                  patch("builtins.print") as said):
                code = candidate.main(body["args"])
            return {"job": {"exit": code or 0}, "stdout": "\n".join(str(c.args[0]) for c in said.call_args_list),
                    "stderr_tail": ""}

        argv = ["prepare", "--commit", self.commit, "--cascade", str(self.cascade), "--workspace", "ws",
                "--commission", "CE-00", "--participant-id", "e"]
        with (patch.object(candidate, "lab", side_effect=lab), patch.object(candidate.time, "sleep") as slept,
              patch("builtins.print") as said):
            code = candidate.main(argv)
        self.assertEqual([c.args[0] for c in slept.call_args_list], [20, 30])
        done = json.loads(said.call_args_list[-1].args[0])
        self.assertEqual((code, events, done["kind"]), (0, [], "server-candidate"))
        self.assertEqual(done["build_id"], self.use(done["build_id"])[2]["build_id"])
        self.assertEqual(done["run"][-1], done["build_id"])
        self.assertEqual(sorted(stored), sorted(f".work/candidate/{self.commit[:12]}/upload/{n}"
                                                for n in ("MANIFEST.json", "part-00.b64")))

    def test_run_names_the_candidate_for_one_command(self):
        with patch.object(candidate.subprocess, "call", return_value=0) as call:
            self.run_tool("run", "--", "tree.py", "status")
        argv, env = call.call_args.args[0], call.call_args.kwargs["env"]
        self.assertEqual(argv[-2:], [str(candidate.HERE / "tree.py"), "status"])
        self.assertEqual(env[tree.CANDIDATE_ENV], str(self.cand))
        self.assertNotIn(tree.CANDIDATE_ENV, os.environ)
        for bad in (["--", "../tree.py"], ["--", "nothing_here.py"], []):
            with self.assertRaisesRegex(SystemExit, "a consolidation tool beside this file"):
                self.run_tool("run", *bad)


if __name__ == "__main__":
    unittest.main()
