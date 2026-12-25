#!/usr/bin/env python3
"""Controls for selection, source refusal, dependency handling and compiler failure (no Lean).
"""
import importlib.util
import contextlib
import hashlib
import os
import io
import json
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).resolve().parents[1] / "research-lean.py"
spec = importlib.util.spec_from_file_location("research_lean", SCRIPT)
r = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r)


def fixture_versions(adopted):
    def foundation(tag, files):
        h = lambda x: hashlib.sha256(f"{tag}-{x}".encode()).hexdigest()  # noqa: E731
        return {"archive": f"{tag}.zip", "archive_sha256": h("archive"), "native_manifest_sha256": h("manifest"),
                "native_files": files, "runtime": {"lock": f"locks/{tag}.json", "lock_sha256": h("lock"),
                                                   "build_key": h("build"), "release": {"repository": "x/y", "tag": tag},
                                                   "bundle_json_sha256": h("bundle")}}
    # The one pointer: cascade.active_release; its release names the foundation in force.
    return {"schema": "CASCADE-ENV-VERSIONS-2",
            "cascade": {"active_release": "r", "releases": {"r": {"source": adopted, "builds": []}}, "builds": {}},
            "foundations": {"N": foundation("N", 374), "N-r2": foundation("N-r2", 372)},
            "runtime": {"lean_version": "4.35.0", "lean_commit": "lean", "mathlib_rev": "m",
                        "minimal_kinds": ["closure"], "full_kinds": ["mathlib-cache"]}}


class ResearchCheck(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name)
        self.call("init", "-q")
        self.call("config", "user.name", "Test")
        self.call("config", "user.email", "test@example.invalid")
        self.write("VERSIONS.json", json.dumps(fixture_versions("N-r2")))
        self.root = "Trial/"
        self.write(self.root + "Helper.lean", "import Cascade.Reference\ntheorem helper : True := True.intro\n")
        self.write(self.root + "Main.lean", "import Helper\ntheorem result : True := helper\n")
        self.write("README.md", "Original documentation.\n")
        self.call("add", ".")
        self.call("commit", "-qm", "fixture")
        self.base = self.call("rev-parse", "HEAD").strip()

    def call(self, *args):
        return subprocess.check_output(["git", "-C", str(self.repo), *args], text=True)

    def write(self, path, text):
        p = self.repo / path
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
        return p

    def test_only_named_files_of_the_checkout_are_checked(self):
        p = r.plan(self.repo, [self.root + "Main.lean"])
        self.assertEqual((p["targets"], p["foundation"]), ([self.root + "Main.lean"], "N-r2"))
        for bad in ([], ["/etc/x.lean"], ["../x.lean"], [self.root + "Missing.lean"], ["README.md"]):
            with self.subTest(bad=bad), self.assertRaises(r.Refused):
                r.plan(self.repo, bad)

    def test_importers_of_a_changed_file_are_affected(self):
        files = {self.root + "Helper.lean", self.root + "Main.lean"}
        g = r.graph(self.repo, files, lambda p: (self.repo / p).read_text())
        self.assertEqual(r.affected([g], {self.root + "Helper.lean"}), files)
        self.assertEqual(r.affected([g], {self.root + "Main.lean"}), {self.root + "Main.lean"})

    def test_the_foundation_is_the_registered_one_unless_named(self):
        f = [self.root + "Helper.lean"]
        with patch.dict(os.environ, {"CASCADE_FOUNDATION": "N"}):
            self.assertEqual(r.plan(self.repo, f)["foundation"], "N-r2")
            self.assertEqual(r.plan(self.repo, f, foundation="N")["foundation"], "N")
        self.write("VERSIONS.json", json.dumps(fixture_versions("N")))      # an adoption: one edit
        self.assertEqual(r.plan(self.repo, f)["foundation"], "N")
        self.assertNotEqual(r.selected_source(self.repo, "N")["cache_key"],
                            r.selected_source(self.repo, "N-r2")["cache_key"])

    def test_an_unregistered_foundation_is_refused_and_the_full_profile_has_its_own_cache(self):
        with self.assertRaisesRegex(r.Refused, "unknown foundation"):
            r.selected_source(self.repo, "N-r3")
        self.assertNotEqual(r.selected_source(self.repo, "N-r2", full=True)["cache_key"],
                            r.selected_source(self.repo, "N-r2")["cache_key"])

    def test_comment_imports_are_ignored(self):
        text = '/- import Wrong\n /- import AlsoWrong -/ -/\n-- import Wrong\npublic import Foo.Bar Helper\n'
        self.assertEqual(r.import_names(text), ["Foo.Bar", "Helper"])

    def test_local_dependencies_compile_first(self):
        calls = []
        def compiler(argv, **kw):
            if Path(argv[-1]).name == "_ResearchAdmissionAudit.lean":
                return self.audit_result()
            calls.append(Path(argv[-1]).read_text())
            return SimpleNamespace(returncode=0, stdout="", stderr="")
        available = {self.root + "Helper.lean", self.root + "Main.lean"}
        with patch.object(r, "run", side_effect=compiler):
            rows = r.compile_target(self.repo, self.root + "Main.lean", available,
                                    self.repo, {"LEAN_PATH": "foundation"}, self.repo)
        self.assertEqual([x["path"] for x in rows], [self.root + "Helper.lean", self.root + "Main.lean"])
        self.assertIn("theorem helper", calls[0])

    def audit_result(self, axioms=(), code=0):
        info = json.dumps({"severity": "information", "data": "RESEARCH_AXIOMS:" +
                           json.dumps({"module": "Fixture", "declarations": 1, "axioms": list(axioms)})})
        error = "\n" + json.dumps({"severity": "error", "data": "research proof admission (sorryAx)"}) if code else ""
        return SimpleNamespace(returncode=code, stdout=info + error, stderr="")

    def test_lint_warnings_pass_and_are_retained(self):
        warning = json.dumps({"severity": "warning", "data": "unused simp argument: I"})
        def compiler(argv, **kw):
            self.assertNotIn("-DwarningAsError=true", argv)
            self.assertIn("--error=hasSorry", argv)
            if Path(argv[-1]).name == "_ResearchAdmissionAudit.lean":
                return self.audit_result(["propext", "ResearchAssumption"])
            return SimpleNamespace(returncode=0, stdout=warning, stderr="")
        with patch.object(r, "run", side_effect=compiler):
            rows = r.compile_target(self.repo, self.root + "Helper.lean", {self.root + "Helper.lean"},
                                    self.repo, {"LEAN_PATH": "foundation"}, self.repo)
        self.assertTrue(rows[0]["ok"])
        self.assertEqual(len(rows[0]["warnings"]), 1)
        self.assertIn("ResearchAssumption", rows[0]["axioms"]["axioms"])

    def test_suppressed_sorry_is_rejected_by_axiom_audit(self):
        def compiler(argv, **kw):
            return self.audit_result(["sorryAx"], code=1) if Path(argv[-1]).name == "_ResearchAdmissionAudit.lean" \
                else SimpleNamespace(returncode=0, stdout="", stderr="")
        rows = []
        with patch.object(r, "run", side_effect=compiler):
            with self.assertRaisesRegex(r.Refused, "admission audit failed"):
                r.compile_target(self.repo, self.root + "Helper.lean", {self.root + "Helper.lean"},
                                 self.repo, {"LEAN_PATH": "foundation"}, self.repo, rows)
        self.assertEqual(rows[0]["axioms"]["axioms"], ["sorryAx"])
        self.assertFalse(rows[0]["ok"])
        self.assertTrue(rows[0]["errors"])

    def test_failed_proof_is_not_success(self):
        failure = SimpleNamespace(returncode=1, stdout="error: type mismatch", stderr="")
        with patch.object(r, "run", return_value=failure):
            with self.assertRaisesRegex(r.Refused, "Research Lean failed"):
                r.compile_target(self.repo, self.root + "Helper.lean", {self.root + "Helper.lean"},
                                 self.repo, {"LEAN_PATH": "foundation"}, self.repo)

    def test_research_failure_preserves_only_reverified_foundation(self):
        for sound in (True, False):
            with self.subTest(sound=sound):
                output = self.repo / "failure.json"
                recheck = {"return_value": {"ok": True}} if sound else {"side_effect": r.Refused("source mismatch")}
                with patch.object(r, "prepare_foundation", return_value=(self.repo / "project", {}, {"kind": "fixture"})), \
                     patch.object(r, "compiler_control", return_value=[]), \
                     patch.object(r, "compile_target", side_effect=r.Refused("failed proof")), \
                     patch.object(r, "recheck_foundation", **recheck), contextlib.redirect_stdout(io.StringIO()):
                    code = r.main(["check", "--repo", str(self.repo), "--file", self.root + "Helper.lean",
                                   "--json-out", str(output)])
                report = json.loads(output.read_text())
                self.assertEqual(code, 1)
                self.assertFalse(report["ok"])
                self.assertEqual(report["verified_foundation"], sound)

    def test_partial_preparation_never_marks_cache_verified(self):
        output = self.repo / "partial.json"
        with patch.object(r, "prepare_foundation", side_effect=r.Refused("missing build")), \
             patch.object(r, "recheck_foundation", side_effect=AssertionError("no prepared foundation")), \
             contextlib.redirect_stdout(io.StringIO()):
            code = r.main(["check", "--repo", str(self.repo), "--file", self.root + "Helper.lean",
                           "--json-out", str(output)])
        self.assertEqual(code, 1)
        self.assertFalse(json.loads(output.read_text())["verified_foundation"])

    def test_source_mismatch_and_unlisted_file_refused(self):
        p = self.write("source/NATIVE/LEAN/A.lean", "example : True := True.intro\n")
        manifest = self.write("source/NATIVE_MANIFEST.sha256", r.digest(p) + "  LEAN/A.lean\n")
        source = {"native_manifest_sha256": r.digest(manifest), "native_files": 1}
        r.verify_source(self.repo / "source", source)
        p.write_text("example : False := True.intro\n")
        with self.assertRaisesRegex(r.Refused, "source mismatch"):
            r.verify_source(self.repo / "source", source)
        p.write_text("example : True := True.intro\n")
        self.write("source/NATIVE/LEAN/lakefile.lean", "-- override\n")
        with self.assertRaisesRegex(r.Refused, "Unlisted file"):
            r.verify_source(self.repo / "source", source)

    def test_whole_archive_is_verified_and_its_lean_is_what_stays(self):
        import zipfile
        files = {"LEAN/A.lean": "example : True := trivial\n", "BOOK/BookI.md": "MARKER-7f3a", "README.md": "MARKER-7f3a"}
        man = "".join(f"{hashlib.sha256(t.encode()).hexdigest()}  ./{n}\n" for n, t in files.items())
        source = {"native_manifest_sha256": hashlib.sha256(man.encode()).hexdigest(), "native_files": 3}

        def archive(name, inside):
            with zipfile.ZipFile(self.repo / name, "w") as z:
                z.writestr("NATIVE_MANIFEST.sha256", man)
                for n, t in inside.items():
                    z.writestr("NATIVE/" + n, t)
            return self.repo / name
        spec = importlib.util.spec_from_file_location("kit", Path(__file__).resolve().parents[2] / "CascadeRuntime/runtime/cascade_runtime.py")
        kit = importlib.util.module_from_spec(spec); spec.loader.exec_module(kit)
        good, root = archive("good.zip", files), self.repo / "work/root"

        def kept():
            return sorted(p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file())

        def kit_reads():
            """The kit's own byte check of the same tree: it goes on to the package pins only when that passes."""
            with patch.object(kit, "LOCK", {"n": {"manifest_sha256": source["native_manifest_sha256"], "files": 3}, "packages": []}):
                kit.check_project(root / "NATIVE/LEAN")
        r.extract_source(good, root, source)
        self.assertEqual(kept(), ["NATIVE/LEAN/A.lean", "NATIVE_MANIFEST.sha256"])
        with self.assertRaisesRegex(FileNotFoundError, "lake-manifest"):
            kit_reads()
        (root / "NATIVE/BOOK").mkdir(); (root / "NATIVE/BOOK/BookI.md").write_text(files["BOOK/BookI.md"])
        with self.assertRaisesRegex(kit.Refused, "differs from its manifest"):
            kit_reads()                                             # neither whole nor the Lean alone
        r.extract_source(good, root, source)                        # a tree an earlier version left there
        self.assertEqual(kept(), ["NATIVE/LEAN/A.lean", "NATIVE_MANIFEST.sha256"])
        (root / "NATIVE/LEAN/A.lean").write_text("changed")
        with self.assertRaisesRegex(r.Refused, "source mismatch"):
            r.extract_source(good, root, source)
        with self.assertRaisesRegex(kit.Refused, "differs from its manifest"):
            kit_reads()
        with self.assertRaisesRegex(r.Refused, "BookI"):            # what is not kept is verified all the same
            r.extract_source(archive("bad.zip", files | {"BOOK/BookI.md": "other"}), self.repo / "work/other", source)

    def test_archive_mismatch_stops_before_runtime(self):
        self.write("bad.zip", "wrong archive")
        source = {"archive": "bad.zip", "archive_sha256": "not-the-digest"}
        with self.assertRaisesRegex(r.Refused, "archive digest"):
            r.prepare_foundation(self.repo, source, self.repo / "cache")


if __name__ == "__main__":
    unittest.main()
