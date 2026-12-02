#!/usr/bin/env python3
"""Controls for selection, source refusal, dependency handling and compiler failure.

No Lean download. The live research check separately runs a genuine valid/invalid Lean
proof control before compiling selected modules against the verified foundation.
"""
import importlib.util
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


class ResearchCheck(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name)
        self.call("init", "-q")
        self.call("config", "user.name", "Test")
        self.call("config", "user.email", "test@example.invalid")
        self.write("VERSIONS.json", json.dumps({
            "source": {"id": "N", "archive_sha256": "old", "native_manifest_sha256": "old-man", "archive": "old.zip"},
            "commission_sources": {"B3-A01": {"id": "N-r2", "archive_sha256": "new", "native_manifest_sha256": "new-man",
                                               "archive": "new.zip", "source_commit": "abc", "build_key": "new-key"}},
            "runtime": {"lean_commit": "lean", "bundle_json_sha256": "bundle", "n_build_key": "old-key"}}))
        self.root = "COMMISSIONS/B3-A03/trial/"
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

    def test_docs_do_not_provision_or_claim_proofs(self):
        self.write("README.md", "Changed documentation.\n")
        output = self.repo / "report.json"
        with patch.object(r, "prepare_foundation", side_effect=AssertionError("must not provision")):
            code = r.main(["check", "--repo", str(self.repo), "--base", self.base, "--json-out", str(output)])
        self.assertEqual(code, 0)
        report = json.loads(output.read_text())
        self.assertFalse(report["needs_check"])
        self.assertIn("skipped", report["research_verification"])

    def test_helper_change_selects_unchanged_importer(self):
        self.write(self.root + "Helper.lean", "import Cascade.Reference\ntheorem helper : True := by trivial\n")
        p = r.plan(self.repo, self.base)
        self.assertEqual(p["targets"], [self.root + "Helper.lean", self.root + "Main.lean"])

    def test_new_untracked_module_is_selected(self):
        p = self.root + "New.lean"
        self.write(p, "import Helper\n")
        self.assertIn(p, r.plan(self.repo, self.base)["targets"])

    def test_deleted_helper_still_selects_importer(self):
        (self.repo / (self.root + "Helper.lean")).unlink()
        p = r.plan(self.repo, self.base)
        self.assertEqual(p["targets"], [self.root + "Main.lean"])
        self.assertEqual(p["deleted"], [self.root + "Helper.lean"])

    def test_historical_probes_are_reported_not_blessed(self):
        p = "COMMISSIONS/B3-A01/repair/probes/Old_INVERTED.lean"
        self.write(p, "example : False := True.intro\n")
        plan = r.plan(self.repo, self.base)
        self.assertEqual(plan["historical_not_checked"], [p])
        self.assertFalse(plan["needs_check"])

    def test_historical_helper_change_selects_current_importer(self):
        helper = "COMMISSIONS/B3-A01/preparation/Helper.lean"
        self.write(helper, "theorem historicalHelper : True := True.intro\n")
        self.write(self.root + "Main.lean",
                   'import COMMISSIONS.«B3-A01».preparation.Helper\n'
                   'theorem result : True := historicalHelper\n')
        self.call("add", ".")
        self.call("commit", "-qm", "historical import")
        base = self.call("rev-parse", "HEAD").strip()
        self.write(helper, "theorem historicalHelper : False := True.intro\n")
        plan = r.plan(self.repo, base)
        self.assertEqual(plan["targets"], [self.root + "Main.lean"])
        self.assertTrue(plan["needs_check"])
        # It will be elaborated as Main's dependency, so do not label it unchecked.
        self.assertNotIn(helper, plan["historical_not_checked"])

    def test_unknown_foundation_is_not_silently_n_r2(self):
        p = "COMMISSIONS/Other/Example.lean"
        self.write(p, "import BookI\n")
        with self.assertRaisesRegex(r.Refused, "No automatic foundation"):
            r.plan(self.repo, self.base)
        self.assertIn(p, r.plan(self.repo, files=[p], foundation="N")["targets"])
        self.assertNotEqual(r.selected_source(self.repo, "N")["cache_key"],
                            r.selected_source(self.repo, "N-r2")["cache_key"])

    def test_comment_imports_are_ignored(self):
        text = '/- import Wrong\n /- import AlsoWrong -/ -/\n-- import Wrong\npublic import Foo.Bar Helper\n'
        self.assertEqual(r.import_names(text), ["Foo.Bar", "Helper"])

    def test_submitted_head_is_separate_from_integration_commit(self):
        with patch.dict(r.os.environ, {"RESEARCH_SUBMITTED_HEAD_SHA": "submitted-commit"}):
            result = r.plan(self.repo, self.base)
        self.assertEqual(result["submitted_head"], "submitted-commit")
        self.assertEqual(result["checked_out_commit"], self.base)

    def test_local_dependencies_compile_first(self):
        calls = []
        def compiler(argv, **kw):
            calls.append(Path(argv[-1]).read_text())
            return SimpleNamespace(returncode=0, stdout="", stderr="")
        available = {self.root + "Helper.lean", self.root + "Main.lean"}
        with patch.object(r, "run", side_effect=compiler):
            rows = r.compile_target(self.repo, self.root + "Main.lean", available,
                                    self.repo, {"LEAN_PATH": "foundation"}, self.repo)
        self.assertEqual([x["path"] for x in rows], [self.root + "Helper.lean", self.root + "Main.lean"])
        self.assertIn("theorem helper", calls[0])

    def test_failed_proof_is_not_success(self):
        failure = SimpleNamespace(returncode=1, stdout="error: type mismatch", stderr="")
        with patch.object(r, "run", return_value=failure):
            with self.assertRaisesRegex(r.Refused, "Research Lean failed"):
                r.compile_target(self.repo, self.root + "Helper.lean", {self.root + "Helper.lean"},
                                 self.repo, {"LEAN_PATH": "foundation"}, self.repo)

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

    def test_archive_mismatch_stops_before_runtime(self):
        self.write("bad.zip", "wrong archive")
        source = {"archive": "bad.zip", "archive_sha256": "not-the-digest"}
        with self.assertRaisesRegex(r.Refused, "archive digest"):
            r.prepare_foundation(self.repo, source, self.repo / "cache")

    def test_workflow_targets_research_and_has_no_doc_provision_step(self):
        workflow = SCRIPT.parents[1] / ".github/workflows/research-lean.yml"
        text = workflow.read_text()
        self.assertIn("branches: [main, 'research/**']", text)
        self.assertIn("branches: ['verify/research/**']", text)
        self.assertIn("if: steps.plan.outputs.needs_check == 'true'", text)
        self.assertIn('--base "$BASE_REF"', text)
        self.assertNotRegex(text, r"(?m)^\s+ref:")

    def test_workflow_initializes_runner_path_only_during_execution(self):
        text = (SCRIPT.parents[1] / ".github/workflows/research-lean.yml").read_text()
        job_env = text.split("    env:\n", 1)[1].split("    steps:", 1)[0]
        self.assertNotRegex(job_env, r"\$\{\{\s*runner\.")
        self.assertIn('CASCADE_HOME=$RUNNER_TEMP/cascade-research', text)
        self.assertIn('>> "$GITHUB_ENV"', text)


if __name__ == "__main__":
    unittest.main()
