#!/usr/bin/env python3
"""Controls for selection, source refusal, dependency handling and compiler failure.

No Lean download. The live research check separately runs a genuine valid/invalid Lean
proof control before compiling selected modules against the verified foundation.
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
            "historical_selections": {"old-route": {"foundation": "N-r2", "runtime_commit": "abc",
                                                    "runtime_patch": "patch.diff",
                                                    "release": {"repository": "x/y", "tag": "old"},
                                                    "bundle_json_sha256": "0" * 64}},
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

    def test_checker_change_rechecks_current_research(self):
        self.write("scripts/research-lean.py", "# changed checker\n")
        result = r.plan(self.repo, self.base)
        self.assertEqual(result["targets"], [self.root + "Helper.lean", self.root + "Main.lean"])

    def test_research_directory_lean_is_current_research(self):
        # RESEARCH/ Lean outside a commission (4 Dec: SecondAssemblyRecovery) is checked against the active release,
        # not refused for want of a foundation; other top-level Lean still is.
        p = "RESEARCH/Recovery/Cells.lean"
        self.write(p, "import Cascade.Reference\ntheorem cells : True := True.intro\n")
        self.assertIn(p, r.plan(self.repo, self.base)["targets"])
        self.assertTrue(r.current_research(p))
        self.assertFalse(r.current_research("RESEARCH/tests/Probe.lean"))
        self.assertFalse(r.current_research("COMMISSIONS/B2-A01/x.lean"))
        self.assertTrue(r.current_research("COMMISSIONS/LIB-P01/bridge/CascadeBridge/AgreementStability.lean"))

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

    def test_automatic_selection_follows_the_one_recorded_adoption(self):
        self.write(self.root + "Helper.lean", "import Cascade.Reference\ntheorem helper : True := by trivial\n")
        self.assertEqual(r.plan(self.repo, self.base)["foundation"], "N-r2")
        self.write("VERSIONS.json", json.dumps(fixture_versions("N")))      # a future adoption: one edit
        p = r.plan(self.repo, self.base)
        self.assertEqual(p["foundation"], "N")
        self.assertEqual(p["targets"], [self.root + "Helper.lean", self.root + "Main.lean"])  # VERSIONS.json changed

    def test_ambient_override_does_not_redirect_book_iii_checks(self):
        self.write(self.root + "Helper.lean", "import Cascade.Reference\ntheorem helper : True := by trivial\n")
        with patch.dict(os.environ, {"CASCADE_FOUNDATION": "N"}):
            self.assertEqual(r.plan(self.repo, self.base)["foundation"], "N-r2")
            self.assertEqual(r.plan(self.repo, self.base, foundation="N")["foundation"], "N")

    def test_lock_or_resolver_change_rechecks_current_research(self):
        for changed in ("locks/N-r2.json", "scripts/foundation.py"):
            with self.subTest(changed=changed):
                self.write(changed, "changed\n")
                self.assertEqual(r.plan(self.repo, self.base)["targets"],
                                 [self.root + "Helper.lean", self.root + "Main.lean"])
                (self.repo / changed).unlink()

    def test_unregistered_foundation_and_historical_route_are_explicit(self):
        with self.assertRaisesRegex(r.Refused, "unknown foundation"):
            r.selected_source(self.repo, "N-r3")
        h = r.selected_source(self.repo, historical="old-route")
        self.assertEqual((h["id"], h["historical"], h["bundle_json_sha256"]), ("N-r2", "old-route", "0" * 64))
        self.assertNotEqual(h["cache_key"], r.selected_source(self.repo, "N-r2")["cache_key"])
        self.assertNotEqual(r.selected_source(self.repo, "N-r2", full=True)["cache_key"],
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
                github_output = self.repo / "github-output"
                github_output.unlink(missing_ok=True)
                recheck = {"return_value": {"ok": True}} if sound else {"side_effect": r.Refused("source mismatch")}
                with patch.object(r, "prepare_foundation", return_value=(self.repo / "project", {}, {"kind": "fixture"})), \
                     patch.object(r, "compiler_control", return_value=[]), \
                     patch.object(r, "compile_target", side_effect=r.Refused("failed proof")), \
                     patch.object(r, "recheck_foundation", **recheck), contextlib.redirect_stdout(io.StringIO()):
                    code = r.main(["check", "--repo", str(self.repo), "--file", self.root + "Helper.lean",
                                   "--json-out", str(output), "--github-output", str(github_output)])
                report = json.loads(output.read_text())
                self.assertEqual(code, 1)
                self.assertFalse(report["ok"])
                self.assertEqual(report["verified_foundation"], sound)
                self.assertIn(f"verified_foundation={str(sound).lower()}", github_output.read_text())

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
        self.assertIn("actions/cache/restore@", text)
        self.assertIn("actions/cache/save@", text)
        self.assertIn("always() && steps.check.outputs.verified_foundation == 'true'", text)

    def test_workflow_initializes_runner_path_only_during_execution(self):
        text = (SCRIPT.parents[1] / ".github/workflows/research-lean.yml").read_text()
        job_env = text.split("    env:\n", 1)[1].split("    steps:", 1)[0]
        self.assertNotRegex(job_env, r"\$\{\{\s*runner\.")
        self.assertIn('CASCADE_HOME=$RUNNER_TEMP/cascade-research', text)
        self.assertIn('>> "$GITHUB_ENV"', text)


if __name__ == "__main__":
    unittest.main()
