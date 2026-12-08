"""The ordinary build is named, never inferred from status or order (notes T-1).

    python3 -I -B scripts/tests/cascade_versions_test.py
"""
import copy, json, sys, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import cascade_versions as CV  # noqa: E402

BASE = {
    "toolchains": {t: {"elan": "x", "lean_commit": "c", "release_tarball_sha256": "d", "bundles": ["lean4lean"]}
                   for t in ("lean4.35.0", "lean4.36.0")},
    "foundations": {"S": {"archive": "a", "archive_sha256": "x", "native_manifest_sha256": "y", "native_files": 1,
                          "runtime": {"build_key": "k"}}},
    "cascade": {
        "active_release": "1.0.0",
        "releases": {"1.0.0": {"status": "adopted", "source": "S",
                               "builds": ["1.0.0+lean4.36.0", "1.0.0+lean4.35.0"],
                               "ordinary_build": "1.0.0+lean4.35.0"}},
        "builds": {"1.0.0+lean4.35.0": {"release": "1.0.0", "toolchain": "lean4.35.0", "status": "verified"},
                   "1.0.0+lean4.36.0": {"release": "1.0.0", "toolchain": "lean4.36.0", "status": "incompatible"}},
    },
}


class OrdinaryBuild(unittest.TestCase):
    def test_named_build(self):
        self.assertEqual(CV.ordinary_build(None, BASE)["name"], "1.0.0+lean4.35.0")
        self.assertEqual(CV.check(BASE), [])

    def test_status_change_does_not_adopt(self):
        # The T-1 hazard: a build listed first becomes verified. It must not become the ordinary build.
        v = copy.deepcopy(BASE)
        v["cascade"]["builds"]["1.0.0+lean4.36.0"]["status"] = "verified"
        self.assertEqual(CV.ordinary_build(None, v)["name"], "1.0.0+lean4.35.0")

    def test_missing_field_is_an_error(self):
        v = copy.deepcopy(BASE)
        del v["cascade"]["releases"]["1.0.0"]["ordinary_build"]
        with self.assertRaises(CV.VersionError):
            CV.ordinary_build(None, v)
        self.assertTrue(CV.check(v))

    def test_named_build_not_verified(self):
        v = copy.deepcopy(BASE)
        v["cascade"]["releases"]["1.0.0"]["ordinary_build"] = "1.0.0+lean4.36.0"
        with self.assertRaises(CV.VersionError):
            CV.ordinary_build(None, v)

    def test_named_build_not_listed(self):
        v = copy.deepcopy(BASE)
        v["cascade"]["releases"]["1.0.0"]["builds"] = ["1.0.0+lean4.36.0"]
        with self.assertRaises(CV.VersionError):
            CV.ordinary_build(None, v)

    def test_unadopted_release_must_not_name_one(self):
        v = copy.deepcopy(BASE)
        v["cascade"]["releases"]["1.0.1"] = {"status": "candidate", "source": "S", "builds": [],
                                             "ordinary_build": "1.0.0+lean4.35.0"}
        self.assertTrue(any("not adopted" in b for b in CV.check(v)))

    def test_unknown_active_release(self):
        v = copy.deepcopy(BASE)
        v["cascade"]["active_release"] = "9.9.9"
        self.assertTrue(any("active_release" in b for b in CV.check(v)))

    def test_repository_registry(self):
        self.assertEqual(CV.check(CV.load()), [])


class SupersededAndTransition(unittest.TestCase):
    """A release the Owner replaced is `superseded` (superseded_by), never a second 'current' pointer; an open move
    is recorded in `transition` until nothing is left on the old release."""

    def two(self):
        v = copy.deepcopy(BASE)
        v["cascade"]["releases"]["1.0.1"] = {"status": "adopted", "source": "S", "builds": ["1.0.1+lean4.36.0"],
                                             "ordinary_build": "1.0.1+lean4.36.0"}
        v["cascade"]["builds"]["1.0.1+lean4.36.0"] = {"release": "1.0.1", "toolchain": "lean4.36.0", "status": "verified"}
        v["cascade"]["active_release"] = "1.0.1"
        return v

    def test_superseded_with_successor_passes(self):
        v = self.two()
        v["cascade"]["releases"]["1.0.0"].update(status="superseded", superseded_by="1.0.1")
        self.assertEqual(CV.check(v), [])
        self.assertEqual(CV.ordinary_build("1.0.0", v)["name"], "1.0.0+lean4.35.0")   # still there for history

    def test_old_release_left_adopted_without_transition_fails(self):
        self.assertTrue(any("adopted but not active" in b for b in CV.check(self.two())))

    def test_open_transition_allows_it_and_has_rules(self):
        v = self.two()
        v["cascade"]["transition"] = {"from": "1.0.0", "to": "1.0.1", "opened": "2026-12-04", "deployer": "oauth:Claude",
                                      "commission": "CE-06", "open": ["workspaces"]}
        self.assertEqual(CV.check(v), [])
        for k, bad, why in (("deployer", " ", "transition.deployer"), ("commission", "B3-A14", "transition.commission")):
            w = copy.deepcopy(v); w["cascade"]["transition"][k] = bad
            self.assertTrue(any(b.startswith(why) for b in CV.check(w)), k)
        w = copy.deepcopy(v); del w["cascade"]["transition"]["deployer"]
        self.assertTrue(any(b.startswith("transition:") for b in CV.check(w)))
        v["cascade"]["transition"]["to"] = "1.0.0"
        self.assertTrue(any("moves to the active release" in b for b in CV.check(v)))
        v["cascade"]["transition"].update(to="1.0.1", open=[])
        self.assertTrue(any("delete the transition" in b for b in CV.check(v)))
        v["cascade"]["transition"] = {"from": "1.0.0", "to": "1.0.1"}
        self.assertTrue(any(b.startswith("transition:") for b in CV.check(v)))

    def test_superseded_needs_an_adopted_successor(self):
        v = self.two()
        v["cascade"]["releases"]["1.0.0"].update(status="superseded")
        self.assertTrue(any("superseded_by (None)" in b for b in CV.check(v)))
        v["cascade"]["releases"]["1.0.0"]["superseded_by"] = "9.9.9"
        self.assertTrue(any("not a registered release" in b for b in CV.check(v)))

    def test_active_must_be_adopted_and_status_known(self):
        v = copy.deepcopy(BASE)
        v["cascade"]["releases"]["1.0.0"]["status"] = "superseded"
        v["cascade"]["releases"]["1.0.0"]["superseded_by"] = "1.0.0"
        bad = CV.check(v)
        self.assertTrue(any("not adopted" in b for b in bad) and any("still the active release" in b for b in bad))
        v = copy.deepcopy(BASE); v["cascade"]["releases"]["1.0.0"]["status"] = "current"
        self.assertTrue(any("unknown status current" in b for b in CV.check(v)))


class BuildStatusesAndReconcile(unittest.TestCase):
    """Notes T-2 and T-5."""

    def test_candidate_status_is_registrable_and_never_ordinary(self):
        v = copy.deepcopy(BASE)
        v["cascade"]["builds"]["1.0.0+lean4.36.0"]["status"] = "candidate"
        self.assertEqual(CV.check(v), [])
        v["cascade"]["releases"]["1.0.0"]["ordinary_build"] = "1.0.0+lean4.36.0"
        self.assertTrue(CV.check(v))
        v = copy.deepcopy(BASE); v["cascade"]["builds"]["1.0.0+lean4.36.0"]["status"] = "maybe"
        self.assertTrue(any("unknown status maybe" in b for b in CV.check(v)))

    def test_reconcile(self):
        bad, notes = CV.reconcile({"1.0.0+lean4.35.0": "verified-build", "1.0.0+lean4.36.0": "incompatible"}, BASE)
        self.assertEqual((bad, notes), ([], []))
        bad, _ = CV.reconcile({"1.0.0+lean4.35.0": "incompatible", "1.0.0+lean4.36.0": "incompatible"}, BASE)
        self.assertTrue(any("registry says verified, this server says incompatible" in b for b in bad))
        v = copy.deepcopy(BASE); v["cascade"]["builds"]["1.0.0+lean4.36.0"]["status"] = "candidate"
        bad, notes = CV.reconcile({"1.0.0+lean4.35.0": "verified-build", "1.0.0+lean4.36.0": "verified-build"}, v)
        self.assertEqual(bad, []); self.assertTrue(any("record it in VERSIONS.json" in n for n in notes))
        _, notes = CV.reconcile({"1.0.0+lean4.35.0": "verified-build"}, BASE)
        self.assertTrue(any("not built on this host" in n for n in notes))

    def test_toolchain_pins_complete(self):
        v = copy.deepcopy(BASE); del v["toolchains"]["lean4.35.0"]["release_tarball_sha256"]
        self.assertTrue(any("lean4.35.0: pin lacks release_tarball_sha256" in b for b in CV.check(v)))


class LiveDocPointers(unittest.TestCase):
    """Prose that states the live release does it in a marked pointer that CI holds to the registry (5 Dec: the
    README still said 1.0.0 after 1.0.1 was adopted)."""

    def repo(self, docs):
        import tempfile
        d = Path(tempfile.mkdtemp())
        (d / "VERSIONS.json").write_text(json.dumps(BASE))
        for rel in CV.LIVE_DOCS:
            (d / rel).parent.mkdir(parents=True, exist_ok=True)
            (d / rel).write_text(docs.get(rel, "Works on <!-- pointer:active_release -->1.0.0<!-- /pointer -->.\n"))
        return d

    def test_agreeing_pointers_pass(self):
        self.assertEqual(CV.check_docs(self.repo({})), [])

    def test_stale_pointer_fails_and_sync_fixes_it(self):
        d = self.repo({"README.md": "On <!-- pointer:active_release -->0.9.0<!-- /pointer --> build "
                                    "<!-- pointer:ordinary_build -->0.9.0+lean4.35.0<!-- /pointer -->.\n"})
        bad = CV.check_docs(d)
        self.assertTrue(any("README.md:1: active_release pointer says 0.9.0" in b for b in bad), bad)
        self.assertTrue(any("ordinary_build pointer says 0.9.0+lean4.35.0" in b for b in bad), bad)
        self.assertEqual(CV.sync_docs(d), ["README.md"])
        self.assertEqual(CV.check_docs(d), [])
        self.assertIn("1.0.0+lean4.35.0", (d / "README.md").read_text())

    def test_plain_text_release_without_pointer_fails(self):
        d = self.repo({"README.md": "Every tool works on Cascade 1.0.0.\n"})
        self.assertTrue(any("README.md: live doc without an active_release pointer" in b for b in CV.check_docs(d)))

    def test_repository_docs(self):
        self.assertEqual(CV.check_docs(), [])


if __name__ == "__main__":
    unittest.main()
