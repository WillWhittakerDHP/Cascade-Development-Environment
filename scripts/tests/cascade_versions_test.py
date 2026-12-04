"""The ordinary build is named, never inferred from status or order (notes T-1).

    python3 -I -B scripts/tests/cascade_versions_test.py
"""
import copy, json, sys, unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import cascade_versions as CV  # noqa: E402

BASE = {
    "toolchains": {"lean4.35.0": {}, "lean4.36.0": {}},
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


if __name__ == "__main__":
    unittest.main()
