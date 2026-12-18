"""Synthetic end-to-end replay from a relocated private snapshot."""
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import common
import lean_index
import pull
import replay_inputs
import run


class LabFixture(pull.Lab):
    def __init__(self, cited):
        super().__init__(api="https://offline.invalid", transport=self.synthetic, commission="CE-36",
                         participant_id="fixture", tries=1)
        self.cited = cited

    def synthetic(self, tool, body):
        if tool in ("research_view", "research_get", "research_search", "sweep_candidates"):
            assert body["commission"] == "CE-36" and body["participant_id"] == "fixture"
        citation = {"decl": "Unreachable.proof", "source": "exp:" + self.cited, "path": "Unreachable.lean"}
        replies = {
            "research_status": {"head": "a" * 40, "records": 1, "by_kind": {"finding": 1}},
            "research_view": {"markdown": "- [card0001 — Synthetic](../records/card0001.md)"},
            "research_schema": {},
            "status": {},
            "ws_list": [],
            "sweep_candidates": {"total": 0, "results": []},
            "commission_status": {"ids": []},
            "research_search": {"count": 0, "results": []},
        }
        if tool == "research_get":
            section = body.get("section")
            answer = {"sources": {"lean": [citation]}, "revisions": {"revisions": []}}.get(section)
            if answer is None:
                answer = {"record": {"id": "card0001", "kind": "finding", "body": "Synthetic.",
                                     "revision": "r01", "frontmatter": {"kind": "finding"}}}
        else:
            answer = replies[tool]
        return 200, {"ok": True, "result": answer}


class Replay(unittest.TestCase):
    def git(self, *args):
        return replay_inputs.git(self.repo, *args).decode().strip()

    def commit(self, files):
        for name, content in files.items():
            path = self.repo / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
        self.git("add", ".")
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.test", "commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="replay-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = pathlib.Path(self.tmp.name)
        self.repo = self.root / "checkout"
        self.repo.mkdir()
        self.git("init", "--quiet")
        self.facts = "CascadeMemory/subjects/toy/facts.json"
        self.head = self.commit({self.facts: json.dumps({"digest": "committed-facts", "decls": []}),
                                 "CascadeMemory/Corpus/Toy.lean": "def Toy.one := 1\n",
                                 "VERSIONS.json": "{}"})
        self.cited = self.commit({"Unreachable.lean": "theorem Unreachable.proof : True := trivial\n"})
        self.git("reset", "--hard", self.head)
        self.git("update-ref", "refs/remotes/origin/atlas", self.head)
        self.git("update-ref", "refs/remotes/origin/topic", self.head)
        self.git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.test", "tag", "-am", "tag", "vfixture")
        self.foundation = self.root / "server" / "lab" / "foundation"
        self.foundation.mkdir(parents=True)
        (self.foundation / "lakefile.toml").write_text('name = "fixture"\n', encoding="utf-8")
        (self.foundation / "Root.lean").write_text("def Fixture.base := 0\n", encoding="utf-8")
        (self.foundation / ".lake").mkdir()
        (self.foundation / ".lake" / "Ephemeral.lean").write_text("ignore me", encoding="utf-8")
        (self.foundation / "W").mkdir()
        (self.foundation / "W" / "Private.lean").write_text("workspace fixture", encoding="utf-8")

    def capture(self, **kwargs):
        return pull.pull(LabFixture(self.cited[:12]), self.root / "data", self.repo,
                         foundation=self.foundation, foundation_id="1.0-fixture",
                         log=lambda *_: None, atlas=lambda: (None, "synthetic"), **kwargs)

    def cli(self, root, cmd, snap, *args):
        return subprocess.run([sys.executable, "-B", str(run.HERE / "run.py"), cmd,
                               "--data", str(root), "--snapshot", snap, *args],
                              capture_output=True, text=True, env=dict(os.environ, CASCADE_FOUNDATION="/wrong/foundation"))

    def test_portable_exact_replay(self):
        (self.repo / self.facts).write_text('{"digest":"dirty-facts"}', encoding="utf-8")
        pins, snap = self.capture()
        digest = replay_inputs.verify(snap)
        self.assertEqual(pins["repository"]["cited_commits"], {self.cited[:12]: self.cited})
        self.assertEqual(pins["repository"]["atlas"], self.head)
        self.assertEqual(pins["repository"]["commit"], self.head)
        self.assertEqual(pins["repository"]["refs"], [("refs/remotes/origin/atlas", self.head),
                                                      ("refs/remotes/origin/topic", self.head),
                                                      ("refs/tags/vfixture", self.head)])
        self.assertIn("committed-facts", (snap / "repo" / self.facts).read_text())
        captured_lean = snap / "foundation" / "1.0-fixture" / "NATIVE" / "LEAN"
        self.assertFalse((captured_lean / ".lake").exists())
        self.assertFalse((captured_lean / "W").exists())
        first = self.cli(self.root / "data", "replay", snap.name, "--manifest-sha256", digest)
        self.assertEqual(first.returncode, 0, first.stdout + first.stderr)
        old_map = run.tree(self.root / "data" / "map" / snap.name)
        self.assertIn("index.html", old_map)
        objects = json.loads((self.root / "data" / "map" / snap.name / "objects.json").read_text())
        self.assertEqual(objects["inputs"]["facts"], {"toy": "committed-facts"})
        self.assertEqual(objects["inputs"]["foundation"]["tag"], "1.0-fixture")

        # Advance the source checkout and refs at the same live memory head. Leave the first capture sealed.
        new_head = self.commit({self.facts: '{"digest":"new-facts"}'})
        self.git("update-ref", "refs/remotes/origin/atlas", new_head)
        _, next_snap = self.capture()
        self.assertNotEqual(snap, next_snap)
        self.assertEqual(replay_inputs.verify(snap), digest)
        self.assertIn("new-facts", (next_snap / "repo" / self.facts).read_text())

        # Retain only the snapshot directory. Replay has no source checkout, foundation, origin, or cache.
        restored = common.private_root(self.root / "restored")
        restored_snap = restored / "snapshot" / snap.name
        restored_snap.parent.mkdir()
        shutil.copytree(snap, restored_snap)
        shutil.rmtree(self.repo)
        shutil.rmtree(self.foundation)
        self.assertEqual(lean_index.Git(restored_snap / "history.git").commit(self.cited), self.cited)
        rerun = self.cli(restored, "rerun", snap.name)
        self.assertEqual(rerun.returncode, 0, rerun.stdout + rerun.stderr)
        second = self.cli(restored, "replay", snap.name, "--manifest-sha256", digest)
        self.assertEqual(second.returncode, 0, second.stdout + second.stderr)
        self.assertEqual(run.tree(restored / "map" / snap.name), old_map)
        exists = self.cli(restored, "replay", snap.name)
        self.assertNotEqual(exists.returncode, 0)
        self.assertEqual(run.tree(restored / "map" / snap.name), old_map)
        (restored_snap / "records.jsonl").write_text("modified", encoding="utf-8")
        tampered = self.cli(restored, "replay", snap.name, "--out-name", "attempt")
        self.assertNotEqual(tampered.returncode, 0)
        self.assertIn("records.jsonl", tampered.stderr)
        self.assertFalse((restored / "map" / "attempt").exists())

    def test_explicit_foundation_and_data(self):
        env = dict(os.environ)
        env.pop("CASCADE_RECOVERY_DATA", None)
        missing = subprocess.run([sys.executable, "-B", str(run.HERE / "run.py"), "verify",
                                  "--snapshot", "foo"], capture_output=True, text=True, env=env)
        self.assertIn("CASCADE_RECOVERY_DATA", missing.stderr)
        with self.assertRaisesRegex(ValueError, "outside Git"):
            common.private_root(self.repo / "private")
        with self.assertRaisesRegex(ValueError, "native bundle or the Lean project"):
            replay_inputs.foundation_source(self.foundation.parent)
        out = self.root / "wrong-foundation"
        bundle = self.root / "bundle"
        (bundle / "NATIVE").mkdir(parents=True)
        shutil.copytree(self.foundation, bundle / "NATIVE" / "LEAN")
        (bundle / "NATIVE_MANIFEST.sha256").write_text("fixture", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "does not match"):
            replay_inputs.capture_foundation(bundle, "fixture", out, "0" * 64)

    def test_server_build_identity_checks_the_actual_project(self):
        foundation = self.foundation
        (foundation / "lake-manifest.json").write_text("{}", encoding="utf-8")
        (foundation / "lean-toolchain").write_text("fixture\n", encoding="utf-8")
        pin = "1" * 64
        info = {
            "schema": "CASCADE-FOUNDATION-BUILD-1", "build_id": "fixture-abc", "name": "fixture",
            "status": "verified-build", "source": {"native_manifest_sha256": pin},
            "build_key_inputs": {"lakefile_sha256": replay_inputs.sha256_file(foundation / "lakefile.toml"),
                                 "manifest_sha256": replay_inputs.sha256_file(foundation / "lake-manifest.json"),
                                 "toolchain_file": "fixture"},
            "lean_files": {"tree_sha256": common.text_digest(
                f"{replay_inputs.sha256_file(foundation / 'Root.lean')}  Root.lean", 64)},
        }
        identity = self.root / "identity.json"
        common.write_json(identity, info)
        captured = replay_inputs.capture_foundation(foundation, "fixture", self.root / "captured", pin, identity)
        self.assertEqual(captured["build_id"], "fixture-abc")
        self.assertEqual(captured["native_manifest_sha256"], pin)
        with self.assertRaisesRegex(ValueError, "adopted source"):
            replay_inputs.capture_foundation(foundation, "fixture", self.root / "wrong-pin", "2" * 64, identity)
        (foundation / "Root.lean").write_text("def changed := 1\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "differs from its build identity"):
            replay_inputs.capture_foundation(foundation, "fixture", self.root / "wrong-source", pin, identity)


if __name__ == "__main__":
    unittest.main()
