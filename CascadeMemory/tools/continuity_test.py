"""Run with python3 -I -B CascadeMemory/tools/continuity_test.py. No Lean or network."""
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
from types import SimpleNamespace
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("memory", Path(__file__).resolve().parents[1] / "memory.py")
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)


class Continuity(unittest.TestCase):
    def setUp(self):
        self.args = SimpleNamespace(build=None, foundation=None, lean=None, portable=False,
                                    prepare_bridge=None, bridge_input=None, bridge_sha256=None)
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_empty_client_and_wrong_pin(self):
        with patch.dict(os.environ, {}, clear=True):
            with self.assertRaisesRegex(SystemExit, "python_script"):
                M.lean_setup(self.args)
            (self.root / ".lake/build/lib/lean").mkdir(parents=True)
            reg = json.loads((Path(M.ROOT) / "VERSIONS.json").read_text())["cascade"]
            expected = reg["releases"][reg["active_release"]]["ordinary_build"]
            os.environ.update(CASCADE_BUILD_ID="other", CASCADE_FOUNDATION=str(self.root))
            with patch.object(M.shutil, "which", return_value="/bin/lean"):
                with self.assertRaisesRegex(SystemExit, "differs"):
                    M.lean_setup(self.args)
                os.environ["CASCADE_BUILD_ID"] = expected + "-0123456789abcdef"
                self.assertEqual(M.lean_setup(self.args)[3], os.environ["CASCADE_BUILD_ID"])
                self.args.build = "guess"
                with self.assertRaisesRegex(SystemExit, "Requested build"):
                    M.lean_setup(self.args)

    def test_cached_importer_across_separate_runs(self):
        (self.root / "A.lean").write_text("-- original")
        (self.root / "B.lean").write_text("import A\n")
        calls = []

        def fake(cmd, **kwargs):
            calls.append(Path(cmd[-1]).stem)
            Path(cmd[cmd.index("-o") + 1]).touch()
            return SimpleNamespace(returncode=0, stdout="")

        def run(name, key="one"):
            M.compile_modules("lean", [], [name], fingerprint=key, root=str(self.root), build=str(self.root / "out"))

        with patch.object(M.subprocess, "run", fake):
            run("B")
            run("B")
            (self.root / "A.lean").write_text("-- different")
            run("A")
            run("B")
            run("B", "two")
        self.assertEqual(calls, ["A", "B"] * 3)

    def test_bridge_packet_checks_pin_and_bytes_without_git_or_lean(self):
        bridge = dict(name="test", file="Test.lean", inherited=["A.lean"], base="exp:" + "a"*40)
        subject = SimpleNamespace(meta={"bridges": [bridge]}, modules={})
        path = self.root / "packet"
        self.args.prepare_bridge = path
        with patch.object(M.subprocess, "run", return_value=SimpleNamespace(returncode=0, stdout=b"-- test")):
            M.cmd_bridge(subject, "test", self.args)
        self.args.prepare_bridge = None
        self.args.bridge_input = path
        with self.assertRaisesRegex(SystemExit, "digest"):
            M.cmd_bridge(subject, "test", self.args)
        self.args.bridge_sha256 = hashlib.sha256(path.read_bytes()).hexdigest()
        with patch.object(M, "lean_setup", side_effect=SystemExit("ready for Lean")):
            with self.assertRaisesRegex(SystemExit, "ready for Lean"):
                M.cmd_bridge(subject, "test", self.args)
            bridge["base"] = "exp:" + "b"*40
            with self.assertRaisesRegex(SystemExit, "subject pin"):
                M.cmd_bridge(subject, "test", self.args)


if __name__ == "__main__":
    with contextlib.redirect_stdout(io.StringIO()):
        unittest.main()
