"""Offline fixtures only. Simulate lchown as an ordinary CI user."""
import importlib.machinery
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


loader = importlib.machinery.SourceFileLoader("migrate", str(Path(__file__).resolve().parents[1] / "sbin/cascade-reclaim-ids"))
spec = importlib.util.spec_from_loader("migrate", loader)
M = importlib.util.module_from_spec(spec)
loader.exec_module(M)


class ReclaimTest(unittest.TestCase):
    def setUp(self):
        t = tempfile.TemporaryDirectory()
        self.addCleanup(t.cleanup)
        self.root = Path(t.name).resolve()
        etc = self.root / "etc"
        etc.mkdir()
        self.passwd = etc / "passwd"
        self.passwd.write_text("cascade-w-a:x:777:776::/home/lab:/usr/sbin/nologin\n")
        (etc / "shadow").write_text("cascade-w-a:!:100:0:99999:7::1:\n")
        (etc / "group").write_text("cascade-w-a:x:776:\noccupied:x:20000:\n")
        self.srv = self.root / "srv/cascade"
        self.tree = self.srv / "workspaces/.retired/a-20261219T000000Z"
        self.tree.mkdir(parents=True)
        self.pin = self.tree.with_suffix(".json")
        self.pin.write_text(json.dumps(dict(ws="a", uid=777, user="cascade-w-a")))
        self.meta = self.srv / "state/gateway/workspaces/a.json"
        self.meta.parent.mkdir(parents=True)
        self.meta.write_text(json.dumps(dict(ws="a", retired_at="today")))
        self.file = self.tree / "unpublished"
        self.file.write_bytes(b"untracked research")
        (self.tree / "link").symlink_to("/nonexistent")
        self.ids = {self.tree: (777, 776), self.file: (777, 776)}
        real = Path.lstat

        def fake(path):
            st = real(path)
            if path in self.ids:
                fields = list(st)
                fields[4:6] = self.ids[path]
                return os.stat_result(fields)
            return st

        def chown(path, uid, gid, follow_symlinks):
            self.assertFalse(follow_symlinks)
            self.ids[path] = (uid, gid)

        for mock in [patch.object(Path, "lstat", fake), patch.object(os, "chown", chown), patch.object(os, "sync")]:
            mock.start()
            self.addCleanup(mock.stop)

    def test_preview_apply_repeat(self):
        M.run(self.root, 1, False)
        self.assertIn("777:776", self.passwd.read_text())
        M.run(self.root, 1, True)
        self.assertEqual(self.ids[self.file], (20001, 20001))
        self.assertEqual(self.file.read_bytes(), b"untracked research")
        self.assertIn("20001:20001", self.passwd.read_text())
        self.assertIn("cascade-w-a:x:20001:", (self.root / "etc/group").read_text())
        self.assertEqual(json.loads(self.pin.read_text())["uid"], 20001)
        M.run(self.root, 1, True)

    def test_outside_reference(self):
        self.ids[self.meta] = (777, 0)
        with self.assertRaisesRegex(ValueError, "outside retired"):
            M.run(self.root, 1, True)
        self.assertIn("777:776", self.passwd.read_text())

    def test_active(self):
        (self.srv / "workspaces/a").mkdir()
        with self.assertRaisesRegex(ValueError, "active path"):
            M.run(self.root, 1, True)

    def test_real_access_and_default_acl(self):
        if not any(int(line.split()[0]) == 0 and int(line.split()[2]) > 60000
                   for line in Path("/proc/self/uid_map").read_text().splitlines()):
            self.skipTest("workspace ids unmapped in this user namespace")
        records = [(1, 7, 0xffffffff), (2, 7, 777), (4, 0, 0xffffffff),
                   (8, 4, 776), (16, 7, 0xffffffff), (32, 0, 0xffffffff)]
        for key in M.ACL_NAMES:
            try:
                os.setxattr(self.tree, key, M.encode(records, {}, {}))
            except OSError as error:
                if error.errno == M.errno.ENOTSUP:
                    self.skipTest("filesystem lacks POSIX ACLs")
                raise
        M.run(self.root, 1, True)
        for key in M.ACL_NAMES:
            self.assertIn((2, 7, 20001), M.acl(self.tree, key))
            self.assertIn((8, 4, 20001), M.acl(self.tree, key))

    def test_named_acls(self):
        entries = [(2, 7, 777), (2, 5, 900), (8, 4, 776)]
        self.assertEqual(M.encode(entries, {777: 20001}, {776: 20001}),
                         M.encode([(2, 5, 900), (2, 7, 20001), (8, 4, 20001)], {}, {}))


if __name__ == "__main__":
    unittest.main()
