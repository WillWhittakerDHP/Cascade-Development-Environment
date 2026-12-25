"""Disposable git origin, delivery key placeholders and fake Office installer. No network or sudo."""
import fcntl
import os
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

worker = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'sbin/cascade-scheduler'))
deploy = worker['deploy']
env = deploy.__globals__


class Scheduler(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        base = Path(tmp.name)
        self.repo = base/'source'
        self.repo.mkdir()
        for name in ('deploy','client','server/src/db/migrations','shared'):
            (self.repo/name).mkdir(parents=True)
        home = base/'office'
        (home/'release').mkdir(parents=True)
        self.home = home
        env.update(HOME=home, DELIVERY=base, REMOTE=self.repo.as_uri(), LOCK=base/'lock')
        for name in ('key','known_hosts'):
            (base/name).touch()
        self.git('init','-q','-b','integrate/p01-p02-review')
        self.git('config','uploadpack.allowFilter','true')
        self.git('config','uploadpack.allowAnySHA1InWant','true')
        for name in ('client/app.js','server/src/db/query.sql','server/src/db/migrations/x_baseline_data.sql',
                     'client/.env.local','shared/private.key','client/.npmrc','server/token.json',
                     'server/x.dump','package.json','deploy/office-build.py'):
            (self.repo/name).write_text('fixture')
        self.installer = self.repo/'deploy/office-host'
        self.installer.write_text(f'''set -eu
test "$4" = --upgrade
echo "$2  $1" | sha256sum -c -
test "$(tar tzf "$1" | sort | paste -sd,)" = client/app.js,deploy/office-build.py,deploy/office-host,package.json
echo "$3" > "{home}/upgraded"
printf '{{"revision":"%s"}}' "$3" > "{home}/release/release.json"
''')
        env['INSTALLER'] = hashlib.sha256(self.installer.read_bytes()).hexdigest()
        self.previous = self.commit()
        (home/'owner').write_text(self.previous)
        (home/'release/release.json').write_text(json.dumps({'revision':self.previous}))
        (self.repo/'client/app.js').write_text('updated')
        self.tip = self.commit()

    def git(self,*args):
        return subprocess.check_output(['git',*args],cwd=self.repo,text=True).strip()

    def commit(self):
        self.git('add','.')
        self.git('-c','user.name=Fixture','-c','user.email=test@example.invalid','commit','-qm','fixture')
        return self.git('rev-parse','HEAD')

    def test_upgrade(self):
        deploy(self.tip)
        self.assertEqual(worker['state']()['revision'],self.tip)

    def test_changed_installer(self):
        self.installer.write_text('exit 0')
        with self.assertRaisesRegex(ValueError,'installer changed'):
            deploy(self.commit())

    def test_stale(self):
        with self.assertRaisesRegex(ValueError,'tip'):
            deploy(self.previous)

    def test_symlink(self):
        (self.repo/'client/link').symlink_to('app.js')
        with self.assertRaisesRegex(ValueError,'Unsafe'):
            deploy(self.commit())

    def test_commission(self):
        from unittest.mock import patch
        with env['LOCK'].open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                deploy(self.tip)
            dup = os.dup
            with patch.object(os, 'dup', side_effect=lambda fd: dup(lock.fileno()) if fd == 9 else dup(fd)):
                deploy(self.tip, inherited=True)
            with self.assertRaises(BlockingIOError):
                deploy(self.tip)
        self.assertEqual(worker['state']()['revision'], self.tip)

    def test_pending(self):
        (self.home/'upgrade-pending').touch()
        with self.assertRaisesRegex(ValueError,'pending'):
            deploy(self.tip)

    def test_unrelated(self):
        self.git('checkout','-q','--orphan','replacement')
        self.git('branch','-M','integrate/p01-p02-review')
        with self.assertRaises(subprocess.CalledProcessError):
            deploy(self.commit())


if __name__ == '__main__':
    unittest.main()
