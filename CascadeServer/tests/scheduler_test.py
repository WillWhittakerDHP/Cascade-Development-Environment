"""Disposable git origin, delivery key placeholders and fake Office installer. No network or sudo."""
import fcntl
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
        self.git('init','-q','-b','main')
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
test "$(tar tzf "$1" | grep -v added.cjs | sort | paste -sd,)" = client/app.js,deploy/office-build.py,deploy/office-host,package.json
echo "$3" > "{home}/upgraded"
printf '{{"revision":"%s"}}' "$3" > "{home}/release/release.json"
''')
        env['INSTALLERS'] = (hashlib.sha256(self.installer.read_bytes()).hexdigest(),)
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

    def test_locked(self):
        with env['LOCK'].open('a') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            with self.assertRaises(BlockingIOError):
                deploy(self.tip)

    def test_side_branch(self):
        self.git('checkout','-q','-b','integrate/other')
        (self.repo/'client/app.js').write_text('side')
        with self.assertRaisesRegex(ValueError,'tip'):
            deploy(self.commit())

    def accepted(self, old, new, status='accepted'):
        """The installer's record of a swap, as deploy/office-host leaves it."""
        work = self.home/f'upgrade.{new[:8]}'
        work.mkdir()
        (work/'pairs').write_text(f'{old} build.a dhp_office\n{new} build.b dhp_before\n')
        (work/'status').write_text(status+'\n')

    def test_rollback(self):
        self.assertFalse(worker['before_this']()['possible'])
        deploy(self.tip)
        self.accepted(self.previous, self.tip)
        found = worker['before_this']()
        self.assertEqual((found['live'], found['target'], found['possible']), (self.tip, self.previous, True))
        (self.repo/'client/app.js').write_text('later, on main and not deployed')
        later = self.commit()
        with self.assertRaisesRegex(ValueError,'before the live one only'):
            deploy(later, back=True)
        deploy(self.previous, back=True)
        self.assertEqual(worker['state']()['revision'], self.previous)
        deploy(later)
        self.assertEqual(worker['state']()['revision'], later)

    def test_rollback_over_migration(self):
        for change in ('added.cjs', 'x_baseline_data.sql'):
            (self.repo/'server/src/db/migrations'/change).write_text('changed '+change)
            live, new = worker['state']()['revision'], self.commit()
            deploy(new)
            self.accepted(live, new)
            found = worker['before_this']()
            self.assertFalse(found['possible'])
            self.assertIn(change, found['why'])
            self.assertIn('discard every booking', found['why'])
            with self.assertRaisesRegex(ValueError,'migration'):
                deploy(live, back=True)
            self.assertEqual((self.home/'upgraded').read_text().strip(), new)
            self.assertEqual(worker['state']()['revision'], new)

    def test_rollback_other_installer(self):
        reviewed = self.installer.read_text()
        self.installer.write_text('exit 0\n')
        older = self.commit()
        (self.home/'release/release.json').write_text(json.dumps({'revision': older}))
        (self.home/'owner').write_text(older)
        self.installer.write_text(reviewed)
        deploy(live := self.commit())
        self.accepted(older, live)
        found = worker['before_this']()
        self.assertEqual((found['target'], found['possible']), (older, False))
        self.assertIn('installer', found['why'])

    def test_rollback_with_the_earlier_reviewed_installer(self):
        deploy(self.tip)
        earlier = self.installer.read_text()
        self.installer.write_text(earlier + '# the next one\n')
        env['INSTALLERS'] = worker['INSTALLERS'] = (hashlib.sha256(self.installer.read_bytes()).hexdigest(), *env['INSTALLERS'])
        new = self.commit()
        deploy(new)
        self.accepted(self.tip, new)
        self.assertTrue(worker['before_this']()['possible'])
        deploy(self.tip, back=True)
        self.assertEqual(worker['state']()['revision'], self.tip)
        self.installer.write_text(earlier)
        with self.assertRaisesRegex(ValueError, 'installer changed'):       # an upgrade takes the newest alone
            deploy(self.commit())

    def test_misleading_names(self):
        """Refs that end in, or are called like, the branch stand elsewhere."""
        self.git('branch','a/refs/heads/main',self.previous)
        self.git('tag','refs/heads/main',self.previous)
        self.git('tag','main',self.previous)
        self.git('tag',self.tip[:12],self.previous)
        deploy(self.tip)
        self.assertEqual(worker['state']()['revision'], self.tip)

    def test_rollback_unfinished_record(self):
        deploy(self.tip)
        self.accepted(self.previous, self.tip, status='candidate')
        self.assertIsNone(worker['before_this']()['target'])

    def test_pending(self):
        (self.home/'upgrade-pending').touch()
        with self.assertRaisesRegex(ValueError,'pending'):
            deploy(self.tip)

    def test_unrelated(self):
        self.git('checkout','-q','--orphan','replacement')
        self.git('branch','-M','main')
        with self.assertRaises(subprocess.CalledProcessError):
            deploy(self.commit())


if __name__ == '__main__':
    unittest.main()
