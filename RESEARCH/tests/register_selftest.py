#!/usr/bin/env python3
"""Synthetic lifecycle test for scripts/research-register.py (stdlib only; touches no real record).

Run from the repository root:  python3 -I -B RESEARCH/tests/register_selftest.py
Each step edits a scratch record directory the way a commission would (ordinary file edits),
then runs the helper and checks its exit status and output. Exit 0 = every expectation met.
"""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
HELPER = REPO / 'scripts' / 'research-register.py'
failures = []


def rec(root, rid, kind='idea', status='open', targets=('Book III',), extra='', title='Synthetic record'):
    tg = ', '.join(f'"{t}"' for t in targets)
    (root / f'{rid}.md').write_text(
        f'+++\nid = "{rid}"\nkind = "{kind}"\nstatus = "{status}"\ntargets = [{tg}]\n'
        f'sources = ["synthetic fixture (CL-04 selftest)"]\n{extra}+++\n# {title}\n\nSynthetic.\n', encoding='utf-8')


def run(root, *args):
    p = subprocess.run([sys.executable, '-I', '-B', str(HELPER), '--root', str(root), *args],
                       capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def expect(name, root, args, code, contains=None, absent=None):
    rc, out = run(root, *args)
    ok = rc == code and (contains is None or contains in out) and (absent is None or absent not in out)
    print(f"{'PASS' if ok else 'FAIL'}  {name}  (exit {rc})")
    if not ok:
        failures.append(name)
        print('      ' + out.replace('\n', '\n      '))


with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp) / 'records'
    root.mkdir()
    # add
    rec(root, 'R-T-a', kind='idea', title='Alpha question')
    expect('add a record', root, ['check'], 0, '1 records structurally valid')
    # change kind and scope
    rec(root, 'R-T-a', kind='obligation', targets=('Book II', 'cross-book'), title='Alpha question')
    expect('change kind and targets', root, ['list', '--kind', 'obligation', '--target', 'cross-book'], 0, 'R-T-a')
    # defer requires a disposition
    rec(root, 'R-T-a', kind='obligation', status='deferred', title='Alpha question')
    expect('defer without disposition is rejected', root, ['check'], 1, 'non-open status requires disposition')
    rec(root, 'R-T-a', kind='obligation', status='deferred', title='Alpha question',
        extra='disposition = "revisit when Book IV opens"\n')
    expect('defer with disposition; still live', root, ['list'], 0, 'R-T-a')
    # reopen
    rec(root, 'R-T-a', kind='obligation', title='Alpha question')
    expect('reopen', root, ['list', '--status', 'open'], 0, 'R-T-a')
    # resolve with stated evidence: leaves the live view, stays retrievable
    rec(root, 'R-T-a', kind='obligation', status='resolved', title='Alpha question',
        extra='disposition = "discharged at stated scope by synthetic theorem T (fixture)"\n')
    expect('resolved leaves live view', root, ['list'], 0, absent='R-T-a')
    expect('resolved listed with --status all', root, ['list', '--status', 'all'], 0, 'R-T-a')
    expect('resolved still retrievable by show', root, ['show', 'R-T-a'], 0, 'discharged at stated scope')
    # merge true duplicates: keep one, retire the other with supersedes + qualified alias
    rec(root, 'R-T-b', kind='opportunity', title='Beta duplicate (kept)', extra='aliases = ["OLD:B-1", "OLD:B-2"]\n')
    rec(root, 'R-T-c', kind='opportunity', status='retired', title='Beta duplicate (retired)',
        extra='supersedes = []\nrelated = ["R-T-b"]\ndisposition = "duplicate of R-T-b; aliases moved there"\n')
    expect('merge duplicates via alias + link', root, ['check'], 0, '3 records structurally valid')
    expect('old ID resolves to kept record', root, ['show', 'OLD:B-2'], 0, 'qualified alias of R-T-b')
    expect('retired leaves live view', root, ['list'], 0, absent='R-T-c')
    # rejections
    rec(root, 'R-T-d', title='Dangling', extra='requires = ["R-T-nope"]\n')
    expect('dangling link rejected', root, ['check'], 1, 'dangling requires link R-T-nope')
    (root / 'R-T-d.md').unlink()
    (root / 'R-T-e.md').write_text('+++\nid = "R-T-e"\nkind = "idea"\nstatus = "closed"\ntargets = []\n'
                                   'sources = ["x"]\n+++\n# Bad status\n', encoding='utf-8')
    expect('invalid status rejected', root, ['check'], 1, 'invalid kind or status')
    (root / 'R-T-e.md').unlink()
    rec(root, 'R-T-f', title='Alias collision', extra='aliases = ["OLD:B-1"]\n')
    expect('duplicate alias rejected', root, ['check'], 1, "alias 'OLD:B-1' already used")
    (root / 'R-T-f.md').unlink()
    rec(root, 'R-T-g', title='Alias shadows id', extra='aliases = ["R-T-b"]\n')
    expect('alias equal to a record id rejected', root, ['check'], 1, 'is also a record id')
    (root / 'R-T-g.md').unlink()
    # remove an unreferenced erroneous draft: ordinary deletion, check stays green
    rec(root, 'R-T-h', title='Erroneous draft')
    (root / 'R-T-h.md').unlink()
    expect('remove unreferenced draft', root, ['check'], 0, '3 records structurally valid')
    # removing a referenced record is caught
    shutil.move(root / 'R-T-b.md', Path(tmp) / 'R-T-b.md')
    expect('removing a referenced record caught', root, ['check'], 1, 'dangling related link R-T-b')
    shutil.move(Path(tmp) / 'R-T-b.md', root / 'R-T-b.md')
    expect('check output disclaims mathematical authority', root, ['check'], 0,
           'mathematical standing and completeness NOT checked')

    # conflicting branch edits of one record need explicit reconciliation (git merge conflict)
    g = Path(tmp) / 'git'
    g.mkdir()
    def git(*a):
        return subprocess.run(['git', '-c', 'user.name=t', '-c', 'user.email=t@t', *a], cwd=g,
                              capture_output=True, text=True)
    git('init', '-q', '-b', 'main')
    rec(g, 'R-T-a', title='Shared record')
    git('add', '.'); git('commit', '-qm', 'base')
    git('checkout', '-qb', 'one'); rec(g, 'R-T-a', status='deferred', title='Shared record',
                                       extra='disposition = "branch one: defer"\n'); git('commit', '-qam', 'one')
    git('checkout', '-q', 'main'); git('checkout', '-qb', 'two')
    rec(g, 'R-T-a', status='resolved', title='Shared record', extra='disposition = "branch two: resolved"\n')
    git('commit', '-qam', 'two')
    m = git('merge', '-q', 'one')
    conflicted = m.returncode != 0 and 'CONFLICT' in (m.stdout + m.stderr)
    print(f"{'PASS' if conflicted else 'FAIL'}  concurrent dispositions conflict in git (no last-writer-wins)")
    if not conflicted:
        failures.append('git conflict')

print(f'\n{len(failures)} failure(s)')
sys.exit(1 if failures else 0)
