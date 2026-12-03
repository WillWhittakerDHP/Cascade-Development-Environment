from pathlib import Path
import json
import subprocess
import sys
import tempfile

repo = Path(__file__).resolve().parents[4]
lab = [sys.executable, '-I', '-B', str(repo / 'CascadeLab/bin/cascadelab')]

def run(*args):
    completed = subprocess.run(lab + list(map(str, args)), capture_output=True, text=True, check=True, cwd=repo)
    return json.loads(completed.stdout)

with tempfile.TemporaryDirectory(prefix='a11-synthetic-branch-probe-') as temporary:
    root = Path(temporary)
    run('bank', 'init-synthetic', root / 'main', '--cases', 12)
    checkpoint = run('bank', 'export', root / 'main', root / 'base.json')
    validation = run('bank', 'validate-snapshot', root / 'base.json', '--trust', checkpoint['head'])
    restored = run('bank', 'restore', root / 'base.json', root / 'restore', '--trust', checkpoint['head'], '--branch', 'requested-but-ignored')
    branched = run('bank', 'branch', root / 'base.json', root / 'branch', '--trust', checkpoint['head'], '--branch', 'b3-a11-coordinator-synthetic-probe')
    status = run('bank', 'status', root / 'branch', '--trust', checkpoint['head'])
    result = {
        'scope': 'Synthetic ledger only. No selections or openings. Temporary ledgers deleted.',
        'source': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip(),
        'archive_identity_pin': '551ec32b3a55ae484de8bade1923a11dc26a6127504fcb34fefac396445dd69d',
        'validate_ok': validation['ok'],
        'restore_with_branch_flag_authority': restored['authority'],
        'bank_branch_authority': branched['authority'],
        'bank_branch_status_ok': status['ok'],
        'commands_after_synthetic_init': [
            'bank export MAIN BASE.json',
            'bank validate-snapshot BASE.json --trust BASE_HEAD',
            'bank restore BASE.json RESTORE --trust BASE_HEAD --branch requested-but-ignored',
            'bank branch BASE.json BRANCH --trust BASE_HEAD --branch b3-a11-coordinator-synthetic-probe',
            'bank status BRANCH --trust BASE_HEAD',
        ],
    }
    assert result['validate_ok'] is True
    assert result['restore_with_branch_flag_authority'] == 'read-only reference copy'
    assert result['bank_branch_authority'] == 'branch b3-a11-coordinator-synthetic-probe (not a head until reconciled)'
    assert result['bank_branch_status_ok'] is True
    print(json.dumps(result, indent=2))
