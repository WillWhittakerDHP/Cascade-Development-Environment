# source scripts/env.sh — the one place that says where this session's Cascade state lives (outside the repo tree).
_repo="$(cd "$(dirname "${BASH_SOURCE[0]:-$0}")/.." && pwd)"
export CASCADE_HOME="${CASCADE_HOME:-$HOME/.cascade}"
export CASCADELAB_WORK="${CASCADELAB_WORK:-$CASCADE_HOME/lab-work}"          # scratch N, runs, directory index
export CASCADE_RUNTIME_HOME="${CASCADE_RUNTIME_HOME:-$CASCADE_HOME/runtime-home}"   # Lean, packages, caches
export CASCADE_REPO="$_repo"
export PYTHONDONTWRITEBYTECODE=1
alias cascadelab="python3 -I -B $_repo/CascadeLab/bin/cascadelab" 2>/dev/null || true
