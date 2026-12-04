#!/usr/bin/env bash
# Claude Code cloud ENVIRONMENT setup (paste the stub from GUIDANCE/ENVIRONMENT.md into the environment's Setup box).
# Runs once before Claude Code launches; if it finishes within ~5 min the filesystem is snapshotted and reused by
# later sessions (until the script/network settings change or ~7 days pass).  It prepares the ADOPTED foundation
# (VERSIONS.json) with the same operation a session would run by hand: scripts/provision-session.sh.  Always exits
# 0: the session starts either way, and scripts/session-check.sh reports what is (not) ready and how to repair it.
# Never downloads anything but this repository's verified release artifacts; never compiles Lean or Mathlib.
set -uo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"; . "$repo/scripts/env.sh"
mkdir -p "$CASCADE_HOME"; t0=$(date +%s)
log() { echo "[cascade-setup $(( $(date +%s) - t0 ))s] $*" | tee -a "$CASCADE_HOME/setup.log"; }
# What the setup phase can see (acceptance runs 1-2 failed here in 0 s; this says why). No secret is printed.
{ echo "--- setup diagnostics $(date -u +%FT%TZ)"; echo "repo $repo @ $(git -C "$repo" rev-parse --short HEAD 2>/dev/null) on $(git -C "$repo" branch --show-current 2>/dev/null)"
  echo "user $(id -un) HOME=$HOME"; echo "gh: $(command -v gh || echo MISSING)  curl: $(command -v curl || echo MISSING)"
  echo "HTTPS_PROXY set: $([ -n "${HTTPS_PROXY:-${https_proxy:-}}" ] && echo yes || echo no)  GH_TOKEN set: $([ -n "${GH_TOKEN:-}" ] && echo yes || echo no)"
  echo "foundation: $(python3 -I -B "$repo/scripts/foundation.py" get id 2>&1) (VERSIONS.json active_release)"
  echo "api.github.com: $(curl -sS -o /dev/null -m 20 -w '%{http_code}' https://api.github.com/ 2>&1)"
  rel="$(python3 -I -B "$repo/scripts/foundation.py" get release 2>/dev/null)"
  echo "public release URL: $(curl -sS -o /dev/null -m 20 -L -w '%{http_code}' "https://github.com/$(python3 -I -c 'import json,sys; r=json.loads(sys.argv[1]); print(r["repository"]+"/releases/download/"+r["tag"])' "$rel")/BUNDLE.json" 2>&1)"
} >> "$CASCADE_HOME/setup.log" 2>&1
if "$repo/scripts/provision-session.sh" --by "environment setup script" >> "$CASCADE_HOME/setup.log" 2>&1; then
  log "provisioned the adopted foundation (cached restore; see SETUP_STATUS.json)"
else
  log "provisioning incomplete (see setup.log); session-check will report the repair command"
fi
cat "$CASCADE_HOME/SETUP_STATUS.json" 2>/dev/null; exit 0
