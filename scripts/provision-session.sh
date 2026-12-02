#!/usr/bin/env bash
# In-session provisioning (when the environment snapshot lacks the runtime, or after the selected N changed).
# usage: scripts/provision-session.sh [--full]   — verified release artifacts → `cascadelab up --bundle` (no compile)
set -euo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"; . "$repo/scripts/env.sh"
mode=--minimal; [ "${1:-}" = --full ] && mode=--full
b="$CASCADE_HOME/bundle"; t0=$(date +%s)
"$repo/scripts/fetch-runtime.sh" "$mode" "$b"
python3 -I -B "$repo/CascadeLab/bin/cascadelab" up --bundle "$b" $([ "$mode" = --minimal ] && echo --minimal)
rm -rf "$b"
python3 -I -B "$repo/CascadeLab/bin/cascadelab" dir build
secs=$(( $(date +%s) - t0 )); echo "provisioned ($mode) in $secs s"
# Record that the runtime came from in-session provisioning, not the environment's cached setup.
printf '{"fetch":"ok","provision":"ok","directory":"ok","secs":%d,"repo_commit":"%s","at":"%s","by":"provision-session (in-session; not the cached environment setup)"}\n' \
  "$secs" "$(git -C "$repo" rev-parse HEAD 2>/dev/null)" "$(date -u +%FT%TZ)" > "$CASCADE_HOME/SETUP_STATUS.json"
"$repo/scripts/session-check.sh"
