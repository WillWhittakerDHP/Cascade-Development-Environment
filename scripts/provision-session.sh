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
echo "provisioned ($mode) in $(( $(date +%s) - t0 )) s"; "$repo/scripts/session-check.sh"
