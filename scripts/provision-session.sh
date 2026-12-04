#!/usr/bin/env bash
# The one provisioning operation: make this session ready for the selected foundation.
#   scripts/provision-session.sh [--foundation ID] [--full] [--no-directory] [--by LABEL]
# Selected foundation: the source of VERSIONS.json `cascade.active_release` unless --foundation names another registered one (e.g. N for
# historical reproduction).  Steps: fetch and verify that foundation's pinned runtime artifacts (reusing any already
# verified download) → `cascadelab up --bundle` (extract + verify the exact source, restore Lean, pinned packages and
# the foundation's own compiled build: no compilation) → build the source-bound directory index → session check.
# --full restores the full pinned Mathlib cache (imports beyond the native closure).  Used by cloud-setup.sh,
# research-lean.py's guidance and by hand.  A missing or mismatching resource stops with a diagnosis; nothing is
# substituted (exit 3 unavailable, 1 mismatch/refusal, 2 other failure).
set -euo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"; . "$repo/scripts/env.sh"
mode=--minimal; fnd=""; dirb=1; by="provision-session (in-session)"
while [ $# -gt 0 ]; do case "$1" in
  --full) mode=--full; shift;; --minimal) mode=--minimal; shift;;
  --foundation) fnd="$2"; shift 2;; --no-directory) dirb=0; shift;; --by) by="$2"; shift 2;;
  *) echo "usage: $0 [--foundation ID] [--full] [--no-directory]" >&2; exit 2;; esac; done
sel=(); [ -n "$fnd" ] && sel=(--foundation "$fnd")
fid="$(python3 -I -B "$repo/scripts/foundation.py" get id "${sel[@]}")"
b="$(python3 -I -B "$repo/scripts/foundation.py" get bundle_dir "${sel[@]}")"
mkdir -p "$CASCADE_HOME"; t0=$(date +%s); fetch=failed; up=failed; dir=skipped
record() {
  printf '{"foundation":"%s","fetch":"%s","provision":"%s","directory":"%s","profile":"%s","secs":%d,"repo_commit":"%s","at":"%s","by":"%s"}\n' \
    "$fid" "$fetch" "$up" "$dir" "${mode#--}" "$(( $(date +%s) - t0 ))" "$(git -C "$repo" rev-parse HEAD 2>/dev/null)" \
    "$(date -u +%FT%TZ)" "$by" > "$CASCADE_HOME/SETUP_STATUS.json"
}
trap record EXIT
echo "[provision] $fid ($mode): fetching verified runtime artifacts → $b"
rc=0; "$repo/scripts/fetch-runtime.sh" "${sel[@]}" "$mode" "$b" || rc=$?
[ "$rc" = 0 ] || { fetch=$([ "$rc" = 3 ] && echo unavailable || echo mismatch); exit "$rc"; }
fetch=ok
echo "[provision] $fid: restoring source, toolchain and compiled foundation (no compilation expected)"
python3 -I -B "$repo/CascadeLab/bin/cascadelab" "${sel[@]}" up --bundle "$b" $([ "$mode" = --minimal ] && echo --minimal) || exit $?
up=ok
rm -rf "$b"            # verified and installed; keep the session (and a cloud snapshot) small
if [ "$dirb" = 1 ]; then
  echo "[provision] $fid: building the source-bound directory index"
  if python3 -I -B "$repo/CascadeLab/bin/cascadelab" "${sel[@]}" dir build > /dev/null; then dir=ok; else dir=failed; fi
fi
echo "[provision] done in $(( $(date +%s) - t0 )) s"
record; trap - EXIT
"$repo/scripts/session-check.sh" "${sel[@]}"
[ "$dir" != failed ]
