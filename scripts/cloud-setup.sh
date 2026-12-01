#!/usr/bin/env bash
# Claude Code cloud ENVIRONMENT setup (paste the 3-line stub from README into the environment's Setup script box).
# Runs once before Claude Code launches; if it finishes within ~5 min the filesystem is snapshotted and reused by
# later sessions (until the script/network settings change or ~7 days pass).  Always exits 0: the session starts
# either way, and `scripts/session-check.sh` reports what is (not) ready.  Never downloads anything but this
# repository's verified release artifacts; never compiles Lean or Mathlib.
set -uo pipefail
repo="$(cd "$(dirname "$0")/.." && pwd)"; . "$repo/scripts/env.sh"
mkdir -p "$CASCADE_HOME"; st="$CASCADE_HOME/SETUP_STATUS.json"; t0=$(date +%s)
log() { echo "[cascade-setup $(( $(date +%s) - t0 ))s] $*" | tee -a "$CASCADE_HOME/setup.log"; }
fetch=unattempted; up=unattempted; dirb=unattempted
if "$repo/scripts/fetch-runtime.sh" --minimal "$CASCADE_HOME/bundle" >> "$CASCADE_HOME/setup.log" 2>&1; then
  fetch=ok; log "runtime artifacts fetched and verified"
  if python3 -I -B "$repo/CascadeLab/bin/cascadelab" up --bundle "$CASCADE_HOME/bundle" --minimal >> "$CASCADE_HOME/setup.log" 2>&1; then
    up=ok; log "provisioned (minimal, cached restore)"
    if [ "${CASCADE_SETUP_DIRECTORY:-1}" = 1 ] && python3 -I -B "$repo/CascadeLab/bin/cascadelab" dir build >> "$CASCADE_HOME/setup.log" 2>&1; then dirb=ok; else dirb=failed; fi
  else up=failed; log "provisioning FAILED (see setup.log)"; fi
  rm -rf "$CASCADE_HOME/bundle"            # verified + installed; keep the cached snapshot small
else fetch=unavailable; log "runtime artifacts UNAVAILABLE here (release missing or no authenticated access during setup)"; fi
printf '{"fetch":"%s","provision":"%s","directory":"%s","secs":%d,"repo_commit":"%s","at":"%s"}\n' "$fetch" "$up" "$dirb" \
  "$(( $(date +%s) - t0 ))" "$(git -C "$repo" rev-parse HEAD 2>/dev/null)" "$(date -u +%FT%TZ)" > "$st"
cat "$st"; exit 0
