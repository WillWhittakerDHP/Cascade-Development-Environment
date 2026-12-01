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
# What the setup phase can see (acceptance runs 1-2 failed here in 0 s; this says why). No secret is printed.
{ echo "--- setup diagnostics $(date -u +%FT%TZ)"; echo "repo $repo @ $(git -C "$repo" rev-parse --short HEAD 2>/dev/null) on $(git -C "$repo" branch --show-current 2>/dev/null)"
  echo "user $(id -un) HOME=$HOME"; echo "gh: $(command -v gh || echo MISSING)  curl: $(command -v curl || echo MISSING)"
  echo "HTTPS_PROXY set: $([ -n "${HTTPS_PROXY:-${https_proxy:-}}" ] && echo yes || echo no)  GH_TOKEN set: $([ -n "${GH_TOKEN:-}" ] && echo yes || echo no)"
  echo "api.github.com: $(curl -sS -o /dev/null -m 20 -w '%{http_code}' https://api.github.com/ 2>&1)"
  echo "api message: $(curl -sS -m 20 https://api.github.com/rate_limit 2>&1 | grep -m1 -E '"message"|"remaining"' | tr -d ' ')"
  echo "public release URL: $(curl -sS -o /dev/null -m 20 -L -w '%{http_code}' "https://github.com/$(python3 -I -c "import json; v=json.load(open('$repo/VERSIONS.json'))['runtime']['release']; print(v['repository']+'/releases/download/'+v['tag'])")/BUNDLE.json" 2>&1)"; } >> "$CASCADE_HOME/setup.log" 2>&1
if "$repo/scripts/fetch-runtime.sh" --minimal "$CASCADE_HOME/bundle" >> "$CASCADE_HOME/setup.log" 2>&1; then
  fetch=ok; log "runtime artifacts fetched and verified"
  if python3 -I -B "$repo/CascadeLab/bin/cascadelab" up --bundle "$CASCADE_HOME/bundle" --minimal >> "$CASCADE_HOME/setup.log" 2>&1; then
    up=ok; log "provisioned (minimal, cached restore)"
    if [ "${CASCADE_SETUP_DIRECTORY:-1}" = 1 ] && python3 -I -B "$repo/CascadeLab/bin/cascadelab" dir build >> "$CASCADE_HOME/setup.log" 2>&1; then dirb=ok; else dirb=failed; fi
  else up=failed; log "provisioning FAILED (see setup.log)"; fi
  rm -rf "$CASCADE_HOME/bundle"            # verified + installed; keep the cached snapshot small
else fetch=unavailable; log "runtime artifacts UNAVAILABLE here (release missing or no authenticated access during setup)"; fi
printf '{"fetch":"%s","provision":"%s","directory":"%s","secs":%d,"repo_commit":"%s","at":"%s","by":"environment setup script"}\n' "$fetch" "$up" "$dirb" \
  "$(( $(date +%s) - t0 ))" "$(git -C "$repo" rev-parse HEAD 2>/dev/null)" "$(date -u +%FT%TZ)" > "$st"
cat "$st"; exit 0
