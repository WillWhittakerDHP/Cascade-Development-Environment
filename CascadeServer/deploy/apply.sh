#!/usr/bin/env bash
# Bring the host to the configuration recorded at a repository commit.
#   sudo /opt/cascade/src/CascadeServer/deploy/apply.sh [--by NAME] [--unmerged REASON] [--rollback REASON] COMMIT [STEP ...]
#   sudo /opt/cascade/src/CascadeServer/deploy/apply.sh --log [N]      the last N deploys (default 20)
# Fetches COMMIT into /opt/cascade/src (root-owned), checks it out detached, then runs the named steps
# (default: every numbered step from 20 on; 00/10 are one-time access steps run explicitly).
#
# Deploy discipline (one deployer at a time; only what is merged):
#   * One deploy at a time: a second apply.sh while one runs is refused, never queued.
#   * COMMIT must be on origin/main. Anything else needs --unmerged "REASON" (an emergency fix, a test).
#   * COMMIT must contain the commit deployed now, so a deploy never silently removes someone else's change.
#     Going back needs --rollback "REASON". Where main has no history in common with the commit deployed now, COMMIT
#     must be main's tip.
#   * Every attempt is appended to /var/log/cascade/deploy.log: time, who, commit, previous commit, steps,
#     overrides and result. /etc/cascade/DEPLOYED_COMMIT records the commit only after every step succeeded.
set -euo pipefail
[ "$(id -u)" = 0 ] || [ -n "${CASCADE_DEPLOY_SRC:-}" ] || { echo "run as root" >&2; exit 1; }
LOG=${CASCADE_DEPLOY_LOG:-/var/log/cascade/deploy.log}          # overrides exist for tests only
DEPLOYED=${CASCADE_DEPLOYED_FILE:-/etc/cascade/DEPLOYED_COMMIT}
install -d -m 755 "$(dirname "$LOG")"

if [ "${1:-}" = --log ]; then tail -n "${2:-20}" "$LOG" 2>/dev/null || echo "(no deploys logged yet)"; exit 0; fi

by=${SUDO_USER:-root}; unmerged=""; rollback="";
while [ $# -gt 0 ]; do case "$1" in
  --by) by="$2 (${SUDO_USER:-root})"; shift 2 ;;
  --unmerged) unmerged=${2:?--unmerged needs a reason}; shift 2 ;;
  --rollback) rollback=${2:?--rollback needs a reason}; shift 2 ;;
  --*) echo "unknown option $1" >&2; exit 1 ;;
  *) break ;;
esac; done
commit=${1:?commit or ref}; shift || true
steps=("$@")

exec 9>"${CASCADE_DEPLOY_LOCK:-/run/cascade-deploy.lock}"
# e2e holds the same lock while it runs (tests/e2e.sh), so a deploy can't restart services under the tests.
flock -n 9 || { echo "refused: another deploy or an e2e run holds the deploy lock (see $LOG; cascade-ops status); wait for it to finish" >&2; exit 1; }

src=${CASCADE_DEPLOY_SRC:-/opt/cascade/src}
[ -n "${CASCADE_DEPLOY_SRC:-}" ] || git config --system --get-all safe.directory | grep -qx "$src" || git config --system --add safe.directory "$src"
# `source_read`/`source_list` read pinned commits first from a full mirror, $CASCADE_ROOT/shared/mirror/repo.git
# (gateway core.MIRROR), then from this checkout. The checkout is a partial clone (blob:none) and the gateway never
# fetches lazily, so without the mirror a file pinned on another branch (lab/rr*, recovery*/*, research/*) was
# "unavailable" (RR-12 report, item 3). The mirror is kept here, full and read-only to the gateway; it is small.
# (Converting the checkout itself with `fetch --refetch` left objects missing and broke repack: don't.)
mirror="${CASCADE_ROOT:-/srv/cascade}/shared/mirror/repo.git"
if [ -z "${CASCADE_DEPLOY_SRC:-}" ]; then
  git config --system --get-all safe.directory | grep -qx "$mirror" || git config --system --add safe.directory "$mirror"
  if [ -d "$mirror" ]; then
    git -C "$mirror" fetch -q --prune origin || echo "[apply] warning: source mirror fetch failed (source_read may miss new branches)" >&2
  else
    git clone -q --mirror "$(git -C "$src" config --get remote.origin.url)" "$mirror" \
      || { rm -rf "$mirror"; echo "[apply] warning: source mirror clone failed" >&2; }
  fi
fi
git -C "$src" fetch -q origin "+refs/heads/*:refs/remotes/origin/*"
sha=$(git -C "$src" rev-parse --verify "$commit^{commit}")
prev=$(cat "$DEPLOYED" 2>/dev/null || echo none)

record() {  # record RESULT
  printf '%s\tby=%s\tcommit=%s\tprevious=%s\tsteps=%s\tunmerged=%s\trollback=%s\tresult=%s\n' \
    "$(date -u +%FT%TZ)" "$by" "$sha" "$prev" "${steps[*]:-all}" "${unmerged:--}" "${rollback:--}" "$1" >> "$LOG"
}
refuse() { record "refused: $1"; echo "refused: $1" >&2; exit 1; }

if ! git -C "$src" merge-base --is-ancestor "$sha" origin/main; then
  [ -n "$unmerged" ] || refuse "$sha is not on origin/main; merge it first, or pass --unmerged \"REASON\""
fi
if [ "$prev" != none ] && [ "$prev" != "$sha" ] && ! git -C "$src" merge-base --is-ancestor "$prev" "$sha" 2>/dev/null; then
  common=0; git -C "$src" merge-base "$prev" origin/main >/dev/null 2>&1 || common=$?        # 1: none; more: git cannot tell
  if [ "$common" = 1 ]; then
    [ -n "$rollback" ] || [ "$sha" = "$(git -C "$src" rev-parse origin/main)" ] || refuse "main has no history in common \
with the deployed commit $prev, and $sha is not main's tip; deploy the tip, or pass --rollback \"REASON\""
  else
    [ -n "$rollback" ] || refuse "$sha does not contain the deployed commit $prev (deploying it would remove changes); \
merge them, or pass --rollback \"REASON\""
  fi
fi

# Software rollback is not data restoration: a commit whose commission service does not keep this registry reads and
# writes another store, and there is none here to put back.
if [ -f "${CASCADE_COMMISSIONS_ROOT:-/srv/cascade-commissions}/repo/REGISTRY.json" ] \
   && ! git -C "$src" grep -qF REGISTRY.json "$sha" -- CascadeServer/research/cascade_research_service.py; then
  refuse "the commission service of $sha does not read the commission registry this host holds"
fi

record started
trap 'record "failed (step ${cur:-setup})"' ERR
git -C "$src" checkout -q --detach "$sha"
echo "[apply] at $sha (previous $prev)"
[ ${#steps[@]} -gt 0 ] || mapfile -t steps < <(cd "$src/CascadeServer/deploy" && ls [2-9][0-9]-*.sh | sed 's/\.sh$//')
for s in "${steps[@]}"; do
  f=$(ls "$src/CascadeServer/deploy/$s"*.sh 2>/dev/null | head -1); [ -n "$f" ] || { echo "no step $s" >&2; false; }
  cur=$(basename "$f"); echo "[apply] === $cur"; bash "$f"
done
trap - ERR
echo "$sha" > "$DEPLOYED"
record ok
