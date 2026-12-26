#!/usr/bin/env bash
# Bring the host to the configuration recorded at a repository commit.
#   sudo /opt/cascade/src/CascadeServer/deploy/apply.sh [--by NAME] [--expect COMMIT] [--unmerged REASON] [--rollback REASON] COMMIT [STEP ...]
#   sudo /opt/cascade/src/CascadeServer/deploy/apply.sh --log [N]      the last N deploys (default 20)
#   sudo /opt/cascade/src/CascadeServer/deploy/apply.sh --fits COMMIT  whether --rollback would take COMMIT now, and why not;
#                                                                      changes and fetches nothing
# Fetches COMMIT into /opt/cascade/src (root-owned), checks it out detached, then runs the named steps
# (default: every numbered step from 20 on; 00/10 are one-time access steps run explicitly).
#
# Deploy discipline (one deployer at a time; only what is merged):
#   * One deploy at a time: a second apply.sh while one runs is refused, never queued.
#   * COMMIT is a commit id: a branch or tag of that name is never taken for one.
#   * COMMIT must be on GitHub's main. Anything else needs --unmerged "REASON" (an emergency fix, a test).
#   * COMMIT must contain the commit deployed now, so a deploy never silently removes someone else's change.
#     Going back needs --rollback "REASON", and works without GitHub when the full COMMIT and its files are here.
#   * With --expect, the commit deployed now must be that one (cascade-ops passes it for a planned deploy).
#   * Every attempt is appended to /var/log/cascade/deploy.log: time, who, commit, previous commit, steps,
#     overrides and result. /etc/cascade/DEPLOYED_COMMIT records the commit only after every step succeeded.
set -euo pipefail
[ "$(id -u)" = 0 ] || [ -n "${CASCADE_DEPLOY_SRC:-}" ] || { echo "run as root" >&2; exit 1; }
LOG=${CASCADE_DEPLOY_LOG:-/var/log/cascade/deploy.log}          # overrides exist for tests only
DEPLOYED=${CASCADE_DEPLOYED_FILE:-/etc/cascade/DEPLOYED_COMMIT}
install -d -m 755 "$(dirname "$LOG")"

if [ "${1:-}" = --log ]; then tail -n "${2:-20}" "$LOG" 2>/dev/null || echo "(no deploys logged yet)"; exit 0; fi

by=${SUDO_USER:-root}; unmerged=""; rollback=""; fits=""; expect=""
while [ $# -gt 0 ]; do case "$1" in
  --by) by="$2 (${SUDO_USER:-root})"; shift 2 ;;
  --expect) expect=${2:?--expect needs a commit}; shift 2 ;;
  --unmerged) unmerged=${2:?--unmerged needs a reason}; shift 2 ;;
  --rollback) rollback=${2:?--rollback needs a reason}; shift 2 ;;
  --fits) fits=1; rollback="asking"; shift ;;
  --*) echo "unknown option $1" >&2; exit 1 ;;
  *) break ;;
esac; done
commit=${1:?a commit id}; shift || true
steps=("$@")
main=refs/remotes/origin/main                # in full: a tag named origin/main would be taken before the branch

exec 9>"${CASCADE_DEPLOY_LOCK:-/run/cascade-deploy.lock}"
# e2e holds the same lock while it runs (tests/e2e.sh), so a deploy can't restart services under the tests.
[ -n "$fits" ] || flock -n 9 || { echo "refused: another deploy or an e2e run holds the deploy lock (see $LOG; cascade-ops status); wait for it to finish" >&2; exit 1; }

src=${CASCADE_DEPLOY_SRC:-/opt/cascade/src}
[ -n "${CASCADE_DEPLOY_SRC:-}" ] || git config --system --get-all safe.directory | grep -qx "$src" || git config --system --add safe.directory "$src"
# `source_read`/`source_list` read pinned commits first from a full mirror, $CASCADE_ROOT/shared/mirror/repo.git
# (gateway core.MIRROR), then from this checkout. The checkout is a partial clone (blob:none) and the gateway never
# fetches lazily, so without the mirror a file pinned on another branch (lab/rr*, recovery*/*, research/*) was
# "unavailable" (RR-12 report, item 3). The mirror is kept here, full and read-only to the gateway; it is small.
# (Converting the checkout itself with `fetch --refetch` left objects missing and broke repack: don't.)
mirror="${CASCADE_ROOT:-/srv/cascade}/shared/mirror/repo.git"
if [ -z "${CASCADE_DEPLOY_SRC:-}" ] && [ -z "$fits" ]; then
  git config --system --get-all safe.directory | grep -qx "$mirror" || git config --system --add safe.directory "$mirror"
  if [ -d "$mirror" ]; then
    timeout 600 git -C "$mirror" fetch -q --no-tags --prune origin || echo "[apply] warning: source mirror fetch failed (source_read may miss new branches)" >&2
  else
    git clone -q --mirror "$(git -C "$src" config --get remote.origin.url)" "$mirror" \
      || { rm -rf "$mirror"; echo "[apply] warning: source mirror clone failed" >&2; }
  fi
fi
sha=-
prev=$(cat "$DEPLOYED" 2>/dev/null || echo none)

record() {  # record RESULT
  printf '%s\tby=%s\tcommit=%s\tprevious=%s\tsteps=%s\tunmerged=%s\trollback=%s\tresult=%s\n' \
    "$(date -u +%FT%TZ)" "$by" "$sha" "$prev" "${steps[*]:-all}" "${unmerged:--}" "${rollback:--}" "$1" >> "$LOG"
}
refuse() { [ -n "$fits" ] || record "refused: $1"; echo "refused: $1" >&2; exit 1; }

[[ $commit =~ ^[0-9a-f]{7,40}$ ]] || refuse "COMMIT must be a commit id (7 to 40 lowercase hexadecimal digits), not the name of a branch or tag"
[ -n "$fits" ] || git -C "$src" for-each-ref --format='delete %(refname)' refs/tags/origin | git -C "$src" update-ref --stdin
fetched=1
[ -n "$fits" ] || timeout 600 git -C "$src" fetch -q --no-tags origin "+refs/heads/*:refs/remotes/origin/*" || fetched=""
# The commits whose id begins so. rev-parse alone would take a branch or tag of that name first.
mapfile -t ids < <(git -C "$src" rev-parse --disambiguate="$commit" | git -C "$src" cat-file --batch-check='%(objecttype) %(objectname)' | sed -n 's/^commit //p')
if [ ${#ids[@]} -ne 1 ]; then refuse "$commit is ${#ids[@]} commits of this server's copy of the repository; give the full id of one on main"; fi
sha=${ids[0]}
if [ -z "$fetched" ]; then
  [ -n "$rollback" ] && [ "$commit" = "$sha" ] && git -C "$src" merge-base --is-ancestor "$sha" "$main" \
    || refuse "GitHub could not be read, and only going back (--rollback) to a full commit id already on this server's copy of main does without it"
  absent=$(git -C "$src" rev-list --objects --missing=print --no-walk "$sha" 2>&1 | grep -v '^[0-9a-f]' || true)
  [ -z "$absent" ] || refuse "GitHub could not be read, and this server does not hold every file of $sha"
  echo "[apply] warning: GitHub could not be read; going back with what is here" >&2
fi

[ -z "$expect" ] || [ "$prev" = "$expect" ] || refuse "planned over $expect, but $prev is deployed now; plan again"
if ! git -C "$src" merge-base --is-ancestor "$sha" "$main"; then
  [ -n "$unmerged" ] || refuse "$sha is not on origin/main; merge it first, or pass --unmerged \"REASON\""
fi
if [ "$prev" != none ] && [ "$prev" != "$sha" ] && ! git -C "$src" merge-base --is-ancestor "$prev" "$sha" 2>/dev/null; then
  [ -n "$rollback" ] || refuse "$sha does not contain the deployed commit $prev (deploying it would remove changes); \
merge them, or pass --rollback \"REASON\""
fi

# Software rollback is not data restoration: a commit whose commission service does not keep this registry reads and
# writes another store, and there is none here to put back.
if [ -f "${CASCADE_COMMISSIONS_ROOT:-/srv/cascade-commissions}/repo/REGISTRY.json" ] \
   && ! git -C "$src" grep -qF REGISTRY.json "$sha" -- CascadeServer/research/cascade_research_service.py; then
  refuse "the commission service of $sha does not read the commission registry this host holds"
fi

# Permissions given and withdrawn on the Owner's page are read by the gateway that keeps them (access.py). An earlier gateway
# lets every `ops` connection read, check and deploy, withdrawn or not. While each still holds exactly that or more, with no
# end, nothing would widen, and a first deploy that fails after step 60 can still be undone.
narrowed() {
  python3 -I - "${CASCADE_ROOT:-/srv/cascade}/state/gateway/access.json" <<'PY'
import json, sys
try:
    held = [c["grants"] for c in json.load(open(sys.argv[1]))["connections"].values()]
    whole = all(k in g and g[k]["expires_at"] is None for g in held for k in ("read", "check", "deploy:cascade", "deploy:scheduler"))
except FileNotFoundError:
    whole = True
except Exception:
    whole = False
sys.exit(whole)
PY
}
grants=CascadeServer/gateway/cascade_gateway/access.py
if ! git -C "$src" cat-file -e "$sha:$grants" 2>/dev/null && { git -C "$src" cat-file -e "$prev:$grants" 2>/dev/null || narrowed; }; then
  refuse "the gateway of $sha does not read the permissions this host holds: withdrawn ones would work again"
fi
if [ -n "$fits" ]; then echo "$sha"; exit 0; fi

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
