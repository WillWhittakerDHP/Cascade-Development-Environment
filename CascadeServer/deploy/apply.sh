#!/usr/bin/env bash
# Bring the host to the configuration recorded at a repository commit.
#   sudo /opt/cascade/src/CascadeServer/deploy/apply.sh COMMIT [STEP ...]
# Fetches COMMIT into /opt/cascade/src (root-owned), checks it out detached, then runs the named steps
# (default: every numbered step from 20 on; 00/10 are one-time access steps run explicitly).
set -euo pipefail
[ "$(id -u)" = 0 ] || { echo "run as root" >&2; exit 1; }
commit=${1:?commit or ref}; shift || true
src=/opt/cascade/src
git config --system --get-all safe.directory | grep -qx "$src" || git config --system --add safe.directory "$src"
git -C "$src" fetch -q origin "+refs/heads/*:refs/remotes/origin/*"
git -C "$src" checkout -q --detach "$commit"
echo "[apply] at $(git -C "$src" rev-parse HEAD)"
steps=("$@")
[ ${#steps[@]} -gt 0 ] || mapfile -t steps < <(cd "$src/CascadeServer/deploy" && ls [2-9][0-9]-*.sh | sed 's/\.sh$//')
for s in "${steps[@]}"; do
  f=$(ls "$src/CascadeServer/deploy/$s"*.sh 2>/dev/null | head -1); [ -n "$f" ] || { echo "no step $s" >&2; exit 1; }
  echo "[apply] === $(basename "$f")"; bash "$f"
done
git -C "$src" rev-parse HEAD > /etc/cascade/DEPLOYED_COMMIT
