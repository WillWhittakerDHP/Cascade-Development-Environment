#!/usr/bin/env bash
# One time only: the server's two copies of the development repository keep only the commits GitHub's has now.
. "$(dirname "$0")/lib.sh"; need_root
src=${CASCADE_DEPLOY_SRC:-/opt/cascade/src}; mirror=${CASCADE_ROOT:-/srv/cascade}/shared/mirror/repo.git
commits() { git -C "$1" cat-file --batch-all-objects --batch-check='%(objecttype)' | grep -c '^commit'; }
reached() { git -C "$1" rev-list --all HEAD | sort -u | wc -l; }
echo "mirror: $(commits "$mirror") commits, deploy checkout: $(commits "$src")"
git -C "$mirror" reflog expire --expire=now --all
git -C "$mirror" gc -q --prune=now
git -C "$mirror" fsck --connectivity-only >/dev/null
# The checkout is a partial clone, whose unreachable commits gc keeps: it gets a new store instead, under the same files.
sha=$(git -C "$src" rev-parse HEAD); new=$(mktemp -d "$src.new.XXXXXX"); trap 'rm -rf "$new"' EXIT
umask 022
git clone -q --filter=blob:none --no-checkout "$(git -C "$src" config --get remote.origin.url)" "$new/w"
git -C "$new/w" checkout -q --detach "$sha"
git -C "$new/w" for-each-ref --format='delete %(refname)' refs/heads | git -C "$new/w" update-ref --stdin
cp -p "$src/.git/config" "$new/w/.git/config"
[ ! -d "$src/.git/info" ] || cp -a "$src/.git/info/." "$new/w/.git/info/"
chmod --reference="$src/.git" "$new/w/.git"; chown -R --reference="$src/.git" "$new/w/.git"
mv "$src/.git" "$new/old"; mv "$new/w/.git" "$src/.git"
git -C "$src" update-index -q --refresh || true
[ -z "$(git -C "$src" status --porcelain --untracked-files=no)" ] || { echo "the checkout differs from $sha" >&2; exit 1; }
for g in "$mirror" "$src"; do
  a=$(commits "$g"); b=$(reached "$g"); echo "$g: $a commits, $b of them reached by a branch or tag"
  [ "$a" = "$b" ] || { echo "a commit nothing reaches is left in $g" >&2; exit 1; }
done
