#!/usr/bin/env bash
# Import the selected canonical archive's native tree into git as CASCADE/, byte-identical, or verify such an import.
#
#   scripts/import-native-source.sh dry-run            # extract to scratch, verify, report what git would track/ignore
#   scripts/import-native-source.sh apply              # copy into CASCADE/ + sources/N/NATIVE_MANIFEST.sha256, git add -f
#   scripts/import-native-source.sh verify-commit REV  # re-export CASCADE/ from commit REV and check it against N's manifest
#
# Changes nothing about source selection (VERSIONS.json). The archive is never edited.
# Exit 0 only if all 374 native files match N's native manifest exactly and nothing extra is tracked under CASCADE/.
set -euo pipefail
cd "$(dirname "$0")/.."
mode="${1:-dry-run}"
# CL-04 tool for ORIGINAL N's tree (CASCADE/, sources/N/NATIVE_MANIFEST.sha256): its identity comes from the
# registry entry N, never from whichever foundation is adopted.
read -r ARCHIVE ARCH_SHA MAN_SHA NFILES < <(python3 -I -B scripts/foundation.py show --foundation N --json | python3 -I -c '
import json, sys; v = json.load(sys.stdin)
print(v["archive"], v["archive_sha256"], v["native_manifest_sha256"], v["native_files"])')
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT

check_tree() {  # $1 = directory holding the native files, $2 = manifest path
  local d="$1" m listed present
  m="$(realpath "$2")"
  [ "$(sha256sum "$m" | cut -d' ' -f1)" = "$MAN_SHA" ] || { echo "FAIL manifest digest"; return 1; }
  listed=$(wc -l < "$m"); present=$(cd "$d" && find . -type f | wc -l)
  (cd "$d" && sha256sum -c --quiet "$m") || { echo "FAIL content mismatch"; return 1; }
  [ "$listed" = "$NFILES" ] && [ "$present" = "$NFILES" ] || { echo "FAIL counts listed=$listed present=$present expected=$NFILES"; return 1; }
  echo "ok: $present/$NFILES files match native manifest ${MAN_SHA:0:16}"
}

case "$mode" in
  dry-run|apply)
    [ "$(sha256sum "$ARCHIVE" | cut -d' ' -f1)" = "$ARCH_SHA" ] || { echo "FAIL archive digest"; exit 1; }
    echo "archive ok: ${ARCH_SHA:0:16}"
    python3 -I -c 'import sys,zipfile; zipfile.ZipFile(sys.argv[1]).extractall(sys.argv[2])' "$ARCHIVE" "$tmp/x"
    check_tree "$tmp/x/NATIVE" "$tmp/x/NATIVE_MANIFEST.sha256"
    echo "files git would ignore without -f (tracked anyway, byte-identical):"
    (cd "$tmp/x/NATIVE" && find . -type f | sed 's|^\./|CASCADE/|') | git check-ignore --no-index --stdin || echo "  (none)"
    echo "symlinks: $(find "$tmp/x/NATIVE" -type l | wc -l); executables: $(find "$tmp/x/NATIVE" -type f -perm -u+x | wc -l)"
    echo "not representable in git: file mtimes (ZIP 2-s times). Consequence: the shipped .pyc caches are stale on any"
    echo "checkout, exactly as on any extraction (F1); run N's Python checks on a scratch export or with -I -B -X pycache_prefix=."
    if [ "$mode" = apply ]; then
      [ ! -e CASCADE ] || { echo "FAIL CASCADE/ already exists: verify it instead of re-importing"; exit 1; }
      cp -a "$tmp/x/NATIVE" CASCADE
      cp "$tmp/x/NATIVE_MANIFEST.sha256" sources/N/NATIVE_MANIFEST.sha256
      check_tree CASCADE sources/N/NATIVE_MANIFEST.sha256
      git add -f CASCADE sources/N/NATIVE_MANIFEST.sha256
      echo "staged $(git diff --cached --name-only -- CASCADE | wc -l) files under CASCADE/ (commit separately: import only)"
    fi ;;
  verify-commit)
    rev="${2:?usage: verify-commit REV}"
    git archive "$rev" CASCADE sources/N/NATIVE_MANIFEST.sha256 | tar -x -C "$tmp"
    tracked=$(git ls-tree -r --name-only "$rev" -- CASCADE | wc -l)
    [ "$tracked" = "$NFILES" ] || { echo "FAIL $tracked files tracked under CASCADE/ at $rev"; exit 1; }
    check_tree "$tmp/CASCADE" "$tmp/sources/N/NATIVE_MANIFEST.sha256"
    echo "commit $(git rev-parse "$rev") reproduces the native tree of archive ${ARCH_SHA:0:16} byte-for-byte" ;;
  *) echo "usage: $0 dry-run | apply | verify-commit REV"; exit 2 ;;
esac
