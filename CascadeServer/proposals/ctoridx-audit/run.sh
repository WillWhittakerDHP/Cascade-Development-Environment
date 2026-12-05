#!/usr/bin/env bash
# Runs every control against the reverted exemption ("old") and the regenerate-and-compare check ("new").
#   LEAN=/path/to/lean-4.36.0/bin/lean bash run.sh
set -u; here=$(cd "$(dirname "$0")" && pwd); tmp=$(mktemp -d)
for f in "$here"/controls/*.lean; do n=$(basename "$f" .lean)
  { cat "$here/Prelude.lean"; echo; cat "$f"; printf '\n#audit_old\n#audit_new\n'; } > "$tmp/$n.lean"
  echo "=== $n"; "${LEAN:-lean}" "$tmp/$n.lean" 2>&1 | sed -E 's/^[^:]*:[0-9]+:[0-9]+: //' | grep -v '^\s*$'
done; rm -rf "$tmp"
