#!/usr/bin/env bash
# Fetch CascadeRuntime artifacts from this repository's PRIVATE release and verify them before use.
# usage: scripts/fetch-runtime.sh [--minimal|--full] DEST_DIR      (default --minimal)
#        scripts/fetch-runtime.sh --from-dir LOCAL_DIR [--minimal|--full] DEST_DIR   (offline: copy + verify)
# Identities come from VERSIONS.json (committed); every file is checked against BUNDLE.json, whose own digest is
# pinned in VERSIONS.json.  Nothing is extracted here: `cascadelab up --bundle DEST` re-verifies and installs.
# Exit: 0 ok · 3 asset unavailable (auth/missing release) · 1 digest mismatch.  Never falls back to upstream.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
mode=minimal; from=""
while [ $# -gt 1 ]; do case "$1" in
  --minimal) mode=minimal; shift;; --full) mode=full; shift;;
  --from-dir) from="$2"; shift 2;; *) break;; esac; done
dest="${1:?DEST_DIR}"; mkdir -p "$dest"
# A Claude Code cloud environment's setup script runs before the session exports its GitHub stand-in token, and gh
# refuses to send any request without one (acceptance run 2026-12-01-1: "fetch: unavailable" in 0 s). Claude's
# GitHub proxy supplies the real credentials, so a non-secret placeholder is enough. It is never a real token; where
# no such proxy exists the request simply fails (exit 3) as before.
if [ -z "$from" ] && [ -z "${GH_TOKEN:-}${GITHUB_TOKEN:-}" ]; then export GH_TOKEN=cascade-proxy-placeholder; fi
read_v() { python3 -I -c "import json,sys; v=json.load(open('$here/VERSIONS.json')); print(eval(sys.argv[1]))" "$1"; }
repo="$(read_v "v['runtime']['release']['repository']")"
tag="$(read_v "v['runtime']['release']['tag']")"
bundle_sha="$(read_v "v['runtime']['bundle_json_sha256']")"
get() {  # get NAME -> $dest/NAME
  local n="$1"
  if [ -n "$from" ]; then cp "$from/$n" "$dest/$n"; return; fi
  local id
  if ! command -v gh >/dev/null 2>&1; then   # gh absent (e.g. an environment setup phase): plain HTTPS to the API
    local api="https://api.github.com/repos/$repo/releases/tags/$tag"
    id="$(curl -fsS -m 60 -H "Accept: application/vnd.github+json" "$api" 2>/dev/null | python3 -I -c "import json,sys; print(next((a['id'] for a in json.load(sys.stdin)['assets'] if a['name']==sys.argv[1]), ''))" "$n" 2>/dev/null || true)"
    if [ -z "$id" ]; then echo "UNAVAILABLE: release $tag asset $n via HTTPS (no gh; private repository or no network)" >&2; exit 3; fi
    curl -fsSL -m 1800 -H "Accept: application/octet-stream" "https://api.github.com/repos/$repo/releases/assets/$id" -o "$dest/$n.part" || { echo "UNAVAILABLE: download of $n failed" >&2; exit 3; }
    mv "$dest/$n.part" "$dest/$n"; return
  fi
  id="$(gh api "repos/$repo/releases/tags/$tag" --jq ".assets[] | select(.name==\"$n\") | .id" 2>/dev/null || true)"
  [ -n "$id" ] || id="$(gh api "repos/$repo/releases" --jq ".[] | select(.tag_name==\"$tag\") | .assets[] | select(.name==\"$n\" and .state==\"uploaded\") | .id" 2>/dev/null | head -1 || true)"
  if [ -z "$id" ]; then echo "UNAVAILABLE: release $tag asset $n (missing release, or no authenticated access)" >&2; exit 3; fi
  gh api -H "Accept: application/octet-stream" "repos/$repo/releases/assets/$id" > "$dest/$n.part" || { echo "UNAVAILABLE: download of $n failed" >&2; exit 3; }
  mv "$dest/$n.part" "$dest/$n"
}
t0=$(date +%s)
get BUNDLE.json
got="$(sha256sum "$dest/BUNDLE.json" | cut -d' ' -f1)"
[ "$got" = "$bundle_sha" ] || { echo "MISMATCH: BUNDLE.json $got != pinned $bundle_sha" >&2; exit 1; }
kinds="lean deps-src deps-native n-build closure"; [ "$mode" = full ] && kinds="lean deps-src deps-native n-build mathlib-cache"
files="$(python3 -I - "$dest/BUNDLE.json" $kinds <<'PY'
import json, sys
b = json.load(open(sys.argv[1]))["artifacts"]
for k in sys.argv[2:]:
    a = b[k]
    print("\n".join(a.get("parts") or [a["file"]]))
PY
)"
for f in $files; do get "$f" & done; wait
python3 -I - "$dest" $kinds <<'PY'
import hashlib, json, sys, pathlib
d = pathlib.Path(sys.argv[1]); b = json.load(open(d / "BUNDLE.json"))["artifacts"]; bad = []
for k in sys.argv[2:]:
    a = b[k]; h = hashlib.sha256(); n = 0
    for p in a.get("parts") or [a["file"]]:
        with open(d / p, "rb") as f:
            for c in iter(lambda: f.read(1 << 20), b""):
                h.update(c); n += len(c)
    ok = h.hexdigest() == a["sha256"] and n == a["bytes"]
    print(f"{'OK ' if ok else 'BAD'} {k:13s} {a['sha256'][:16]}… {n} bytes")
    bad += [] if ok else [k]
sys.exit(1 if bad else 0)
PY
echo "fetched $mode runtime ($kinds) in $(( $(date +%s) - t0 )) s → $dest"
