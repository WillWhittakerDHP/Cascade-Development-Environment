#!/usr/bin/env bash
# Fetch the selected foundation's CascadeRuntime artifacts from this repository's releases and verify them.
# usage: scripts/fetch-runtime.sh [--foundation ID] [--minimal|--full] [--from-dir LOCAL_DIR] [DEST_DIR]
#   DEST_DIR defaults to the foundation's bundle directory under $CASCADE_HOME (scripts/foundation.py get bundle_dir).
#   --from-dir copies from a local directory instead of downloading (offline); digests are checked the same way.
# The foundation (default: the source of VERSIONS.json `cascade.active_release`) supplies the release, the pinned BUNDLE.json digest and the
# runtime lock.  An artifact may live in another immutable release (its `origin` in BUNDLE.json): N-r2 reuses the
# CascadeRuntime 1.0.0 Lean, package and Mathlib assets and adds its own n-build and closure.  Files already present with the right
# whole-artifact digest are reused, never downloaded again.  Every artifact is also checked against the lock.
# Nothing is extracted here: `cascade-runtime provision --bundle DEST` (or `cascadelab up`) re-verifies and installs.
# Exit: 0 ok · 3 asset unavailable (auth/missing release) · 1 digest mismatch · 2 bad usage/registry.
# Never falls back to another foundation's resources or to upstream.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
mode=minimal; from=""; fnd=""
while [ $# -gt 0 ]; do case "$1" in
  --minimal) mode=minimal; shift;; --full) mode=full; shift;;
  --from-dir) from="$2"; shift 2;; --foundation) fnd="$2"; shift 2;;
  --historical) echo "use scripts/research-lean.py --historical for historical runtime routes" >&2; exit 2;;
  -*) echo "unknown option $1" >&2; exit 2;; *) break;; esac; done
F() { python3 -I -B "$here/scripts/foundation.py" get "$1" ${fnd:+--foundation "$fnd"}; }
fid="$(F id)" || exit 2
dest="${1:-$(F bundle_dir)}"; mkdir -p "$dest"
# A Claude Code cloud environment's setup script runs before the session exports its GitHub stand-in token, and gh
# refuses to send any request without one (acceptance run 2026-12-01-1: "fetch: unavailable" in 0 s). Claude's
# GitHub proxy supplies the real credentials, so a non-secret placeholder is enough. It is never a real token; where
# no such proxy exists the request simply fails (exit 3) as before.
# Only behind that proxy: sent directly to GitHub, the placeholder just earns "Bad credentials" (acceptance diagnostic).
if [ -z "$from" ] && [ -z "${GH_TOKEN:-}${GITHUB_TOKEN:-}" ] && [ -n "${HTTPS_PROXY:-${https_proxy:-}}" ]; then
  export GH_TOKEN=cascade-proxy-placeholder; fi
repo="$(python3 -I -c 'import json,sys; print(json.loads(sys.argv[1])["repository"])' "$(F release)")"
tag="$(python3 -I -c 'import json,sys; print(json.loads(sys.argv[1])["tag"])' "$(F release)")"
bundle_sha="$(F bundle_json_sha256)"; lock="$(F lock_path)"
get() {  # get NAME TAG -> $dest/NAME   (digests are checked afterwards whichever route delivered the bytes)
  local n="$1" t="$2" id=""
  if [ -n "$from" ]; then cp "$from/$n" "$dest/$n"; return; fi
  if command -v gh >/dev/null 2>&1; then
    id="$(gh api "repos/$repo/releases/tags/$t" --jq ".assets[] | select(.name==\"$n\") | .id" 2>/dev/null || true)"
    [[ "$id" =~ ^[0-9]+$ ]] || id=""      # an error body is not an asset id (acceptance diagnostic, 2026-12-01)
    if [ -z "$id" ]; then
      id="$(gh api "repos/$repo/releases" --jq ".[] | select(.tag_name==\"$t\") | .assets[] | select(.name==\"$n\" and .state==\"uploaded\") | .id" 2>/dev/null | head -1 || true)"
      [[ "$id" =~ ^[0-9]+$ ]] || id=""
    fi
    if [ -n "$id" ] && gh api -H "Accept: application/octet-stream" "repos/$repo/releases/assets/$id" > "$dest/$n.part" 2>/dev/null; then
      mv "$dest/$n.part" "$dest/$n"; return
    fi
  fi
  # No usable API access (an environment setup phase has no proxy and no credentials): the public download URL.
  if curl -fsSL -m 1800 "https://github.com/$repo/releases/download/$t/$n" -o "$dest/$n.part" 2>/dev/null; then
    mv "$dest/$n.part" "$dest/$n"; return
  fi
  rm -f "$dest/$n.part"
  echo "UNAVAILABLE: release $t asset $n (no authenticated API access and no public download)" >&2; return 3
}
t0=$(date +%s)
if [ ! -f "$dest/BUNDLE.json" ] || [ "$(sha256sum "$dest/BUNDLE.json" | cut -d' ' -f1)" != "$bundle_sha" ]; then
  rm -f "$dest/BUNDLE.json"; get BUNDLE.json "$tag" || exit 3
fi
got="$(sha256sum "$dest/BUNDLE.json" | cut -d' ' -f1)"
[ "$got" = "$bundle_sha" ] || { echo "MISMATCH: $fid BUNDLE.json $got != pinned $bundle_sha" >&2; exit 1; }
kinds="$(python3 -I -c 'import json,sys; print(" ".join(json.loads(sys.argv[1])))' "$(F ${mode}_kinds)")"
# Plan: which parts each artifact needs, from which release, and which are already present and verified.
plan="$(python3 -I - "$dest" "$lock" "$tag" $kinds <<'PY'
import hashlib, json, sys, pathlib
d, lock, tag = pathlib.Path(sys.argv[1]), json.load(open(sys.argv[2])), sys.argv[3]
b = json.load(open(d / "BUNDLE.json"))["artifacts"]
for k in sys.argv[4:]:
    if k not in b:
        sys.exit(f"BUNDLE.json has no artifact {k!r}")
    a = b[k]; parts = a.get("parts") or [a["file"]]
    want = lock["lean"]["official_sha256"] if k == "lean" else (lock.get("artifacts", {}).get(k) or {}).get("sha256")
    if want != a["sha256"]:
        sys.exit(f"BUNDLE.json artifact {k} {a['sha256'][:16]}… is not the one the runtime lock pins ({str(want)[:16]}…)")
    for p in parts:                                   # asset names come from a pinned index; still refuse paths
        if "/" in p or p.startswith("."):
            sys.exit(f"unsafe asset name {p!r}")
    have = all((d / p).is_file() for p in parts)
    if have:
        h = hashlib.sha256()
        for p in parts:
            with open(d / p, "rb") as f:
                for c in iter(lambda: f.read(1 << 20), b""):
                    h.update(c)
        have = h.hexdigest() == a["sha256"]
    t = (a.get("origin") or {}).get("tag") or tag
    for p in parts:
        print(f"{'have' if have else 'need'} {t} {p}")
PY
)" || { echo "$plan" >&2; exit 1; }
pids=()
while read -r state t f; do
  if [ "$state" = need ]; then rm -f "$dest/$f"; get "$f" "$t" & pids+=($!); else echo "reuse $f (verified)"; fi
done <<< "$plan"
rc=0; for p in "${pids[@]}"; do wait "$p" || rc=3; done
[ "$rc" = 0 ] || exit 3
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
    print(f"{'OK ' if ok else 'BAD'} {k:13s} {a['sha256'][:16]}… {n} bytes  (release {(a.get('origin') or {}).get('tag', 'own')})")
    bad += [] if ok else [k]
sys.exit(1 if bad else 0)
PY
echo "fetched $fid $mode runtime ($kinds) in $(( $(date +%s) - t0 )) s → $dest"
