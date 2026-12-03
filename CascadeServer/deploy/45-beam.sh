#!/usr/bin/env bash
# Lean Beam for toolchains that do not bundle it (Lean 4.36+ ships lean-beam-mcp in the toolchain itself).
# Installs the tagged Lean Beam release into the shared, read-only $CASCADE_ROOT/shared/beam for every registered
# toolchain without a bundled Beam. Beam v0.2.0 validates 4.34.1 and 4.35.0 and supports the 4.34–4.36 line.
. "$(dirname "$0")/lib.sh"; need_root
BEAM_TAG=v0.2.0; BEAM_COMMIT=0f8ec71eb87def8bfc5db4d35c4ac5fef16cb705
B="$CASCADE_ROOT/shared/beam"; E="$CASCADE_ROOT/shared/elan"
install -d -o cascade-lean -g cascade-lean "$B" "$B/home"
need=$(python3 -I - "$REPO_DIR/VERSIONS.json" "$E" <<'PY'
import json, sys, os
v = json.load(open(sys.argv[1]))
for t in v["toolchains"].values():
    d = os.path.join(sys.argv[2], "toolchains", t["elan"].replace("/", "--").replace(":", "---"), "bin", "lean-beam-mcp")
    if not os.path.exists(d): print("--toolchain", t["elan"], end=" ")
PY
)
[ -n "$need" ] || { log "every toolchain bundles Beam"; exit 0; }
as_lean() { sudo -u cascade-lean env HOME="$B/home" ELAN_HOME="$E" PATH="$E/bin:/usr/bin:/bin" BEAM_INSTALL_ROOT="$B/install" "$@"; }
[ -d "$B/src/.git" ] || as_lean git clone -q --branch "$BEAM_TAG" --depth 1 https://github.com/leanprover/lean-beam "$B/src"
[ "$(as_lean git -C "$B/src" rev-parse HEAD)" = "$BEAM_COMMIT" ] || die "Lean Beam checkout is not $BEAM_TAG ($BEAM_COMMIT)"
if [ ! -x "$B/home/.local/bin/lean-beam-mcp" ] || [ -n "${CASCADE_FORCE:-}" ]; then
  log "building Lean Beam $BEAM_TAG for: $need"
  (cd "$B/src" && as_lean ./scripts/install-beam.sh --dont-ask $need >/dev/null)
fi
chmod -R a+rX,go-w "$B"
log "Lean Beam $BEAM_TAG: $(as_lean "$B/home/.local/bin/lean-beam" --version 2>/dev/null | head -1)"
