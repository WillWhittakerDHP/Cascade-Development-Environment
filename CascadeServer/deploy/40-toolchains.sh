#!/usr/bin/env bash
# Lean toolchains under one shared, read-only elan home owned by cascade-lean.
# Installed toolchains are checked against the exact release commits recorded in VERSIONS.json
# ("toolchains"); a mismatch is a refusal, never a substitution.
. "$(dirname "$0")/lib.sh"; need_root
ELAN_VERSION=v4.5.0
ELAN_SHA256=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4
export ELAN_HOME="$CASCADE_ROOT/shared/elan"
as_lean() { sudo -u cascade-lean env ELAN_HOME="$ELAN_HOME" HOME="$CASCADE_ROOT/shared" PATH="$ELAN_HOME/bin:/usr/bin:/bin" "$@"; }

if [ ! -x "$ELAN_HOME/bin/elan" ]; then
  log "elan $ELAN_VERSION"
  t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
  curl -fsSL -o "$t/elan.tgz" "https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-x86_64-unknown-linux-gnu.tar.gz"
  echo "$ELAN_SHA256  $t/elan.tgz" | sha256sum -c --quiet
  tar -xzf "$t/elan.tgz" -C "$t"; chown -R cascade-lean: "$t"
  as_lean "$t/elan-init" -y --no-modify-path --default-toolchain none >/dev/null
fi

python3 -I - "$REPO_DIR/VERSIONS.json" <<'EOF' > /tmp/cascade-toolchains.txt
import json, sys
for name, t in json.load(open(sys.argv[1]))["toolchains"].items():
    print(name, t["elan"], t["lean_commit"])
EOF
while read -r name sel commit; do
  as_lean elan toolchain install "$sel" >/dev/null 2>&1 || as_lean elan toolchain list | grep -q "^${sel}" || die "cannot install $sel"
  got=$(as_lean elan run "$sel" lean --version)
  case "$got" in *"commit $commit"*) log "$name ok: $got";; *) die "$name: expected commit $commit, got: $got";; esac
done < /tmp/cascade-toolchains.txt
chmod -R a+rX,go-w "$ELAN_HOME"
