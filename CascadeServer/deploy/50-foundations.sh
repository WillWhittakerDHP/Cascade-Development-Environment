#!/usr/bin/env bash
# Build every registered computational build not already present (or those named in $CASCADE_FOUNDATIONS).
# Builds run as cascade-lean into the shared store; existing builds with the same build id are reused.
. "$(dirname "$0")/lib.sh"; need_root
export ELAN_HOME="$CASCADE_ROOT/shared/elan"
store="$CASCADE_ROOT/shared/foundations"
names=${CASCADE_FOUNDATIONS:-$(python3 -I -c "import json;print(' '.join(json.load(open('$REPO_DIR/VERSIONS.json'))['cascade']['builds']))")}
# cascade-lean needs a private readable copy of the repository at this commit (archives + scripts).
snap="$CASCADE_ROOT/shared/mirror/deploy-src"
rm -rf "$snap"; install -d -o cascade-lean -g cascade-lean "$snap"
git -C "$REPO_DIR" archive HEAD VERSIONS.json scripts sources CascadeServer/deploy | tar -x -C "$snap"
git -C "$REPO_DIR" rev-parse HEAD > "$snap/COMMIT"; chown -R cascade-lean: "$snap"
for n in $names; do
  if [ -L "$store/$n" ] && [ -z "${CASCADE_FORCE:-}" ]; then log "$n present: $(readlink "$store/$n")"; continue; fi
  log "building $n (this compiles the foundation; Mathlib comes from its official cache)"
  rc=0
  sudo -u cascade-lean env ELAN_HOME="$ELAN_HOME" HOME="$CASCADE_ROOT/shared" CASCADE_REPO_COMMIT="$(cat "$snap/COMMIT")" \
    python3 -I -B "$snap/CascadeServer/deploy/foundation_build.py" "$snap" "$n" "$store" ${CASCADE_FORCE:+--force} || rc=$?
  case $rc in 0) log "$n verified";; 2) log "$n published as INCOMPATIBLE (see identity.json)";; *) die "$n build failed ($rc)";; esac
done
# T-2: the registry's build statuses must agree with what this server built (a contradiction stops the deploy).
python3 -I "$REPO_DIR/scripts/cascade_versions.py" --reconcile "$store" > /tmp/cascade-reconcile.json || {
  cat /tmp/cascade-reconcile.json; die "registry and server disagree about a build's status (VERSIONS.json vs identity.json)"; }
python3 -I -c "import json;[print('[50] notice:', n) for n in json.load(open('/tmp/cascade-reconcile.json'))['notices']]"
active=$(python3 -I "$REPO_DIR/scripts/cascade_versions.py" | python3 -I -c "import json,sys;print(json.load(sys.stdin)['ordinary_build'])")
[ -L "$store/$active" ] || die "ordinary build $active of the active release is not present"
st=$(python3 -I -c "import json;print(json.load(open('$store/$active/identity.json'))['status'])")
[ "$st" = verified-build ] || die "ordinary build $active did not verify on this host ($st)"
log "active release ordinary build $active -> $(readlink "$store/$active")"
