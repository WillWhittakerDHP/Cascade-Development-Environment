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
# A job reads its build's Lean source (the build's own project) with the manifest that lists it: the manifest is laid
# down beside every build a workspace can be pinned to, from the archive the build names.
python3 -I "$DEPLOY_DIR/source_manifests.py" "$REPO_DIR" "$store" || die "a build has no source manifest"
# E2: every verified build carries Lake's standard check in identity.json. A build made before that gets it once,
# on a scratch overlay of its project (the store is never written except this one field). Recorded, never blocking.
for n in $names; do
  [ -L "$store/$n" ] || continue
  d=$(readlink -f "$store/$n")
  python3 -I -c "import json,sys;i=json.load(open(sys.argv[1]));sys.exit(0 if i.get('status')=='verified-build' and not i.get('lake_check') else 1)" "$d/identity.json" || continue
  log "lake check for $n (once; tens of minutes)"
  w="$CASCADE_ROOT/scratch/lake-check/$(basename "$d")"; umount "$w/merged" 2>/dev/null || true; rm -rf "$w"
  install -d -m 0700 "$w/work"; install -d -o cascade-lean -g cascade-lean "$w/upper" "$w/merged" "$w/out"
  mount -t overlay overlay -o "lowerdir=$d/project,upperdir=$w/upper,workdir=$w/work,redirect_dir=off,metacopy=off" "$w/merged"
  rc=0; sudo -u cascade-lean env ELAN_HOME="$ELAN_HOME" HOME="$CASCADE_ROOT/shared" \
    python3 -I -B "$snap/CascadeServer/deploy/foundation_build.py" --lake-check "$w/merged" "$w/out/lake-check.json" || rc=$?
  umount "$w/merged" || true
  if [ -s "$w/out/lake-check.json" ]; then
    python3 -I - "$d/identity.json" "$w/out/lake-check.json" <<'PY'
import json, os, stat, sys
p, rec = sys.argv[1], json.load(open(sys.argv[2]))
i = json.load(open(p)); i["lake_check"] = rec
mode = os.stat(p).st_mode; os.chmod(p, mode | stat.S_IWUSR)
open(p, "w").write(json.dumps(i, indent=1) + "\n"); os.chmod(p, mode)
PY
    acc=$(python3 -I -c "import json,sys;print(json.load(open(sys.argv[1]))['accepted'])" "$w/out/lake-check.json")
    [ "$acc" = True ] && log "$n: lake check accepted" || log "WARNING $n: lake check NOT accepted (see identity.json lake_check)"
  else
    log "WARNING $n: lake check did not run ($rc)"
  fi
  rm -rf "$w"
done
# Lake `.hash` files the Mathlib cache wrote without their leading zero: Lake rejects them, tries to rewrite them in
# this read-only store and fails with EACCES (Beam's setup-file for `import Mathlib`, 10 Dec 2026). Builds made
# since are normalized before sealing; this repairs earlier ones in place (same inode, so the shelf's hard links
# are repaired too). Idempotent; an unrepairable file is reported, not fatal.
for n in $names; do
  [ -L "$store/$n" ] || continue
  d=$(readlink -f "$store/$n")
  [ -d "$d/project/.lake" ] || continue
  python3 -I -B "$REPO_DIR/CascadeServer/deploy/lake_hashes.py" "$d/project" > /tmp/cascade-lake-hashes.json \
    || log "WARNING $n: .hash files Lake cannot read remain (see /tmp/cascade-lake-hashes.json)"
  python3 -I -c "import json,sys;r=json.load(open(sys.argv[1]))[0];[print('[50] $n: repaired', x['file']) for x in r['repaired']]" /tmp/cascade-lake-hashes.json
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
