#!/usr/bin/env bash
# The Mathlib shelf for release workspaces (item 0b): shared/mathlib/<toolchain>--<mathlib rev>/ holds a compiled
# package tree (Mathlib and its dependencies, Mathlib's official cache) for every Mathlib revision a registered build
# names, with shelf.json recording the toolchain it was built with and each package's revision.
# Entries are taken from the foundation builds step 50 already made (hard links: no copy, no download); a revision no
# foundation has needs a registered build first (a `candidate` will do; notes T-2). Read-only to everyone else.
. "$(dirname "$0")/lib.sh"; need_root
store="$CASCADE_ROOT/shared/foundations"; shelf="$CASCADE_ROOT/shared/mathlib"
install -d -o cascade-lean -g cascade-lean -m 755 "$shelf"
for link in "$store"/*; do
  [ -L "$link" ] || continue
  real=$(readlink -f "$link"); proj="$real/project"
  [ -f "$proj/lake-manifest.json" ] && [ -d "$proj/.lake/packages/mathlib/.lake/build" ] || { log "$(basename "$link"): no compiled packages; skipped"; continue; }
  key=$(python3 -I - "$real/identity.json" "$proj/lake-manifest.json" <<'PY'
import json, sys
ident, man = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
sel = ident["toolchain"]["elan"]                                    # leanprover/lean4:v4.36.0
rev = next(p["rev"] for p in man["packages"] if p["name"] == "mathlib")
print(f"lean{sel.split(':v')[1]}--{rev}")
PY
)
  if [ -f "$shelf/$key/shelf.json" ]; then
    # hard links from step 50's repair usually fix the shelf too; this covers an entry that is not linked
    python3 -I -B "$REPO_DIR/CascadeServer/deploy/lake_hashes.py" "$shelf/$key/packages" > /tmp/cascade-shelf-hashes.json \
      || log "WARNING shelf $key: .hash files Lake cannot read remain (see /tmp/cascade-shelf-hashes.json)"
    log "shelf $key present"; continue
  fi
  log "shelf $key from $(basename "$link") (hard links)"
  tmp="$shelf/.tmp-$key"; rm -rf "$tmp"; install -d -o cascade-lean -g cascade-lean "$tmp"
  sudo -u cascade-lean cp -al "$proj/.lake/packages" "$tmp/packages"
  python3 -I - "$real/identity.json" "$proj/lake-manifest.json" "$(basename "$link")" > "$tmp/shelf.json" <<'PY'
import json, sys, time
ident, man = json.load(open(sys.argv[1])), json.load(open(sys.argv[2]))
print(json.dumps({"schema": "CASCADE-MATHLIB-SHELF-1", "toolchain": ident["toolchain"]["elan"],
                  "lean_commit": ident["toolchain"].get("lean_commit"), "from_build": sys.argv[3],
                  "packages": {p["name"]: p["rev"] for p in man["packages"]},
                  "made_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}, indent=1))
PY
  chown cascade-lean: "$tmp/shelf.json"; chmod 644 "$tmp/shelf.json"
  mv "$tmp" "$shelf/$key"
done
ls "$shelf"
