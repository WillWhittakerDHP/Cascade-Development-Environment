#!/usr/bin/env bash
# The restore drill (cascade-backup drill) on a throwaway tree: no server, no root paths touched.
#   bash CascadeServer/tests/backup_drill_test.sh        (needs root for the file layout only, age, zstd, git, python3)
# cascade-backup is copied with its absolute paths moved under a scratch root; the bank is absent (its restore path is
# `verify`, tested on the server), so this covers the off-server comparison, research, library, lessons, lab, the
# freshness limit and DRILL.json, with negative controls for each kind of failure.
set -uo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); SRC=$HERE/../sbin/cascade-backup
T=$(mktemp -d /tmp/drill-test-XXXX); P=0; F=0
check() { if eval "$2"; then P=$((P+1)); echo "PASS $1"; else F=$((F+1)); echo "FAIL $1"; fi; }
for b in age age-keygen zstd git python3; do command -v $b >/dev/null || { echo "SKIP: $b missing"; exit 0; }; done

sed -e "s#/srv/#$T/srv/#g" -e "s#/etc/cascade#$T/etc/cascade#g" -e "s#/var/lib/cascade-backup#$T/var/lib/cascade-backup#g" \
    -e "s#tar -C /etc -cf#tar -C $T/etc -cf#" -e 's#^\[ "$(id -u)" = 0 \] || exec sudo .*#:#' "$SRC" > "$T/cascade-backup"
chmod +x "$T/cascade-backup"
export GIT_CONFIG_GLOBAL=$T/gitconfig; git config --global init.defaultBranch main
git config --global user.name t; git config --global user.email t@t
mkdir -p "$T/etc/cascade/secrets" "$T/srv/cascade/state/gateway" "$T/srv/cascade-library/records" \
         "$T/srv/cascade-library/restricted" "$T/srv/cascade-lessons/state" "$T/srv/cascade-research"
age-keygen -o "$T/etc/cascade/secrets/backup-age-key" 2>/dev/null
age-keygen -y "$T/etc/cascade/secrets/backup-age-key" > "$T/etc/cascade/backup-recipients"
age-keygen 2>/dev/null | age-keygen -y >> "$T/etc/cascade/backup-recipients"     # stands in for the Owner's recovery key
git init -q --bare "$T/remote.git"
echo "CASCADE_BACKUP_REPO=$T/remote.git" > "$T/etc/cascade/server.env"
git init -q "$T/srv/cascade-research/repo" && echo "# r" > "$T/srv/cascade-research/repo/r.md" \
  && git -C "$T/srv/cascade-research/repo" add -A && git -C "$T/srv/cascade-research/repo" commit -qm r
echo '{}' > "$T/srv/cascade-library/records/LIB-1.json"
python3 -I -c 'import sqlite3,sys;c=sqlite3.connect(sys.argv[1]);c.execute("create table t(x)");c.commit()' "$T/srv/cascade-lessons/state/lessons.db"
echo s > "$T/srv/cascade/state/gateway/x"

"$T/cascade-backup" run > "$T/run.log" 2>&1
check "run makes every archive and pushes" "grep -q 'pushed off-server' $T/run.log"
"$T/cascade-backup" drill > "$T/d1.log" 2>&1; rc=$?
J=$T/var/lib/cascade-backup/DRILL.json
check "a fresh, complete backup passes the drill" "[ $rc = 0 ] && python3 -I -c 'import json,sys;r=json.load(open(sys.argv[1]));sys.exit(0 if r[\"ok\"] and set(r[\"checks\"])>={\"recovery\",\"offsite\",\"research\",\"library\",\"lessons\",\"lab\"} else 1)' $J"

R=$T/var/lib/cascade-backup/repo
# Not pushed: a local commit the remote lacks.
git -C "$R" commit -q --allow-empty -m local
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a local commit the remote lacks fails offsite" "[ $rc = 1 ] && grep -q '\"ok\": false' $J && python3 -I -c 'import json,sys;sys.exit(0 if not json.load(open(sys.argv[1]))[\"checks\"][\"offsite\"][\"ok\"] else 1)' $J"
git -C "$R" push -q origin main

# Stale: the newest library archive older than the limit.
touch -d '3 days ago' "$R"/library/*.age
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a stale archive fails, named" "[ $rc = 1 ] && python3 -I -c 'import json,sys;c=json.load(open(sys.argv[1]))[\"checks\"][\"library\"];sys.exit(0 if not c[\"ok\"] and \"STALE\" in c[\"detail\"] else 1)' $J"
touch "$R"/library/*.age

# Corrupt: the newest research archive doesn't decrypt.
f=$(ls -1t "$R"/research/*.age | head -1); head -c 200 "$f" > "$f.x" && mv "$f.x" "$f"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a research archive that doesn't decrypt fails" "[ $rc = 1 ] && python3 -I -c 'import json,sys;sys.exit(0 if not json.load(open(sys.argv[1]))[\"checks\"][\"research\"][\"ok\"] else 1)' $J"

# Recorded HEAD not in the live repository (the memory was rewritten after the backup).
"$T/cascade-backup" run > /dev/null 2>&1
git -C "$T/srv/cascade-research/repo" commit -q --amend -m rewritten && git -C "$T/srv/cascade-research/repo" reflog expire --expire=now --all && git -C "$T/srv/cascade-research/repo" gc -q --prune=now
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a recorded HEAD missing from the live memory fails" "[ $rc = 1 ] && python3 -I -c 'import json,sys;c=json.load(open(sys.argv[1]))[\"checks\"][\"research\"];sys.exit(0 if not c[\"ok\"] and \"live repo\" in c[\"detail\"] else 1)' $J"

# Corrupt lessons store inside a valid archive.
"$T/cascade-backup" run > /dev/null 2>&1
python3 -I - "$T" <<'PY'
import os, subprocess, sys, tempfile
T = sys.argv[1]; R = f"{T}/var/lib/cascade-backup/repo/lessons"
d = tempfile.mkdtemp(); open(f"{d}/lessons.db", "wb").write(b"SQLite format 3\x00" + b"\x00" * 200)
rcpt = open(f"{T}/etc/cascade/backup-recipients").read().strip()
tar = subprocess.run(["tar", "-C", d, "-cf", "-", "."], capture_output=True).stdout
z = subprocess.run(["zstd", "-q"], input=tar, capture_output=True).stdout
enc = subprocess.run(["age", "-r", rcpt], input=z, capture_output=True).stdout
open(f"{R}/29991231T000000Z.tar.zst.age", "wb").write(enc)
PY
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a lessons store that fails its integrity check fails" "[ $rc = 1 ] && python3 -I -c 'import json,sys;sys.exit(0 if not json.load(open(sys.argv[1]))[\"checks\"][\"lessons\"][\"ok\"] else 1)' $J"

# Sealed to the server's key only.
head -1 "$T/etc/cascade/backup-recipients" > "$T/r1" && cp "$T/etc/cascade/backup-recipients" "$T/r2" && mv "$T/r1" "$T/etc/cascade/backup-recipients"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "archives sealed to the server's key only fail recovery" "[ $rc = 1 ] && python3 -I -c 'import json,sys;sys.exit(0 if not json.load(open(sys.argv[1]))[\"checks\"][\"recovery\"][\"ok\"] else 1)' $J"

echo "== $P passed, $F failed"; rm -rf "$T"; [ $F = 0 ]
