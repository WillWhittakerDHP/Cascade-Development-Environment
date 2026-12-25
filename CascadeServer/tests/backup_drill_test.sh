#!/usr/bin/env bash
# The restore drill (cascade-backup drill) on a throwaway tree: no server, no root paths touched.
#   bash CascadeServer/tests/backup_drill_test.sh        (needs root for the file layout only, age, zstd, sqlite3, git, python3)
# cascade-backup is copied with its absolute paths moved under a scratch root; the bank is absent (its restore path is
# `verify`, tested on the server), so this covers the off-server comparison, commissions, library, lessons, lab, the
# freshness limit and DRILL.json, with negative controls for each kind of failure.
set -uo pipefail
has() { grep "$@" > /dev/null; }   # for pipes: grep -q leaves at the first match, and under pipefail the writer it cut off fails the check
HERE=$(cd "$(dirname "$0")" && pwd); SRC=$HERE/../sbin/cascade-backup
T=$(mktemp -d /tmp/drill-test-XXXX); P=0; F=0
check() { if eval "$2"; then P=$((P+1)); echo "PASS $1"; else F=$((F+1)); echo "FAIL $1"; fi; }
for b in age age-keygen zstd sqlite3 git python3; do command -v $b >/dev/null || { echo "FAIL: $b is not installed (needed: age zstd sqlite3 git python3)"; exit 2; }; done   # sqlite3: the Owner's script

sed -e "s#/srv/#$T/srv/#g" -e "s#/etc/cascade#$T/etc/cascade#g" -e "s#/var/lib/cascade-backup#$T/var/lib/cascade-backup#g" \
    -e "s#tar -C /etc -cf#tar -C $T/etc -cf#" -e 's#^\[ "$(id -u)" = 0 \] || exec sudo .*#:#' "$SRC" > "$T/cascade-backup"
chmod +x "$T/cascade-backup"
export CASCADE_BACKUP_INVENTORY=0 CASCADE_BACKUP_MANIFEST=0   # each taken once, below
export GIT_CONFIG_GLOBAL=$T/gitconfig; git config --global init.defaultBranch main
git config --global user.name t; git config --global user.email t@t
mkdir -p "$T/etc/cascade/secrets" "$T/srv/cascade/state/gateway" "$T/srv/cascade-library/records" \
         "$T/srv/cascade-library/restricted" "$T/srv/cascade-lessons/state" "$T/srv/cascade-research/requests" "$T/srv/cascade-commissions"
age-keygen -o "$T/etc/cascade/secrets/backup-age-key" 2>/dev/null
age-keygen -y "$T/etc/cascade/secrets/backup-age-key" > "$T/etc/cascade/backup-recipients"
age-keygen -o "$T/owner-key" 2>/dev/null; age-keygen -y "$T/owner-key" >> "$T/etc/cascade/backup-recipients"   # the Owner's recovery key
git init -q --bare "$T/remote.git"
echo "CASCADE_BACKUP_REPO=$T/remote.git" > "$T/etc/cascade/server.env"
CS=$T/srv/cascade-commissions; echo '{}' > "$T/srv/cascade-research/requests/r1.json"
git init -q "$CS/repo" && mkdir -p "$CS/repo/commissions/CE-01" "$CS/repo/legacy" && echo 'id: CE-01' > "$CS/repo/commissions/CE-01/commission.yaml" \
  && echo '{}' > "$CS/repo/legacy/former-ids.json" && echo '{}' > "$CS/repo/REGISTRY.json" \
  && git -C "$CS/repo" add -A && git -C "$CS/repo" commit -qm r && touch "$CS/ACTIVE"
echo '{}' > "$T/srv/cascade-library/records/LIB-1.json"
python3 -I -c 'import sqlite3,sys;c=sqlite3.connect(sys.argv[1]);c.execute("create table t(x)");c.commit()' "$T/srv/cascade-lessons/state/lessons.db"
echo s > "$T/srv/cascade/state/gateway/x"

"$T/cascade-backup" run > "$T/run.log" 2>&1
check "run makes every archive and pushes" "grep -q 'pushed off-server' $T/run.log"
"$T/cascade-backup" drill > "$T/d1.log" 2>&1; rc=$?
J=$T/var/lib/cascade-backup/DRILL.json
check "a fresh, complete backup passes the drill" "[ $rc = 0 ] && python3 -I -c 'import json,sys;r=json.load(open(sys.argv[1]));sys.exit(0 if r[\"ok\"] and set(r[\"checks\"])>={\"recovery\",\"offsite\",\"commissions\",\"library\",\"lessons\",\"lab\"} else 1)' $J"

R=$T/var/lib/cascade-backup/repo; O=$T/var/lib/cascade-backup/offsite
offok() { python3 -I -c 'import json,sys;c=json.load(open(sys.argv[1]))["checks"]["offsite"];sys.exit(0 if c["ok"] == (sys.argv[2] == "1") and sys.argv[3] in c["detail"] else 1)' $J "$1" "$2"; }
check "the local store is a plain directory; the off-server copy is one parentless commit" \
  "[ ! -d $R/.git ] && [ \$(git -C $T/remote.git rev-list --count main) = 1 ]"
# A second run replaces the off-server snapshot: still one commit, holding at most OKEEP per kind.
sleep 1; "$T/cascade-backup" run > /dev/null 2>&1      # archive names are per-second
check "a second run force-pushes a fresh single-commit snapshot" "[ \$(git -C $T/remote.git rev-list --count main) = 1 ] && [ \$(git -C $T/remote.git ls-tree -r --name-only main library | wc -l) = 2 ]"
sleep 1; CASCADE_BACKUP_OFFSITE_KEEP=1 "$T/cascade-backup" run > /dev/null 2>&1
check "OFFSITE_KEEP bounds the snapshot (local keeps more)" "[ \$(git -C $T/remote.git ls-tree -r --name-only main library | wc -l) = 1 ] && [ \$(ls $R/library | wc -l) = 3 ]"

# Not pushed: the last snapshot was never pushed.
git -C "$O" commit -q --allow-empty -m local
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a snapshot the remote lacks fails offsite" "[ $rc = 1 ] && offok 0 'last pushed'"
git -C "$O" reset -q --hard origin/main
# Stale off-server copy: a newer local archive the snapshot lacks.
f=$(ls -1t "$R"/library/*.age | head -1); cp "$f" "$R/library/29990101T000000Z.tar.zst.age"; touch -d '+1 min' "$R/library/29990101T000000Z.tar.zst.age"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a newest archive missing off-server fails offsite, named" "[ $rc = 1 ] && offok 0 'library/29990101T000000Z'"
rm -f "$R/library/29990101T000000Z.tar.zst.age"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "the drill passes again once the snapshot is current" "[ $rc = 0 ] && offok 1 'newest of every kind'"
# Same name, different bytes off-server (#386): the drill compares blob hashes, not names.
f=$(ls -1t "$R"/library/*.age | head -1); cp -p "$f" "$f.keep"; { cat "$f.keep"; echo x; } > "$f.new"; touch -r "$f.keep" "$f.new"; mv "$f.new" "$f"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "an off-server archive with different bytes fails offsite, named" "[ $rc = 1 ] && offok 0 'different bytes for: library/'"
mv "$f.keep" "$f"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "byte-identical off-server copy passes" "[ $rc = 0 ] && offok 1 'byte-identical'"
# An archive over GitHub's file limit (the real `lab` archive, 149 MB against 95 MB, failed cascade-backup.service from 17 Dec
# on) leaves the server as parts beside a manifest; the run succeeds, the drill rejoins and compares, and the Owner's
# script joins them. A manifest that is missing, a part that is missing, corrupt or short, or a manifest that lies, is a
# failure that the server drill names and that the Owner's check will not paper over with an older archive.
OWN=$HERE/../../scripts/owner-recovery-check.sh; mkdir -p "$T/gh"
oc2() { CASCADE_RECOVERY_GITHUB=$T/gh CASCADE_RECOVERY_BACKUP_REPO=$T/remote.git CASCADE_RECOVERY_REPOS= \
        CASCADE_RECOVERY_REQUIRE="library" bash "$OWN" "$T/owner-key" "$T/mac2" > "$T/own2.log" 2>&1; }
sleep 1; "$T/cascade-backup" run > /dev/null 2>&1
oc2; check "before the big archive: the Owner's copy holds an ordinary newest library archive" "grep -q 'RESULT ok' $T/mac2/last-check.txt"
BIG=$T/bigx; rm -rf "$BIG"; mkdir -p "$BIG"; f=$(ls -1t "$R"/library/*.age | head -1)
age -d -i "$T/etc/cascade/secrets/backup-age-key" "$f" | zstd -dq | tar -C "$BIG" -xf -; head -c 3000000 /dev/urandom > "$BIG/pad.bin"
tar -C "$BIG" -cf - . | zstd -q | age -R "$T/etc/cascade/backup-recipients" > "$R/library/29990102T000000Z.tar.zst.age"
touch -d '+2 min' "$R/library/29990102T000000Z.tar.zst.age"; BN=29990102T000000Z.tar.zst.age
export CASCADE_BACKUP_MAX_FILE_MB=1 CASCADE_BACKUP_PART_MB=1
sleep 1; "$T/cascade-backup" run > "$T/big.log" 2>&1; rc=$?
check "an oversized newest archive no longer fails the run: it is sent in parts, named" "[ $rc = 0 ] && grep -q 'sent in parts (over 1 MB.*library/$BN' $T/big.log && grep -q 'pushed off-server' $T/big.log"
check "the remote holds numbered parts and a manifest, and no whole file over the limit" \
  "git -C $T/remote.git ls-tree -r --name-only main | has 'library/$BN.part000' && git -C $T/remote.git ls-tree -r --name-only main | has 'library/$BN.parts' && ! git -C $T/remote.git ls-tree -r --name-only main | has -x 'library/$BN'"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "the drill rejoins the remote's parts and passes byte-identical" "[ $rc = 0 ] && offok 1 'byte-identical'"
oc2; rc=$?
check "the Owner's script joins the parts, verifies them and checks that archive as the newest" "[ $rc = 0 ] && grep -q 'RESULT ok' $T/mac2/last-check.txt && grep -q \"^library: $BN decrypts\" $T/mac2/last-check.txt && cmp $T/mac2/archives/library/$BN $R/library/$BN"
rm -f "$T/mac2/archives/library/$BN"      # as if it had only just arrived: the checks below start from the snapshot
GOOD=$(git -C "$O" rev-parse HEAD)
mutate() { ( cd "$O" && eval "$1" && git add -A && git commit -q --allow-empty -m mutated && git push -q --force origin HEAD:main ); }
restore() { git -C "$O" reset -q --hard "$GOOD" && git -C "$O" push -q --force origin HEAD:main; rm -rf "$T/mac2/archives/library/$BN" "$T/mac2/offsite"; }
negative() {  # negative NAME 'shell mutation of the snapshot' 'text the server drill names'
  mutate "$2"
  "$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
  check "$1: the server drill fails, naming the archive" "[ $rc = 1 ] && python3 -I -c 'import json,sys;c=json.load(open(sys.argv[1]))[\"checks\"][\"offsite\"];sys.exit(0 if not c[\"ok\"] and \"library/$BN\" in c[\"detail\"] else 1)' $J"
  oc2; rc=$?
  check "$1: the Owner's check fails and does not accept an older archive as current" \
    "[ $rc = 1 ] && grep -q 'FAIL offsite: library/$BN is sent in parts' $T/mac2/last-check.txt && grep -q 'FAIL library: the newest archive ($BN) did not arrive complete' $T/mac2/last-check.txt && ! grep -q 'RESULT ok' $T/mac2/last-check.txt && ! grep -q '^library: .* decrypts' $T/mac2/last-check.txt && [ ! -e $T/mac2/archives/library/$BN ]"
  restore
}
negative "a missing manifest" "rm library/$BN.parts"
negative "a missing part" "rm library/$BN.part001"
negative "the last part missing (short, manifest unchanged)" "rm \$(ls library/$BN.part[0-9][0-9][0-9] | tail -1)"
negative "a corrupt part" "echo x >> library/$BN.part000"
negative "a truncated part" "head -c 1000 library/$BN.part000 > t && mv t library/$BN.part000"
negative "a manifest that undercounts its parts" "sed -i 's/^parts .*/parts 1/' library/$BN.parts"
negative "a manifest that lies about the digest" "sed -i '/^sha256 /{s/ 0/ 1/;t;s/ ./ 0/}' library/$BN.parts"
negative "parts without any manifest" "rm library/$BN.parts library/$BN.part001"
oc2; rc=$?
check "after restoring the snapshot the Owner's check passes again" "[ $rc = 0 ] && grep -q 'RESULT ok' $T/mac2/last-check.txt && grep -q \"^library: $BN decrypts\" $T/mac2/last-check.txt"
unset CASCADE_BACKUP_MAX_FILE_MB CASCADE_BACKUP_PART_MB
rm -f "$R/library/$BN"
# An OLDER archive over the limit is also sent in parts now (it was left off), so the run succeeds and nothing is dropped.
head -c 2200000 /dev/urandom > "$R/library/20000101T000000Z.tar.zst.age"; touch -d '2000-01-01' "$R/library/20000101T000000Z.tar.zst.age"
sleep 1; CASCADE_BACKUP_OFFSITE_KEEP=100 CASCADE_BACKUP_MAX_FILE_MB=1 CASCADE_BACKUP_PART_MB=1 "$T/cascade-backup" run > "$T/old.log" 2>&1; rc=$?
check "an older oversized archive is sent in parts too, and the push succeeds" "[ $rc = 0 ] && grep -q 'sent in parts.*library/20000101T000000Z' $T/old.log && git -C $T/remote.git ls-tree -r --name-only main | has 'library/20000101T000000Z.tar.zst.age.parts'"
rm -f "$R/library/20000101T000000Z.tar.zst.age"
# A push the remote rejects: git's own error is logged and the run fails.
cp "$T/etc/cascade/server.env" "$T/env.keep"; echo "CASCADE_BACKUP_REPO=$T/no-such-remote.git" > "$T/etc/cascade/server.env"
sleep 1; "$T/cascade-backup" run > "$T/rej.log" 2>&1; rc=$?
mv "$T/env.keep" "$T/etc/cascade/server.env"
check "a rejected push logs git's error and the run exits 1" "[ $rc = 1 ] && grep -q 'NOT pushed off-server: .\\+' $T/rej.log && grep -q 'NOT current' $T/rej.log"
"$T/cascade-backup" run > /dev/null 2>&1

# Stale: the newest library archive older than the limit.
touch -d '3 days ago' "$R"/library/*.age
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a stale archive fails, named" "[ $rc = 1 ] && python3 -I -c 'import json,sys;c=json.load(open(sys.argv[1]))[\"checks\"][\"library\"];sys.exit(0 if not c[\"ok\"] and \"STALE\" in c[\"detail\"] else 1)' $J"
touch "$R"/library/*.age

# Corrupt: the newest commissions archive doesn't decrypt.
f=$(ls -1t "$R"/commissions/*.age | head -1); head -c 200 "$f" > "$f.x" && mv "$f.x" "$f"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a commissions archive that doesn't decrypt fails" "[ $rc = 1 ] && python3 -I -c 'import json,sys;sys.exit(0 if not json.load(open(sys.argv[1]))[\"checks\"][\"commissions\"][\"ok\"] else 1)' $J"

# Recorded HEAD not in the live repository (the store was rewritten after the backup).
"$T/cascade-backup" run > /dev/null 2>&1
git -C "$CS/repo" commit -q --amend -m rewritten && git -C "$CS/repo" reflog expire --expire=now --all && git -C "$CS/repo" gc -q --prune=now
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a recorded HEAD missing from the live store fails" "[ $rc = 1 ] && python3 -I -c 'import json,sys;c=json.load(open(sys.argv[1]))[\"checks\"][\"commissions\"];sys.exit(0 if not c[\"ok\"] and \"live store\" in c[\"detail\"] else 1)' $J"

# #386: a commission write landing while the backup runs. The service commits at any moment; before the fix the bundle
# was made first and HEAD read afterwards, so a commit in between was recorded but not in the bundle (drill of
# 12 Dec 2026: "recorded HEAD 31ab1bcd74fc: in bundle '', in live repo 'commit'"). A shim stands in for the writer:
# the tar of the request journal commits to the registry, exactly between the two reads.
M=$CS/repo
git -C "$M" checkout -q -b records
# As on the server, the registry belongs to its service's user, not to root (git's safe.directory applies).
id nobody >/dev/null 2>&1 && chown -R nobody "$M"; GM="git -c safe.directory=* -C $M"
mkdir -p "$T/shim"; cat > "$T/shim/tar" <<SH
#!/usr/bin/env bash
if [ "\$2" = "$T/srv/cascade-research" ] && [ ! -e "$T/shim/fired" ]; then
  : > "$T/shim/fired"; echo w >> "$M/w.md"; $GM add -A; $GM commit -qm "write during backup"
fi
exec /usr/bin/env -u PATH PATH=/usr/bin:/bin tar "\$@"
SH
chmod +x "$T/shim/tar"
sleep 1; PATH=$T/shim:$PATH "$T/cascade-backup" run > "$T/race.log" 2>&1; rc=$?
check "a write during the backup happened (the shim fired)" "[ -e $T/shim/fired ]"
check "a write during the backup: the run succeeds" "[ $rc = 0 ]"
"$T/cascade-backup" drill > "$T/race-d.log" 2>&1; rc=$?
check "a write during the backup: the archive is consistent and the drill passes" "[ $rc = 0 ] && python3 -I -c 'import json,sys;c=json.load(open(sys.argv[1]))[\"checks\"][\"commissions\"];sys.exit(0 if c[\"ok\"] else 1)' $J"
f=$(ls -1t "$R"/commissions/*.age | head -1); X=$T/resx; mkdir -p "$X"
age -d -i "$T/etc/cascade/secrets/backup-age-key" "$f" | zstd -dq | tar -C "$X" -xf -
check "the recorded HEAD is the branch tip the bundle carries" "[ -s $X/refs ] && $GM rev-parse -q --verify \$(cat $X/HEAD)^{commit} >/dev/null && git bundle list-heads $X/records.bundle | has \"^\$(cat $X/HEAD) refs/heads/records\""
# A ref the archive lists but the bundle lacks fails the drill (a bundle that is not the recorded state).
python3 -I - "$T" "$X" <<'PY'
import subprocess, sys
T, X = sys.argv[1:3]
with open(f"{X}/refs", "a") as f: f.write("1111111111111111111111111111111111111111 refs/heads/lost\n")
rcpt = open(f"{T}/etc/cascade/backup-recipients").read().strip().splitlines()[0]
tar = subprocess.run(["tar", "-C", X, "-cf", "-", "."], capture_output=True).stdout
z = subprocess.run(["zstd", "-q"], input=tar, capture_output=True).stdout
open(f"{T}/var/lib/cascade-backup/repo/commissions/29991231T000000Z.tar.zst.age", "wb").write(
    subprocess.run(["age", "-r", rcpt], input=z, capture_output=True).stdout)
PY
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a ref recorded beside the bundle but missing from it fails the drill, named" "[ $rc = 1 ] && python3 -I -c 'import json,sys;c=json.load(open(sys.argv[1]))[\"checks\"][\"commissions\"];sys.exit(0 if not c[\"ok\"] and \"refs/heads/lost\" in c[\"detail\"] else 1)' $J"
rm -f "$T/var/lib/cascade-backup/repo/commissions/29991231T000000Z.tar.zst.age"

# The Owner's own drill (scripts/owner-recovery-check.sh, run on his Mac): fetch the off-server snapshot, decrypt the
# newest of every kind with HIS key, restore. A key that is not a recipient fails, named.
OWN=$HERE/../../scripts/owner-recovery-check.sh; mkdir -p "$T/gh"
sleep 1; "$T/cascade-backup" run > /dev/null 2>&1
git clone -q --bare "$O" "$T/gh/Mirrored.git"
oc() { CASCADE_RECOVERY_GITHUB=$T/gh CASCADE_RECOVERY_BACKUP_REPO=$T/remote.git CASCADE_RECOVERY_REPOS=Mirrored \
       CASCADE_RECOVERY_REQUIRE="commissions library lessons lab retired" bash "$OWN" "$1" "$T/mac" > "$T/own.log" 2>&1; }
oc "$T/owner-key"; rc=$?
check "the Owner's key decrypts and restores every kind from the off-server copy" "[ $rc = 0 ] && grep -q 'RESULT ok' $T/mac/last-check.txt && grep -q '^commissions: .*restored repository complete.* 1 commissions' $T/mac/last-check.txt && grep -q '^lessons: .*integrity ok' $T/mac/last-check.txt && grep -q '^retired: .*readable' $T/mac/last-check.txt"
check "the Owner's copy keeps the archives and mirrors a repository" "[ \$(find $T/mac/archives -name '*.age' | wc -l) -ge 4 ] && [ -d $T/mac/git/Mirrored.git ]"
oc "$T/owner-key"; rc=$?
check "a second check copies nothing again" "[ $rc = 0 ] && grep -q '^archives: 0 new' $T/mac/last-check.txt"
age-keygen -o "$T/wrong-key" 2>/dev/null; oc "$T/wrong-key"; rc=$?
check "a key that is not a recipient fails, named" "[ $rc = 1 ] && grep -q 'FAIL commissions: .*does not decrypt with this key' $T/mac/last-check.txt && ! grep -q 'AGE-SECRET' $T/own.log"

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
cp "$T/r2" "$T/etc/cascade/backup-recipients"

# Workspace bundles carry only commits not on GitHub: the starting commit (head_at_creation) and its ancestors are
# excluded even when the workspace has no remote-tracking refs (#238: such bundles carried the whole history).
W=$T/srv/cascade/workspaces; GD=$T/srv/cascade/state/gateway/git; WM=$T/srv/cascade/state/gateway/workspaces
mkdir -p "$W/w1/repo" "$W/w2/repo" "$GD" "$WM"
for w in w1 w2; do git --git-dir="$GD/$w.git" init -q; done
mk() { echo "$3" > "$W/$1/repo/f$3"; git --git-dir="$GD/$1.git" --work-tree="$W/$1/repo" add -A; git --git-dir="$GD/$1.git" --work-tree="$W/$1/repo" commit -qm "c$3"; }
for i in 1 2 3; do mk w1 x $i; mk w2 x $i; done
b1=$(git --git-dir="$GD/w1.git" rev-parse HEAD); b2=$(git --git-dir="$GD/w2.git" rev-parse HEAD)
echo "{\"head_at_creation\": \"$b1\"}" > "$WM/w1.json"; echo "{\"head_at_creation\": \"$b2\"}" > "$WM/w2.json"
mk w2 x 4                                                  # one unpublished commit in w2, none in w1
sleep 1; "$T/cascade-backup" run > /dev/null 2>&1
f=$(ls -1t "$R"/lab/*.age | head -1); X=$T/labx; mkdir -p "$X"
age -d -i "$T/etc/cascade/secrets/backup-age-key" "$f" | zstd -dq | tar -C "$X" -xf -
check "a workspace with nothing unpublished bundles nothing" "[ ! -s $X/ws-w1.bundle ]"
check "a workspace's unpublished commit is bundled, its starting commit excluded" "[ -s $X/ws-w2.bundle ] && head -c 2000 $X/ws-w2.bundle | grep -aq -- "^-$b2" && [ \$(git --git-dir=$GD/w2.git rev-list --count $b2..HEAD) = 1 ]"

# The storage inventory (#386): measured, classified, embedded in DRILL.json; retired workspaces' unpublished work is
# counted (the backup loop takes workspaces/*/ only).
mkdir -p "$W/.retired/w3-20261201T000000Z/repo"; git --git-dir="$GD/w3.git" init -q
mk3() { echo "$1" > "$W/.retired/w3-20261201T000000Z/repo/f$1"; git --git-dir="$GD/w3.git" --work-tree="$W/.retired/w3-20261201T000000Z/repo" add -A; git --git-dir="$GD/w3.git" --work-tree="$W/.retired/w3-20261201T000000Z/repo" commit -qm "c$1"; }
mk3 1; echo "{\"head_at_creation\": \"$(git --git-dir="$GD/w3.git" rev-parse HEAD)\"}" > "$WM/w3.json"; mk3 2
echo draft > "$W/.retired/w3-20261201T000000Z/repo/Draft.lean"
CASCADE_BACKUP_INVENTORY=1 CASCADE_BACKUP_INVENTORY_DISK=$T "$T/cascade-backup" drill > /dev/null 2>&1
check "the drill reports a storage inventory, with retired workspaces' unpublished work counted" "python3 -I -c '
import json,sys; i=json.load(open(sys.argv[1]))[\"inventory\"]; w=i[\"workspaces\"]
sys.exit(0 if w[\"active\"] == 2 and w[\"retired\"] == 1 and w[\"retired_with_unpublished_work\"] == 1 and w[\"retired_unpublished_commits\"] == 1
  and w[\"retired_unpublished_examples\"][0][\"changed_files\"] == 1 and i[\"disk\"][\"total_mib\"] > 0 and i[\"data_roots\"] and {\"commissions\",\"lab\",\"retired\"} <= set(i[\"newest_archive_mib\"]) else 1)' $J"

# Retired workspaces' unpublished work is sealed as its own kind (#386), and the drill reads it back.
mkdir -p "$T/srv/cascade/state/usage" "$T/srv/cascade/state/jobs"; echo '{}' > "$T/srv/cascade/state/usage/u.jsonl"; echo j > "$T/srv/cascade/state/jobs/j.log"
mkdir -p "$T/srv/cascade/state/gateway/test-history/e2e-pool-a/g1/repo.git"; echo pack > "$T/srv/cascade/state/gateway/test-history/e2e-pool-a/g1/repo.git/pack"
sleep 1; "$T/cascade-backup" run > "$T/ret.log" 2>&1
f=$(ls -1t "$R"/retired/*.age | head -1); X=$T/retx; mkdir -p "$X"
age -d -i "$T/etc/cascade/secrets/backup-age-key" "$f" | zstd -dq | tar -C "$X" -xf -
check "the usage history and job logs are sealed with the gateway state" "f=\$(ls -1t $R/lab/*.age | head -1); age -d -i $T/etc/cascade/secrets/backup-age-key \$f | zstd -dq | tar -xOf - ./gateway-state.tar | tar -t | has '^usage/u.jsonl$'"
check "retired test slots' repositories are not, and the workspaces' records are" "f=\$(ls -1t $R/lab/*.age | head -1); age -d -i $T/etc/cascade/secrets/backup-age-key \$f | zstd -dq | tar -xOf - ./gateway-state.tar | tar -t > $T/gs.lst; ! grep -q test-history $T/gs.lst && grep -q '^gateway/workspaces/w1.json$' $T/gs.lst"
check "a retired workspace's unpublished commit and draft are sealed" "[ -s $X/ws-w3-20261201T000000Z.bundle ] && tar -tf $X/ws-w3-20261201T000000Z-changes.tar | has -x Draft.lean && [ \$(git --git-dir=$GD/w3.git bundle list-heads $X/ws-w3-20261201T000000Z.bundle | wc -l) -ge 1 ] && grep -q 'retired workspaces: 1 with unpublished commits, 1 with changed files' $T/ret.log"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "the drill reads the retired archive back" "[ $rc = 0 ] && python3 -I -c 'import json,sys;c=json.load(open(sys.argv[1]))[\"checks\"][\"retired\"];sys.exit(0 if c[\"ok\"] and \"1 bundles\" in c[\"detail\"] else 1)' $J"

# Caps: a retired workspace's big untracked file is listed (size, path), not copied; an archive over the file limit
# is set aside, named, and the run fails, rather than stopping every kind's off-server push.
head -c 3000000 /dev/urandom > "$W/.retired/w3-20261201T000000Z/repo/big.olean"
sleep 1; "$T/cascade-backup" run > "$T/cap.log" 2>&1
f=$(ls -1t "$R"/retired/*.age | head -1); X=$T/capx; mkdir -p "$X"
age -d -i "$T/etc/cascade/secrets/backup-age-key" "$f" | zstd -dq | tar -C "$X" -xf -
check "a retired file over the cap is listed with its size, not copied; the draft still is" "grep -qx '3000000 big.olean' $X/ws-w3-20261201T000000Z.uncopied && ! tar -tf $X/ws-w3-20261201T000000Z-changes.tar | has big.olean && tar -tf $X/ws-w3-20261201T000000Z-changes.tar | has -x Draft.lean && grep -q '1 with files listed but not copied' $T/cap.log"
sleep 1; CASCADE_BACKUP_RETIRED_FILE_MB=5 CASCADE_BACKUP_MAX_FILE_MB=1 "$T/cascade-backup" run > "$T/over.log" 2>&1; rc=$?
check "a retired archive over the file limit is set aside, named, and the run fails" "[ $rc = 1 ] && ls $R/retired/*.over-limit >/dev/null 2>&1 && grep -q 'retired: archive over 1 MB set aside' $T/over.log && grep -q 'NOT consistent: retired(over 1 MB)' $T/over.log"
rm -f "$R"/retired/*.over-limit "$W/.retired/w3-20261201T000000Z/repo/big.olean"; sleep 1; "$T/cascade-backup" run > /dev/null 2>&1

# The manifest (#386): fingerprints of every authoritative store. A faithful copy on another "host" matches it
# section for section; any change to a record shows up in its section.
MF=$T/var/lib/cascade-backup/MANIFEST.json
"$T/cascade-backup" manifest > /dev/null 2>&1; d1=$(python3 -I -c 'import json,sys;print(json.load(open(sys.argv[1]))["digest"])' $MF)
"$T/cascade-backup" manifest > /dev/null 2>&1; d2=$(python3 -I -c 'import json,sys;print(json.load(open(sys.argv[1]))["digest"])' $MF)
check "the manifest is stable at rest" "[ -n '$d1' ] && [ '$d1' = '$d2' ]"
T2=$T/host2; mkdir -p "$T2"
sed "s#$T/#$T2/#g" "$T/cascade-backup" > "$T2/cascade-backup"; chmod +x "$T2/cascade-backup"
cp -a "$T/srv" "$T/etc" "$T2/"; mkdir -p "$T2/var/lib"
python3 -I -c 'import sqlite3,sys; d=sqlite3.connect(sys.argv[2]); sqlite3.connect(sys.argv[1]).backup(d); d.close()' \
  "$T/srv/cascade-lessons/state/lessons.db" "$T2/srv/cascade-lessons/state/lessons.db"      # copied the way a backup copies it
"$T2/cascade-backup" manifest > /dev/null 2>&1
mcmp() { python3 -I -c '
import json,sys; a=json.load(open(sys.argv[1]))["sections"]; b=json.load(open(sys.argv[2]))["sections"]
diff=sorted(k for k in a if json.dumps(a[k],sort_keys=True)!=json.dumps(b.get(k),sort_keys=True)); print(" ".join(diff))' "$MF" "$T2/var/lib/cascade-backup/MANIFEST.json"; }
check "a faithful copy on another host has the same manifest, every section" "[ -z \"\$(mcmp)\" ]"
echo '{"x":1}' > "$T2/srv/cascade-library/records/LIB-2.json"; echo more >> "$T2/srv/cascade-commissions/repo/r.md"
"$T2/cascade-backup" manifest > /dev/null 2>&1
check "a missing record and an uncommitted change are named by section" "[ \"\$(mcmp)\" = 'commissions library' ]"
CASCADE_BACKUP_MANIFEST=1 "$T/cascade-backup" drill > /dev/null 2>&1
check "the drill carries the manifest's section digests" "python3 -I -c 'import json,sys;m=json.load(open(sys.argv[1]))[\"manifest\"];sys.exit(0 if m[\"digest\"] and \"each\" not in m[\"sections\"][\"workspaces\"] and m[\"sections\"][\"workspaces\"][\"count\"]==3 else 1)' $J"

# Workspaces (#422, #433): every live workspace's unpublished work (a probe's candidate files too) comes back from the
# lab archive.
PW="$T/srv/cascade/workspaces/probe-x/repo"; PG="$T/srv/cascade/state/gateway/git/probe-x.git"
mkdir -p "$PW/NATIVE/LEAN" "$T/srv/cascade/state/gateway/workspaces"; git init -q --bare "$PG"
echo "theorem a : True := trivial" > "$PW/NATIVE/LEAN/A.lean"
git --git-dir="$PG" --work-tree="$PW" add -A && git --git-dir="$PG" --work-tree="$PW" commit -qm base
echo "theorem a : True := by trivial" > "$PW/NATIVE/LEAN/A.lean"; echo "-- witness" > "$PW/NATIVE/LEAN/W.lean"
mkdir -p "$PW/NATIVE/LEAN/.lake/build"; echo olean > "$PW/NATIVE/LEAN/.lake/build/A.olean"   # nested build output: never sealed
echo '{"ws": "probe-x", "probe": true}' > "$T/srv/cascade/state/gateway/workspaces/probe-x.json"
sleep 1; "$T/cascade-backup" run > "$T/ed.log" 2>&1
"$T/cascade-backup" drill > "$T/edd.log" 2>&1; rc=$?
wj() { python3 -I -c 'import json,sys;w=json.load(open(sys.argv[1])).get("workspaces",{});sys.exit(0 if sys.argv[2] in w and sys.argv[3] in w[sys.argv[2]] else 1)' $J "$1" "$2"; }
cj() { python3 -I -c 'import json,sys;c=json.load(open(sys.argv[1]))["checks"].get(sys.argv[2]) or {};sys.exit(0 if c.get("ok") == (sys.argv[3] == "1") and sys.argv[4] in c.get("detail","") else 1)' $J "$1" "$2" "$3"; }
check "the drill restores the probe's uncommitted files, identical" "cj workspaces 1 '2 files identical' && wj probe-x '1 branch head(s), 2 file(s) restored identical'"
check "the drill restores w2's unpublished commit by its branch head" "wj w2 '1 branch head(s), 0 file(s)' && ! wj w1 ''"
echo "theorem b : True := trivial" >> "$PW/NATIVE/LEAN/A.lean"
"$T/cascade-backup" drill > /dev/null 2>&1
check "a probe changed since the archive is reported, not failed" "cj workspaces 1 'changed since the archive: probe-x'"
QW="$T/srv/cascade/workspaces/probe-y/repo"; QG="$T/srv/cascade/state/gateway/git/probe-y.git"
mkdir -p "$QW"; git init -q --bare "$QG"; echo x > "$QW/x.lean"; touch -d 2020-01-01 "$QW/x.lean"   # older than the archive, yet not in it
echo '{"ws": "probe-y", "probe": true, "created_at": "2020-01-01T00:00:00Z"}' > "$T/srv/cascade/state/gateway/workspaces/probe-y.json"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a workspace with uncommitted work missing from the archive fails, named" "[ $rc = 1 ] && cj workspaces 0 'probe-y(1 missing)' && wj probe-y 'MISSING from the archive: x.lean'"
echo '{"ws": "probe-y", "probe": true, "created_at": "2999-01-01T00:00:00Z"}' > "$T/srv/cascade/state/gateway/workspaces/probe-y.json"
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a workspace made since the newest archive is reported, not failed" "[ $rc = 0 ] && cj workspaces 1 'made since the newest archive: probe-y'"
rm -rf "$T/srv/cascade/workspaces/probe-y" "$T/srv/cascade/state/gateway/workspaces/probe-y.json"
sleep 1; git --git-dir="$PG" --work-tree="$PW" rm -q --cached NATIVE/LEAN/A.lean >/dev/null; git --git-dir="$PG" --work-tree="$PW" reset -q
rm -f "$PW/NATIVE/LEAN/A.lean"; "$T/cascade-backup" run > /dev/null 2>&1; "$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "a file deleted in a probe is not reported missing" "cj workspaces 1 '' && wj probe-x '2 file(s) restored identical'"
GIT_COMMITTER_DATE='2020-01-01T00:00:00Z' git --git-dir="$GD/w2.git" --work-tree="$W/w2/repo" commit -q --allow-empty -m backdated   # older than the archive, yet not in it
"$T/cascade-backup" drill > /dev/null 2>&1; rc=$?
check "an unpublished commit missing from the bundle fails the drill, named by branch" "[ $rc = 1 ] && cj workspaces 0 'w2(' && wj w2 'MISSING from the archive: main@'"
sleep 1; "$T/cascade-backup" run > /dev/null 2>&1

f=$(ls -1t "$R"/commissions/*.age | head -1)
check "the kind \`commissions\` holds the registry and its journal alone" \
  "[ \"\$(age -d -i $T/etc/cascade/secrets/backup-age-key $f | zstd -dq | tar -t | grep -v '/\$' | sort | tr '\\n' ' ')\" = './HEAD ./records.bundle ./refs ./requests.tar ' ]"
$GM rm -q legacy/former-ids.json; $GM commit -qm unmapped
sleep 1; "$T/cascade-backup" run > /dev/null 2>&1; "$T/cascade-backup" drill > /dev/null 2>&1; rd=$?
check "a registry without the map of former ids fails the drill, in a sentence" "[ $rd = 1 ] && cj commissions 0 'without legacy/former-ids.json'"
mv "$M" "$T/coms-away"
sleep 1; "$T/cascade-backup" run > /dev/null 2>&1; rc=$?; "$T/cascade-backup" drill > /dev/null 2>&1; rd=$?
check "an active store without its repository fails the run and the drill" "[ $rc != 0 ] && [ $rd = 1 ] && cj commissions 0 'does not restore'"
mv "$T/coms-away" "$M"; rm -f "$(ls -1t "$R"/commissions/*.age | head -1)"
sleep 1; "$T/cascade-backup" run > /dev/null 2>&1

cp -r "$R/library" "$R/older"; sleep 1; "$T/cascade-backup" run > /dev/null 2>&1
# A host half restored (RECOVERY.md) must not replace the off-server snapshot with one that lacks a kind.
was=$(git -C "$T/remote.git" rev-parse main); mkdir "$T/aside"; mv "$R/older" "$T/aside/"
sleep 1; "$T/cascade-backup" run > "$T/gone.log" 2>&1; rc=$?
check "a kind the off-server snapshot holds and this host lacks: the run fails, naming it, and the snapshot stays" \
  "[ $rc != 0 ] && grep -q 'no archive of: older' $T/gone.log && [ \$(git -C $T/remote.git rev-parse main) = $was ]"
mv "$O" "$T/aside/offsite"; sleep 1; "$T/cascade-backup" run > "$T/gone2.log" 2>&1; rc=$?
check "the same on a host that has never pushed" \
  "[ $rc != 0 ] && grep -q 'no archive of: older' $T/gone2.log && [ \$(git -C $T/remote.git rev-parse main) = $was ]"
sleep 1; CASCADE_BACKUP_DROP_KINDS="older" "$T/cascade-backup" run > "$T/gone3.log" 2>&1
check "control: named in CASCADE_BACKUP_DROP_KINDS, the kind is given up" \
  "grep -q 'pushed off-server' $T/gone3.log && ! git -C $T/remote.git ls-tree --name-only main | has -x older"

echo "== $P passed, $F failed"; [ -n "${KEEP_T:-}" ] || rm -rf "$T"; [ $F = 0 ]
