#!/usr/bin/env bash
# OPTIONAL (Owner decision, 19 Dec 2026): not a gate, not scheduled; nothing waits for its result.
# owner-recovery-check.sh — the Owner's own recovery copy and key drill, run on the Owner's Mac (or any machine the
# Owner trusts). It is a COPY, never a system of record: the server and GitHub stay authoritative (ENGINEERING.md §3).
#
#   scripts/owner-recovery-check.sh KEYFILE [DIR]
#
#   KEYFILE  the Owner's OFFLINE age identity (AGE-SECRET-KEY-PQ-…), e.g. on a removable drive. It is read only by
#            `age -d`; it is never copied, printed or sent anywhere.
#   DIR      where the copy lives (default ~/CascadeRecovery); an encrypted volume (FileVault, or an encrypted APFS
#            external drive) if the private repositories are mirrored there.
#
# What it does, every time:
#   1. Refreshes DIR/offsite from the private backup repository (the server's force-pushed encrypted snapshot) and
#      copies every archive into DIR/archives/<kind>/, never overwriting: the copy accumulates history the off-server
#      snapshot does not keep (it holds only the newest few of each kind).
#   2. Refreshes bare mirrors of the GitHub repositories under DIR/git/ (CASCADE_RECOVERY_REPOS, see below).
#   3. Decrypts the newest archive of every kind WITH KEYFILE (not the server's key) into a private temporary
#      directory, checks each the way a restore would use it, and deletes the plaintext.
#   4. Prints one line per kind and writes them to DIR/last-check.txt. Paste that file into the owner-action issue:
#      it holds stamps, commit ids and counts, no secrets and no case text.
#
# Needs: git, age (v1.3 or later, for post-quantum keys; the server uses v1.4.0), zstd, sqlite3, tar, python3. On macOS:
#   brew install age zstd       (git, sqlite3, tar and python3 ship with macOS and its command-line tools)
# GitHub access: the Owner's own (SSH key or gh auth); the backup and memory repositories are private.
set -uo pipefail
KEY=${1:?usage: owner-recovery-check.sh KEYFILE [DIR]}; DIR=${2:-$HOME/CascadeRecovery}
GH=${CASCADE_RECOVERY_GITHUB:-git@github.com:WillWhittakerDHP}
BACKUP_REPO=${CASCADE_RECOVERY_BACKUP_REPO:-$GH/Cascade-Case-Bank.git}
REPOS=${CASCADE_RECOVERY_REPOS-"Cascade Cascade-Development-Environment Cascade-Research-Memory"}
REQUIRE=" ${CASCADE_RECOVERY_REQUIRE:-bank research library lessons lab retired atlas} "   # kinds that must be present
[ -r "$KEY" ] || { echo "cannot read $KEY"; exit 2; }
for b in git age zstd sqlite3 tar python3; do command -v $b >/dev/null || { echo "missing: $b (brew install age zstd)"; exit 2; }; done
umask 077; mkdir -p "$DIR/archives" "$DIR/git"
OUT=$DIR/last-check.txt; : > "$OUT"
say() { echo "$*" | tee -a "$OUT" >&2; }   # stderr: checks also run inside $(…)
bad() { say "FAIL $*"; }       # the result is read back from $OUT: checks run in subshells too
T=$(mktemp -d "${TMPDIR:-/tmp}/cascade-recovery.XXXXXX"); trap 'rm -rf "$T"' EXIT

say "owner recovery check $(date -u +%Y-%m-%dT%H:%M:%SZ) on $(hostname -s 2>/dev/null || hostname)"
# 1. The encrypted snapshot, and the accumulating local archive store.
if [ -d "$DIR/offsite/.git" ]; then
  git -C "$DIR/offsite" fetch -q --depth 1 origin main && git -C "$DIR/offsite" reset -q --hard FETCH_HEAD
else git clone -q --depth 1 "$BACKUP_REPO" "$DIR/offsite"; fi || bad "offsite: cannot fetch $BACKUP_REPO"
say "offsite: snapshot $(git -C "$DIR/offsite" rev-parse --short=12 HEAD 2>/dev/null) ($(git -C "$DIR/offsite" log -1 --format=%s 2>/dev/null))"
sha256() { if command -v shasum >/dev/null; then shasum -a 256 "$@"; else sha256sum "$@"; fi; }
size() { wc -c < "$1" | tr -d ' '; }
join_parts() {  # join_parts SRCDIR STEM DEST → prints "new" or "present"; else prints why and fails
  local d=$1 stem=$2 dest=$3 m n got i bytes want
  m=$d/$stem.parts
  [ -f "$m" ] || { echo "its manifest $stem.parts is missing"; return 1; }
  n=$(sed -n 's/^parts //p' "$m"); want=$(sed -n 's/^sha256 //p' "$m"); bytes=$(sed -n 's/^bytes //p' "$m")
  case "$n" in ''|*[!0-9]*) echo "its manifest has no part count"; return 1;; esac
  [ "$n" -ge 1 ] || { echo "its manifest has no part count"; return 1; }
  got=$(ls -1 "$d" | grep -c "^$(printf %s "$stem" | sed 's/\./\\./g')\.part[0-9][0-9][0-9]$")
  [ "$got" = "$n" ] || { echo "$got of $n parts are present"; return 1; }
  for i in $(seq 0 $((n - 1))); do [ -f "$d/$stem.part$(printf %03d "$i")" ] || { echo "part $(printf %03d "$i") is missing"; return 1; }; done
  [ -e "$dest" ] && { [ "$(sha256 "$dest" | cut -d' ' -f1)" = "$want" ] && { echo present; return 0; }; echo "the copy already held does not match its manifest"; return 1; }
  for i in $(seq 0 $((n - 1))); do cat "$d/$stem.part$(printf %03d "$i")"; done > "$dest.joining"
  if [ "$(size "$dest.joining")" = "$bytes" ] && [ "$(sha256 "$dest.joining" | cut -d' ' -f1)" = "$want" ]; then mv "$dest.joining" "$dest"; echo new
  else rm -f "$dest.joining"; echo "joined, it does not match its recorded size and SHA-256 (a part is corrupt)"; return 1; fi
}
new=0
for k in "$DIR"/offsite/*/; do
  [ -d "$k" ] || continue; k=$(basename "$k"); mkdir -p "$DIR/archives/$k"
  for f in "$DIR/offsite/$k"/*.age; do
    [ -e "$f" ] || continue
    [ -e "$DIR/archives/$k/$(basename "$f")" ] || { cp -p "$f" "$DIR/archives/$k/"; new=$((new + 1)); }
  done
  # An archive over GitHub's file limit arrives as NAME.age.part000, .part001, … beside NAME.age.parts (the whole file's
  # SHA-256, byte count and part count). Each is joined and kept only if complete and exact. One that is not is a
  # FAILURE for its kind: its stem is remembered, and the kind is not checked against an older archive (see open_).
  for stem in $(ls -1 "$DIR/offsite/$k" 2>/dev/null | sed -n 's/^\(.*\.age\)\.part\(s\|[0-9][0-9][0-9]\)$/\1/p' | sort -u); do
    why=$(join_parts "$DIR/offsite/$k" "$stem" "$DIR/archives/$k/$stem") || { echo "$stem" > "$T/broken.$k"; bad "offsite: $k/$stem is sent in parts but $why; the older archives are NOT accepted in its place"; continue; }
    [ "$why" = new ] && new=$((new + 1))
  done
done
[ -f "$DIR/offsite/HEAD.txt" ] && cp -p "$DIR/offsite/HEAD.txt" "$DIR/archives/HEAD.txt"
say "archives: $new new; held: $(find "$DIR/archives" -name '*.age' | wc -l | tr -d ' ') ($(du -sh "$DIR/archives" | cut -f1))"

# 2. Mirrors of the repositories GitHub holds (published mathematics, environment, research memory).
for r in $REPOS; do
  m=$DIR/git/$r.git
  if [ -d "$m" ]; then git -C "$m" remote update --prune >/dev/null 2>&1 || bad "mirror $r: update failed"
  else git clone -q --mirror "$GH/$r.git" "$m" 2>/dev/null || bad "mirror $r: clone failed (access?)"; fi
  [ -d "$m" ] && say "mirror $r: $(git -C "$m" for-each-ref --format='%(refname)' refs/heads refs/tags | wc -l | tr -d ' ') refs; default branch $(git -C "$m" log -1 --format='%h %cI' HEAD 2>/dev/null)"
done

# 3. Decrypt the newest of each kind with the Owner's key, and check it as a restore would.
newest() { ls -1 "$DIR/archives/$1"/*.age 2>/dev/null | sort | tail -1; }   # names are UTC stamps
open_() {  # open_ KIND → plaintext under $T/KIND, or fail
  local f; f=$(newest "$1")
  if [ -f "$T/broken.$1" ] && { [ -z "$f" ] || [ "$(cat "$T/broken.$1")" \> "$(basename "$f")" ]; }; then
    bad "$1: the newest archive ($(cat "$T/broken.$1")) did not arrive complete; not checking an older one in its place"; return 1
  fi
  if [ -z "$f" ]; then case "$REQUIRE" in *" $1 "*) bad "$1: no archive";; *) say "$1: none (not required)";; esac; return 1; fi
  mkdir -p "$T/$1"
  if age -d -i "$KEY" "$f" 2>"$T/$1.err" | zstd -dq 2>/dev/null | tar -C "$T/$1" -xf - 2>>"$T/$1.err"; then echo "$(basename "$f")"
  else bad "$1: $(basename "$f") does not decrypt with this key ($(grep -m1 'error' "$T/$1.err" | cut -c1-160))"; return 1; fi
}
if f=$(open_ bank); then
  h=$(python3 -I -c 'import json,sys;print(json.load(open(sys.argv[1]))["head"])' "$T/bank/snapshot.json" 2>/dev/null)
  w=$(awk '/^head/{print $2}' "$DIR/archives/HEAD.txt" 2>/dev/null)
  if [ -n "$h" ]; then say "bank: $f decrypts; snapshot head ${h:0:16} $([ "$h" = "$w" ] && echo "= HEAD.txt" || echo "(HEAD.txt ${w:0:16}: the newest bank archive may postdate it)")"
  else bad "bank: $f decrypts but holds no snapshot head"; fi
fi
if f=$(open_ research); then
  C=$T/research/restored.git; git init -q --bare "$C"
  if git -C "$C" fetch -q "$T/research/records.bundle" '+refs/*:refs/*' 2>/dev/null \
     && git -C "$C" fsck --no-dangling --no-progress --connectivity-only >/dev/null 2>&1; then
    want=$(cat "$T/research/HEAD"); n=$(git -C "$C" ls-tree -r --name-only "$want" 2>/dev/null | grep -c '\.md$')
    gh=""; [ -d "$DIR/git/Cascade-Research-Memory.git" ] && \
      gh=$(git -C "$DIR/git/Cascade-Research-Memory.git" cat-file -t "$want" 2>/dev/null)
    if git -C "$C" cat-file -e "$want^{commit}" 2>/dev/null; then
      say "research: $f decrypts; restored repository complete; HEAD ${want:0:12}, $n Markdown files; $([ "$gh" = commit ] && echo "that commit is on GitHub too" || echo "that commit is NOT in the GitHub mirror (unpushed, or the mirror is older)")"
    else bad "research: $f: recorded HEAD ${want:0:12} not in the bundle"; fi
  else bad "research: $f decrypts but the bundle does not restore"; fi
  # Commissions (CE-37): after the transfer the commission records are a repository of their own, sealed in the same
  # archive. Before it there is none (they live in the research repository above). CASCADE_RECOVERY_REQUIRE_COMMISSIONS=1
  # makes its absence a failure: use it for the drill that precedes a production cutover's reversal, and afterwards.
  if [ -f "$T/research/commissions/records.bundle" ]; then
    CC=$T/research/commissions.git; git init -q --bare "$CC"
    cw=$(cat "$T/research/commissions/HEAD" 2>/dev/null)
    if git -C "$CC" fetch -q "$T/research/commissions/records.bundle" '+refs/*:refs/*' 2>/dev/null \
       && git -C "$CC" fsck --no-dangling --no-progress --connectivity-only >/dev/null 2>&1 \
       && git -C "$CC" cat-file -e "$cw^{commit}" 2>/dev/null; then
      cn=$(git -C "$CC" ls-tree -r --name-only "$cw" 2>/dev/null | grep -c '/commission\.yaml$')
      cp=$(git -C "$CC" show "$cw:legacy/ARCHIVE.json" 2>/dev/null | sed -n 's/.*"card_head": "\([0-9a-f]*\)".*/\1/p')
      say "commissions: restored repository complete; HEAD ${cw:0:12}, $cn commissions; archive pin to the research repository ${cp:0:12}"
    else bad "commissions: the bundle does not restore its recorded HEAD ${cw:0:12}"; fi
  elif [ "${CASCADE_RECOVERY_REQUIRE_COMMISSIONS:-0}" = 1 ]; then bad "commissions: the research archive holds no commissions bundle"
  else say "commissions: none in this archive (they are still inside the research repository)"; fi
fi
if f=$(open_ library); then
  n=$(tar -tf "$T/library/library.tar" 2>/dev/null | grep -c '^\./records/.*\.json$')
  [ "$n" -gt 0 ] && say "library: $f decrypts; $n records" || bad "library: $f holds no records"
fi
if f=$(open_ lessons); then
  ic=$(sqlite3 "$T/lessons/lessons.db" 'pragma integrity_check' 2>&1)
  [ "$ic" = ok ] && say "lessons: $f decrypts; readers' store integrity ok" || bad "lessons: $f integrity: $ic"
fi
if f=$(open_ lab); then
  b=""; for t in "$T"/lab/*.tar; do [ -e "$t" ] && { tar -tf "$t" >/dev/null 2>&1 || b="$b $(basename "$t")"; }; done
  nb=$(ls "$T"/lab/*.bundle 2>/dev/null | wc -l | tr -d ' '); nc=$(ls "$T"/lab/*-changes.tar 2>/dev/null | wc -l | tr -d ' ')
  [ -z "$b" ] && say "lab: $f decrypts; gateway state, /etc/cascade, $nb workspace bundles and $nc workspace change sets read" || bad "lab: unreadable:$b"
fi
# Historical archives (#433): staged originals that archive:sha256 citations name; each must match its digest.
if f=$(open_ historical); then
  b=""; n=0
  if tar -C "$T/historical" -xf "$T/historical/historical.tar" 2>/dev/null; then
    for e in "$T"/historical/historical-archives/*/; do
      [ -d "$e" ] || continue; n=$((n + 1)); h=$(basename "$e")
      [ "$(shasum -a 256 < "$e/source.zip" | cut -c1-64)" = "$h" ] || b="$b ${h:0:12}"
    done
  else b=" historical.tar"; fi
  [ -z "$b" ] && say "historical: $f decrypts; $n staged originals match their SHA-256" || bad "historical: $f wrong:$b"
fi
# Retired workspaces: verify the sealed unpublished commits and changed-file archives.
if f=$(open_ retired); then
  b=""
  for t in "$T"/retired/*.tar; do
    [ -e "$t" ] || continue
    tar -tf "$t" >/dev/null 2>&1 || b="$b $(basename "$t")"
  done
  for t in "$T"/retired/*.bundle; do
    [ -s "$t" ] || continue
    git bundle list-heads "$t" >/dev/null 2>&1 || b="$b $(basename "$t")"
  done
  if [ -z "$b" ]; then
    nb=$(find "$T/retired" -maxdepth 1 -name '*.bundle' | wc -l | tr -d ' ')
    nc=$(find "$T/retired" -maxdepth 1 -name '*-changes.tar' | wc -l | tr -d ' ')
    nu=$(find "$T/retired" -maxdepth 1 -name '*.uncopied' | wc -l | tr -d ' ')
    say "retired: $f decrypts; $nb bundles and $nc change sets readable; $nu oversized-file lists"
  else bad "retired: $f has unreadable files:$b"; fi
fi

# Atlas: check the immutable edition bytes against their sealed SHA-256 manifest.
if f=$(open_ atlas); then
  if n=$(python3 -I - "$T/atlas" <<'PY'
import hashlib, pathlib, re, sys
root = pathlib.Path(sys.argv[1])
manifest = root / "SHA256SUMS"
if not manifest.is_file():
    sys.exit(1)
entries = manifest.read_text().splitlines()
if not entries:
    sys.exit(1)
seen = set()
for line in entries:
    digest, sep, rel = line.partition("  ")
    parts = pathlib.PurePosixPath(rel).parts
    if not sep or not re.fullmatch(r"[0-9a-f]{64}", digest) or len(parts) != 2 or parts[0] != "editions" or not parts[1].endswith(".json"):
        sys.exit(1)
    path = root.joinpath(*parts)
    if path.is_symlink() or not path.is_file() or path.name in seen:
        sys.exit(1)
    seen.add(path.name)
    h = hashlib.sha256()
    with path.open("rb") as file:
        for chunk in iter(lambda: file.read(1 << 20), b""):
            h.update(chunk)
    if h.hexdigest() != digest:
        sys.exit(1)
if seen != {p.name for p in (root / "editions").glob("*.json")}:
    sys.exit(1)
print(len(seen))
PY
  ); then say "atlas: $f decrypts; $n immutable edition files match SHA-256"
  else bad "atlas: $f edition checksums or manifest failed"; fi
fi

rm -rf "$T"
if grep -q '^FAIL' "$OUT"; then say "RESULT FAILED (lines above)"; exit 1; fi
say "RESULT ok: every required archive kind decrypts with the Owner's key and passes its checks"
