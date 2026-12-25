# Sourced by 60-services.sh and 67-lessons.sh (after lib.sh). A co-hosted application runs it as a command, as root:
#   caddy_apply.sh check      what an apply would enable, and why anything would be left out; changes nothing
#   caddy_apply.sh apply      apply the fragments as they are now (caddy_apply_current)
#   caddy_apply.sh rollback   restore and load the configuration from before the last apply
# Renders Cascade's Caddy configuration from its templates, validates the whole candidate in a private
# staging directory, installs it, checks that the Caddy service's own user can read it, and only then loads it.
#
# Co-hosted applications (OPERATIONS.md, "Co-hosted applications") put fragments in $CADDY_ETC/apps-available, which
# Cascade reads and never writes:
#   <app>.site.caddy      the application's own origin, https://<app>.$CASCADE_APPS_DOMAIN, and nothing else, proxied
#                         only to Unix sockets in /run/<app>/
#   <app>.redirect.caddy  the body of /<app> on the lessons host, which lessons.caddy.tmpl reserves (only "scheduler"):
#                         a temporary redirect to the application's origin, nothing else
# A fragment is enabled only if it is root's, not writable by anyone else, free of environment placeholders, valid for
# this Caddy alone and within its bounds (caddy_fragment_check.py). A redirect is enabled only beside its own enabled
# site, and only once that hostname resolves to this host. Otherwise the reserved path answers 503. If the fragments
# break the whole, all of them are left out. An absent, broken or stopped application never stops Cascade deploying
# or serving, and never leaves a redirect to somewhere that cannot answer for it.
#
# Enabled copies are root:$CADDY_GROUP 0640 in a root:$CADDY_GROUP 0750 directory behind the apps-enabled symlink,
# whatever the source's mode; the last differing set is kept for caddy_rollback, older ones removed. One apply runs
# at a time ($CADDY_ETC/.caddy_apply.lock). Diagnostics are printed with bcrypt hashes redacted and are not kept.
#
# CADDY_ETC, CADDY_SYSTEMCTL, CADDY_SERVICE_USER, CADDY_GROUP, CADDY_FILE_OWNER and CADDY_FRAGMENT_UID exist for
# isolated rehearsals (CascadeServer/tests/caddy_apply_test.sh); production uses the defaults.

: "${CADDY_ETC:=/etc/caddy}"
: "${CADDY_SYSTEMCTL:=systemctl}"
: "${CADDY_SERVICE_USER:=caddy}"     # the identity caddy.service reads its configuration as
: "${CADDY_GROUP:=caddy}"
: "${CADDY_FILE_OWNER:=root}"
: "${CADDY_FRAGMENT_UID:=0}"         # who must own a fragment for Cascade to enable it
: "${CADDY_LOCK_WAIT:=600}"
: "${CADDY_APP_RUN:=/run}"           # a site may proxy only to Unix sockets in $CADDY_APP_RUN/<app>/
: "${CASCADE_APPS_DOMAIN:=${CASCADE_LESSONS_HOSTNAME:-}}"
CADDY_APP_NAME='^[a-z0-9][a-z0-9-]{0,39}$'
CADDY_REDIRECT_APPS=" scheduler "   # applications whose /<app> path lessons.caddy.tmpl reserves
CADDY_CHECK="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/caddy_fragment_check.py"

_caddy_hook() { :; }                 # rehearsals inject failures here (tests only)
_caddy_redact() { sed -E 's/\$2[abxy]?\$[0-9]{2}\$[./A-Za-z0-9]{53}/[bcrypt hash]/g'; }
_caddy_say() { _caddy_redact < "$1" | grep -v '"level":"\(info\|warn\)"' | sed 's/^/  /' | head -20 >&2; }
_caddy_first() { _caddy_redact < "$1" | grep -v '"level":"\(info\|warn\)"' | grep -m1 . | cut -c1-240; }

# _caddy_valid CONFIG DIAG
_caddy_valid() { caddy validate --adapter caddyfile --config "$1" >/dev/null 2>"$2"; }

# _caddy_render_main OUT SITES_DIR APPS_DIR
_caddy_render_main() {
  local glob=""; [ -n "${CASCADE_ACME_EMAIL:-}" ] && glob="{\\n\\temail $CASCADE_ACME_EMAIL\\n}\\n"
  [ -n "${CADDY_TEST_GLOBAL:-}" ] && glob="$CADDY_TEST_GLOBAL"     # isolated rehearsals only: ports, admin, local CA
  sed -e "s/@HOSTNAME@/$CASCADE_HOSTNAME/" -e "s|@GLOBAL@|$glob|" -e "s|@SITES@|$2|g" -e "s|@APPS@|$3|g" \
    "$DEPLOY_DIR/files/Caddyfile.tmpl" > "$1"
}

# _caddy_render_lessons OUT APPS_DIR
_caddy_render_lessons() {
  sed -e "s/@HOST@/$CASCADE_LESSONS_HOSTNAME/" -e "s|@SITE@|$CASCADE_LESSONS_ROOT/site|g" -e "s|@APPS@|$2|g" \
    "$DEPLOY_DIR/files/lessons.caddy.tmpl" > "$1"
}

# _caddy_resolve HOST: the addresses HOST resolves to, one per line (a rehearsal may replace this).
_caddy_resolve() { getent ahosts "$1" 2>/dev/null | awk '{print $1}' | sort -u; }

# _caddy_points_here HOST: does HOST resolve, and only to addresses Cascade's own hostnames resolve to?
_caddy_points_here() {
  local a b; [ -n "$CASCADE_HOSTNAME" ] || return 1
  a="$(_caddy_resolve "$1")"
  b="$( { _caddy_resolve "$CASCADE_HOSTNAME"; [ -n "$CASCADE_LESSONS_HOSTNAME" ] && _caddy_resolve "$CASCADE_LESSONS_HOSTNAME"; true; } | sort -u)"
  [ -n "$a" ] && [ -z "$(comm -23 <(printf '%s\n' "$a") <(printf '%s\n' "$b"))" ]
}

# _caddy_file_ok FRAGMENT: prints why Cascade will not enable it, if it won't.
_caddy_file_ok() {
  local f="$1" m
  [ -L "$f" ] && { echo "is a symbolic link"; return 1; }
  [ -f "$f" ] || { echo "is not a regular file"; return 1; }
  [ "$(stat -c %u "$f")" = "$CADDY_FRAGMENT_UID" ] || { echo "is not owned by root"; return 1; }
  m="$(stat -c %a "$f")"; (( 8#$m & 8#022 )) && { echo "is writable by group or others (mode $m)"; return 1; }
  [ "$(stat -c %s "$f")" -le 65536 ] || { echo "is over 64 KiB"; return 1; }
  grep -Eq '\{\$|\{env\.' "$f" && { echo "uses an environment placeholder (deploy steps validate without the service's environment)"; return 1; }
  (( 8#$m & 8#004 )) && log "WARNING: co-hosted fragment $f is readable by everyone (mode $m); its enabled copy is 0640" >&2
  return 0
}

# _caddy_reserved_wrap APP LINE: a site whose reserved /APP holds LINE between two sentinels (caddy_fragment_check.py).
_caddy_reserved_wrap() {
  printf 'http://localhost:9 {\n\t@r path /%s /%s/*\n\thandle @r {\n\t\theader X-Cascade-Reserved before\n\t\t%s\n\t\trespond "after" 503\n\t}\n\trespond "site" 404\n}\n' "$1" "$1" "$2"
}

# _caddy_fragment_ok FRAGMENT KIND APP DIR: valid for this Caddy alone and within its bounds? Prints why not.
_caddy_fragment_ok() {
  local f="$1" kind="$2" app="$3" d="$4" host="$3.$CASCADE_APPS_DOMAIN" w
  [ -n "$CASCADE_APPS_DOMAIN" ] || { echo "no domain for co-hosted applications (CASCADE_APPS_DOMAIN)"; return 1; }
  case "$host" in "$CASCADE_HOSTNAME"|"$CASCADE_LESSONS_HOSTNAME") echo "$host is Cascade's"; return 1 ;; esac
  w="$d/$app.$kind.wrap"
  if [ "$kind" = site ]; then
    printf 'http://localhost:9 {\n\trespond 204\n}\nimport %s\n' "$f" > "$w"
  else   # the fragment between two sentinels, as lessons.caddy.tmpl places it; the baseline is the same without it
    _caddy_reserved_wrap "$app" "import $f" > "$w"; _caddy_reserved_wrap "$app" "" > "$w.base"
    caddy adapt --adapter caddyfile --config "$w.base" > "$w.base.json" 2>"$w.err" || { echo "baseline does not adapt: $(_caddy_first "$w.err")"; return 1; }
  fi
  _caddy_valid "$w" "$w.err" || { echo "does not validate with this Caddy ($(caddy version | cut -d' ' -f1)): $(_caddy_first "$w.err")"; return 1; }
  caddy adapt --adapter caddyfile --config "$w" > "$w.json" 2>"$w.err" || { echo "does not adapt: $(_caddy_first "$w.err")"; return 1; }
  if [ "$kind" = site ]; then python3 -I "$CADDY_CHECK" site "$host" "$w.json" "$CADDY_APP_RUN/$app"
  else python3 -I "$CADDY_CHECK" redirect "$host" "$w.json" "$w.base.json" "$app"; fi
}

# _caddy_stage DIR APPS(on|off) LESSONS(on|off): render a complete candidate into DIR, paths pointing inside DIR.
_caddy_stage() {
  local s="$1" f b app kind why
  install -d -m 700 "$s/sites" "$s/apps" "$s/diag"
  for f in "$CADDY_ETC"/sites/*.caddy; do          # other sites keep their files; Cascade re-renders its own
    [ -e "$f" ] || continue; [ "$(basename "$f")" = lessons.caddy ] && continue
    cp -p "$f" "$s/sites/"
  done
  if [ "$2" = on ] && [ -d "$CADDY_ETC/apps-available" ]; then
    b="$(stat -c '%u %a' "$CADDY_ETC/apps-available")"
    if [ "${b% *}" != "$CADDY_FRAGMENT_UID" ] || (( 8#${b#* } & 8#022 )); then
      log "WARNING: $CADDY_ETC/apps-available is not root's alone; every co-hosted fragment left out"
    else
      for f in "$CADDY_ETC"/apps-available/*; do
        [ -e "$f" ] || [ -L "$f" ] || continue; [ -d "$f" ] && continue     # a subdirectory is a parking place
        b="$(basename "$f")"
        case "$b" in
          *.site.caddy) kind=site; app="${b%.site.caddy}" ;;
          *.redirect.caddy) kind=redirect; app="${b%.redirect.caddy}" ;;
          *.route.caddy) log "WARNING: co-hosted fragment $f: path-hosted applications are no longer supported (use <app>.site.caddy and <app>.redirect.caddy): left out"; continue ;;
          *) log "WARNING: $f is not a co-hosted fragment (<app>.site.caddy or <app>.redirect.caddy): left out"; continue ;;
        esac
        if [[ ! $app =~ $CADDY_APP_NAME ]]; then log "WARNING: co-hosted fragment $f has an invalid name: left out"; continue; fi
        if [ "$kind" = redirect ] && [[ $CADDY_REDIRECT_APPS != *" $app "* ]]; then
          log "WARNING: co-hosted fragment $f: Cascade reserves no /$app path: left out"; continue
        fi
        why="$(_caddy_file_ok "$f")" || { log "WARNING: co-hosted fragment $f $why: left out"; continue; }
        why="$(_caddy_fragment_ok "$f" "$kind" "$app" "$s/diag")" || { log "WARNING: co-hosted fragment $f $why: left out"; continue; }
        cp "$f" "$s/apps/$b"
      done
      for f in "$s"/apps/*.redirect.caddy; do      # a redirect only beside its own site, and only once DNS points here
        [ -e "$f" ] || continue; app="$(basename "$f" .redirect.caddy)"
        if [ ! -e "$s/apps/$app.site.caddy" ]; then
          log "WARNING: /$app redirect held back: $app.site.caddy is not enabled; /$app answers 503"; rm -f "$f"
        elif ! _caddy_points_here "$app.$CASCADE_APPS_DOMAIN"; then
          log "WARNING: /$app redirect held back: $app.$CASCADE_APPS_DOMAIN does not resolve to this host yet; /$app answers 503"; rm -f "$f"
        fi
      done
    fi
  fi
  [ "$3" = on ] && _caddy_render_lessons "$s/sites/lessons.caddy" "$s/apps"
  _caddy_render_main "$s/Caddyfile" "$s/sites" "$s/apps"
}

# _caddy_service_reads CONFIG DIR: does the Caddy service's user see exactly the configuration root validated? (Only as
# root.) Comparing the adapted results matters: an import glob over a directory that user cannot list matches nothing,
# so an unreadable site would otherwise vanish without any error. DIR must be private; both results are removed.
_caddy_same_json() {   # equal once lists of plain values are put in order (Caddy lists the files it hides unordered)
  python3 -I -c 'import json,sys
def c(x):
    if isinstance(x, dict): return {k: c(v) for k, v in x.items()}
    if isinstance(x, list):
        x = [c(v) for v in x]
        return sorted(x, key=json.dumps) if all(not isinstance(v, (dict, list)) for v in x) else x
    return x
sys.exit(c(json.load(open(sys.argv[1]))) != c(json.load(open(sys.argv[2]))))' "$1" "$2"
}
_caddy_service_reads() {
  [ "$(id -u)" = 0 ] && id "$CADDY_SERVICE_USER" >/dev/null 2>&1 || return 0
  local rc=0
  caddy adapt --adapter caddyfile --config "$1" > "$2/root.json" 2>"$2/reads" || rc=1
  [ "$rc" = 0 ] && { (cd / && runuser -u "$CADDY_SERVICE_USER" -- caddy adapt --adapter caddyfile --config "$1" > "$2/service.json" 2>>"$2/reads") || rc=1; }
  [ "$rc" = 0 ] && { _caddy_same_json "$2/root.json" "$2/service.json" || { echo "the $CADDY_SERVICE_USER user sees a different configuration (an unreadable file or directory)" >> "$2/reads"; rc=1; }; }
  rm -f "$2/root.json" "$2/service.json"; return "$rc"
}

# _caddy_load: reload a running Caddy (a rejected configuration leaves the running one in place); start a stopped one.
_caddy_load() {
  if "$CADDY_SYSTEMCTL" is-active --quiet caddy; then "$CADDY_SYSTEMCTL" reload caddy
  else "$CADDY_SYSTEMCTL" restart caddy && "$CADDY_SYSTEMCTL" is-active --quiet caddy; fi
}

# _caddy_restore_files SOURCE: put the files recorded in $CADDY_ETC/SOURCE (.restore or .previous) back (no load).
_caddy_restore_files() {
  local p="$CADDY_ETC/$1" t
  if [ -e "$p/Caddyfile" ]; then cp -p "$p/Caddyfile" "$CADDY_ETC/.Caddyfile.new" && mv -fT "$CADDY_ETC/.Caddyfile.new" "$CADDY_ETC/Caddyfile"; fi
  if [ -e "$p/sites/lessons.caddy" ]; then
    cp -p "$p/sites/lessons.caddy" "$CADDY_ETC/sites/.lessons.caddy.new" && mv -fT "$CADDY_ETC/sites/.lessons.caddy.new" "$CADDY_ETC/sites/lessons.caddy"
  else rm -f "$CADDY_ETC/sites/lessons.caddy"; fi
  if [ -e "$p/apps-enabled" ] && t="$(cat "$p/apps-enabled")" && [ -d "$t" ]; then
    ln -sfn "$t" "$CADDY_ETC/.apps-enabled.new" && mv -T "$CADDY_ETC/.apps-enabled.new" "$CADDY_ETC/apps-enabled"
  elif [ -e "$p/no-apps-enabled" ]; then rm -f "$CADDY_ETC/apps-enabled"; fi
  rm -f "$CADDY_ETC/.Caddyfile.new" "$CADDY_ETC/sites/.lessons.caddy.new" "$CADDY_ETC/.apps-enabled.new"
}

# _caddy_switch NEW_APPS_DIR LESSONS: three atomic renames of files prepared beforehand; any failure returns 1.
_caddy_switch() {
  ln -sfn "$1" "$CADDY_ETC/.apps-enabled.new" || return 1
  mv -T "$CADDY_ETC/.apps-enabled.new" "$CADDY_ETC/apps-enabled" || return 1
  _caddy_hook apps-enabled || return 1
  if [ "$2" = on ]; then mv -fT "$CADDY_ETC/sites/.lessons.caddy.new" "$CADDY_ETC/sites/lessons.caddy" || return 1
  else rm -f "$CADDY_ETC/sites/lessons.caddy" || return 1; fi
  _caddy_hook lessons || return 1
  mv -fT "$CADDY_ETC/.Caddyfile.new" "$CADDY_ETC/Caddyfile" || return 1
  _caddy_hook caddyfile || return 1
}

# _caddy_digest: what the live set says (Caddyfile, lessons site, enabled fragments), as one hash.
_caddy_digest() {
  { cat "$CADDY_ETC/Caddyfile" "$CADDY_ETC/sites/lessons.caddy" 2>/dev/null
    for f in "$CADDY_ETC"/apps-enabled/*.caddy; do [ -e "$f" ] && { echo "== $(basename "$f")"; cat "$f"; }; done; true; } | sha256sum
}

_caddy_lock() {
  install -d -m 755 "$CADDY_ETC"
  exec {CADDY_LOCK_FD}>"$CADDY_ETC/.caddy_apply.lock"
  flock -w "$CADDY_LOCK_WAIT" "$CADDY_LOCK_FD" || die "another Caddy apply has held $CADDY_ETC/.caddy_apply.lock for ${CADDY_LOCK_WAIT}s; nothing changed"
}
_caddy_unlock() { exec {CADDY_LOCK_FD}>&-; }

# caddy_apply LESSONS(on|off): validate the whole candidate, install it and load it. Nothing live changes unless
# Cascade's own configuration validates; co-hosted fragments that break the whole are dropped, not Cascade.
caddy_apply() {
  _caddy_lock
  _caddy_apply_locked "$1"
  _caddy_unlock
}

_caddy_apply_locked() {
  local lessons="$1" s new p was apps_dir="$CADDY_ETC/apps-enabled" cur prev old f
  install -d -m 755 "$CADDY_ETC/sites"
  [ -d "$CADDY_ETC/apps-available" ] || install -d -m 755 "$CADDY_ETC/apps-available"
  # We hold the lock, so anything left by an interrupted apply is stale.
  rm -rf "$CADDY_ETC"/.stage.* "$CADDY_ETC"/.check.* "$CADDY_ETC/.restore" "$CADDY_ETC/.apps-enabled.new" "$CADDY_ETC/.Caddyfile.new" \
    "$CADDY_ETC/sites/.lessons.caddy.new" "$CADDY_ETC/Caddyfile.err"
  s="$(mktemp -d "$CADDY_ETC/.stage.XXXXXX")"
  _caddy_stage "$s" on "$lessons"
  if ! _caddy_valid "$s/Caddyfile" "$s/diag/whole"; then
    if [ -n "$(ls -A "$s/apps")" ]; then
      log "WARNING: co-hosted fragments break the whole configuration; continuing without them:"; _caddy_say "$s/diag/whole"
      rm -rf "$s"; s="$(mktemp -d "$CADDY_ETC/.stage.XXXXXX")"
      _caddy_stage "$s" off "$lessons"
    fi
    _caddy_valid "$s/Caddyfile" "$s/diag/whole" || { _caddy_say "$s/diag/whole"; rm -rf "$s"; die "Caddy rejects Cascade's own configuration; nothing changed"; }
  fi

  # Prepare everything before anything live is switched.
  new="$(mktemp -d "$CADDY_ETC/apps.$(date -u +%Y%m%dT%H%M%SZ).XXXXXX")"
  chown "$CADDY_FILE_OWNER:$CADDY_GROUP" "$new"; chmod 750 "$new"
  for f in "$s"/apps/*.caddy; do
    [ -e "$f" ] && install -m 0640 -o "$CADDY_FILE_OWNER" -g "$CADDY_GROUP" "$f" "$new/"
  done
  [ "$lessons" = on ] && _caddy_render_lessons "$CADDY_ETC/sites/.lessons.caddy.new" "$apps_dir"
  _caddy_render_main "$CADDY_ETC/.Caddyfile.new" "$CADDY_ETC/sites" "$apps_dir"
  p="$CADDY_ETC/.restore"; rm -rf "$p"; install -d -m 700 "$p/sites"    # the running set, restored on failure
  [ -e "$CADDY_ETC/Caddyfile" ] && cp -p "$CADDY_ETC/Caddyfile" "$p/"
  [ -e "$CADDY_ETC/sites/lessons.caddy" ] && cp -p "$CADDY_ETC/sites/lessons.caddy" "$p/sites/"
  if [ -L "$apps_dir" ]; then readlink "$apps_dir" > "$p/apps-enabled"; else : > "$p/no-apps-enabled"; fi
  was="$(_caddy_digest)"
  _caddy_hook prepared

  if ! _caddy_switch "$new" "$lessons"; then
    _caddy_restore_files .restore; rm -rf "$s"; die "installing the Caddy configuration failed; previous files restored, nothing loaded"
  fi
  if ! _caddy_service_reads "$CADDY_ETC/Caddyfile" "$s/diag"; then
    _caddy_say "$s/diag/reads"; _caddy_restore_files .restore; rm -rf "$s"
    die "the $CADDY_SERVICE_USER user cannot read the new configuration; previous files restored, nothing loaded"
  fi
  if ! _caddy_hook load || ! _caddy_load; then
    log "ERROR: Caddy did not load the new configuration; restoring the previous one"
    _caddy_restore_files .restore; rm -rf "$s"
    _caddy_load || die "Caddy did not load the previous configuration either: Caddy may not be serving (systemctl status caddy)"
    die "Caddy did not load the new configuration; previous configuration restored and loaded"
  fi
  rm -rf "$s"
  # caddy_rollback returns to the last configuration that differed from this one, so re-renders that change nothing
  # (step 60 then 67 in one deploy, or a repeated apply) do not use up the rollback.
  if [ "$(_caddy_digest)" != "$was" ]; then rm -rf "$CADDY_ETC/.previous"; mv -T "$CADDY_ETC/.restore" "$CADDY_ETC/.previous"
  else rm -rf "$CADDY_ETC/.restore"; fi
  cur="$(readlink "$apps_dir")"; prev="$(cat "$CADDY_ETC/.previous/apps-enabled" 2>/dev/null || true)"
  for old in "$CADDY_ETC"/apps.*; do               # keep the live set and the one before it
    [ "$old" = "$cur" ] || [ "$old" = "$prev" ] || rm -rf "$old"
  done
  for f in "$apps_dir"/*.caddy; do [ -e "$f" ] && log "co-hosted fragment enabled: $(basename "$f")"; done; true
}

# caddy_rollback: put back the configuration that was live before the last caddy_apply, and load it.
caddy_rollback() {
  local d
  _caddy_lock
  [ -d "$CADDY_ETC/.previous" ] || die "no previous Caddy configuration to restore"
  _caddy_restore_files .previous
  d="$(mktemp -d)"
  if ! _caddy_service_reads "$CADDY_ETC/Caddyfile" "$d"; then _caddy_say "$d/reads"; rm -rf "$d"; die "the $CADDY_SERVICE_USER user cannot read the previous configuration"; fi
  rm -rf "$d"
  _caddy_load || die "Caddy did not load the previous configuration (systemctl status caddy)"
  _caddy_unlock
}

# caddy_apply_current: re-apply with the lessons site as it is now (step 60, and a co-hosted application after it
# changes its fragments).
caddy_apply_current() {
  local lessons=off
  [ -n "$CASCADE_LESSONS_HOSTNAME" ] && [ -e "$CADDY_ETC/sites/lessons.caddy" ] && lessons=on
  caddy_apply "$lessons"
}

# caddy_check: report what an apply would enable, without changing anything. Exits 1 if any fragment in apps-available
# would be left out, or if the fragments would break the whole configuration.
caddy_check() {
  local s lessons=off f n=0 m=0 rc=0
  [ -n "$CASCADE_LESSONS_HOSTNAME" ] && [ -e "$CADDY_ETC/sites/lessons.caddy" ] && lessons=on
  _caddy_lock
  s="$(mktemp -d "$CADDY_ETC/.check.XXXXXX")"
  _caddy_stage "$s" on "$lessons"
  for f in "$CADDY_ETC"/apps-available/*; do { [ -f "$f" ] || [ -L "$f" ]; } && n=$((n+1)); done
  for f in "$s"/apps/*.caddy; do [ -e "$f" ] && { m=$((m+1)); log "would enable: $(basename "$f")"; }; done
  if [ "$m" -gt 0 ] && ! _caddy_valid "$s/Caddyfile" "$s/diag/whole"; then
    log "WARNING: these fragments break the whole configuration; an apply would leave all of them out:"; _caddy_say "$s/diag/whole"; rc=1
  fi
  [ "$m" -lt "$n" ] && rc=1
  rm -rf "$s"; _caddy_unlock; log "$m of $n co-hosted fragment(s) would be enabled"; return "$rc"
}

if [ "${BASH_SOURCE[0]}" = "$0" ]; then      # run as a command
  . "$(dirname "${BASH_SOURCE[0]}")/lib.sh"; need_root
  case "${1:-}" in
    check) caddy_check ;;
    apply) caddy_apply_current ;;
    rollback) caddy_rollback ;;
    *) echo "usage: sudo $0 check|apply|rollback" >&2; exit 2 ;;
  esac
fi
