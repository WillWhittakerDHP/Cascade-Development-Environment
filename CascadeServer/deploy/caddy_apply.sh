# Sourced by 60-services.sh and 67-lessons.sh (after lib.sh). Renders Cascade's Caddy configuration from its
# templates, validates the whole candidate in a staging directory, and only then installs it and reloads Caddy.
#
# Co-hosted applications (OPERATIONS.md, "Co-hosted applications") supply fragments that Cascade never writes:
#   $CADDY_ETC/apps-available/<app>.route.caddy   the body of a path Cascade reserves on the lessons host
#                                                  (lessons.caddy.tmpl reserves /scheduler); without a valid
#                                                  fragment the reserved path answers 503 and never reaches invitations
#   $CADDY_ETC/apps-available/<app>.site.caddy    a whole site on a hostname of the application's own
# Each fragment is checked on its own and then with the rest; a fragment that fails is left out with a warning, so an
# absent, broken or stopped application never stops Cascade's own sites from deploying or serving.
#
# CADDY_ETC and CADDY_RELOAD exist for isolated rehearsals (CascadeServer/tests/caddy_apply_test.sh).

: "${CADDY_ETC:=/etc/caddy}"
: "${CADDY_RELOAD:=systemctl reload caddy || systemctl restart caddy}"
CADDY_APP_NAME='^[a-z0-9][a-z0-9-]{0,39}$'

_caddy_valid() { caddy validate --adapter caddyfile --config "$1" >/dev/null 2>"$1.err"; }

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

# _caddy_app_alone FRAGMENT: does the fragment adapt by itself, in the position Cascade gives it?
_caddy_app_alone() {
  local f="$1" t; t="$(mktemp -d)"
  case "$f" in
    *.route.caddy) printf 'http://localhost:9 {\n\t@r path /r /r/*\n\thandle @r {\n\t\timport %s\n\t}\n}\n' "$f" > "$t/C" ;;
    *.site.caddy)
      # A site fragment may not claim a hostname Cascade serves.
      for h in "$CASCADE_HOSTNAME" "$CASCADE_LESSONS_HOSTNAME"; do
        [ -n "$h" ] && grep -Eq "(^|[^a-z0-9.-])$(printf '%s' "$h" | sed 's/\./\\./g')([^a-z0-9.-]|$)" "$f" && { rm -rf "$t"; return 1; }
      done
      printf 'import %s\n' "$f" > "$t/C" ;;
    *) rm -rf "$t"; return 1 ;;
  esac
  local rc=0; _caddy_valid "$t/C" || rc=$?; rm -rf "$t"; return $rc
}

# _caddy_stage DIR LESSONS(on|off) APPS(on|off): render a complete candidate into DIR, paths pointing inside DIR.
_caddy_stage() {
  local s="$1" f n
  install -d -m 755 "$s/sites" "$s/apps"
  for f in "$CADDY_ETC"/sites/*.caddy; do          # other sites keep their files; Cascade re-renders its own
    [ -e "$f" ] || continue; [ "$(basename "$f")" = lessons.caddy ] && continue
    cp "$f" "$s/sites/"
  done
  if [ "$3" = on ]; then
    for f in "$CADDY_ETC"/apps-available/*.caddy; do
      [ -e "$f" ] || continue; n="$(basename "$f")"; n="${n%.caddy}"; n="${n%.route}"; n="${n%.site}"
      if [[ ! $n =~ $CADDY_APP_NAME ]]; then log "WARNING: co-hosted fragment $f has an invalid name: left out"; continue; fi
      if _caddy_app_alone "$f"; then cp "$f" "$s/apps/"
      else log "WARNING: co-hosted fragment $f does not validate with this Caddy ($(caddy version | cut -d' ' -f1)): left out"; fi
    done
  fi
  [ "$2" = on ] && _caddy_render_lessons "$s/sites/lessons.caddy" "$s/apps"
  _caddy_render_main "$s/Caddyfile" "$s/sites" "$s/apps"
}

# caddy_apply LESSONS(on|off): validate the whole candidate, install it and reload. Nothing live changes unless
# Cascade's own configuration validates; co-hosted fragments that break the whole are dropped, not Cascade.
caddy_apply() {
  local lessons="$1" s live apps_dir new old f
  install -d -m 755 "$CADDY_ETC" "$CADDY_ETC/sites" "$CADDY_ETC/apps-available"
  s="$(mktemp -d "$CADDY_ETC/.stage.XXXXXX")"
  _caddy_stage "$s" "$lessons" on
  if ! _caddy_valid "$s/Caddyfile"; then
    if [ -n "$(ls -A "$s/apps")" ]; then
      log "WARNING: co-hosted fragments break the whole configuration; continuing without them:"; sed 's/^/  /' "$s/Caddyfile.err" >&2
      rm -rf "$s"; s="$(mktemp -d "$CADDY_ETC/.stage.XXXXXX")"
      _caddy_stage "$s" "$lessons" off
    fi
    _caddy_valid "$s/Caddyfile" || { cat "$s/Caddyfile.err" >&2; rm -rf "$s"; die "Caddy rejects Cascade's own configuration; nothing changed"; }
  fi
  # Keep the running set for one-step rollback (caddy_rollback).
  rm -rf "$CADDY_ETC/.previous"; install -d -m 700 "$CADDY_ETC/.previous/sites"
  [ -e "$CADDY_ETC/Caddyfile" ] && cp -p "$CADDY_ETC/Caddyfile" "$CADDY_ETC/.previous/"
  [ -e "$CADDY_ETC/sites/lessons.caddy" ] && cp -p "$CADDY_ETC/sites/lessons.caddy" "$CADDY_ETC/.previous/sites/"
  [ -L "$CADDY_ETC/apps-enabled" ] && readlink "$CADDY_ETC/apps-enabled" > "$CADDY_ETC/.previous/apps-enabled"
  # The enabled app set is a directory behind a symlink, switched atomically.
  new="$(mktemp -d "$CADDY_ETC/apps.$(date -u +%Y%m%dT%H%M%SZ).XXXXXX")"; cp -a "$s/apps/." "$new/"; chmod 755 "$new"
  apps_dir="$CADDY_ETC/apps-enabled"
  ln -sfn "$new" "$CADDY_ETC/.apps-enabled.new" && mv -T "$CADDY_ETC/.apps-enabled.new" "$apps_dir"
  if [ "$lessons" = on ]; then
    _caddy_render_lessons "$CADDY_ETC/sites/.lessons.caddy.new" "$apps_dir"; mv -f "$CADDY_ETC/sites/.lessons.caddy.new" "$CADDY_ETC/sites/lessons.caddy"
  else rm -f "$CADDY_ETC/sites/lessons.caddy"; fi
  _caddy_render_main "$CADDY_ETC/.Caddyfile.new" "$CADDY_ETC/sites" "$apps_dir"; mv -f "$CADDY_ETC/.Caddyfile.new" "$CADDY_ETC/Caddyfile"
  rm -rf "$s"
  for old in "$CADDY_ETC"/apps.*; do                # keep the live set and the one before it
    [ "$old" = "$new" ] && continue; [ -e "$CADDY_ETC/.previous/apps-enabled" ] && [ "$old" = "$(cat "$CADDY_ETC/.previous/apps-enabled")" ] && continue
    rm -rf "$old"
  done
  for f in "$CADDY_ETC"/apps-enabled/*.caddy; do [ -e "$f" ] && log "co-hosted fragment enabled: $(basename "$f")"; done; true
  if ! _caddy_valid "$CADDY_ETC/Caddyfile" || ! eval "$CADDY_RELOAD"; then
    log "ERROR: the installed configuration did not load; restoring the previous one"
    caddy_rollback; die "Caddy reload failed; previous configuration restored"
  fi
}

# caddy_rollback: put back the configuration that was live before the last caddy_apply, and reload.
caddy_rollback() {
  local p="$CADDY_ETC/.previous"
  [ -d "$p" ] || die "no previous Caddy configuration to restore"
  [ -e "$p/Caddyfile" ] && cp -p "$p/Caddyfile" "$CADDY_ETC/Caddyfile"
  if [ -e "$p/sites/lessons.caddy" ]; then cp -p "$p/sites/lessons.caddy" "$CADDY_ETC/sites/lessons.caddy"
  else rm -f "$CADDY_ETC/sites/lessons.caddy"; fi
  if [ -e "$p/apps-enabled" ] && [ -d "$(cat "$p/apps-enabled")" ]; then
    ln -sfn "$(cat "$p/apps-enabled")" "$CADDY_ETC/.apps-enabled.new" && mv -T "$CADDY_ETC/.apps-enabled.new" "$CADDY_ETC/apps-enabled"
  fi
  eval "$CADDY_RELOAD"
}

# caddy_apply_current: re-apply with the lessons site as it is now (step 60, and a co-hosted application after it
# changes its fragments).
caddy_apply_current() {
  local lessons=off
  [ -n "$CASCADE_LESSONS_HOSTNAME" ] && [ -e "$CADDY_ETC/sites/lessons.caddy" ] && lessons=on
  caddy_apply "$lessons"
}
