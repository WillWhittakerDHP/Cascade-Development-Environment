#!/usr/bin/env bash
# Lessons: build Lessons/ from this commit into a static directory and serve it at $CASCADE_LESSONS_HOSTNAME.
# Static files only; no process of its own. Case-bank originals a lesson quotes are not in Git: they live in
# $CASCADE_LESSONS_ROOT/private (root-only) and are covered by cascade-backup.
. "$(dirname "$0")/lib.sh"; need_root

R="$CASCADE_LESSONS_ROOT"; REPO="$(dirname "$SERVER_DIR")"
install -d -m 755 -o root -g root "$R" "$R/builds"
install -d -m 700 -o root -g root "$R/private"

log "build"
commit=$(git -C "$REPO" rev-parse HEAD)
new="$R/builds/$commit-$(date -u +%Y%m%dT%H%M%SZ)"
python3 -I "$REPO/Lessons/build.py" --out "$new" --originals "$R/private" --commit "$commit" \
  || die "lesson build failed; a missing original goes in $R/private (Lessons/README.md)"
find "$new" -type d -exec chmod 755 {} +; find "$new" -type f -exec chmod 644 {} +
ln -sfn "$new" "$R/site.new" && mv -T "$R/site.new" "$R/site"     # atomic switch
ls -1dt "$R"/builds/*/ | tail -n +4 | xargs -r rm -rf               # keep the last three builds

log "HTTPS"
F=/etc/caddy/sites/lessons.caddy
if [ -n "$CASCADE_LESSONS_HOSTNAME" ]; then
  install -d -m 755 /etc/caddy/sites
  cat > "$F" <<EOF
# Managed by CascadeServer/deploy/67-lessons.sh — do not edit here.
$CASCADE_LESSONS_HOSTNAME {
	encode gzip
	root * $R/site
	file_server
	header {
		Strict-Transport-Security "max-age=31536000"
		X-Content-Type-Options nosniff
		Referrer-Policy no-referrer
		Cache-Control "no-cache"
		-Server
	}
}
EOF
  caddy validate --config /etc/caddy/Caddyfile --adapter caddyfile >/dev/null || die "Caddy rejects $F"
  systemctl reload caddy || systemctl restart caddy
  for i in 1 2 3 4 5 6; do
    got=$(curl -fsS --resolve "$CASCADE_LESSONS_HOSTNAME:443:127.0.0.1" "https://$CASCADE_LESSONS_HOSTNAME/version.json" 2>/dev/null \
          | python3 -c 'import json,sys; print(json.load(sys.stdin)["build"])' 2>/dev/null || true)
    [ "$got" = "$commit" ] && break; sleep 5
  done
  [ "$got" = "$commit" ] && log "serving https://$CASCADE_LESSONS_HOSTNAME/ at ${commit:0:7}" \
    || log "WARNING: https://$CASCADE_LESSONS_HOSTNAME/ not answering with this build yet (certificate? DNS?)"
else
  rm -f "$F"; systemctl reload caddy 2>/dev/null || true
  log "CASCADE_LESSONS_HOSTNAME unset: lessons built in $R/site, not served"
fi
