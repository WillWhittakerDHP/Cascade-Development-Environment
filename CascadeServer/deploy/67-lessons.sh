#!/usr/bin/env bash
# Lessons: the invited-reader service (cascade-lessons) and the static lesson site at $CASCADE_LESSONS_HOSTNAME.
# A build goes live only if Lessons/check.py passes it against the active release (declarations, sections, a
# headless run of every station).
# Every lesson file is behind Caddy's forward_auth to the gateway's /_lesson/check, which asks cascade-lessons whether
# the reader's invite cookie is valid; only /enter (which takes the invite) and /_lesson/ are reachable without one.
# cascade-backup covers the readers' store; the site is rebuilt from Git.
. "$(dirname "$0")/lib.sh"; need_root

R="$CASCADE_LESSONS_ROOT"; REPO="$(dirname "$SERVER_DIR")"
install -d -m 755 -o root -g root "$R" "$R/builds"

log "identity, store, service and CLI"
ensure_group cascade-lessonsclient
ensure_user cascade-lessons "$R/state"
usermod -aG cascade-lessonsclient cascade-gw
install -d -m 700 -o cascade-lessons -g cascade-lessons "$R/state"
install -D -m 755 "$SERVER_DIR/lessons/cascade_lessons_service.py" "$CASCADE_OPT/lessons/cascade_lessons_service.py"
chown -R root:root "$CASCADE_OPT/lessons"; chmod -R go-w "$CASCADE_OPT/lessons"
install -m 755 "$SERVER_DIR/sbin/cascade-lessons" /usr/local/sbin/cascade-lessons
install -m 644 "$DEPLOY_DIR/files/cascade-lessons.service" /etc/systemd/system/
systemctl daemon-reload
systemctl enable --now cascade-lessons >/dev/null; systemctl restart cascade-lessons
for i in 1 2 3 4 5; do [ -S /run/cascade-lessons/lessons.sock ] && break; sleep 1; done
[ -S /run/cascade-lessons/lessons.sock ] || die "lessons socket missing (journalctl -u cascade-lessons)"
sudo -u cascade-gw python3 -I -c "
import socket,json; s=socket.socket(socket.AF_UNIX); s.settimeout(20); s.connect('/run/cascade-lessons/lessons.sock')
s.sendall(b'GET /status HTTP/1.1\r\nHost: l\r\nConnection: close\r\n\r\n'); d=b''
while (c:=s.recv(65536)): d+=c
print(json.loads(d.split(b'\r\n\r\n',1)[1]))" | sed 's/^/[lessons] /' || die "gateway identity cannot reach the lessons socket"
for u in cascade-bank cascade-lean cascade-library; do
  sudo -u $u python3 -I -c "import socket;s=socket.socket(socket.AF_UNIX);s.connect('/run/cascade-lessons/lessons.sock')" 2>/dev/null \
    && die "$u can open the lessons socket (it must not)"
done
# The gateway picks up the new group, module and CASCADE_LESSONS_HOSTNAME only on restart.
systemctl restart cascade-gateway; sleep 2
curl -fsS http://127.0.0.1:8471/healthz >/dev/null || die "gateway not healthy after restart (journalctl -u cascade-gateway)"

log "checker (Node + jsdom, pinned by Lessons/check/package-lock.json)"
command -v node >/dev/null && command -v npm >/dev/null || \
  { NEEDRESTART_MODE=l DEBIAN_FRONTEND=noninteractive apt-get install -y -q nodejs npm >/dev/null; }
NM="$CASCADE_OPT/lessons-check"
if ! cmp -s "$REPO/Lessons/check/package-lock.json" "$NM/package-lock.json" 2>/dev/null; then
  rm -rf "$NM"; install -d -m 755 "$NM"
  cp "$REPO/Lessons/check/package.json" "$REPO/Lessons/check/package-lock.json" "$NM/"
  (cd "$NM" && npm ci --ignore-scripts --no-audit --no-fund --loglevel=error) || die "npm ci for the lesson checker failed"
  chown -R root:root "$NM"; chmod -R go-w "$NM"
fi

log "build"
commit=$(git -C "$REPO" rev-parse HEAD)
new="$R/builds/$commit-$(date -u +%Y%m%dT%H%M%SZ)"
python3 -I "$REPO/Lessons/build.py" --out "$new" --commit "$commit" || die "lesson build failed"
find "$new" -type d -exec chmod 755 {} +; find "$new" -type f -exec chmod 644 {} +

log "check (declarations of the active build, sections of its books, every station run headless)"
# The lesson's scripts run under jsdom, so the check runs as an unprivileged user.
if ! sudo -u nobody env HOME=/tmp python3 -I "$REPO/Lessons/check.py" --built "$new" --server-root "$CASCADE_ROOT" \
       --node-modules "$NM/node_modules" > "$new.check.txt" 2>&1; then
  sed 's/^/[check] /' "$new.check.txt"; rm -rf "$new"
  die "the lesson check failed; the site was not changed (the stations above say why)"
fi
sed 's/^/[check] /' "$new.check.txt"
ln -sfn "$new" "$R/site.new" && mv -T "$R/site.new" "$R/site"     # atomic switch
ls -1dt "$R"/builds/*/ | tail -n +4 | xargs -r rm -rf               # keep the last three builds
ls -1t "$R"/builds/*.check.txt 2>/dev/null | tail -n +4 | xargs -r rm -f

log "HTTPS"
F=/etc/caddy/sites/lessons.caddy
if [ -n "$CASCADE_LESSONS_HOSTNAME" ]; then
  install -d -m 755 /etc/caddy/sites
  sed -e "s/@HOST@/$CASCADE_LESSONS_HOSTNAME/" -e "s|@SITE@|$R/site|g" "$DEPLOY_DIR/files/lessons.caddy.tmpl" > "$F"
  caddy validate --config /etc/caddy/Caddyfile --adapter caddyfile >/dev/null || die "Caddy rejects $F"
  systemctl reload caddy || systemctl restart caddy
  U="https://$CASCADE_LESSONS_HOSTNAME"; RS=(--resolve "$CASCADE_LESSONS_HOSTNAME:443:127.0.0.1")
  gate=; enter=
  for i in 1 2 3 4 5 6; do
    gate=$(curl -s -o /dev/null -w '%{http_code}' "${RS[@]}" "$U/" || true)
    enter=$(curl -s -o /dev/null -w '%{http_code}' "${RS[@]}" "$U/enter" || true)
    [ "$gate" = 401 ] && [ "$enter" = 200 ] && break; sleep 5
  done
  atlas=$(curl -s -o /dev/null -w '%{http_code}' "${RS[@]}" "$U/atlas/" || true)
  if [ "$atlas" = 200 ]; then
    rm -f "$F"; systemctl reload caddy
    die "$U/atlas/ answered 200 without an invitation: site withdrawn, the atlas gate is not working"
  fi
  if [ "$gate" = 401 ] && [ "$enter" = 200 ]; then
    log "serving $U/ at ${commit:0:7}: lessons need an invitation (no cookie: 401), /enter open; /atlas/ without one: $atlas"
  elif [ "$gate" = 200 ]; then
    rm -f "$F"; systemctl reload caddy
    die "$U/ answered 200 without an invitation: site withdrawn, the gate is not working"
  else
    log "WARNING: $U/ not answering as expected yet (/ → $gate, /enter → $enter; certificate? DNS?)"
  fi
else
  rm -f "$F"; systemctl reload caddy 2>/dev/null || true
  log "CASCADE_LESSONS_HOSTNAME unset: lessons built in $R/site, not served"
fi
