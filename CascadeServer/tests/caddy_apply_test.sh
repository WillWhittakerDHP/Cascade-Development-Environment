#!/usr/bin/env bash
# Isolated rehearsal of CascadeServer/deploy/caddy_apply.sh with the real templates and the distribution's Caddy
# (Ubuntu 24.04: caddy 2.6.2, as deploy step 20 installs it). No network, no live configuration.
#
#   bash CascadeServer/tests/caddy_apply_test.sh                 as any user: behaviour
#   sudo bash CascadeServer/tests/caddy_apply_test.sh            as root: also ownership, modes and what the caddy user
#                                                                can read, with Caddy run as that user
#   sudo CADDY_TEST_SYSTEMD=1 bash .../caddy_apply_test.sh       CI only: the packaged caddy.service itself, on
#                                                                /etc/caddy (refuses on a Cascade host)
#
# Stubs stand in for the gateway (127.0.0.1:8471, as the templates name it) and the scheduler. The scheduler's
# fragments are realistic and carry a literal synthetic bcrypt hash; nothing reads the Caddy service's environment.
set -uo pipefail
command -v caddy >/dev/null || { echo "SKIP: caddy not installed"; exit 0; }
HERE="$(cd "$(dirname "$0")" && pwd)"; REAL_DEPLOY="$(cd "$HERE/../deploy" && pwd)"

MODE=user
if [ "$(id -u)" = 0 ]; then
  id caddy >/dev/null 2>&1 || { echo "SKIP: running as root needs the packaged caddy user"; exit 0; }
  MODE=root
  if [ "${CADDY_TEST_SYSTEMD:-}" = 1 ]; then
    [ -e /etc/cascade ] && { echo "REFUSED: CADDY_TEST_SYSTEMD replaces /etc/caddy; never run it on a Cascade host"; exit 2; }
    MODE=systemd
  fi
fi
# caddy.service has PrivateTmp, so its files must live outside /tmp in systemd mode.
if [ "$MODE" = systemd ]; then T="$(mktemp -d /srv/caddy-test.XXXXXX)"; else T="$(mktemp -d)"; fi
chmod 755 "$T"; PIDS=()
export TMPDIR="$T/tmp"; mkdir -p "$TMPDIR"
cleanup() {
  [ "$MODE" = systemd ] && systemctl stop caddy 2>/dev/null
  [ "$MODE" != systemd ] && "$T/svc" stop caddy 2>/dev/null
  for p in "${PIDS[@]}"; do kill "$p" 2>/dev/null; done; rm -rf "$T"
}
trap cleanup EXIT

P=0; F=0
check() { if [ "$1" = "$2" ]; then P=$((P+1)); echo "PASS $3"; else F=$((F+1)); echo "FAIL $3 (got '$1', want '$2')"; fi; }
log() { printf '[test] %s\n' "$*" >&2; }
die() { log "ERROR: $*"; exit 1; }

export DEPLOY_DIR="$REAL_DEPLOY" CASCADE_HOSTNAME=api.cascade.localhost
export CASCADE_LESSONS_HOSTNAME=cascade.localhost CASCADE_LESSONS_ROOT="$T/lessons"
export CADDY_TEST_GLOBAL='{\n\tadmin localhost:20199\n\thttp_port 18080\n\thttps_port 18443\n\tlocal_certs\n\tskip_install_trust\n\tstorage file_system '"$T"'/data\n}\n'
if [ "$MODE" = systemd ]; then export CADDY_ETC=/etc/caddy CADDY_SYSTEMCTL=systemctl; rm -rf /etc/caddy/*
else export CADDY_ETC="$T/etc" CADDY_SYSTEMCTL="$T/svc"; fi
if [ "$MODE" = user ]; then
  export CADDY_FILE_OWNER="$(id -un)" CADDY_GROUP="$(id -gn)" CADDY_FRAGMENT_UID="$(id -u)"; RUNAS=
else RUNAS=caddy; fi
SVC_STATE="$T/svc.d"; mkdir -p "$SVC_STATE" "$T/data" "$T/run/scheduler"; export SVC_STATE RUNAS
export CADDY_APP_RUN="$T/run"; SOCK="$T/run/scheduler/app.sock"; UP="unix/$SOCK"   # as /run/scheduler/app.sock
chmod 755 "$T/run"; chmod 750 "$T/run/scheduler"
[ "$MODE" != user ] && chown caddy:caddy "$T/data" && chown root:caddy "$T/run/scheduler"
mkdir -p "$CASCADE_LESSONS_ROOT/site/slides" "$CASCADE_LESSONS_ROOT/site/books"
echo lessons-index > "$CASCADE_LESSONS_ROOT/site/index.html"; echo slides > "$CASCADE_LESSONS_ROOT/site/slides/index.html"
echo books > "$CASCADE_LESSONS_ROOT/site/books/index.html"; chmod -R a+rX "$CASCADE_LESSONS_ROOT"

# A stand-in for `systemctl {is-active,reload,restart,stop} caddy`: Caddy run (as the caddy user when root) exactly as
# caddy.service's ExecStart and ExecReload run it.
cat > "$T/svc" <<'EOF'
#!/usr/bin/env bash
# Like systemd, start Caddy with no descriptors inherited from the caller (the apply lock among them).
for f in /proc/$$/fd/*; do n="${f##*/}"; [ "$n" -gt 2 ] && eval "exec $n>&-"; done 2>/dev/null
set -u; [ "${2:-}" = --quiet ] && set -- "$1" "${3:-}"; [ "${2:-}" = caddy ] || exit 1
as() { if [ -n "$RUNAS" ]; then (cd / && exec setpriv --reuid="$RUNAS" --regid="$RUNAS" --init-groups -- "$@"); else (cd / && exec "$@"); fi; }
active() { [ -f "$SVC_STATE/pid" ] && kill -0 "$(cat "$SVC_STATE/pid")" 2>/dev/null; }
case "$1" in
  is-active) active ;;
  reload) active || exit 3; as caddy reload --config "$CADDY_ETC/Caddyfile" --force >>"$SVC_STATE/svc.log" 2>&1 ;;
  stop) active && kill "$(cat "$SVC_STATE/pid")"; for _ in $(seq 50); do active || break; sleep 0.1; done; rm -f "$SVC_STATE/pid" ;;
  restart)
    "$0" stop
    cd /
    if [ -n "$RUNAS" ]; then setpriv --reuid="$RUNAS" --regid="$RUNAS" --init-groups -- caddy run --environ --config "$CADDY_ETC/Caddyfile" >>"$SVC_STATE/caddy.log" 2>&1 &
    else caddy run --environ --config "$CADDY_ETC/Caddyfile" >>"$SVC_STATE/caddy.log" 2>&1 & fi
    echo $! > "$SVC_STATE/pid"
    for _ in $(seq 75); do
      active || { rm -f "$SVC_STATE/pid"; exit 1; }
      curl -s -o /dev/null http://localhost:20199/config/ && { sleep 0.2; active && exit 0; }; sleep 0.2
    done; exit 1 ;;
  *) exit 1 ;;
esac
EOF
chmod 755 "$T/svc"
svc() { "$CADDY_SYSTEMCTL" "$@" caddy; }

curl -s -o /dev/null --max-time 2 http://localhost:20199/config/ && { echo "REFUSED: another Caddy answers on the test's admin port 20199"; exit 2; }

# Stubs: the gateway and the scheduler answer with what they received, including the peer address.
cat > "$T/stub.py" <<'EOF'
import http.server, json, os, socketserver, sys
name, where = sys.argv[1], sys.argv[2]
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        peer = self.client_address[0] if isinstance(self.client_address, tuple) else "unix"
        body = json.dumps({"who": name, "path": self.path, "peer": peer,
                           "authorization": self.headers.get("Authorization")}).encode()
        self.send_response(200); self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body))); self.end_headers(); self.wfile.write(body)
    def log_message(self, *a): pass
if where.startswith("/"):
    class S(socketserver.ThreadingMixIn, socketserver.UnixStreamServer): daemon_threads = True
    if os.path.exists(where): os.unlink(where)
    s = S(where, H); os.chmod(where, 0o660)
    if len(sys.argv) > 3: os.chown(where, 0, int(sys.argv[3]))
else:
    host, port = where.rsplit(":", 1); s = http.server.ThreadingHTTPServer((host, int(port)), H)
s.serve_forever()
EOF
python3 "$T/stub.py" gateway 127.0.0.1:8471 & PIDS+=($!)
# The scheduler listens on a socket the caddy user can open: 0660, group caddy, in a directory that group can traverse.
start_app() {
  if [ "$MODE" = user ]; then python3 "$T/stub.py" scheduler "$SOCK" & else python3 "$T/stub.py" scheduler "$SOCK" "$(getent group caddy | cut -d: -f3)" & fi
  APP_PID=$!; PIDS+=($APP_PID); sleep 0.4
}
start_app

. "$REAL_DEPLOY/caddy_apply.sh"
DNS_SCHED=127.0.0.1
_caddy_resolve() { case "$1" in scheduler.cascade.localhost) [ -n "$DNS_SCHED" ] && echo "$DNS_SCHED" ;; *.localhost) echo 127.0.0.1 ;; esac; true; }
N=0
apply() { N=$((N+1)); ( set -euo pipefail; caddy_apply "$@" ) 2>&1 | tee "$T/apply.$N.log" > "$T/apply.log"; return "${PIPESTATUS[0]}"; }
apply_current() { N=$((N+1)); ( set -euo pipefail; caddy_apply_current ) 2>&1 | tee "$T/apply.$N.log" > "$T/apply.log"; return "${PIPESTATUS[0]}"; }
rollback() { N=$((N+1)); ( set -euo pipefail; caddy_rollback ) 2>&1 | tee "$T/apply.$N.log" > "$T/apply.log"; return "${PIPESTATUS[0]}"; }
said() { grep -q -- "$1" "$T/apply.log" && echo yes || echo no; }
code() { curl -sk -o /dev/null -w '%{http_code}' --max-time 5 "$@"; }
body() { curl -sk --max-time 5 "$@"; }
field() { python3 -c 'import json,sys
try: print(json.load(sys.stdin)[sys.argv[1]])
except Exception: print("-")' "$1"; }
loc() { curl -sk -o /dev/null -w '%{http_code} %header{location}' --max-time 5 "$L$1"; }
live() { cat "$CADDY_ETC/Caddyfile" "$CADDY_ETC/sites/lessons.caddy" 2>/dev/null; readlink "$CADDY_ETC/apps-enabled"; }
L=https://cascade.localhost:18443; S=https://scheduler.cascade.localhost:18443; CRED=(-u preview:synthetic-preview-pass)
A="$CADDY_ETC/apps-available"
# A synthetic bcrypt hash (of "synthetic-preview-pass"), written literally into the fragments as the scheduler does.
HASH="$(caddy hash-password --plaintext synthetic-preview-pass)"
frag() {  # frag NAME [MODE]   (content on stdin) as the scheduler installs it: root:caddy 0640
  local f="$A/$1"; mkdir -p "$A"; cat > "$f"
  if [ "$MODE" = user ]; then chmod "${2:-0640}" "$f"; else chown root:caddy "$f"; chmod "${2:-0640}" "$f"; fi
}
site_fragment() {
  frag scheduler.site.caddy <<EOF
scheduler.cascade.localhost {
	encode gzip
	header {
		Cache-Control "private, no-store"
		-Server
	}
	basicauth {
		preview $HASH
	}
	reverse_proxy ${1:-$UP} {
		header_up -Authorization
	}
}
EOF
}
redirect_fragment() {
  frag scheduler.redirect.caddy <<'EOF'
route {
	uri strip_prefix /scheduler
	redir * https://scheduler.cascade.localhost{uri} 307
}
EOF
}
held() { check "$(loc /scheduler/admin)" "503 " "$1: /scheduler answers 503, with no redirect"; }
cascade_ok() {
  check "$(code $L/)" 200 "$1: lessons"
  check "$(body $L/teacher | field path)" /_lesson/word "$1: an invitation word reaches the gateway"
  check "$(body https://api.cascade.localhost:18443/mcp | field who)" gateway "$1: gateway host"
}

# --- 1. No fragment: the reservation answers 503 and never reaches invitations.
mkdir -p "$CADDY_ETC"
_caddy_render_main "$CADDY_ETC/Caddyfile" "$CADDY_ETC/sites" "$CADDY_ETC/apps-enabled"
[ "$MODE" = systemd ] && systemctl enable caddy >/dev/null 2>&1
svc restart; check "$?" 0 "Caddy starts"
apply on; check $? 0 "apply with no co-hosted fragment"
# Caddy issues a new site's certificate in the background after a reload: the first handshake can come too early.
for _ in $(seq 50); do [ "$(code $L/)" != 000 ] && break; sleep 0.1; done
cascade_ok "no fragment"
check "$(code $L/slides/)" 200 "slides"
check "$(code $L/books/)" 200 "books"
check "$(body $L/atlas/ | field who)" gateway "atlas goes to the gateway"
check "$(curl -sk -o /dev/null -w '%{http_code} %header{cache-control}' $L/scheduler)" "503 no-store" "reserved /scheduler answers 503, uncached"
for p in /scheduler/ /scheduler/booking /scheduler/admin /scheduler/admin/booking; do held "no fragment $p"; done
check "$(body $L/schedulerx | field path)" /_lesson/word "/schedulerx is not reserved"
check "$(code $S/)" 000 "no scheduler origin"

# --- 2. The separate origin: the redirect and the site, as the scheduler supplies them.
site_fragment; redirect_fragment
before="$(live | sha256sum)"
( set -euo pipefail; caddy_check ) > "$T/check.log" 2>&1; check $? 0 "check: both fragments would be enabled"
check "$(grep -c 'would enable' "$T/check.log")" 2 "check names them"; check "$(live | sha256sum)" "$before" "check changes nothing"
apply on; check $? 0 "apply the scheduler's site and redirect"
check "$(said 'enabled: scheduler.site.caddy')$(said 'enabled: scheduler.redirect.caddy')" yesyes "both reported enabled"
O=https://scheduler.cascade.localhost
check "$(loc /scheduler)" "307 $O/" "/scheduler → /"
check "$(loc /scheduler/)" "307 $O/" "/scheduler/ → /"
check "$(loc /scheduler/booking)" "307 $O/booking" "/scheduler/booking → /booking (wizard)"
check "$(loc /scheduler/admin)" "307 $O/admin" "/scheduler/admin → /admin"
check "$(loc /scheduler/admin/booking)" "307 $O/admin/booking" "/scheduler/admin/booking → /admin/booking"
check "$(loc '/scheduler/booking/step/2?date=2027-01-04&tz=America%2FNew_York')" "307 $O/booking/step/2?date=2027-01-04&tz=America%2FNew_York" "descendant path and query kept"
check "$(loc '/scheduler?ref=sms')" "307 $O/?ref=sms" "query on the entry kept"
check "$(loc /scheduler//evil.example/x)" "307 $O/evil.example/x" "a doubled slash stays on the scheduler's origin"
check "$(curl -sk -D - -o /dev/null $L/scheduler/admin | tr -d '\r' | grep -i '^cache-control:' | cut -d' ' -f2-)" "no-store" "the redirect is never cached"
check "$(code $S/)" 401 "the scheduler origin requires authentication"
check "$(code $S/admin/booking)" 401 "administration requires authentication"
for p in / /booking /admin /admin/booking; do
  check "$(body "${CRED[@]}" "$S$p" | field path)" "$p" "the origin serves $p with no prefix"
done
check "$(body "${CRED[@]}" $S/ | field authorization)" None "credentials are not forwarded to the application"
check "$(body "${CRED[@]}" $S/ | field peer)" unix "the origin is served over the scheduler's socket"
cascade_ok "with the scheduler"
if [ "$MODE" != user ]; then
  E="$(readlink "$CADDY_ETC/apps-enabled")"
  check "$(stat -c '%U:%G %a' "$E")" "root:caddy 750" "the enabled directory is root:caddy 0750"
  check "$(stat -c '%U:%G %a' "$E"/*.caddy | sort -u)" "root:caddy 640" "enabled fragments are root:caddy 0640"
  check "$(cd / && setpriv --reuid=caddy --regid=caddy --init-groups -- cat "$CADDY_ETC/apps-enabled/scheduler.site.caddy" "$CADDY_ETC/apps-enabled/scheduler.redirect.caddy" >/dev/null 2>&1; echo $?)" 0 "the caddy user reads the enabled fragments through the symlink"
  check "$(cd / && setpriv --reuid=caddy --regid=caddy --init-groups -- sh -c "echo x >> '$E/scheduler.site.caddy'" 2>/dev/null && echo yes || echo no)" no "the caddy user cannot change them"
  check "$(cd / && setpriv --reuid=nobody --regid=nogroup --clear-groups -- cat "$E/scheduler.site.caddy" >/dev/null 2>&1; echo $?)" 1 "other users cannot read them"
  check "$(cd / && setpriv --reuid=caddy --regid=caddy --init-groups -- caddy adapt --adapter caddyfile --config "$CADDY_ETC/Caddyfile" >/dev/null 2>&1; echo $?)" 0 "the caddy user adapts the whole installed configuration"
fi

# --- 3. Later Cascade deploys keep the scheduler: step 60, then step 67, re-render and re-check everything.
apply_current; check $? 0 "step 60's re-apply"
apply on; check $? 0 "step 67's re-apply"
check "$(loc /scheduler/admin)" "307 $O/admin" "the redirect survives Cascade deploys"
check "$(body "${CRED[@]}" $S/booking | field path)" /booking "and so does the origin"
check "$(ls -d "$CADDY_ETC"/apps.* | wc -l)" 2 "only the live and previous enabled sets are kept"

# --- 4. The scheduler stops: only its own origin fails.
kill "$APP_PID"; sleep 0.3
check "$(code "${CRED[@]}" $S/)" 502 "a stopped scheduler answers 502 on its own origin"
cascade_ok "scheduler stopped"
start_app

# --- 5. A redirect with no site beside it is held back.
mv "$A/scheduler.site.caddy" "$T/site.keep"
( set -euo pipefail; caddy_check ) > "$T/check.log" 2>&1; check $? 1 "check: a redirect without its site fails the check"
apply on; check $? 0 "a redirect alone does not stop the deploy"
check "$(said 'redirect held back: scheduler.site.caddy is not enabled')" yes "and is reported held"
held "redirect without its site"; cascade_ok "redirect without its site"

# --- 6. A site written for a newer Caddy (basic_auth, log_skip) beside a valid redirect: neither is enabled.
frag scheduler.site.caddy <<EOF
scheduler.cascade.localhost {
	log_skip
	basic_auth {
		preview $HASH
	}
	reverse_proxy 127.0.2.1:18301
}
EOF
apply on; check $? 0 "a newer-syntax site does not stop the deploy"
check "$(said 'does not validate with this Caddy')" yes "it is reported"
held "invalid site"; check "$(code $S/)" 000 "no scheduler origin"; cascade_ok "invalid site"
frag scheduler.site.caddy <<EOF
scheduler.cascade.localhost {
	basicauth {
		preview $HASH stray-token
	}
}
EOF
apply on; check $? 0 "a site with a malformed credential line does not stop the deploy"
held "malformed site"

# --- 7. Environment placeholders are refused: deploy steps validate without the service's environment.
frag scheduler.site.caddy <<'EOF'
scheduler.cascade.localhost {
	basicauth {
		preview {$DHP_PREVIEW_HASH}
	}
	reverse_proxy 127.0.2.1:18301
}
EOF
apply on; check "$(said 'environment placeholder')" yes "an environment placeholder is refused"; held "placeholder"

# --- 8. A site may serve its own hostname and nothing else.
bad_site() {  # bad_site LABEL ADDRESS
  printf '%s {\n\trespond "hijack" 200\n}\n' "$2" | frag scheduler.site.caddy
  apply on; check $? 0 "$1: the deploy continues"
  check "$(ls "$CADDY_ETC/apps-enabled/" | grep -c site)" 0 "$1: not enabled"
  held "$1"; cascade_ok "$1"
}
bad_site "the lessons host" "cascade.localhost"
bad_site "the gateway host" "api.cascade.localhost"
bad_site "a second host" "scheduler.cascade.localhost, other.cascade.localhost"
bad_site "every host" ":443"
bad_site "a wildcard" "*.cascade.localhost"
bad_site "another port" "scheduler.cascade.localhost:8471"

# --- 9. A redirect may only send /scheduler to the scheduler's origin, temporarily.
site_fragment
bad_redirect() {  # bad_redirect LABEL BODY
  printf 'route {\n\turi strip_prefix /scheduler\n%s\n}\n' "$2" | frag scheduler.redirect.caddy
  apply on; check $? 0 "$1: the deploy continues"
  check "$(ls "$CADDY_ETC/apps-enabled/" | tr '\n' ' ')" "scheduler.site.caddy " "$1: only the site is enabled"
  held "$1"
}
bad_redirect "another destination" '	redir * https://elsewhere.example{uri} 307'
bad_redirect "a look-alike host" '	redir * https://scheduler.cascade.localhost.evil.example{uri} 307'
bad_redirect "a host built from the request" '	redir * https://scheduler.cascade.localhost{query} 307'
bad_redirect "plain http" '	redir * http://scheduler.cascade.localhost{uri} 307'
bad_redirect "a permanent redirect" '	redir * https://scheduler.cascade.localhost{uri} 308'
bad_redirect "serving on the shared origin" '	reverse_proxy 127.0.2.1:18301'
bad_redirect "files on the shared origin" "	root * $T	file_server"
bad_redirect "its own Location header" '	header Location https://elsewhere.example
	respond "" 302
	redir * https://scheduler.cascade.localhost{uri} 307'
bad_redirect "content on the lessons origin" '	respond "<script>location=1</script>" 200
	redir * https://scheduler.cascade.localhost{uri} 307'
bad_redirect "a cookie on the lessons origin" '	header Set-Cookie "x=1; Path=/"
	redir * https://scheduler.cascade.localhost{uri} 307'
bad_redirect "a body with the redirect" '	respond "moved" 307 {
		close
	}'
bad_redirect "a rewritten request URI" '	rewrite * @elsewhere.example
	redir * https://scheduler.cascade.localhost{uri} 307'
bad_redirect_raw() {  # bad_redirect_raw LABEL (fragment on stdin)
  frag scheduler.redirect.caddy
  apply on; check $? 0 "$1: the deploy continues"
  check "$(ls "$CADDY_ETC/apps-enabled/" | tr '\n' ' ')" "scheduler.site.caddy " "$1: only the site is enabled"
  held "$1"; cascade_ok "$1"
  check "$(code $L/slides/)" 200 "$1: slides still served"
}
bad_redirect_raw "braces that escape the reserved block" <<'EOF2'
redir * https://scheduler.cascade.localhost{uri} 307
}
}
http://sink.invalid:9 {
	handle {
EOF2
bad_redirect_raw "a bare redirect, not one route block" <<'EOF2'
redir * https://scheduler.cascade.localhost{uri} 307
EOF2
bad_redirect_raw "two blocks" <<'EOF2'
route {
	redir * https://scheduler.cascade.localhost{uri} 307
}
route {
	respond "second" 200
}
EOF2
redirect_fragment
bad_site_body() {  # bad_site_body LABEL BODY
  printf 'scheduler.cascade.localhost {\n%s\n}\n' "$2" | frag scheduler.site.caddy
  apply on; check "$(ls "$CADDY_ETC/apps-enabled/" | grep -c site)" 0 "$1: refused"; held "$1"
}
bad_site_body "files from the host" '	root * /
	file_server browse'
bad_site_body "templates" "	root * $T
	templates
	file_server"
bad_site_body "a log written to a file" "	log {
		output file $T/stolen.log
	}
	reverse_proxy $UP"
bad_site_body "on-demand certificates" "	tls {
		on_demand
	}
	reverse_proxy $UP"
bad_site_body "a FastCGI upstream" '	reverse_proxy 127.0.2.1:9000 {
		transport fastcgi
	}'
site_fragment
frag scheduler.site.caddy <<EOF2
scheduler.cascade.localhost {
	log
	encode gzip
	request_body {
		max_size 2MB
	}
	header -Server
	basicauth {
		preview $HASH
	}
	handle_errors {
		respond "Scheduler unavailable" 503
	}
	reverse_proxy $UP {
		header_up -Authorization
	}
}
EOF2
apply on; check "$(ls "$CADDY_ETC/apps-enabled/" | tr '\n' ' ')" "scheduler.redirect.caddy scheduler.site.caddy " "an ordinary site (log, limits, errors page) is enabled"
site_fragment

# --- 10. The abandoned shared-origin fragment is left out.
printf 'route {\n\treverse_proxy 127.0.2.1:18301\n}\n' | frag scheduler.route.caddy
apply on; check "$(said 'path-hosted applications are no longer supported')" yes "a shared-origin route fragment is left out"
check "$(loc /scheduler/admin)" "307 $O/admin" "the separate-origin pair is still enabled"
rm -f "$A/scheduler.route.caddy"

# --- 11. Before DNS points here the redirect is held back; the origin itself is enabled.
DNS_SCHED=""; apply on
check "$(said 'does not resolve to this host yet')" yes "unresolved hostname: the redirect is held back"; held "no DNS"
check "$(code $S/)" 401 "the origin is enabled meanwhile"
DNS_SCHED=203.0.113.9; apply on; held "DNS pointing elsewhere"
DNS_SCHED=127.0.0.1; apply on; check "$(loc /scheduler/admin)" "307 $O/admin" "once DNS points here the redirect is enabled"

# --- 12. Only root's fragments, writable by nobody else, are enabled; the enabled copy is always 0640.
chmod 0660 "$A/scheduler.site.caddy"; apply on
check "$(said 'writable by group or others')" yes "a group-writable fragment is refused"; held "group-writable"
chmod 0644 "$A/scheduler.site.caddy"; apply on
check "$(said 'readable by everyone')" yes "a world-readable fragment is warned about"
check "$(stat -c %a "$CADDY_ETC/apps-enabled/scheduler.site.caddy")" 640 "and its enabled copy is 0640"
chmod 0640 "$A/scheduler.site.caddy"
mv "$A/scheduler.site.caddy" "$T/real.site"; ln -s "$T/real.site" "$A/scheduler.site.caddy"; apply on
check "$(said 'is a symbolic link')" yes "a symlinked fragment is refused"; held "symlink"
rm -f "$A/scheduler.site.caddy"; mv "$T/real.site" "$A/scheduler.site.caddy"
if [ "$MODE" != user ]; then
  chown nobody "$A/scheduler.site.caddy"; apply on
  check "$(said 'is not owned by root')" yes "a fragment another user owns is refused"; held "not root's"
  chown root "$A/scheduler.site.caddy"
fi
chmod 0775 "$A"; apply on
check "$(said "apps-available is not root's alone")" yes "a writable apps-available leaves every fragment out"; held "open directory"
chmod 0755 "$A"; apply on; check "$(loc /scheduler/admin)" "307 $O/admin" "restored"

# --- 13. The site proxies only to a fixed socket of its own: never Caddy's admin API, the gateway or a TCP address.
bad_site_body "Caddy's admin API" "	reverse_proxy localhost:20199 {
		header_up Host localhost:20199
	}"
bad_site_body "the gateway" "	reverse_proxy 127.0.0.1:8471"
bad_site_body "a loopback TCP address" "	reverse_proxy 127.0.2.1:18301"
bad_site_body "an upstream the client chooses" "	reverse_proxy {http.request.header.X-Up}"
bad_site_body "a socket outside its directory" "	reverse_proxy unix/$T/run/other.sock"
bad_site_body "a path out of its directory" "	reverse_proxy unix/$T/run/scheduler/../other.sock"
site_fragment; apply on; check "$(body "${CRED[@]}" $S/admin/booking | field path)" /admin/booking "its own socket is enabled"

# --- 14. Pause and resume: the scheduler parks its fragments and re-applies.
mkdir -p "$A/paused"; mv "$A"/scheduler.*.caddy "$A/paused/"; apply_current; check $? 0 "pause"
held "paused"; check "$(code $S/)" 000 "the origin is gone while paused"; cascade_ok "paused"
mv "$A"/paused/*.caddy "$A/"; apply_current; check $? 0 "resume"
check "$(loc /scheduler/booking)" "307 $O/booking" "resumed"

# --- 15. Rollback returns to the last configuration that differed: here the pause, even after a Cascade deploy's
#     re-renders (step 60 then 67) that changed nothing.
apply_current; apply on
rollback; check $? 0 "rollback"
held "after rollback"; check "$(code $S/)" 000 "the origin is gone after rollback"; cascade_ok "after rollback"
rollback; check $? 0 "a second rollback is harmless"
apply on; check "$(loc /scheduler/booking)" "307 $O/booking" "re-applied"

# --- 16. A broken Cascade template: nothing live changes.
before="$(live | sha256sum)"
mkdir -p "$T/bad/files"; cp "$REAL_DEPLOY"/files/*.tmpl "$T/bad/files/"; echo "nonsense {" >> "$T/bad/files/lessons.caddy.tmpl"
( set -euo pipefail; DEPLOY_DIR="$T/bad"; caddy_apply on ) 2>"$T/apply.log"; check $? 1 "a broken Cascade template is refused"
check "$(live | sha256sum)" "$before" "live files unchanged"; cascade_ok "broken template"

# --- 17. An enabled set the caddy user cannot read is never loaded.
if [ "$MODE" != user ]; then
  ( set -euo pipefail; CADDY_GROUP=root; caddy_apply on ) 2>"$T/apply.log"; check $? 1 "an enabled set unreadable by caddy is refused"
  check "$(said 'user cannot read the new configuration')" yes "with the reason"
  check "$(live | sha256sum)" "$before" "previous files restored"
  check "$(svc is-active --quiet; echo $?)" 0 "Caddy still running"
  check "$(loc /scheduler/booking)" "307 $O/booking" "and still serving the previous configuration"; cascade_ok "unreadable set"
fi

# --- 18. A configuration Caddy will not load: the previous one is restored and loaded.
( set -euo pipefail; _caddy_hook() { [ "$1" != load ]; }; rm -f "$A/scheduler.redirect.caddy"; caddy_apply on ) 2>"$T/apply.log"
check $? 1 "a failed load is reported"; redirect_fragment
check "$(said 'previous configuration restored and loaded')" yes "and the previous configuration is back"
check "$(live | sha256sum)" "$before" "previous files restored"
check "$(loc /scheduler/booking)" "307 $O/booking" "previous configuration serving"; cascade_ok "failed load"

# --- 19. A stopped Caddy is started (step 60's restart path).
svc stop; check "$(code $L/)" 000 "Caddy stopped"
apply on; check $? 0 "apply starts a stopped Caddy"
check "$(svc is-active --quiet; echo $?)" 0 "Caddy running"; cascade_ok "restarted"
check "$(loc /scheduler/booking)" "307 $O/booking" "with the scheduler"

# --- 20. Caddy cannot start at all (its port is taken): a loud error, the previous files kept.
svc stop; python3 -c 'import socket,time; s=socket.socket(); s.setsockopt(socket.SOL_SOCKET,socket.SO_REUSEADDR,1); s.bind(("0.0.0.0",18443)); s.listen(); time.sleep(30)' & BLOCK=$!; sleep 0.3
before="$(live | sha256sum)"
apply on; check $? 1 "a Caddy that cannot start is reported"
check "$(said 'Caddy may not be serving')" yes "loudly"
check "$(live | sha256sum)" "$before" "previous files kept"
kill "$BLOCK"; wait "$BLOCK" 2>/dev/null; sleep 0.3
apply on; check $? 0 "once the port is free, apply starts Caddy"; cascade_ok "after the outage"

# --- 21. A failure between the switches restores every file and loads nothing.
for at in apps-enabled lessons caddyfile; do
  before="$(live | sha256sum)"
  ( set -euo pipefail; _caddy_hook() { [ "$1" != "$at" ]; }; rm -f "$A/scheduler.redirect.caddy"; caddy_apply on ) 2>"$T/apply.log"
  check $? 1 "failure after switching $at is reported"; redirect_fragment
  check "$(live | sha256sum)" "$before" "after $at: previous files restored"
  check "$(ls -A "$CADDY_ETC" | grep -c '\.new$')" 0 "after $at: nothing half-installed left"
  check "$(loc /scheduler/booking)" "307 $O/booking" "after $at: previous configuration serving"
done

# --- 22. One apply at a time; a check waits for an apply rather than failing beside it.
exec 8>"$CADDY_ETC/.caddy_apply.lock"; flock 8; before="$(live | sha256sum)"
( set -euo pipefail; CADDY_LOCK_WAIT=1; caddy_apply on ) 2>"$T/apply.log"; check $? 1 "an apply waits for the lock and gives up"
check "$(said 'another Caddy apply')" yes "saying why"; check "$(live | sha256sum)" "$before" "nothing changed"
exec 8>&-
( set -euo pipefail; caddy_apply on ) 2>"$T/c1.log" & c1=$!
( set -euo pipefail; caddy_apply_current ) 2>"$T/c2.log" & c2=$!
wait $c1; r1=$?; wait $c2; r2=$?
check "$r1 $r2" "0 0" "two concurrent applies both complete"
( set -euo pipefail; caddy_apply on ) 2>"$T/c1.log" & c1=$!
( set -euo pipefail; caddy_check ) >"$T/c3.log" 2>&1 & c3=$!
wait $c1; r1=$?; wait $c3; r3=$?
check "$r1 $r3" "0 0" "a check during an apply completes"
check "$(ls -d "$CADDY_ETC"/apps.* | wc -l)" 2 "and leave a consistent live and previous set"
check "$(loc /scheduler/booking)" "307 $O/booking" "serving"; cascade_ok "after concurrent applies"

# --- 23. Hygiene: nothing left behind, and the hash only where it must be.
check "$(ls -A "$CADDY_ETC" | grep -c '^\.stage\.')" 0 "no staging directories left behind"
check "$(find "$CADDY_ETC" -name '*.err' | wc -l)" 0 "no diagnostics kept"
check "$(find "$TMPDIR" -mindepth 1 | wc -l)" 0 "no temporary files left behind"
cat "$T"/apply.*.log "$T"/c?.log "$T/check.log" > "$T/all.log"
check "$(grep -c '\$2a\$' "$T/all.log")" 0 "no bcrypt hash in any deploy output"
check "$(printf 'line 3: %s unexpected\n' "$HASH" | _caddy_redact)" "line 3: [bcrypt hash] unexpected" "diagnostics are printed with hashes redacted"
check "$(grep -rl -- "$HASH" "$CADDY_ETC" | sed "s|$CADDY_ETC/||" | sed 's|/.*||' | sort -u | grep -v -e '^apps-available$' -e "^$(basename "$(readlink "$CADDY_ETC/apps-enabled")")\$" -e "^$(basename "$(cat "$CADDY_ETC/.previous/apps-enabled")")\$" | wc -l)" 0 "the hash is only in apps-available and the live and previous sets"

echo "$MODE mode: $P passed, $F failed"; [ "$F" = 0 ]
