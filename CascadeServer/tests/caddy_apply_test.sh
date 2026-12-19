#!/usr/bin/env bash
# Isolated rehearsal of CascadeServer/deploy/caddy_apply.sh with the real templates and the distribution's Caddy
# (Ubuntu 24.04: caddy 2.6.2, as deploy step 20 installs it). No root, no live configuration, no network:
#   bash CascadeServer/tests/caddy_apply_test.sh
# Stubs stand in for the gateway (127.0.0.1:8471, as the templates name it) and a co-hosted application.
# Exercises: an absent, valid, stopped, version-incompatible and conflicting co-hosted fragment; a site fragment
# that claims a Cascade hostname; the separate-origin variant; rollback; a broken Cascade template; a failed reload.
set -uo pipefail
command -v caddy >/dev/null || { echo "SKIP: caddy not installed"; exit 0; }
HERE="$(cd "$(dirname "$0")" && pwd)"; REAL_DEPLOY="$(cd "$HERE/../deploy" && pwd)"
T="$(mktemp -d)"; PIDS=()
cleanup() {  [ -n "${CADDY_PID:-}" ] && kill "$CADDY_PID" 2>/dev/null; for p in "${PIDS[@]}"; do kill "$p" 2>/dev/null; done; rm -rf "$T"; }
trap cleanup EXIT

P=0; F=0
check() { if [ "$1" = "$2" ]; then P=$((P+1)); echo "PASS $3"; else F=$((F+1)); echo "FAIL $3 (got '$1', want '$2')"; fi; }
log() { printf '[test] %s\n' "$*" >&2; }
die() { log "ERROR: $*"; exit 1; }

export CADDY_ETC="$T/etc" DEPLOY_DIR="$REAL_DEPLOY" CASCADE_HOSTNAME=api.cascade.localhost
export CASCADE_LESSONS_HOSTNAME=cascade.localhost CASCADE_LESSONS_ROOT="$T/lessons"
export CADDY_TEST_GLOBAL='{\n\tadmin localhost:20199\n\thttp_port 18080\n\thttps_port 18443\n\tlocal_certs\n\tskip_install_trust\n\tstorage file_system '"$T"'/data\n}\n'
export CADDY_RELOAD="caddy reload --adapter caddyfile --config $CADDY_ETC/Caddyfile --address localhost:20199 >/dev/null 2>&1"
mkdir -p "$CASCADE_LESSONS_ROOT/site/slides" "$CASCADE_LESSONS_ROOT/site/books"
echo lessons-index > "$CASCADE_LESSONS_ROOT/site/index.html"; echo slides > "$CASCADE_LESSONS_ROOT/site/slides/index.html"
echo books > "$CASCADE_LESSONS_ROOT/site/books/index.html"

# Stubs: the gateway answers "gateway <path>"; the application echoes what it received.
cat > "$T/stub.py" <<'EOF'
import http.server, json, sys
name = sys.argv[2]
class H(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        body = json.dumps({"who": name, "path": self.path, "authorization": self.headers.get("Authorization"),
                           "cookie": self.headers.get("Cookie")}).encode()
        self.send_response(200); self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body))); self.end_headers(); self.wfile.write(body)
    def log_message(self, *a): pass
http.server.ThreadingHTTPServer(("127.0.0.1", int(sys.argv[1])), H).serve_forever()
EOF
python3 "$T/stub.py" 8471 gateway & PIDS+=($!)
python3 "$T/stub.py" 18301 scheduler & APP_PID=$!; PIDS+=($APP_PID)
sleep 0.5

. "$REAL_DEPLOY/caddy_apply.sh"
apply() { ( set -euo pipefail; caddy_apply "$@" ) 2>"$T/apply.log"; }   # as under deploy/lib.sh
code() { curl -sk -o /dev/null -w '%{http_code}' --max-time 5 "$@"; }
body() { curl -sk --max-time 5 "$@"; }
L=https://cascade.localhost:18443

# --- 1. No co-hosted fragment: the reservation answers 503 and never reaches invitations.
mkdir -p "$CADDY_ETC"
caddy_render_first() { _caddy_render_main "$CADDY_ETC/Caddyfile" "$CADDY_ETC/sites" "$CADDY_ETC/apps-enabled"; }
caddy_render_first
caddy run --adapter caddyfile --config "$CADDY_ETC/Caddyfile" >"$T/caddy.log" 2>&1 & CADDY_PID=$!
for _ in $(seq 50); do curl -s -o /dev/null localhost:20199/config/ && break; sleep 0.2; done
apply on; check $? 0 "apply with no co-hosted fragment"
check "$(code $L/)" 200 "lessons root"
check "$(code $L/slides/)" 200 "slides"
check "$(body $L/atlas/ | python3 -c 'import json,sys;print(json.load(sys.stdin)["who"])')" gateway "atlas goes to the gateway"
check "$(body $L/teacher | python3 -c 'import json,sys;print(json.load(sys.stdin)["path"])')" /_lesson/word "an invitation word still reaches the gateway"
check "$(code $L/scheduler)" 503 "reserved /scheduler answers 503 when no application is installed"
check "$(code $L/scheduler/deep/link)" 503 "reserved descendants answer 503"
check "$(body $L/schedulerx | python3 -c 'import json,sys;print(json.load(sys.stdin)["path"])')" /_lesson/word "/schedulerx is not reserved"
check "$(body https://api.cascade.localhost:18443/mcp | python3 -c 'import json,sys;print(json.load(sys.stdin)["who"])')" gateway "gateway host"

# --- 2. A valid route fragment (shared-origin variant, Caddy 2.6 syntax).
HASH="$(caddy hash-password --plaintext synthetic-preview-pass)"
cat > "$CADDY_ETC/apps-available/scheduler.route.caddy" <<EOF
route {
	header {
		Cache-Control "private, no-store"
	}
	basicauth {
		preview $HASH
	}
	redir /scheduler /scheduler/ 308
	uri strip_prefix /scheduler
	reverse_proxy 127.0.0.1:18301 {
		header_up -Authorization
	}
}
EOF
apply on; check $? 0 "apply with a valid fragment"
grep -q "co-hosted fragment enabled: scheduler.route.caddy" "$T/apply.log"; check $? 0 "the fragment is reported enabled"
check "$(code $L/scheduler/)" 401 "proxy authentication before anything else"
check "$(code $L/scheduler/assets/x.js)" 401 "assets are protected"
check "$(code $L/scheduler/api/v1/x)" 401 "API is protected"
check "$(code -u preview:synthetic-preview-pass $L/scheduler)" 308 "exact entry redirects after authentication"
check "$(body -u preview:synthetic-preview-pass $L/scheduler/api/v1/x | python3 -c 'import json,sys;d=json.load(sys.stdin);print(d["path"], d["authorization"])')" "/api/v1/x None" "prefix stripped and credentials not forwarded"
check "$(code $L/)" 200 "lessons unaffected"

# --- 3. The application stops: only its path fails.
kill "$APP_PID"; sleep 0.3
check "$(code -u preview:synthetic-preview-pass $L/scheduler/)" 502 "a stopped application answers 502 on its own path"
check "$(code $L/)" 200 "lessons still served"
check "$(body $L/teacher | python3 -c 'import json,sys;print(json.load(sys.stdin)["path"])')" /_lesson/word "invitations still served"

# --- 4. A fragment written for a newer Caddy (basic_auth, log_skip) is left out; Cascade deploys.
cat > "$CADDY_ETC/apps-available/scheduler.route.caddy" <<'EOF'
route {
	basic_auth {
		preview $2a$14$Zkx19XLiW6VYouLHR5NmfOFU0z2GTNmpkT/5qqR7hx4IjWJPDhjvG
	}
	reverse_proxy 127.0.0.1:18301
}
EOF
apply on; check $? 0 "a newer-syntax fragment does not stop the deploy"
grep -q "does not validate with this Caddy" "$T/apply.log"; check $? 0 "and is reported"
check "$(code $L/scheduler/)" 503 "its path falls back to 503"
check "$(code $L/)" 200 "lessons served"

# --- 5. Fragments valid alone that break the whole: all co-hosted fragments are dropped, Cascade is kept.
printf 'http://other.localhost:18080 {\n\trespond "other" 200\n}\n' > "$CADDY_ETC/sites/other.caddy"
printf 'http://other.localhost:18080 {\n\trespond "clash" 200\n}\n' > "$CADDY_ETC/apps-available/clash.site.caddy"
rm -f "$CADDY_ETC/apps-available/scheduler.route.caddy"
apply on; check $? 0 "a conflicting site fragment does not stop the deploy"
grep -q "break the whole configuration" "$T/apply.log"; check $? 0 "and is reported"
check "$(body http://other.localhost:18080/)" other "the existing site keeps its address"
rm -f "$CADDY_ETC/apps-available/clash.site.caddy" "$CADDY_ETC/sites/other.caddy"

# --- 6. A site fragment may not claim a Cascade hostname.
printf 'cascade.localhost:18444 {\n\trespond "hijack" 200\n}\n' > "$CADDY_ETC/apps-available/evil.site.caddy"
apply on; check $? 0 "a site fragment naming a Cascade host does not stop the deploy"
check "$(ls "$CADDY_ETC/apps-enabled/" | grep -c evil)" 0 "and is not enabled"
rm -f "$CADDY_ETC/apps-available/evil.site.caddy"

# --- 7. Separate-origin variant: the application's own hostname; /scheduler keeps working as the entry address.
python3 "$T/stub.py" 18301 scheduler & APP_PID=$!; PIDS+=($APP_PID); sleep 0.4
cat > "$CADDY_ETC/apps-available/scheduler.site.caddy" <<EOF
scheduler.cascade.localhost {
	basicauth {
		preview $HASH
	}
	reverse_proxy 127.0.0.1:18301 {
		header_up -Authorization
	}
}
EOF
printf 'route {\n\turi strip_prefix /scheduler\n\tredir * https://scheduler.cascade.localhost{uri} 308\n}\n' > "$CADDY_ETC/apps-available/scheduler.route.caddy"
apply on; check $? 0 "apply the separate-origin variant"
check "$(curl -sk -o /dev/null -w '%{redirect_url}' $L/scheduler/book/1?x=2)" "https://scheduler.cascade.localhost/book/1?x=2" "/scheduler/... redirects to the scheduler's own origin, path kept"
check "$(curl -sk -o /dev/null -w '%{redirect_url}' $L/scheduler)" "https://scheduler.cascade.localhost/" "/scheduler redirects to the scheduler's root"
check "$(code https://scheduler.cascade.localhost:18443/)" 401 "the scheduler origin requires authentication"
check "$(body -u preview:synthetic-preview-pass https://scheduler.cascade.localhost:18443/api/x | python3 -c 'import json,sys;print(json.load(sys.stdin)["path"])')" /api/x "the scheduler origin serves without a path prefix"
check "$(code $L/)" 200 "lessons served"

# --- 8. Rollback restores the configuration before the last apply.
( set -euo pipefail; caddy_rollback ) 2>>"$T/apply.log"; check $? 0 "rollback"
check "$(code $L/scheduler/)" 503 "after rollback /scheduler is back to the placeholder"
check "$(code https://scheduler.cascade.localhost:18443/)" 000 "and the scheduler origin is gone"
check "$(code $L/)" 200 "lessons served after rollback"

# --- 9. A broken Cascade template: nothing live changes.
before="$(cat "$CADDY_ETC/Caddyfile" "$CADDY_ETC/sites/lessons.caddy" | sha256sum)"
mkdir -p "$T/bad/files"; cp "$REAL_DEPLOY"/files/*.tmpl "$T/bad/files/"; echo "nonsense {" >> "$T/bad/files/lessons.caddy.tmpl"
( set -euo pipefail; DEPLOY_DIR="$T/bad"; caddy_apply on ) 2>>"$T/apply.log"; check $? 1 "a broken Cascade template is refused"
check "$(cat "$CADDY_ETC/Caddyfile" "$CADDY_ETC/sites/lessons.caddy" | sha256sum)" "$before" "live files unchanged"
check "$(code $L/)" 200 "lessons still served"

# --- 10. A reload that fails restores the previous configuration.
( set -euo pipefail; CADDY_RELOAD=false; caddy_apply off ) 2>>"$T/apply.log"; check $? 1 "a failed reload is reported"
check "$(cat "$CADDY_ETC/Caddyfile" "$CADDY_ETC/sites/lessons.caddy" | sha256sum)" "$before" "previous files restored"
check "$(code $L/)" 200 "lessons still served"

ls -d "$CADDY_ETC"/.stage.* >/dev/null 2>&1; check $? 2 "no staging directories left behind"
echo "$P passed, $F failed"; [ "$F" = 0 ]
