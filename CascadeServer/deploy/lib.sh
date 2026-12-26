# Shared helpers for CascadeServer deploy steps. Sourced, not executed.
# Every step is idempotent and runs as root on a plain Ubuntu 24.04 x86-64 host (no provider assumptions).
set -euo pipefail
umask 022

CASCADE_ENV=/etc/cascade/server.env
[ -r "$CASCADE_ENV" ] && . "$CASCADE_ENV"

: "${CASCADE_ADMIN_USER:=cascadeadmin}"
: "${CASCADE_ROOT:=/srv/cascade}"            # shared resources, workspaces, gateway state
: "${CASCADE_BANK_ROOT:=/srv/cascade-bank}"  # protected bank data (cascade-bank only)
: "${CASCADE_LIBRARY_ROOT:=/srv/cascade-library}"  # library records + restricted texts (cascade-library only)
: "${CASCADE_OPT:=/opt/cascade}"             # deployed code (root-owned, read-only to services)
: "${CASCADE_HOSTNAME:=}"                    # empty until DNS exists; HTTPS is then not served publicly
: "${CASCADE_REPO_URL:=https://github.com/WillWhittakerDHP/Cascade-Development-Environment}"
: "${CASCADE_LESSONS_ROOT:=/srv/cascade-lessons}"  # built lesson site + private case texts (step 67)
: "${CASCADE_LESSONS_HOSTNAME:=}"            # e.g. cascadelab.dev; empty = lessons built but not served
: "${CASCADE_MEMORY_ROOT:=/srv/cascade-research}"   # the commission service's home and request journal (cascade-research only)
: "${CASCADE_COMMISSIONS_ROOT:=/srv/cascade-commissions}"  # the commission registry (cascade-research only)
: "${CASCADE_RESEARCH_MEM:=8G}"              # whole research slice; tune to the host (see README capacity)
: "${CASCADE_JOB_MEM:=6G}"                   # per job ceiling
: "${CASCADE_JOB_CPU:=400%}"
: "${CASCADE_JOB_TASKS:=512}"
: "${CASCADE_JOB_SECS:=3600}"
: "${CASCADE_JOB_SLOTS:=4}"                  # compute jobs at once (gateway admission)

DEPLOY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SERVER_DIR="$(dirname "$DEPLOY_DIR")"
REPO_DIR="$(dirname "$SERVER_DIR")"

log() { printf '[cascade-deploy %s] %s\n' "$(basename "$0")" "$*"; }
# What a gateway restart interrupts: the gateway's record of running and queued compute jobs, logged before
# every restart so the deploy log says what was dropped.
gateway_jobs_note() {
  python3 -I -c 'import json,sys
try: d=json.load(open(sys.argv[1]))
except Exception as e: print("active jobs unknown (%s)" % e); sys.exit()
r=[j for j in d.get("jobs",[]) if j.get("class")=="research"]
print("restart interrupts %s running and %s queued job(s) (as of %s; by class running %s, queued %s; research commissions: %s)" % (
  d.get("running"), d.get("queued"), d.get("at"), d.get("running_by_class"), d.get("queued_by_class"),
  ", ".join(sorted({j.get("commission") or "(none)" for j in r})) or "none"))' \
    "${CASCADE_ROOT:-/srv/cascade}/state/gateway/jobs-active.json" | while read -r l; do log "$l"; done
}
commissions_status() {  # commissions_status PYTHON: run it with the commission service's GET /status as r; waits for a restart
  sudo -u cascade-gw python3 -I -c '
import json, socket, sys, time
for i in range(15):   # a service just started may refuse connections: retry for about 30 s
    s = socket.socket(socket.AF_UNIX); s.settimeout(60)
    try: s.connect("/run/cascade-research/research.sock"); break
    except OSError: s.close(); time.sleep(2)
else: sys.exit("the commission service refused connections for 30 s")
s.sendall(b"GET /status HTTP/1.1\r\nHost: r\r\nConnection: close\r\n\r\n"); d = b""
while (c := s.recv(65536)): d += c
r = json.loads(d.split(b"\r\n\r\n", 1)[1]); exec(sys.argv[1])' "$1"
}
die() { log "ERROR: $*"; exit 1; }
need_root() { [ "$(id -u)" = 0 ] || die "run as root (sudo)"; }

# install SRC DEST MODE [OWNER] — copy only when content differs; prints CHANGED when it did.
put() {
  local src=$1 dst=$2 mode=$3 owner=${4:-root:root}
  if [ -f "$dst" ] && cmp -s "$src" "$dst"; then chmod "$mode" "$dst"; chown "$owner" "$dst"; return 1; fi
  install -D -m "$mode" -o "${owner%%:*}" -g "${owner##*:}" "$src" "$dst"; echo CHANGED; return 0
}

# Ids for new service users and groups. Debian's system range (100-999) is full of workspace users on the research server
# (cascade-job), so these come from the login range, just below the ids workspace users get now. Existing ones keep theirs.
SERVICE_IDS=(-K SYS_GID_MIN=19000 -K SYS_GID_MAX=19999)
ensure_group() { getent group "$1" >/dev/null || groupadd --system "${SERVICE_IDS[@]}" "$1"; }
ensure_user() {  # ensure_user NAME HOME [extra groups...]
  local u=$1 h=$2; shift 2
  id "$u" >/dev/null 2>&1 || useradd --system "${SERVICE_IDS[@]}" -K SYS_UID_MIN=19000 -K SYS_UID_MAX=19999 --home-dir "$h" --no-create-home --shell /usr/sbin/nologin --user-group "$u"
  for g in "$@"; do ensure_group "$g"; usermod -aG "$g" "$u"; done
}
