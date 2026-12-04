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
: "${CASCADE_MEMORY_ROOT:=/srv/cascade-research}"   # research memory (cascade-research only)
: "${CASCADE_MEMORY_REMOTE:=git@github.com:WillWhittakerDHP/Cascade-Research-Memory.git}"  # the memory's own private repository
: "${CASCADE_MEMORY_BRANCH:=research-memory}"
: "${CASCADE_MEMORY_BASE:=research-memory}"
: "${CASCADE_RESEARCH_MEM:=8G}"              # whole research slice; tune to the host (see README capacity)
: "${CASCADE_JOB_MEM:=6G}"                   # per job ceiling
: "${CASCADE_JOB_CPU:=400%}"
: "${CASCADE_JOB_TASKS:=512}"
: "${CASCADE_JOB_SECS:=3600}"

DEPLOY_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SERVER_DIR="$(dirname "$DEPLOY_DIR")"
REPO_DIR="$(dirname "$SERVER_DIR")"

log() { printf '[cascade-deploy %s] %s\n' "$(basename "$0")" "$*"; }
die() { log "ERROR: $*"; exit 1; }
need_root() { [ "$(id -u)" = 0 ] || die "run as root (sudo)"; }

# install SRC DEST MODE [OWNER] — copy only when content differs; prints CHANGED when it did.
put() {
  local src=$1 dst=$2 mode=$3 owner=${4:-root:root}
  if [ -f "$dst" ] && cmp -s "$src" "$dst"; then chmod "$mode" "$dst"; chown "$owner" "$dst"; return 1; fi
  install -D -m "$mode" -o "${owner%%:*}" -g "${owner##*:}" "$src" "$dst"; echo CHANGED; return 0
}

ensure_group() { getent group "$1" >/dev/null || groupadd --system "$1"; }
ensure_user() {  # ensure_user NAME HOME [extra groups...]
  local u=$1 h=$2; shift 2
  id "$u" >/dev/null 2>&1 || useradd --system --home-dir "$h" --no-create-home --shell /usr/sbin/nologin --user-group "$u"
  for g in "$@"; do ensure_group "$g"; usermod -aG "$g" "$u"; done
}
