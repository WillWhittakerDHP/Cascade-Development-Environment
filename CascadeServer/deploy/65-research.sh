#!/usr/bin/env bash
# CascadeResearch: the research memory service. Installs its code and unit, creates (once) its GitHub key, starts
# or clones its record repository, and starts the service. Touches no other service.
#
# The records live in the memory's own private repository ($CASCADE_MEMORY_REMOTE, branch $CASCADE_MEMORY_BRANCH),
# never the release repository: the key below can write wherever it is installed. Until the key printed below has WRITE access there, the memory works and
# commits locally; `cascade-admin research sync` (or any later write) then places those commits on the branch.
. "$(dirname "$0")/lib.sh"; need_root
id cascade-research >/dev/null 2>&1 || die "run step 30-identities first"
R="$CASCADE_MEMORY_ROOT"; S="$R/secrets"
python3 -I -c "import yaml" 2>/dev/null || apt-get -y -qq install python3-yaml >/dev/null

log "code"
install -d -m 755 "$CASCADE_OPT/research"
install -m 644 "$SERVER_DIR/research/cascade_research_service.py" "$SERVER_DIR/research/FORMAT.md" \
  "$SERVER_DIR/research/commissions_migrate.py" "$CASCADE_OPT/research/"

log "configuration"
cat > /etc/cascade/research.env.new <<ENV
CASCADE_RESEARCH_ROOT=$R
CASCADE_RESEARCH_SOCKET=/run/cascade-research/research.sock
CASCADE_RESEARCH_REMOTE=$CASCADE_MEMORY_REMOTE
CASCADE_RESEARCH_BRANCH=$CASCADE_MEMORY_BRANCH
CASCADE_RESEARCH_BASE=$CASCADE_MEMORY_BASE
CASCADE_VERSIONS_JSON=$CASCADE_OPT/src/VERSIONS.json
CASCADE_RESEARCH_FORMAT=$CASCADE_OPT/research/FORMAT.md
CASCADE_RESEARCH_ORGANIZATION=1
CASCADE_FOUNDATIONS_ROOT=$CASCADE_ROOT/shared/foundations
ENV
# Commissions in a store of their own (CE-37): only once step 72 has moved them (it creates ACTIVE after verifying).
CM="${CASCADE_COMMISSIONS_ROOT:-/srv/cascade-commissions}"
if [ -f "$CM/ACTIVE" ]; then echo "CASCADE_COMMISSIONS_ROOT=$CM" >> /etc/cascade/research.env.new; fi
mv /etc/cascade/research.env.new /etc/cascade/research.env; chmod 644 /etc/cascade/research.env

log "GitHub key (created once; public half printed for the Owner)"
install -d -m 700 -o cascade-research -g cascade-research "$S"
[ -f "$S/github-key" ] || sudo -u cascade-research ssh-keygen -q -t ed25519 -N "" -C "cascade-research@$(hostname)" -f "$S/github-key"
# GitHub's published SSH host key (https://docs.github.com/en/authentication/keeping-your-account-and-data-secure/githubs-ssh-key-fingerprints)
echo "github.com ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIOMqqnkVzrm0SdG6UOoqKLsabgH5C9okWi0dh2l9GKJl" > "$S/known_hosts"
chown cascade-research:cascade-research "$S/known_hosts"; chmod 644 "$S/known_hosts"

log "record repository"
sudo -u cascade-research env -i PATH=/usr/bin:/bin HOME="$R" $(grep -v '^#' /etc/cascade/research.env | xargs) \
  python3 -I -B "$CASCADE_OPT/research/cascade_research_service.py" init | tail -n +1 | head -40
# An existing repository keeps the remote it was created with: follow the configured one.
sudo -u cascade-research git -C "$R/repo" remote set-url origin "$CASCADE_MEMORY_REMOTE" 2>/dev/null || true

log "service"
install -m 644 "$DEPLOY_DIR/files/cascade-research.service" /etc/systemd/system/
systemctl daemon-reload
systemctl enable --now cascade-research >/dev/null; systemctl restart cascade-research
# Working editions (step 71) run this same code: restart them too, or they keep serving the old service (CE-23).
for u in $(systemctl list-units 'cascade-research-edition-*.service' --no-legend --plain 2>/dev/null | awk '{print $1}'); do
  systemctl restart "$u" && log "restarted $u on the new code"
done
for i in $(seq 20); do [ -S /run/cascade-research/research.sock ] && break; sleep 0.5; done
sudo -u cascade-gw python3 -I -c "
import socket,json,time
for i in range(15):   # a busy service may briefly refuse new connections: retry for about 30 s
    s=socket.socket(socket.AF_UNIX); s.settimeout(60)
    try: s.connect('/run/cascade-research/research.sock'); break
    except (BlockingIOError, ConnectionRefusedError, FileNotFoundError):
        s.close(); time.sleep(2)
else: raise SystemExit('research socket refused connections for 30 s')
s.sendall(b'GET /status HTTP/1.1\r\nHost: r\r\nConnection: close\r\n\r\n'); d=b''
while (c:=s.recv(65536)): d+=c
r=json.loads(d.split(b'\r\n\r\n',1)[1]); print('research memory:', r['records'], 'records, valid' if r['valid'] else 'INVALID', 'head', (r['head'] or '')[:12], 'push', (r.get('last_push') or {}).get('pushed'))" \
  || die "research memory not answering (journalctl -u cascade-research)"
log "GitHub key for the research memory (add to $CASCADE_MEMORY_REMOTE as a deploy key WITH WRITE access): $(cat "$S/github-key.pub")"
