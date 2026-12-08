#!/usr/bin/env bash
# The digestion pilot's research memory: a second instance of the CascadeResearch service, with the pilot's
# provisional mechanisms on (CASCADE_RESEARCH_PILOT=1), over its own clone of the memory on branch
# $CASCADE_PILOT_BRANCH (started from the production branch the first time). It pushes only that branch. The gateway
# sends reads there with store="pilot", and writes whose commission is open there. Production is untouched.
# Retire it with: systemctl disable --now cascade-research-pilot (the branch stays on GitHub).
. "$(dirname "$0")/lib.sh"; need_root
: "${CASCADE_PILOT_ROOT:=/srv/cascade-research-pilot}"
: "${CASCADE_PILOT_BRANCH:=pilot/digest-1}"
id cascade-research >/dev/null 2>&1 || die "run step 30-identities first"
[ -f "$CASCADE_OPT/research/cascade_research_service.py" ] || die "run step 65-research first"
P="$CASCADE_PILOT_ROOT"
if [ -f /etc/cascade/research-pilot.retired ]; then
  log "pilot retired ($(cat /etc/cascade/research-pilot.retired)); nothing to do"; exit 0
fi

log "configuration"
cat > /etc/cascade/research-pilot.env.new <<ENV
CASCADE_RESEARCH_ROOT=$P
CASCADE_RESEARCH_SOCKET=/run/cascade-research-pilot/research.sock
CASCADE_RESEARCH_REMOTE=$CASCADE_MEMORY_REMOTE
CASCADE_RESEARCH_BRANCH=$CASCADE_PILOT_BRANCH
CASCADE_RESEARCH_BASE=$CASCADE_MEMORY_BRANCH
CASCADE_VERSIONS_JSON=$CASCADE_OPT/src/VERSIONS.json
CASCADE_RESEARCH_FORMAT=$CASCADE_OPT/research/FORMAT.md
CASCADE_RESEARCH_PILOT=1
ENV
mv /etc/cascade/research-pilot.env.new /etc/cascade/research-pilot.env; chmod 644 /etc/cascade/research-pilot.env

log "root and key (the production memory's key; it pushes only the pilot branch)"
install -d -m 750 -o cascade-research -g cascade-research "$P" "$P/secrets"
install -m 600 -o cascade-research -g cascade-research "$CASCADE_MEMORY_ROOT/secrets/github-key" "$P/secrets/github-key"
install -m 644 -o cascade-research -g cascade-research "$CASCADE_MEMORY_ROOT/secrets/github-key.pub" "$CASCADE_MEMORY_ROOT/secrets/known_hosts" "$P/secrets/"

log "record repository (first time: from the production branch)"
sudo -u cascade-research env -i PATH=/usr/bin:/bin HOME="$P" $(grep -v '^#' /etc/cascade/research-pilot.env | xargs) \
  python3 -I -B "$CASCADE_OPT/research/cascade_research_service.py" init | head -20

log "service"
sed -e 's#/srv/cascade-research$#'"$P"'#' -e 's#research.env#research-pilot.env#' \
    -e 's#RuntimeDirectory=cascade-research#RuntimeDirectory=cascade-research-pilot#' \
    -e 's#Description=.*#Description=Cascade research memory, digestion pilot (Unix socket only)#' \
    "$DEPLOY_DIR/files/cascade-research.service" > /etc/systemd/system/cascade-research-pilot.service
systemctl daemon-reload
systemctl enable --now cascade-research-pilot >/dev/null; systemctl restart cascade-research-pilot
for i in $(seq 20); do [ -S /run/cascade-research-pilot/research.sock ] && break; sleep 0.5; done
sudo -u cascade-gw python3 -I -c "
import socket,json; s=socket.socket(socket.AF_UNIX); s.settimeout(60); s.connect('/run/cascade-research-pilot/research.sock')
s.sendall(b'GET /status HTTP/1.1\r\nHost: r\r\nConnection: close\r\n\r\n'); d=b''
while (c:=s.recv(65536)): d+=c
r=json.loads(d.split(b'\r\n\r\n',1)[1]); print('pilot memory:', r['records'], 'records,', 'valid' if r['valid'] else 'INVALID', 'branch', r['branch'], 'head', (r['head'] or '')[:12])" \
  || die "pilot memory not answering (journalctl -u cascade-research-pilot)"
