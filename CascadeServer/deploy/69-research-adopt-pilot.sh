#!/usr/bin/env bash
# Adopt the digestion pilot (Owner, 7 Dec 2026): merge branch $CASCADE_PILOT_BRANCH into the production research
# memory and retire the pilot instance. The production service already runs the adopted mechanisms
# (CASCADE_RESEARCH_ORGANIZATION=1, step 65). Idempotent: once merged and retired, it does nothing.
. "$(dirname "$0")/lib.sh"; need_root
: "${CASCADE_PILOT_BRANCH:=pilot/digest-1}"
if [ -f /etc/cascade/research-pilot.retired ] && ! systemctl is-active -q cascade-research-pilot; then
  log "pilot already adopted and retired ($(cat /etc/cascade/research-pilot.retired))"; exit 0
fi
grep -q '^CASCADE_RESEARCH_ORGANIZATION=1' /etc/cascade/research.env || die "run step 65 first (production must run the adopted mechanisms)"

log "freeze both memories"
systemctl stop cascade-research-pilot 2>/dev/null || true
systemctl stop cascade-research

log "merge $CASCADE_PILOT_BRANCH into production"
set +e
out=$(sudo -u cascade-research env -i PATH=/usr/bin:/bin HOME="$CASCADE_MEMORY_ROOT" $(grep -v '^#' /etc/cascade/research.env | xargs) \
  python3 -I -B "$CASCADE_OPT/research/cascade_research_service.py" merge "$CASCADE_PILOT_BRANCH" 2>&1)
rc=$?
set -e
echo "$out" | tail -20
systemctl start cascade-research
[ $rc -eq 0 ] || { systemctl start cascade-research-pilot 2>/dev/null || true; die "merge refused; both memories restarted unchanged"; }

log "retire the pilot instance (its branch stays on GitHub)"
systemctl disable --now cascade-research-pilot >/dev/null 2>&1 || true
echo "adopted $(date -u +%FT%TZ) from $CASCADE_PILOT_BRANCH" > /etc/cascade/research-pilot.retired
for i in $(seq 20); do [ -S /run/cascade-research/research.sock ] && break; sleep 0.5; done
sudo -u cascade-gw python3 -I -c "
import socket,json; s=socket.socket(socket.AF_UNIX); s.settimeout(60); s.connect('/run/cascade-research/research.sock')
s.sendall(b'GET /status HTTP/1.1\r\nHost: r\r\nConnection: close\r\n\r\n'); d=b''
while (c:=s.recv(65536)): d+=c
r=json.loads(d.split(b'\r\n\r\n',1)[1]); print('research memory:', r['records'], 'records,', 'valid' if r['valid'] else 'INVALID', 'head', (r['head'] or '')[:12], 'unpushed', r['unpushed_commits'])"
