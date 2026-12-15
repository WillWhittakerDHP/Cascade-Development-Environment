#!/usr/bin/env bash
# Working editions of the research memory (CE-23): for each name in files/editions.txt, an instance of the
# CascadeResearch service (cascade-research-edition-<name>) over its own clone of the memory on branch
# consolidation/<name>, started from the production branch the first time. It pushes only that branch. The gateway
# sends a call there with store="edition:<name>", or when the commission it names is open there (gateway research.py).
# Production is untouched. An edition no longer listed is stopped and disabled; its root and branch stay.
# Reuses the digestion pilot's pattern (step 68), with the production mechanisms (CASCADE_RESEARCH_ORGANIZATION=1).
. "$(dirname "$0")/lib.sh"; need_root
: "${CASCADE_EDITIONS_ROOT:=/srv/cascade-research-editions}"
id cascade-research >/dev/null 2>&1 || die "run step 30-identities first"
[ -f "$CASCADE_OPT/research/cascade_research_service.py" ] || die "run step 65-research first"
LIST="$DEPLOY_DIR/files/editions.txt"
mapfile -t names < <(sed -e 's/#.*//' -e 's/[[:space:]]//g' "$LIST" | grep -v '^$' || true)
for n in "${names[@]}"; do
  [[ "$n" =~ ^[a-z][a-z0-9-]{1,30}$ ]] || die "editions.txt: bad edition name '$n'"
done

log "stop editions no longer listed"
for u in $(systemctl list-unit-files 'cascade-research-edition-*.service' --no-legend 2>/dev/null | awk '{print $1}'); do
  n=${u#cascade-research-edition-}; n=${n%.service}
  if ! printf '%s\n' "${names[@]}" | grep -qx "$n"; then
    systemctl disable --now "$u" >/dev/null 2>&1 || true
    log "edition $n stopped (root $CASCADE_EDITIONS_ROOT/$n and branch consolidation/$n kept)"
  fi
done

install -d -m 750 -o cascade-research -g cascade-research "$CASCADE_EDITIONS_ROOT"
for n in "${names[@]}"; do
  P="$CASCADE_EDITIONS_ROOT/$n"; ENVF="/etc/cascade/research-edition-$n.env"; U="cascade-research-edition-$n"
  log "edition $n: configuration"
  cat > "$ENVF.new" <<ENV
CASCADE_RESEARCH_ROOT=$P
CASCADE_RESEARCH_SOCKET=/run/$U/research.sock
CASCADE_RESEARCH_REMOTE=$CASCADE_MEMORY_REMOTE
CASCADE_RESEARCH_BRANCH=consolidation/$n
CASCADE_RESEARCH_BASE=$CASCADE_MEMORY_BRANCH
CASCADE_VERSIONS_JSON=$CASCADE_OPT/src/VERSIONS.json
CASCADE_RESEARCH_FORMAT=$CASCADE_OPT/research/FORMAT.md
CASCADE_RESEARCH_ORGANIZATION=1
CASCADE_RESEARCH_EDITION=$n
ENV
  mv "$ENVF.new" "$ENVF"; chmod 644 "$ENVF"

  log "edition $n: root and key (the production memory's key; it pushes only consolidation/$n)"
  install -d -m 750 -o cascade-research -g cascade-research "$P" "$P/secrets"
  install -m 600 -o cascade-research -g cascade-research "$CASCADE_MEMORY_ROOT/secrets/github-key" "$P/secrets/github-key"
  install -m 644 -o cascade-research -g cascade-research "$CASCADE_MEMORY_ROOT/secrets/github-key.pub" "$CASCADE_MEMORY_ROOT/secrets/known_hosts" "$P/secrets/"

  log "edition $n: record repository (first time: from the production branch)"
  sudo -u cascade-research env -i PATH=/usr/bin:/bin HOME="$P" $(grep -v '^#' "$ENVF" | xargs) \
    python3 -I -B "$CASCADE_OPT/research/cascade_research_service.py" init | head -20

  log "edition $n: service"
  sed -e 's#/srv/cascade-research$#'"$P"'#' -e "s#research.env#research-edition-$n.env#" \
      -e "s#RuntimeDirectory=cascade-research#RuntimeDirectory=$U#" \
      -e "s#Description=.*#Description=Cascade research memory, working edition $n (Unix socket only)#" \
      "$DEPLOY_DIR/files/cascade-research.service" > "/etc/systemd/system/$U.service"
  systemctl daemon-reload
  systemctl enable --now "$U" >/dev/null; systemctl restart "$U"
  for i in $(seq 20); do [ -S "/run/$U/research.sock" ] && break; sleep 0.5; done
  sudo -u cascade-gw python3 -I -c "
import socket,json; s=socket.socket(socket.AF_UNIX); s.settimeout(60); s.connect('/run/$U/research.sock')
s.sendall(b'GET /status HTTP/1.1\r\nHost: r\r\nConnection: close\r\n\r\n'); d=b''
while (c:=s.recv(65536)): d+=c
r=json.loads(d.split(b'\r\n\r\n',1)[1]); print('edition $n:', r['records'], 'records,', 'valid' if r['valid'] else 'INVALID', 'branch', r['branch'], 'head', (r['head'] or '')[:12])" \
    || die "edition $n not answering (journalctl -u $U)"
done
