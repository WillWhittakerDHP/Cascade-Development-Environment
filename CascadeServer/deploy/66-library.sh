#!/usr/bin/env bash
# CascadeLibrary: its own identity, data root, service and admin CLI. Reached only by the gateway over a Unix
# socket (group cascade-libraryclient); outside research sandboxes, which cannot reach it. Data it holds that GitHub
# does not (the authoritative registry until exported, and restricted texts) is covered by cascade-backup.
. "$(dirname "$0")/lib.sh"; need_root

log "identity and data root"
ensure_group cascade-libraryclient
ensure_user cascade-library "$CASCADE_LIBRARY_ROOT"
usermod -aG cascade-libraryclient cascade-gw
install -d -m 700 -o cascade-library -g cascade-library "$CASCADE_LIBRARY_ROOT"
for d in records restricted inbox requests; do
  install -d -m 700 -o cascade-library -g cascade-library "$CASCADE_LIBRARY_ROOT/$d"
done
[ "$(stat -c '%a %U' "$CASCADE_LIBRARY_ROOT")" = "700 cascade-library" ] || die "library root permissions wrong"

log "text extraction (poppler-utils)"
command -v pdftotext >/dev/null || { NEEDRESTART_MODE=l DEBIAN_FRONTEND=noninteractive apt-get install -y -q poppler-utils >/dev/null; }

log "service code, unit and CLI"
install -D -m 755 "$SERVER_DIR/library/cascade_library_service.py" "$CASCADE_OPT/library/cascade_library_service.py"
chown -R root:root "$CASCADE_OPT/library"; chmod -R go-w "$CASCADE_OPT/library"
install -m 755 "$SERVER_DIR/sbin/cascade-library" /usr/local/sbin/cascade-library
install -m 644 "$DEPLOY_DIR/files/cascade-library.service" /etc/systemd/system/
systemctl daemon-reload
systemctl enable --now cascade-library >/dev/null; systemctl restart cascade-library
sleep 1
for i in 1 2 3 4 5; do [ -S /run/cascade-library/library.sock ] && break; sleep 1; done
[ -S /run/cascade-library/library.sock ] || die "library socket missing (journalctl -u cascade-library)"
sudo -u cascade-gw python3 -I -c "
import socket,json; s=socket.socket(socket.AF_UNIX); s.settimeout(20); s.connect('/run/cascade-library/library.sock')
s.sendall(b'GET /status HTTP/1.1\r\nHost: l\r\nConnection: close\r\n\r\n'); d=b''
while (c:=s.recv(65536)): d+=c
print(json.loads(d.split(b'\r\n\r\n',1)[1]))" | sed 's/^/[library] /' || die "gateway identity cannot reach the library socket"
for u in cascade-bank cascade-lean; do
  sudo -u $u python3 -I -c "import socket;s=socket.socket(socket.AF_UNIX);s.connect('/run/cascade-library/library.sock')" 2>/dev/null \
    && die "$u can open the library socket (it must not)"
done
log "library service healthy; reachable by the gateway only"
