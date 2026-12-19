#!/usr/bin/env bash
# Commissions' own store (CE-37). Converges the server to deploy/files/commissions.state:
#   store=embedded  commission records inside the research repository (nothing to do, unless a move was made: reverse it)
#   store=separate  commission records in $CASCADE_COMMISSIONS_ROOT, a repository of their own
# Inert while the file and the server agree, so an ordinary deploy never moves anything. A move needs the Owner to
# have merged the state file; it is refused unless the server's sealed backup succeeds right now (cutover condition 1),
# and the records are compared file by file before the service is pointed at them. Commission writes are paused for
# the minutes it takes (reads, bindings and card writes go on); a failure leaves the old arrangement in place.
. "$(dirname "$0")/lib.sh"; need_root
CM="${CASCADE_COMMISSIONS_ROOT:-/srv/cascade-commissions}"; R="$CASCADE_MEMORY_ROOT"
WANT=$(sed -n 's/^store=//p' "$DEPLOY_DIR/files/commissions.state" | head -1)
case "$WANT" in embedded|separate) ;; *) die "files/commissions.state: store=embedded or store=separate";; esac
HAVE=embedded; [ -f "$CM/ACTIVE" ] && HAVE=separate
if [ "$WANT" = "$HAVE" ]; then log "commissions: $HAVE, as wanted"; exit 0; fi
log "commissions: $HAVE -> $WANT"

SOCK=/run/cascade-research/research.sock
call() {  # call PATH JSON -> prints the reply body; fails on a non-200
  sudo -u cascade-gw python3 -I -c '
import socket,sys,json
s=socket.socket(socket.AF_UNIX); s.settimeout(120); s.connect(sys.argv[1]); b=sys.argv[3].encode()
s.sendall(b"POST "+sys.argv[2].encode()+b" HTTP/1.1\r\nHost: r\r\nContent-Type: application/json\r\nContent-Length: "+str(len(b)).encode()+b"\r\nConnection: close\r\n\r\n"+b)
d=b""
while (c:=s.recv(65536)): d+=c
h,_,body=d.partition(b"\r\n\r\n"); print(body.decode())
sys.exit(0 if b" 200 " in h.split(b"\r\n")[0] else 1)' "$SOCK" "$1" "$2"
}
pause() { call /commission/pause "{\"principal\":\"cutover:deploy\",\"on\":$1,\"reason\":\"$2\"}" >/dev/null; }
migrate() { sudo -u cascade-research env -i PATH=/usr/bin:/bin HOME="$R" python3 -I -B "$CASCADE_OPT/research/commissions_migrate.py" "$1" \
  --research-root "$R" --commissions-root "$CM"; }
reload() {  # regenerate research.env for the arrangement now on disk, restart the service and its editions
  bash "$DEPLOY_DIR/65-research.sh" >/dev/null
}
status() { sudo -u cascade-gw python3 -I -c '
import socket,json,sys
s=socket.socket(socket.AF_UNIX); s.settimeout(60); s.connect(sys.argv[1])
s.sendall(b"GET /status HTTP/1.1\r\nHost: r\r\nConnection: close\r\n\r\n"); d=b""
while (c:=s.recv(65536)): d+=c
print(json.loads(d.split(b"\r\n\r\n",1)[1]).get("commissions",{}).get("store"))' "$SOCK"; }

if [ "$WANT" = separate ]; then
  log "preflight: a sealed backup (local archives and the off-server copy) must succeed now"
  /usr/local/sbin/cascade-backup run || die "backup did not succeed: no move until it does (cutover condition 1)"
  install -d -m 700 -o cascade-research -g cascade-research "$CM"
  pause true "move to the commissions store"
  trap 'pause false "aborted" || true' ERR
  migrate export
  migrate verify || die "the copy differs from the original: nothing was switched"
  touch "$CM/ACTIVE"; chown cascade-research:cascade-research "$CM/ACTIVE"
  trap 'rm -f "$CM/ACTIVE"; pause false "aborted" || true' ERR
  reload
  [ "$(status)" = separate ] || die "the service does not report the separate store; ACTIVE removed"
  trap - ERR
  rm -f "$R/commissions-paused"; pause false "moved"
  /usr/local/sbin/cascade-backup run || log "WARNING: the backup after the move did not succeed; run it and read the journal"
  log "commissions: now in $CM (the card repository's copy is kept, read-only in practice, as the legacy archive)"
else
  pause true "move back to the research repository"
  trap 'pause false "aborted" || true' ERR
  migrate reverse
  mv "$CM/ACTIVE" "$CM/ACTIVE.reversed.$(date -u +%Y%m%dT%H%M%SZ)"
  trap - ERR
  reload
  [ "$(status)" = embedded ] || die "the service does not report the embedded store"
  rm -f "$R/commissions-paused" "$CM/commissions-paused"
  log "commissions: back in the research repository with every write since the move replayed once (the store $CM is kept)"
fi
