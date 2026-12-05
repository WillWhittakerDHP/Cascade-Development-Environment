#!/usr/bin/env bash
# Service identities and the filesystem layout that separates them.
#
#   cascade-lean   owns immutable shared resources (toolchains, Mathlib, compiled foundations, indexes)
#   cascade-gw     runs the authenticated gateway (MCP + REST); member of cascade-ws and cascade-bankclient
#   cascade-bank   runs the case-bank service; sole owner of protected bank data
#   cascade-research runs the research memory (CascadeResearch); sole owner of its record repository and GitHub key
#   cascade-library runs the CascadeLibrary registry service; sole owner of library records and restricted texts
#   cascade-w-*    one system user per research workspace (created by cascade-job); runs that workspace's
#                  sandboxed jobs. A sandbox escape reaches one workspace's uid, nothing else.
#
# Research code never runs as cascade-gw, cascade-bank, cascade-lean or root.
. "$(dirname "$0")/lib.sh"; need_root

ensure_group cascade-ws          # gateway + workspace users: read/write workspace trees
ensure_group cascade-bankclient  # may connect to the bank socket (gateway only)
ensure_group cascade-researchclient  # may connect to the research memory socket (gateway only)
ensure_group cascade-libraryclient  # may connect to the library socket (gateway only)
ensure_group cascade-lessonsclient  # may connect to the lessons socket (gateway only)
ensure_group cascade-run         # every workspace user; used for the research slice and lab access
ensure_user cascade-lean "$CASCADE_ROOT/shared"
ensure_user cascade-gw   "$CASCADE_ROOT/state/gateway" cascade-ws cascade-bankclient cascade-researchclient cascade-libraryclient cascade-lessonsclient
ensure_user cascade-bank "$CASCADE_BANK_ROOT"
ensure_user cascade-research "$CASCADE_MEMORY_ROOT"
ensure_user cascade-library "$CASCADE_LIBRARY_ROOT"
ensure_user cascade-lessons "$CASCADE_LESSONS_ROOT/state"

install -d -m 755 -o root -g root "$CASCADE_ROOT" "$CASCADE_OPT"
install -d -m 755 -o cascade-lean -g cascade-lean "$CASCADE_ROOT/shared" "$CASCADE_ROOT/shared/foundations" \
  "$CASCADE_ROOT/shared/directory" "$CASCADE_ROOT/shared/mirror"
install -d -m 711 -o root -g root "$CASCADE_ROOT/workspaces"   # traverse only: nobody lists workspaces
install -d -m 711 -o root -g root "$CASCADE_ROOT/mounts"
install -d -m 750 -o cascade-gw -g cascade-gw "$CASCADE_ROOT/state" "$CASCADE_ROOT/state/gateway" "$CASCADE_ROOT/state/jobs"
install -d -m 700 -o cascade-bank -g cascade-bank "$CASCADE_BANK_ROOT"
install -d -m 700 -o cascade-research -g cascade-research "$CASCADE_MEMORY_ROOT"
install -d -m 700 -o cascade-library -g cascade-library "$CASCADE_LIBRARY_ROOT"
install -d -m 750 -o root -g root /etc/cascade
install -d -m 700 -o root -g root /etc/cascade/secrets

# Nobody but root and cascade-bank can list the bank tree; check rather than trust.
[ "$(stat -c '%a %U' "$CASCADE_BANK_ROOT")" = "700 cascade-bank" ] || die "bank root permissions wrong"
[ "$(stat -c '%a %U' "$CASCADE_LIBRARY_ROOT")" = "700 cascade-library" ] || die "library root permissions wrong"
log "identities: $(for u in cascade-lean cascade-gw cascade-bank cascade-research cascade-library; do printf '%s ' "$(id "$u")"; done)"
