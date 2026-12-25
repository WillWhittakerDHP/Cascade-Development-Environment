#!/usr/bin/env bash
# One time only: remove the workspaces of finished commissions, which the Owner agreed to by name.
. "$(dirname "$0")/lib.sh"; need_root
df -h /srv/cascade | tail -1
nice -n 10 python3 -I "$DEPLOY_DIR/ended_workspaces.py" --apply
df -h /srv/cascade | tail -1
