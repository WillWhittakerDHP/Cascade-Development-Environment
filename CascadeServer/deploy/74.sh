#!/usr/bin/env bash
# One time only: what the workspaces of finished commissions hold that GitHub never had. It deletes nothing.
. "$(dirname "$0")/lib.sh"; need_root
nice -n 10 python3 -I "$DEPLOY_DIR/ended_workspaces.py" survey
