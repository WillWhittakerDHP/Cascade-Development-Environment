#!/usr/bin/env bash
# One time only: which workspaces belong to finished commissions. It deletes nothing.
. "$(dirname "$0")/lib.sh"; need_root
nice -n 10 python3 -I "$DEPLOY_DIR/ended_workspaces.py" list | grep -v '^stays:'
