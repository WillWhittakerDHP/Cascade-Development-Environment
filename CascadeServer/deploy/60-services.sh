#!/usr/bin/env bash
# Install the gateway, bank service, sandbox tools and job wrapper from this commit; configure systemd and Caddy.
. "$(dirname "$0")/lib.sh"; need_root
. "$DEPLOY_DIR/gateway_swap.sh"
gateway_keep "$SERVER_DIR/gateway/requirements.txt"
F="$DEPLOY_DIR/files"

log "python environment for the gateway (pinned)"
[ -x "$CASCADE_OPT/venv/bin/python" ] || python3 -m venv "$CASCADE_OPT/venv"
"$CASCADE_OPT/venv/bin/pip" install -q --disable-pip-version-check -r "$SERVER_DIR/gateway/requirements.txt"

# What the bank runs from, as one digest. A new host has none of it.
bank_sum() { { cat "$CASCADE_OPT/bank/cascade_bank_service.py" "$CASCADE_OPT/bank/cascade_resolver.py" /etc/systemd/system/cascade-bank.service 2>/dev/null || true
              tar -C "$CASCADE_OPT/bank-lab" --sort=name -cf - . 2>/dev/null || true; } | sha256sum; }
log "code: gateway, bank service, bank's own Lab copy, sandbox tools, cascade-job"
rsync -a --delete "$SERVER_DIR/gateway/" "$CASCADE_OPT/gateway/"
git -C "$REPO_DIR" rev-parse HEAD > "$CASCADE_OPT/gateway/COMMIT"      # lab_status reports the deployed commit
install -D -m 755 "$SERVER_DIR/bank/cascade_bank_service.py" "$CASCADE_OPT/bank/cascade_bank_service.py"
# The shared resolver's reader, beside the service: the table it reads belongs to the served corpus edition.
install -m 644 "$REPO_DIR/CascadeMemory/consolidation/resolver.py" "$CASCADE_OPT/bank/cascade_resolver.py"
# The bank runs CascadeLab code pinned at this commit, independent of any research foundation.
rsync -a --delete --exclude INPUTS/Cascade_Gen9_Case_Bank_Companion.zip "$REPO_DIR/CascadeLab/" "$CASCADE_OPT/bank-lab/"
install -d -m 755 "$CASCADE_OPT/sandbox"
install -m 644 "$SERVER_DIR/sandbox/elab.py" "$CASCADE_OPT/sandbox/elab.py"
install -m 644 "$SERVER_DIR/sandbox/axiom_map.py" "$CASCADE_OPT/sandbox/axiom_map.py"   # release_check's axiom map (Mode B)
install -m 644 "$SERVER_DIR/sandbox/gitconfig" "$CASCADE_OPT/sandbox/gitconfig"   # bound at /etc/gitconfig in jobs
install -m 644 "$REPO_DIR/scripts/research-lean.py" "$CASCADE_OPT/sandbox/research_lean.py"
install -m 644 "$REPO_DIR/scripts/foundation.py" "$CASCADE_OPT/sandbox/foundation.py"   # research_lean resolves through it
install -m 755 "$SERVER_DIR/sbin/cascade-job" /usr/local/sbin/cascade-job
log "workspace uid/gid allocation: $(/usr/local/sbin/cascade-job id-census 2>&1 || true)"
install -m 755 "$SERVER_DIR/sbin/cascade-admin" /usr/local/sbin/cascade-admin
install -m 755 "$SERVER_DIR/sbin/cascade-scheduler" /usr/local/sbin/cascade-scheduler
install -m 755 "$SERVER_DIR/sbin/cascade-tidy" /usr/local/sbin/cascade-tidy      # first: cascade-ops shows a log only through it
install -m 755 "$SERVER_DIR/sbin/cascade-ops" /usr/local/sbin/cascade-ops
install -m 755 "$SERVER_DIR/sbin/cascade-github" /usr/local/sbin/cascade-github
install -m 755 "$SERVER_DIR/sbin/cascade-watch" /usr/local/sbin/cascade-watch
install -m 755 "$SERVER_DIR/sbin/cascade-land" /usr/local/sbin/cascade-land
install -m 755 "$SERVER_DIR/sbin/cascade-release" /usr/local/sbin/cascade-release
ensure_user cascade-check /nonexistent                         # runs the checks of a change that asks to land; owns nothing else
install -d -m 711 /var/lib/cascade-land
install -m 755 "$SERVER_DIR/sbin/cascade-native-check" /usr/local/sbin/cascade-native-check
install -m 755 "$SERVER_DIR/sbin/cascade-capacity" /usr/local/sbin/cascade-capacity
# Alert check every 30 minutes (Owner, 19 Dec 2026): failed units and stale backups go to GET /status/alerts, and
# become GitHub issues labelled `alert`.
install -m 644 "$F/cascade-alerts.service" "$F/cascade-alerts.timer" /etc/systemd/system/
# A new stable Lean and Mathlib pair becomes one issue.
install -m 644 "$F/cascade-toolchain-watch.service" "$F/cascade-toolchain-watch.timer" /etc/systemd/system/
# The gateway's watch, every minute: it restarts a gateway that has stopped answering, a few times, then raises an alert.
install -m 644 "$F/cascade-gateway-watch.service" "$F/cascade-gateway-watch.timer" /etc/systemd/system/
install -d -m 700 /var/lib/cascade-tidy
systemctl daemon-reload; systemctl enable --now cascade-alerts.timer cascade-gateway-watch.timer cascade-toolchain-watch.timer >/dev/null; systemctl start --no-block cascade-alerts.service
install -d -m 750 /var/log/cascade/ops
chown -R root:root "$CASCADE_OPT"; chmod -R go-w "$CASCADE_OPT"

# The gateway unit names cascade-libraryclient and cascade-lessonsclient as supplementary groups; make sure they
# exist even when this step runs alone (systemd refuses to start a unit whose group is missing).
ensure_group cascade-libraryclient; usermod -aG cascade-libraryclient cascade-gw
ensure_group cascade-lessonsclient; usermod -aG cascade-lessonsclient cascade-gw

log "sudo rule: cascade-gw → cascade-job and cascade-ops only"
install -m 440 "$F/sudoers-cascade-gw" /etc/sudoers.d/60-cascade-gw; visudo -cf /etc/sudoers.d/60-cascade-gw >/dev/null

log "systemd units"
sed "s/@RESEARCH_MEM@/$CASCADE_RESEARCH_MEM/" "$F/cascade-research.slice" > /etc/systemd/system/cascade-research.slice
install -m 644 "$F/cascade-gateway.service" "$F/cascade-bank.service" /etc/systemd/system/
systemctl daemon-reload

# Bank working directory: never created over an existing one. A synthetic ledger is used until the protected
# population is migrated (see README "Case bank"); the service refuses to start with no working directory.
if [ ! -e "$CASCADE_BANK_ROOT/wd/LEDGER.json" ] && [ "${CASCADE_BANK_INIT:-}" = synthetic ]; then
  log "initializing a SYNTHETIC bank ledger for testing"
  sudo -u cascade-bank env HOME="$CASCADE_BANK_ROOT" python3 -I -B "$CASCADE_OPT/bank-lab/bin/cascadelab" bank init-synthetic "$CASCADE_BANK_ROOT/wd" --cases 60 >/dev/null
fi
# The bank is restarted only when what is installed is not what it was last started from: a gateway-only deploy leaves it
# running, and one that follows a deploy cut short before this line does not. The note goes with a reboot.
BANK_STARTED=${CASCADE_BANK_STARTED:-/run/cascade-bank.started}
if [ -e "$CASCADE_BANK_ROOT/wd/LEDGER.json" ]; then
  systemctl enable --now cascade-bank >/dev/null
  if [ "$(bank_sum)" != "$(cat "$BANK_STARTED" 2>/dev/null)" ]; then
    log "the bank was not started from the code installed now: restarting it"; systemctl restart cascade-bank; bank_sum > "$BANK_STARTED"
  else log "bank code unchanged: bank left running"; fi
fi
gateway_jobs_note
gateway_start

log "HTTPS"
if [ -n "$CASCADE_HOSTNAME" ]; then
  . "$DEPLOY_DIR/caddy_apply.sh"
  systemctl enable caddy >/dev/null
  caddy_apply_current          # keeps the lessons site as step 67 left it, re-rendered from this commit's template; starts a stopped Caddy
  log "serving https://$CASCADE_HOSTNAME/mcp"
else
  systemctl disable --now caddy >/dev/null 2>&1 || true
  log "CASCADE_HOSTNAME unset: gateway listens on 127.0.0.1:8471 only (nothing public)"
fi
