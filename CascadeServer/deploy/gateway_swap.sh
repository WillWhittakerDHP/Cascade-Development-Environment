# The gateway a deploy replaces is kept until the new one has answered. Sourced by 60-services.sh, after lib.sh.
# With no gateway, no tool can be called, so nobody without SSH could undo the deploy: a new one that does not answer is
# replaced by the one before it, and the step fails. That one can then be asked to go back or to deploy a correction.
GATEWAY_KEPT=$CASCADE_OPT/gateway.kept
GATEWAY_UNIT=${CASCADE_SYSTEMD_DIR:-/etc/systemd/system}/cascade-gateway.service      # overrides exist for tests only
GATEWAY_SECS=${CASCADE_GATEWAY_SECS:-90}
gateway_restarted=""

gateway_keep() {  # gateway_keep REQUIREMENTS: before anything of the gateway is touched
  if [ ! -d "$GATEWAY_KEPT" ]; then          # one that is there is from a run that was cut short: the last that answered
    [ -d "$CASCADE_OPT/gateway" ] || return 0                 # the first install has nothing before it
    rm -rf "$GATEWAY_KEPT.new"; install -d -m 700 "$GATEWAY_KEPT.new"
    cp -a "$CASCADE_OPT/gateway" "$GATEWAY_KEPT.new/gateway"
    if [ -f "$GATEWAY_UNIT" ]; then cp -a "$GATEWAY_UNIT" "$GATEWAY_KEPT.new/unit"; fi
    mv "$GATEWAY_KEPT.new" "$GATEWAY_KEPT"
  fi
  # Its Python packages, only when this deploy installs others.
  if [ -d "$CASCADE_OPT/venv" ] && [ ! -d "$GATEWAY_KEPT/venv" ] && ! cmp -s "$1" "$GATEWAY_KEPT/gateway/requirements.txt"; then
    rm -rf "$GATEWAY_KEPT/venv.new"; cp -a "$CASCADE_OPT/venv" "$GATEWAY_KEPT/venv.new"; mv "$GATEWAY_KEPT/venv.new" "$GATEWAY_KEPT/venv"
  fi
  trap gateway_put_back EXIT
}

gateway_answers() {  # gateway_answers SECONDS: twice in a row, since one that dies as it starts can answer once
  local until=$((SECONDS + $1)) good=0
  while :; do
    if curl -fsS --max-time 5 http://127.0.0.1:8471/healthz >/dev/null 2>&1; then good=$((good + 1)); else good=0; fi
    [ "$good" -lt 2 ] || return 0
    [ "$SECONDS" -lt "$until" ] || return 1
    sleep "${CASCADE_GATEWAY_PAUSE:-2}"
  done
}

gateway_start() {  # restart it, and keep the new one only if it answers
  gateway_restarted=1
  systemctl enable cascade-gateway >/dev/null; systemctl restart cascade-gateway
  gateway_answers "$GATEWAY_SECS" || die "the new gateway does not answer (journalctl -u cascade-gateway, or ops_diagnose)"
  trap - EXIT; rm -rf "$GATEWAY_KEPT"
  log "gateway healthy"
}

gateway_put_back() {  # the EXIT trap from gateway_keep to the end of gateway_start
  local rc=$? d
  trap - EXIT; set +e
  [ "$rc" -ne 0 ] || rc=1
  if [ ! -d "$GATEWAY_KEPT/gateway" ]; then log "ERROR: there is no earlier gateway to put back"; exit "$rc"; fi
  log "ERROR: the new gateway is not kept: putting back $(cat "$GATEWAY_KEPT/gateway/COMMIT" 2>/dev/null || echo 'the one before it')"
  for d in gateway venv; do                  # into the same directory: a gateway that still runs stands in it
    [ -d "$GATEWAY_KEPT/$d" ] || continue
    find "$CASCADE_OPT/$d" -mindepth 1 -delete; cp -a "$GATEWAY_KEPT/$d/." "$CASCADE_OPT/$d/"
  done
  if [ -f "$GATEWAY_KEPT/unit" ]; then cp -a "$GATEWAY_KEPT/unit" "$GATEWAY_UNIT"; systemctl daemon-reload; fi
  if [ -z "$gateway_restarted" ]; then rm -rf "$GATEWAY_KEPT"; exit "$rc"; fi      # it never stopped running
  systemctl reset-failed cascade-gateway; systemctl restart cascade-gateway
  if gateway_answers "$GATEWAY_SECS"; then rm -rf "$GATEWAY_KEPT"; log "the gateway before this deploy answers again; this deploy has failed"
  else log "ERROR: the gateway before this deploy does not answer either"; fi
  exit "$rc"
}
