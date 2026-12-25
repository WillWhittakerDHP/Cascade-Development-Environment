#!/usr/bin/env bash
# The commission service (cascade-research): commissions, participants, reviews of declarations and first readings.
# Installs its code and unit, starts an empty registry where there is none, and starts it. It has no network, no GitHub
# key and no remote: its records are on this server and in its sealed backups (the kind `commissions`).
. "$(dirname "$0")/lib.sh"; need_root
id cascade-research >/dev/null 2>&1 || die "run step 30-identities first"
R="$CASCADE_MEMORY_ROOT"; CM="$CASCADE_COMMISSIONS_ROOT"
python3 -I -c "import yaml" 2>/dev/null || apt-get -y -qq install python3-yaml >/dev/null

# Its other instances, if any still run: stopped, their files left where they are.
for u in $(systemctl list-unit-files 'cascade-research-edition-*.service' 'cascade-research-pilot.service' --no-legend 2>/dev/null | awk '{print $1}'); do
  systemctl disable --now "$u" >/dev/null 2>&1 || true; rm -f "/etc/systemd/system/$u"; log "stopped $u"
done
rm -f /etc/cascade/research-edition-*.env /etc/cascade/research-pilot.env

log "code"
rm -rf "$CASCADE_OPT/research"; install -d -m 755 "$CASCADE_OPT/research"
install -m 644 "$SERVER_DIR/research/cascade_research_service.py" "$CASCADE_OPT/research/"

log "configuration"
cat > /etc/cascade/research.env.new <<ENV
CASCADE_RESEARCH_ROOT=$R
CASCADE_COMMISSIONS_ROOT=$CM
CASCADE_RESEARCH_SOCKET=/run/cascade-research/research.sock
CASCADE_VERSIONS_JSON=$CASCADE_OPT/src/VERSIONS.json
CASCADE_FOUNDATIONS_ROOT=$CASCADE_ROOT/shared/foundations
ENV
mv /etc/cascade/research.env.new /etc/cascade/research.env; chmod 644 /etc/cascade/research.env

log "registry"
install -d -m 700 -o cascade-research -g cascade-research "$R" "$CM"
sudo -u cascade-research env -i PATH=/usr/bin:/bin HOME="$R" $(xargs < /etc/cascade/research.env) \
  python3 -I -B "$CASCADE_OPT/research/cascade_research_service.py" init | head -40
[ -e "$CM/ACTIVE" ] || install -m 600 -o cascade-research -g cascade-research /dev/null "$CM/ACTIVE"

log "service"
install -m 644 "$DEPLOY_DIR/files/cascade-research.service" /etc/systemd/system/
systemctl daemon-reload
systemctl enable --now cascade-research >/dev/null; systemctl restart cascade-research
commissions_status 'print("commissions:", r["commissions"]["count"], r["commissions"]["by_state"], "head", (r["commissions"]["head"] or "")[:12])
sys.exit(0 if r["valid"] else "not valid: %s" % r["errors"])' || die "the commission service is not answering, or a record is wrong (journalctl -u cascade-research)"
