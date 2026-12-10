#!/usr/bin/env bash
# Base operating system: packages, automatic security updates, firewall, swap, logging limits, bwrap userns.
. "$(dirname "$0")/lib.sh"; need_root
export DEBIAN_FRONTEND=noninteractive
# needrestart (Ubuntu 24.04) restarts affected services itself when apt runs noninteractively. List only, as steps
# 66/67 do, so a deploy never restarts a service it doesn't own; the step that owns a service restarts it.
export NEEDRESTART_MODE=l NEEDRESTART_SUSPEND=1

log "packages"
apt-get update -qq
apt-get -y -qq -o Dpkg::Options::=--force-confold upgrade >/dev/null
apt-get -y -qq install git curl ca-certificates python3-venv python3-pip bubblewrap zstd ufw \
  unattended-upgrades jq sqlite3 age caddy acl rsync sysstat util-linux patch python3-yaml >/dev/null
# The exploratory `python_script` sandbox's libraries (Owner, CE-02 step 8; a Level 3 environment change). Jobs run
# the system python3 with /usr bound read-only, so these are the versions every python_script sees. Lab instruments
# stay standard-library: a library being here doesn't make it allowed in CascadeLab (PROCEDURE.md).
# hypothesis (property tests with shrinking) and z3 (finite constraint witnesses): Owner, CE-18 item 5. Ubuntu 24.04
# universe packages python3-hypothesis and python3-z3 (imports `hypothesis`, `z3`).
apt-get -y -qq install python3-numpy python3-sympy python3-networkx python3-hypothesis python3-z3 >/dev/null

log "automatic security updates (reboot window 04:30 UTC if required)"
cat > /etc/apt/apt.conf.d/52cascade-unattended <<'EOF'
Unattended-Upgrade::Allowed-Origins { "${distro_id}:${distro_codename}-security"; "${distro_id}ESMApps:${distro_codename}-apps-security"; "${distro_id}ESM:${distro_codename}-infra-security"; };
Unattended-Upgrade::Automatic-Reboot "true";
Unattended-Upgrade::Automatic-Reboot-Time "04:30";
Unattended-Upgrade::Remove-Unused-Kernel-Packages "true";
EOF
printf 'APT::Periodic::Update-Package-Lists "1";\nAPT::Periodic::Unattended-Upgrade "1";\n' > /etc/apt/apt.conf.d/20auto-upgrades
systemctl enable --now unattended-upgrades >/dev/null 2>&1 || true
timedatectl set-timezone UTC

log "firewall: deny inbound except ssh, http (ACME), https"
ufw --force default deny incoming >/dev/null; ufw --force default allow outgoing >/dev/null
ufw allow 22/tcp >/dev/null; ufw allow 80/tcp >/dev/null; ufw allow 443/tcp >/dev/null
ufw --force enable >/dev/null

log "swap"
if ! swapon --show=NAME --noheadings | grep -q .; then
  fallocate -l "${CASCADE_SWAP:-8G}" /swapfile && chmod 600 /swapfile && mkswap -q /swapfile && swapon /swapfile
  grep -q '^/swapfile' /etc/fstab || echo '/swapfile none swap sw 0 0' >> /etc/fstab
fi
printf 'vm.swappiness=10\n' > /etc/sysctl.d/60-cascade.conf; sysctl -q --system

log "journald size cap; sysstat history"
install -d /etc/systemd/journald.conf.d
printf '[Journal]\nSystemMaxUse=1G\nMaxRetentionSec=30day\n' > /etc/systemd/journald.conf.d/60-cascade.conf
systemctl restart systemd-journald
sed -i 's/^ENABLED=.*/ENABLED="true"/' /etc/default/sysstat 2>/dev/null || true
systemctl enable --now sysstat >/dev/null 2>&1 || true

log "AppArmor: allow bubblewrap (only) to create user namespaces for the research sandbox"
cat > /etc/apparmor.d/cascade-bwrap <<'EOF'
# Managed by CascadeServer. Ubuntu restricts unprivileged user namespaces; the research sandbox needs them.
abi <abi/4.0>,
include <tunables/global>
profile cascade-bwrap /usr/bin/bwrap flags=(unconfined) {
  userns,
  include if exists <local/cascade-bwrap>
}
EOF
apparmor_parser -r /etc/apparmor.d/cascade-bwrap

# Caddy is configured by 60-services.sh. On a fresh host keep the distro default site from serving anything; once 60
# has written our Caddyfile (it creates /etc/caddy/sites), leave Caddy running. Before 5 Dec 2026 this stopped Caddy
# unconditionally, so deploying step 20 alone took https://api.cascadelab.dev down until step 60 ran (CE-02 step 8).
if [ ! -d /etc/caddy/sites ]; then
  systemctl disable --now caddy >/dev/null 2>&1 || true
fi
log "done"
