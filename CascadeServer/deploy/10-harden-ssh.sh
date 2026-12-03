#!/usr/bin/env bash
# Key-only SSH, no root login, only members of cascade-ssh.
# Refuses to run unless the administrative identity already holds a key and the operator confirms that a
# key login as that identity (with sudo) has been exercised: never lock out before replacement access works.
. "$(dirname "$0")/lib.sh"; need_root
[ "${1:-}" = "--admin-login-verified" ] || die "first log in as $CASCADE_ADMIN_USER by key and run 'sudo -n true'; then pass --admin-login-verified"
id "$CASCADE_ADMIN_USER" >/dev/null || die "$CASCADE_ADMIN_USER does not exist (run 00-admin-access.sh)"
[ -s "/home/$CASCADE_ADMIN_USER/.ssh/authorized_keys" ] || die "$CASCADE_ADMIN_USER has no authorized key"
id -nG "$CASCADE_ADMIN_USER" | grep -qw cascade-ssh || die "$CASCADE_ADMIN_USER is not in cascade-ssh"

conf=/etc/ssh/sshd_config.d/01-cascade-hardening.conf   # sorts first: sshd keeps the first value it reads
tmp=$(mktemp)
cat > "$tmp" <<'EOF'
# Managed by CascadeServer/deploy/10-harden-ssh.sh
PasswordAuthentication no
KbdInteractiveAuthentication no
PermitRootLogin no
PubkeyAuthentication yes
AuthenticationMethods publickey
AllowGroups cascade-ssh
MaxAuthTries 3
LoginGraceTime 30
X11Forwarding no
AllowAgentForwarding no
PermitTunnel no
EOF
put "$tmp" "$conf" 0644 >/dev/null || true; rm -f "$tmp"
sshd -t || { rm -f "$conf"; die "sshd rejected the configuration; removed it"; }
systemctl reload ssh
log "effective: $(sshd -T | grep -E '^(passwordauthentication|permitrootlogin|allowgroups) ' | tr '\n' ' ')"
log "existing sessions are unaffected; verify a NEW key login as $CASCADE_ADMIN_USER now"
