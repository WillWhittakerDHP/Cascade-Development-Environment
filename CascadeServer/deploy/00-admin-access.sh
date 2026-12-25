#!/usr/bin/env bash
# Create the dedicated administrative identity from a key already authorized for root.
# Usage (as root, once): 00-admin-access.sh 'KEY-COMMENT-SUBSTRING'
# Copies only the matching public key line. Password and root access are left alone (see 10-harden-ssh.sh).
. "$(dirname "$0")/lib.sh"; need_root
match=${1:?key comment substring, e.g. cascade-lab-admin@}
u=$CASCADE_ADMIN_USER
id "$u" >/dev/null 2>&1 || adduser --disabled-password --gecos "Cascade administrator" "$u" >/dev/null
ensure_group cascade-ssh; usermod -aG sudo,cascade-ssh "$u"
install -d -m 700 -o "$u" -g "$u" "/home/$u/.ssh"
grep -F -- "$match" /root/.ssh/authorized_keys > "/home/$u/.ssh/authorized_keys" || die "no root key matches '$match'"
chown "$u:" "/home/$u/.ssh/authorized_keys"; chmod 600 "/home/$u/.ssh/authorized_keys"
echo "$u ALL=(ALL) NOPASSWD:ALL" > /etc/sudoers.d/90-cascadeadmin; chmod 440 /etc/sudoers.d/90-cascadeadmin
visudo -cf /etc/sudoers.d/90-cascadeadmin >/dev/null
log "$u ready: $(ssh-keygen -lf /home/$u/.ssh/authorized_keys | awk '{print $2, $3}')"
