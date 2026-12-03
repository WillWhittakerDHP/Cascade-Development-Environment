#!/usr/bin/env bash
# Backup keys and schedule. Creates (once) the server's age identity and an SSH deploy key for the private backup
# repository, and prints their PUBLIC halves for the Owner. Private halves stay in /etc/cascade/secrets (root, 0700).
. "$(dirname "$0")/lib.sh"; need_root
install -m 755 "$SERVER_DIR/sbin/cascade-backup" /usr/local/sbin/cascade-backup
install -m 644 "$DEPLOY_DIR/files/cascade-backup.service" "$DEPLOY_DIR/files/cascade-backup.timer" /etc/systemd/system/
S=/etc/cascade/secrets
[ -f $S/backup-age-key ] || { age-keygen -o $S/backup-age-key 2>/dev/null; chmod 600 $S/backup-age-key; }
[ -f $S/backup-deploy-key ] || ssh-keygen -q -t ed25519 -N "" -C "cascade-backup@$(hostname)" -f $S/backup-deploy-key
touch /etc/cascade/backup-recipients; chmod 644 /etc/cascade/backup-recipients
srv=$(age-keygen -y $S/backup-age-key)
grep -qxF "$srv" /etc/cascade/backup-recipients || echo "$srv" >> /etc/cascade/backup-recipients
systemctl daemon-reload; systemctl enable --now cascade-backup.timer >/dev/null
log "server backup recipient: $srv"
log "backup repository deploy key (add with WRITE access to the private backup repo): $(cat $S/backup-deploy-key.pub)"
log "recipients: $(wc -l < /etc/cascade/backup-recipients) (add the Owner's offline age recipient for disaster recovery)"
