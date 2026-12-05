#!/usr/bin/env bash
# Backup keys and schedule. Creates (once) the server's age identity and an SSH deploy key for the private backup
# repository, and prints their PUBLIC halves for the Owner. Private halves stay in /etc/cascade/secrets (root, 0700).
. "$(dirname "$0")/lib.sh"; need_root
# age 1.4 (post-quantum recipients, `age1pq…`); Ubuntu 24.04 packages 1.1.
AGE_VERSION=v1.4.0; AGE_SHA256=63d2f666efd5456eff86c956449ecb322f2b6eb6c5a5af4714ebb318650867cd
if ! /usr/local/bin/age --version 2>/dev/null | grep -qx "$AGE_VERSION"; then
  t=$(mktemp -d); curl -fsSL -o "$t/age.tgz" "https://github.com/FiloSottile/age/releases/download/$AGE_VERSION/age-$AGE_VERSION-linux-amd64.tar.gz"
  echo "$AGE_SHA256  $t/age.tgz" | sha256sum -c --quiet; tar -xzf "$t/age.tgz" -C "$t"
  install -m 755 "$t/age/age" "$t/age/age-keygen" /usr/local/bin/; rm -rf "$t"
fi
install -m 755 "$SERVER_DIR/sbin/cascade-backup" /usr/local/sbin/cascade-backup
install -m 644 "$DEPLOY_DIR/files/cascade-backup.service" "$DEPLOY_DIR/files/cascade-backup.timer" \
  "$DEPLOY_DIR/files/cascade-backup-drill.service" "$DEPLOY_DIR/files/cascade-backup-drill.timer" /etc/systemd/system/
S=/etc/cascade/secrets
AGE=/usr/local/bin/age-keygen
# The server's own post-quantum identity; an earlier classic key (if any) is kept only to read older archives.
[ -f $S/backup-age-key ] && ! grep -q "AGE-SECRET-KEY-PQ" $S/backup-age-key && mv $S/backup-age-key $S/backup-age-key-classic
[ -f $S/backup-age-key ] || { $AGE -pq -o $S/backup-age-key 2>/dev/null; chmod 600 $S/backup-age-key; }
[ -f $S/backup-deploy-key ] || ssh-keygen -q -t ed25519 -N "" -C "cascade-backup@$(hostname)" -f $S/backup-deploy-key
# Recipients: the server's key plus the Owner's offline recovery key(s) (/etc/cascade/owner-recovery-recipients,
# public halves only). Classic recipients are dropped so archives keep post-quantum protection.
srv=$($AGE -y $S/backup-age-key)
{ echo "$srv"; grep -h '^age1pq1' /etc/cascade/owner-recovery-recipients 2>/dev/null || true; } > /etc/cascade/backup-recipients
chmod 644 /etc/cascade/backup-recipients
systemctl daemon-reload; systemctl enable --now cascade-backup.timer cascade-backup-drill.timer >/dev/null
log "server backup recipient: ${srv:0:24}… (post-quantum)"
log "backup repository deploy key (add with WRITE access to the private backup repo): $(cat $S/backup-deploy-key.pub)"
n=$(wc -l < /etc/cascade/backup-recipients)
log "recipients: $n ($([ "$n" -ge 2 ] && echo "server + Owner recovery" || echo "server only: add the Owner's age1pq… key to /etc/cascade/owner-recovery-recipients"))"
