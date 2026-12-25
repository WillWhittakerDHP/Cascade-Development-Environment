#!/usr/bin/env bash
# Everything generated from the corpus: the job that keeps it current, its timer, and a first run now.
#   shared/corpus/            the served edition: families and index, the searched population (sbin/cascade-corpus-refresh)
#   shared/loogle/corpus/     Loogle's index of the same corpus, read by search_theorems(match="loogle")
# The timer looks every ten minutes for a new corpus head, foundation build, tool or setting, and does nothing when
# there is none; a run rebuilds only what changed. This step does not wait for it: a deploy is never held up, and
# until a new edition is complete the last one keeps serving, marked not current. Progress and the first error of a
# failed run are in lab_status (`structural_index.corpus`), in `cascade-corpus-refresh --status` and, as a failed
# unit, in the alerts. Settings: config/corpus.json, and config/loogle.json for the Loogle index.
. "$(dirname "$0")/lib.sh"; need_root
install -m 755 "$SERVER_DIR/sbin/cascade-corpus-refresh" /usr/local/sbin/cascade-corpus-refresh
install -d -m 755 -o root -g root "$CASCADE_ROOT/shared/corpus"
install -d -m 755 -o cascade-lean -g cascade-lean "$CASCADE_ROOT/shared/loogle" "$CASCADE_ROOT/shared/loogle/corpus"
install -m 644 "$DEPLOY_DIR/files/cascade-corpus-pinned.service" "$DEPLOY_DIR/files/cascade-corpus-refresh.service" "$DEPLOY_DIR/files/cascade-corpus-refresh.timer" \
  /etc/systemd/system/
systemctl daemon-reload
systemctl enable --now cascade-corpus-refresh.timer >/dev/null
systemctl start --no-block cascade-corpus-refresh.service
log "corpus refresh started in the background; served now: $(readlink "$CASCADE_ROOT/shared/corpus/current" 2>/dev/null || echo none)"
