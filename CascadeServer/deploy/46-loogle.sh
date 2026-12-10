#!/usr/bin/env bash
# Loogle (CE-17 L1): stage the pinned Loogle binary for pattern search over Mathlib. Stages the binary only; no index
# is built here (step 47, held) and no query is served until config/loogle.json enables it.
#   shared/loogle/<commit12>-<toolchain>/bin/loogle   self-contained executable, read-only, owned by cascade-lean
#   shared/loogle/current.json                         the staged binary the sandbox's `loogle` profile runs
# Upstream pins Lean v4.30.0-rc1; config/loogle.json records the one adaptation (lean-toolchain -> v4.36.0) and its
# evidence. Building takes ~2 min and ~2.2 GB; it is deferred, not run, while research jobs are running.
. "$(dirname "$0")/lib.sh"; need_root
CFG="$SERVER_DIR/config/loogle.json"
read -r URL COMMIT SEL < <(python3 -I -c 'import json,sys; c=json.load(open(sys.argv[1])); print(c["upstream"], c["commit"], c["toolchain"])' "$CFG")
[[ "$COMMIT" =~ ^[0-9a-f]{40}$ ]] || die "config/loogle.json: commit must be a full SHA"
E="$CASCADE_ROOT/shared/elan"; TC="$E/toolchains/$(echo "$SEL" | sed 's#/#--#; s#:#---#')"
[ -x "$TC/bin/lake" ] || die "toolchain $SEL is not installed (step 40)"
ver=${SEL##*:}; L="$CASCADE_ROOT/shared/loogle"; dest="$L/${COMMIT:0:12}-lean${ver#v}"
install -d -o cascade-lean -g cascade-lean -m 755 "$L" "$L/index"

if [ ! -x "$dest/bin/loogle" ] || [ -n "${CASCADE_FORCE:-}" ]; then
  research=$(python3 -I -c 'import json,sys
try: d=json.load(open(sys.argv[1]))
except Exception: print(0); sys.exit()
print(sum(1 for j in d.get("jobs",[]) if j.get("class")=="research"))' "$CASCADE_ROOT/state/gateway/jobs-active.json")
  if [ "$research" != 0 ]; then
    log "WARNING Loogle build deferred: $research research job(s) running or queued; re-run step 46 in a quiet window"
    exit 0
  fi
  src="$L/src-${COMMIT:0:12}"; rm -rf "$src"; install -d -o cascade-lean -g cascade-lean "$src"
  as_lean() { sudo -u cascade-lean env HOME="$src" ELAN_HOME="$E" PATH="$TC/bin:/usr/bin:/bin" "$@"; }
  as_lean git clone -q "$URL" "$src/loogle"
  as_lean git -C "$src/loogle" checkout -q --detach "$COMMIT"
  [ "$(as_lean git -C "$src/loogle" rev-parse HEAD)" = "$COMMIT" ] || die "Loogle checkout is not $COMMIT"
  echo "$SEL" | as_lean tee "$src/loogle/lean-toolchain" >/dev/null
  log "building Loogle ${COMMIT:0:12} with $SEL"
  t0=$(date +%s)
  (cd "$src/loogle" && as_lean nice -n 10 ionice -c3 lake build loogle 2>&1 | tail -3)
  secs=$(( $(date +%s) - t0 ))
  tmp="$dest.tmp"; rm -rf "$tmp"; install -d "$tmp/bin"
  install -m 755 "$src/loogle/.lake/build/bin/loogle" "$tmp/bin/loogle"
  python3 -I - "$tmp/build.json" "$COMMIT" "$SEL" "$secs" <<'PY'
import json, sys, time
json.dump({"schema": "CASCADE-LOOGLE-BUILD-1", "commit": sys.argv[2], "toolchain": sys.argv[3],
           "build_secs": int(sys.argv[4]), "built_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())},
          open(sys.argv[1], "w"), indent=1)
PY
  chown -R cascade-lean:cascade-lean "$tmp"; rm -rf "$dest"; mv "$tmp" "$dest"; rm -rf "$src"
fi

# Probe: one name query over Lean core (Init), no index. Cheap (~3 s, <2 GB): it shows the binary runs on this host's
# toolchain. A Mathlib or Cascade query needs the Mathlib index (step 47).
t0=$(date +%s%N)
probe=$(sudo -u cascade-lean env LEAN_PATH="$TC/lib/lean" HOME=/tmp nice -n 10 \
        "$dest/bin/loogle" --module Init --index-mode none --json --max-results 1 'Nat.add_comm' 2>&1 | tail -1)
ms=$(( ($(date +%s%N) - t0) / 1000000 ))
python3 -I - "$L/current.json" "$dest" "$SEL" "$COMMIT" "$ms" "$probe" <<'PY'
import json, sys, time, os
path, dest, sel, commit, ms, probe = sys.argv[1:7]
try:
    out = json.loads(probe)
    ok = any(h.get("name") == "Nat.add_comm" for h in out.get("hits", []))
except ValueError:
    ok = False
b = json.load(open(os.path.join(dest, "build.json")))
rec = {"schema": "CASCADE-LOOGLE-CURRENT-1", "bin": os.path.join(dest, "bin/loogle"), "commit": commit, "toolchain": sel,
       "build_secs": b.get("build_secs"), "built_at": b.get("built_at"),
       "probe": {"query": "Nat.add_comm", "module": "Init", "ok": ok, "ms": int(ms), "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
                 "output": probe[:300]}}
tmp = path + ".tmp"; json.dump(rec, open(tmp, "w"), indent=1); os.chmod(tmp, 0o644); os.replace(tmp, path)
print("probe", "ok" if ok else "FAILED", ms, "ms")
PY
chmod -R a+rX,go-w "$L"
python3 -I -c 'import json,sys; c=json.load(open(sys.argv[1])); sys.exit(0 if c["probe"]["ok"] else 1)' "$L/current.json" \
  || die "Loogle probe failed: $(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["probe"]["output"])' "$L/current.json")"
log "Loogle ${COMMIT:0:12} ($SEL) staged at $dest; pattern search is $(python3 -I -c 'import json,sys; print("ENABLED" if json.load(open(sys.argv[1]))["pattern_search"] else "disabled")' "$CFG") in config/loogle.json"
