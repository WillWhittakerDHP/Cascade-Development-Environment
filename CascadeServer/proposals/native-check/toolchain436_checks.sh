#!/usr/bin/env bash
# 4.36 readiness checks against a server-built Cascade candidate (T-4 and handoff item 2), as cascade-lean, no network:
#   1. the research runner's compiler controls (elab.py controls: valid lint, false proof, sorry, hidden sorry);
#   2. elab.py check of a clean module and of a sorry module (the admission audit must admit one, refuse the other);
#   3. Beam: the 4.36 toolchain's bundled lean-beam-mcp and the shared v0.2.0 build: version and tools/list.
#   sudo bash toolchain436_checks.sh CANDIDATE_RUN_DIR      (a candidate.sh run directory)
set -euo pipefail
R=${1:?candidate run dir}; P=$R/src/NATIVE/LEAN; ROOT=/srv/cascade
sel=$(tr -d '[:space:]' < "$P/lean-toolchain"); TCB=$ROOT/shared/elan/toolchains/$(printf %s "$sel" | sed 's#/#--#; s#:#---#')/bin
O=$R/t436; install -d -o cascade-lean -g cascade-lean "$O" "$O/work/COMMISSIONS/CE-01" "$O/home"
cat > "$O/work/COMMISSIONS/CE-01/Clean436.lean" <<'L'
import Cascade.Public
theorem ce01_clean (n : Nat) : n + 0 = n := rfl
L
cat > "$O/work/COMMISSIONS/CE-01/Sorry436.lean" <<'L'
import Cascade.Public
theorem ce01_sorry : (1 : Nat) = 2 := by sorry
L
cat > "$O/beam.py" <<'PY'
import json, subprocess, sys
def tools(cmd, cwd):
    p = subprocess.Popen(cmd, cwd=cwd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    def send(m): p.stdin.write(json.dumps(m) + "\n"); p.stdin.flush()
    def recv():
        while True:
            line = p.stdout.readline()
            if not line: return None
            try: m = json.loads(line)
            except ValueError: continue
            if "id" in m: return m
    send({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18", "capabilities": {},
          "clientInfo": {"name": "cascade-check", "version": "0"}}})
    init = recv()
    send({"jsonrpc": "2.0", "method": "notifications/initialized"})
    send({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    tl = recv()
    p.kill()
    return {"server": (init or {}).get("result", {}).get("serverInfo"),
            "tools": sorted(t["name"] for t in (tl or {}).get("result", {}).get("tools", [])),
            "args": {t["name"]: sorted((t.get("inputSchema") or {}).get("properties", {})) for t in (tl or {}).get("result", {}).get("tools", [])}}
out = {"bundled_4.36": tools([sys.argv[1]], sys.argv[3]), "shared_v0.2.0": tools([sys.argv[2]], sys.argv[3])}
b, s = out["bundled_4.36"], out["shared_v0.2.0"]
out["only_in_bundled"] = sorted(set(b["tools"]) - set(s["tools"])); out["only_in_shared"] = sorted(set(s["tools"]) - set(b["tools"]))
out["args_differ"] = {n: {"bundled": b["args"][n], "shared": s["args"][n]} for n in set(b["tools"]) & set(s["tools"]) if b["args"][n] != s["args"][n]}
for k in ("bundled_4.36", "shared_v0.2.0"): out[k].pop("args")
print(json.dumps(out, indent=1))
PY
chown -R cascade-lean: "$O"
unit=t436-$(date -u +%H%M%S)
systemd-run --unit="$unit" --wait --pipe --uid=cascade-lean --gid=cascade-lean -p MemoryMax=7G -p PrivateNetwork=yes -p PrivateTmp=yes \
  --setenv=PATH="$TCB:$ROOT/shared/elan/bin:/usr/bin:/bin" --setenv=ELAN_HOME="$ROOT/shared/elan" --setenv=HOME="$O/home" \
  --setenv=LANG=C.UTF-8 --setenv=CASCADE_FOUNDATION="$P" --setenv=CASCADE_WORK="$O/work" --setenv=CASCADE_BUILD_ID="1.0.1-rc.2+lean4.36.0-candidate" \
  --setenv=MATHLIB_NO_CACHE_ON_UPDATE=1 /usr/bin/bash -c "
    echo '== lean'; lean --version
    echo '== controls'; python3 -I -B /opt/cascade/sandbox/elab.py controls
    echo '== check clean'; python3 -I -B /opt/cascade/sandbox/elab.py check COMMISSIONS/CE-01/Clean436.lean
    echo '== check sorry'; python3 -I -B /opt/cascade/sandbox/elab.py check COMMISSIONS/CE-01/Sorry436.lean
    echo '== beam'; python3 -I -B $O/beam.py $TCB/lean-beam-mcp $ROOT/shared/beam/home/.local/bin/lean-beam-mcp $P
  " 2>&1 | tee "$O/result.txt"
