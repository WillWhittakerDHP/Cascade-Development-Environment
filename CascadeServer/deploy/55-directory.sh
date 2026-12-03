#!/usr/bin/env bash
# Persistent declaration index per foundation build: every non-internal constant of the build's own modules and of
# full Mathlib (and its dependencies), with module, kind and package. Rebuilt only when the build id changes.
# Output: $CASCADE_ROOT/shared/directory/<build_id>/{declarations.jsonl,META.json}
. "$(dirname "$0")/lib.sh"; need_root
export ELAN_HOME="$CASCADE_ROOT/shared/elan"
store="$CASCADE_ROOT/shared/foundations"; out_root="$CASCADE_ROOT/shared/directory"
for link in "$store"/*; do
  [ -L "$link" ] || continue
  bid=$(readlink "$link"); ident="$store/$bid/identity.json"
  [ "$(python3 -I -c "import json;print(json.load(open('$ident'))['status'])")" = verified-build ] || continue
  [ -s "$out_root/$bid/declarations.jsonl" ] && { log "$bid indexed"; continue; }
  log "indexing $bid"
  work=$(sudo -u cascade-lean mktemp -d)
  proj="$store/$bid/project"
  # Every module of the build's own libraries (executables' Main/Docs define `main` and are excluded).
  sudo -u cascade-lean python3 -I - "$proj" "$work/Index.lean" <<'EOF'
import sys, os
from pathlib import Path
proj, out = Path(sys.argv[1]), Path(sys.argv[2])
mods = []
lib = proj / ".lake" / "build" / "lib" / "lean"       # exactly what the build compiled
for d, dirs, names in os.walk(lib):
    for n in names:
        if n.endswith(".olean"):
            rel = (Path(d) / n).relative_to(lib).with_suffix("")
            if rel.parts[0] in ("Main", "Docs", "bench"):   # executable roots define `main`
                continue
            mods.append(".".join(rel.parts))
own = sorted(mods)
lines = ["import Mathlib"] + [f"import {m}" for m in own] + ["import Lean", "open Lean Elab Command", "",
  "def kindOf : ConstantInfo → String",
  "  | .thmInfo _ => \"theorem\" | .defnInfo _ => \"def\" | .axiomInfo _ => \"axiom\" | .opaqueInfo _ => \"opaque\"",
  "  | .inductInfo _ => \"inductive\" | .ctorInfo _ => \"constructor\" | .recInfo _ => \"recursor\" | .quotInfo _ => \"quot\"",
  "", "run_cmd do",
  "  let env ← getEnv",
  "  let h ← IO.FS.Handle.mk (System.FilePath.mk (← IO.getEnv \"CASCADE_INDEX_OUT\").get!) IO.FS.Mode.write",
  "  for (n, ci) in env.constants.toList do",
  "    if n.isInternalDetail then continue",
  "    if let some idx := env.getModuleIdxFor? n then",
  "      let m := env.header.moduleNames[idx.toNat]!",
  "      h.putStrLn (Json.mkObj [(\"name\", toJson n.toString), (\"module\", toJson m.toString), (\"kind\", toJson (kindOf ci))]).compress",
  ""]
out.write_text("\n".join(lines))
(out.parent / "own_modules.txt").write_text("\n".join(own))
EOF
  sudo -u cascade-lean env ELAN_HOME="$ELAN_HOME" PATH="$ELAN_HOME/bin:/usr/bin:/bin" HOME="$work" CASCADE_INDEX_OUT="$work/raw.jsonl" \
    bash -c "cd '$proj' && lake env lean '$work/Index.lean'" > "$work/lean.log" 2>&1 || { tail -20 "$work/lean.log"; die "index generation failed for $bid"; }
  sudo -u cascade-lean python3 -I - "$work" "$ident" <<'EOF'
import json, sys, hashlib, time
from pathlib import Path
w = Path(sys.argv[1]); ident = json.load(open(sys.argv[2]))
own = set(Path(w / "own_modules.txt").read_text().split())
rows = []
for line in open(w / "raw.jsonl"):
    d = json.loads(line)
    top = d["module"].split(".")[0]
    d["package"] = ("cascade-" + ident["release"]) if d["module"] in own else \
        {"Mathlib": "mathlib", "Batteries": "batteries", "Aesop": "aesop", "Qq": "Qq", "ProofWidgets": "proofwidgets",
         "Plausible": "plausible", "Lean": "lean", "Init": "lean", "Std": "lean", "Lake": "lean"}.get(top, top)
    rows.append(d)
rows.sort(key=lambda d: (d["package"] != "cascade-" + ident["release"], d["name"]))
with open(w / "declarations.jsonl", "w") as f:
    for d in rows: f.write(json.dumps(d, ensure_ascii=False) + "\n")
by = {}
for d in rows: by[d["package"]] = by.get(d["package"], 0) + 1
meta = {"schema": "CASCADE-DECL-INDEX-1", "build_id": ident["build_id"], "release": ident["release"],
        "lean": ident["lean_version"], "declarations": len(rows), "by_package": by,
        "sha256": hashlib.sha256(open(w / "declarations.jsonl", "rb").read()).hexdigest(),
        "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "scope": "non-internal constants of the build's own library modules and of full Mathlib and dependencies; "
                 "names, modules and kinds only (CascadeLab's `dir` instruments give types, references and citations)"}
json.dump(meta, open(w / "META.json", "w"), indent=1)
print(json.dumps({k: meta[k] for k in ("declarations", "by_package")}))
EOF
  install -d -o cascade-lean -g cascade-lean -m 755 "$out_root/$bid"
  install -o cascade-lean -g cascade-lean -m 444 "$work/declarations.jsonl" "$work/META.json" "$out_root/$bid/"
  rm -rf "$work"
done
