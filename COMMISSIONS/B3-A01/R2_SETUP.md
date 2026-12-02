# Selecting the Book III foundation

Use the [N-r2 lock](FOUNDATION_LOCK.md). A prepared Book III source may import the November 30 assembly for historical reproduction. New research imports the Book III foundation identified here.

The 1.0.0 tools' default session and CI still select original N. For this commission, the following commands reuse the verified Lean and Mathlib resources and apply the repairer's tested source selection in a separate working directory. A prebuilt r2 installation from the repair session is also suitable: verify it with its r2 runtime, check its build key and run the downstream import below.

## Prepare source and runtime

In a Bash shell at the repository root, run the following together. Keep the printed directory for the duration of the investigation.

```bash
set -euo pipefail
repo=$(pwd -P)
. "$repo/scripts/env.sh"
mkdir -p "$CASCADE_HOME"
b3_work=$(mktemp -d "$CASCADE_HOME/b3-a01-r2.XXXXXX")
echo "$b3_work"
archive="$repo/sources/N-r2-candidate/Cascade_Books_I_II_Version_N_Repair_Candidate_r2_2026-12-02.zip"
echo "4af9ec4a88af1b456d7c8780567b2c86bfcac7ac2cdcf71c7f304e43083d5ec4  $archive" | sha256sum -c -
unzip -q "$archive" -d "$b3_work/source"
(
  cd "$b3_work/source"
  echo '3d348586edf5eb4eb9b4612e385a5260d4c61c40475501bdc74a31bd137239a8  NATIVE_MANIFEST.sha256' | sha256sum -c -
  cd NATIVE
  sha256sum -c --quiet ../NATIVE_MANIFEST.sha256
)
repair_commit=1487703e509dd1acffe533448e7d486028aa15e1
git archive "$repair_commit" CascadeRuntime | tar -x -C "$b3_work"
git show "$repair_commit:COMMISSIONS/B3-A01/repair/tools/RUNTIME_LOCK_scratch_candidate.diff" |
  patch --batch --fuzz=0 "$b3_work/CascadeRuntime/RUNTIME_LOCK.json"
runtime="$b3_work/CascadeRuntime/bin/cascade-runtime"
project="$b3_work/source/NATIVE/LEAN"
```

## Build or reuse, then continue into state

For a fresh session, use an available 1.0.0 minimal bundle or fetch it once. The reviewed runtime binding checks the package pins and builds the r2 modules under their own key. For an investigation needing Mathlib imports beyond the minimal closure, fetch the full bundle and omit `--minimal` from provisioning.

```bash
bundle=${CASCADE_BUNDLE:-"$CASCADE_HOME/bundle-b3-a01"}
if [ -z "${CASCADE_BUNDLE:-}" ] && [ ! -f "$bundle/BUNDLE.json" ]; then
  "$repo/scripts/fetch-runtime.sh" --minimal "$bundle"
fi
"$runtime" --bundle "$bundle" provision --minimal --project "$project"
```

Run the following checks for either a fresh or a reused build. For reuse, set `repo`, `runtime`, and `project` to the checkout, the r2 runtime executable and the r2 `NATIVE/LEAN` directory. If a bundle download was interrupted, run `scripts/fetch-runtime.sh --minimal "$bundle"` again.

```bash
"$runtime" verify --project "$project"
r2_bin=$("$runtime" status --project "$project" | python3 -c '
import json, sys
s = json.load(sys.stdin)
key = "0100a243e0214a15e1591280e1b01fbb808584aa33212ffb53b0edb3c2629dea"
if s["n_cache_key_expected"] != key or s["n_cache_stamp"]["key"] != key:
    sys.exit("Book III build key differs from the lock")
print(s["lean"]["bin"])')
(cd "$project" && env -u LEAN_PATH PATH="$r2_bin:$PATH" lake env lean "$repo/COMMISSIONS/B3-A01/repair/probes/B3Smoke.lean")
```

Put new work on a research branch outside the extracted native tree. Use the verified project to elaborate downstream files or as the path dependency for a downstream Lake project. Use generic Lab instruments for discovery and the restricted ledger for real draws. For a source-bound claim, use the r2 source and proof directly, or a tool/index verified against the r2 manifest. Original-N tool outputs retain their original provenance. Continue with [the state question](STATE.md) in the same session.
