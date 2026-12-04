# Selecting the Book III foundation

> **Historical setup (December 2–3, 2026).** Since the foundation-selection repair, N-r2 is the adopted foundation in [VERSIONS.json](../../VERSIONS.json) and every ordinary path — session setup, CascadeLab, the research runner and CI — selects it without the steps below; see the [environment guide](../../GUIDANCE/ENVIRONMENT.md). This page records the route used for earlier B3 checks; `research-lean.py --historical B3-A01-patched-runtime` reproduces it. Its commands are unchanged.

Use the [N-r2 lock](FOUNDATION_LOCK.md). A prepared Book III source may import the November 30 assembly for historical reproduction. New research imports the Book III foundation identified here.

The default session and original-N verification still select original N. The research path below explicitly selects locked N-r2 for downstream Book III proofs. The manual setup remains available for reproducing the repairer's tested selection or working from an earlier checkout.

## Check Book III research proofs

From the repository root, check the research Lean changed since the commission's starting commit. For B3-A03:

```sh
python3 -I -B scripts/research-lean.py check --base e0ef129380630292ab5f72163cc8bba8048bc5bc
```

Use the base assigned to your investigation when it differs. `plan --base` with the same commit previews the selected files without provisioning. Changed tracked files and new untracked research Lean are included, together with relevant local dependencies and affected importers. On a branch that contains a particular existing module, `check --file COMMISSIONS/B3-A02/attribution/Designation.lean` selects it directly; repeat `--file` for more modules.

For current Book III research, the runner selects the exact N-r2 commission pin in `VERSIONS.json`. It verifies and reuses a matching isolated foundation or provisions it with the pinned runtime and repair patch below. It respects `CASCADE_HOME`, `CASCADE_RUNTIME_HOME` and `CASCADE_BUNDLE`; sourcing `env.sh` is optional. Use `--full` when a proof needs Mathlib imports outside the minimal closure. Historical preparation/evidence/repair files are excluded from automatic selection and reported; a deliberate historical check needs an explicit foundation. Consult `--help` for options.

This path checks the selected research proofs against N-r2; it does not turn original-N integration checks into evidence for those proofs, re-adopt the foundation, or claim fresh verification of the entire native library. Keep the reported file and source scope with the result. A run selecting no research Lean reports a skip without preparing a runtime; it is not a proof check.

## Manual source and runtime setup

The following commands reuse the verified Lean and Mathlib resources and apply the repairer's tested source selection in a separate working directory. A prebuilt r2 installation from the repair session is also suitable: verify it with its r2 runtime, check its build key and run the downstream import below.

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

## Build or reuse, then continue the investigation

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

Put new work on a research branch outside the extracted native tree. Use the verified project to elaborate downstream files or as the path dependency for a downstream Lake project. Use generic Lab instruments for discovery and the restricted ledger for real draws. For a source-bound claim, use the r2 source and proof directly, or a tool/index verified against the r2 manifest. Original-N tool outputs retain their original provenance. Return to the particular commission supplied in the launch prompt; the [repository front door](../../README.md) routes to the shared resources.
