# CL-03 deployment acceptance — 2026-12-01 (acceptance/2026-12-01-1)

Repo commit: 61f32142aab7964e9bf90196b7fc848099407072. No tracked files modified; no case-bank material touched.

## Readiness
- Session start (SETUP_STATUS `at`): 21:29:36Z. Ready (provision finished): 21:33:29Z → **≈233 s** session start to ready.
- `scripts/provision-session.sh`: wall **202–203 s** (`time` real 3m22.9s); runtime fetch 95 s, runtime provision 31.7 s. Exit 0.
- **SETUP_STATUS did NOT show a cached setup**: `fetch: unavailable, provision: unattempted, directory: unattempted, secs: 0`. The startup setup did not run, so the full `provision-session.sh` was needed. (The file was not updated by the later manual provision; the provision's own status JSON reported `ready: true`, verification kind "cached: N oleans restored… NOT re-checked by the kernel".)
- Lean: 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc (x86_64-unknown-linux-gnu).
- N build key: b599a8bacccffdd4 (full `n_cache_key_expected`: b599a8bacccffdd454ea34c8cc960a74ac23d491ff33377bd058aecbcea9d695). Mathlib pin 56a005855ea17e0b0958f73ec801ae140b0a1679.
- Directory index: N-554151c131ae7bf8 (22284 declarations, 286 modules, 0 declmap/trace disagreements).

## Exit codes
| Step | Command | Exit |
|---|---|---|
| 1 | `cat SETUP_STATUS.json` | 0 |
| 1 | `scripts/session-check.sh` (before and after provision) | 0 |
| 2 | `scripts/provision-session.sh` | 0 |
| 3 | `ask book1_small.json` | 0 (answers e.g. `yes`/determined) |
| 3 | `relational relational_implication.json --kernel` | 0 (kernel_checked; axioms propext, Classical.choice, Quot.sound) |
| 3 | `dir show Organization.Correspondence.cback_graph_iff --source-lines 3` | 0 |
| 3 | `verify-n` | 0 (374 checked, no bad/missing/unlisted) |
| 3 | `cascade-runtime status --project …/N/NATIVE/LEAN` | 0 |
| 4 | `fetch-runtime.sh --minimal /tmp/acc/b` (clean fetch) | 0 |
| 4 | `fetch-runtime.sh --from-dir /tmp/acc/b --minimal /tmp/acc/c` after appending `x` to closure.tar.gz | **1** (expected 1; `BAD closure`, size 269590107) |
| 5 | `bank init-synthetic /tmp/acc/syn` | 0 |
| 5 | `bank export /tmp/acc/syn /tmp/acc/s.json` | 0 |
| 5 | `bank validate-snapshot /tmp/acc/s.json` | 0 (SYNTHETIC ledger, notice present) |

## Notes
- Only deviation: SETUP_STATUS shows the startup setup as unattempted/unavailable rather than cached.
- Exit codes were captured per command (not through a pipe's last stage).
