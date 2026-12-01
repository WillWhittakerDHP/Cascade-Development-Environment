# CL-03 deployment acceptance — 2026-12-01 (branch acceptance/2026-12-01-2)

Repo commit at start: 62cca74d46dea7c72a3807119e44b4db8dd1b321

## Readiness
- Seconds from session start to ready: **163 s** (`provision-session.sh` self-reported; `time` real 2m44s; 168 s wall measured from my first command). Of this: runtime fetch 72 s, runtime provision 21.6 s, directory index build the remainder.
- SETUP_STATUS at session start: **NOT the cached setup** — `fetch: unavailable, provision: unattempted, directory: unattempted, secs: 0`. Session check said to run provision-session.sh; the final check reads "provision-session (in-session; not the cached environment setup)".
- Verification kind: cached (N oleans accepted by Lake trace check; N proofs NOT kernel-rechecked in this run; `cascade` exe from the pinned n-build artifact).
- Lean: 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc (x86_64-unknown-linux-gnu, Release). Mathlib pin 56a005855ea17e0b0958f73ec801ae140b0a1679.
- N build key: b599a8bacccffdd454ea34c8cc960a74ac23d491ff33377bd058aecbcea9d695 (short b599a8bacccffdd4).
- Directory: 22284 declarations, 286 modules, 4397 citations; index_md_check_agrees true; trace disagreements 0.

## Exit codes
| Step | Exit |
|---|---|
| 1 `session-check.sh` (pre-provision) | 0 |
| 2 `provision-session.sh` | 0 (runtime provision exit 0) |
| 3 `ask book1_small.json` | 0 (polar answers "yes"/determined seen in tail) |
| 3 `relational relational_implication.json --kernel` | 0 (kernel_checked; axioms propext, Classical.choice, Quot.sound; validation agree) |
| 3 `dir show Organization.Correspondence.cback_graph_iff --source-lines 3` | 0 |
| 3 `verify-n` | 0 (ok, 374 checked, no bad/missing/unlisted) |
| 3 `cascade-runtime status` | 0 |
| 4 clean `fetch-runtime.sh --minimal` | 0 |
| 4 corrupt-artifact `--from-dir` (closure.tar.gz +1 byte) | **1** (expected 1; `BAD closure`, refused) |
| 5 `bank init-synthetic` | 0 |
| 5 `bank export` | 0 |
| 5 `bank validate-snapshot` | 0 (problems: []) |

## Notes
- Existing remote branch acceptance/2026-12-01-1 found, hence -2.
- No tracked files modified (other than adding this report); no case-bank material touched (synthetic ledger only, in /tmp/acc).
- Output of steps 3 was viewed via `tail`; exit codes are those of the commands themselves.
