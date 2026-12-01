# CL-02 paired round: economics, second and final bounded round

Design: `PROTOCOL.md`, fixed before dispatch. Briefs: `briefs/`, by an independent author, sealed at 15:04:16Z;
the digest of `SHA256SUMS` is `aa66e442…`. Lab under test: **CascadeLab 0.2.0 frozen** (`f69ea557…`, 15:17:56Z).
Runtime: identical and warm for both arms. Raw outputs: `raw/*.zip`. Lean re-execution: `reexecution/`.
Numbers: `raw_measures.json`.

## Results (one run per cell; harness-measured tokens, tool uses and duration)

| task | arm | criteria | tokens | tool uses | duration | .py lines | .lean lines | Lean validation (re-executed by the builder) |
|---|---|---|---|---|---|---|---|---|
| P0 practice | Lab | 3/3 | 85,096 | 15 | 100 s | 45 | 0 | not required |
| P0 familiarization | control | 3/3 | 80,676 | 13 | 84 s | 55 | 0 | not required |
| T4 Book I | Lab | 9/9 | 134,601 | 38 | 414 s | 248 | 292 | `T4.lean` exit 0: 41 `#guard` (compiled) + 6 kernel-checked organization theorems; negative control exit 1 |
| T4 Book I | control | 9/9 | 168,401 | 46 | 456 s | 334 | 502 | `T4.lean` exit 0: 44 `#guard` + kernel-checked organization facts **+ a hand-proved, kernel-checked full P1 verdict** (extra); mutant exit 1 |
| T5 Book II | Lab | 8/8 | 156,945 | 32 | 349 s | 245 | 357 | `T5.lean` exit 0: kernel-checked `listing_invariant` instances + extension proof; 30 `#guard`; adverse exit 1 |
| T5 Book II | control | 8/8 | 155,456 | 27 | 333 s | 260 | 316 | `T5.lean` exit 0: kernel-checked `listing_invariant` instances + extras; planted exit 1 |
| T6 transfer | Lab | 9/9 | 180,523 | 44 | 540 s | 727 | 228 | `T6.lean` exit 0 (15 `#guard`); `T6_kernel.lean` kernel-checked underdetermination; neg exit 1; **Q2 witness encoded over N** (extra) |
| T6 transfer | control | 9/9 | 147,578 | 37 | 394 s | 629 | 194 | `T6.lean` exit 0 (guards + kernel-checked underdetermination); neg exit 1; Q2 witness over N skipped (not required) |

- **Re-execution.** I re-ran all 16 Lean files the arms produced. Every positive deliverable exits 0, and every
  negative control or mutant exits 1 (`reexecution/SUMMARY.txt`). `#print axioms` shows `sorryAx` nowhere. Every
  `native_decide` use was labelled compiled by its arm.
- **N afterwards.** N was 374/374 with no unlisted files after the round.
- **Agreement across arms.** The two arms of each task reached the same mathematical results by separate code:
  - T4: 40/40 replies; R1 changes exactly P1, P3, P5, W1 and W2.
  - T5: RC1 is refuted as worded and RC2/RC3 are confirmed; c* = 15.
  - T6: the Q2 strict counts are 0, 0, 0, 1, 3, 8, 17 for n = 0…6; Q3 pays off first at n=2; no record determines
    the jam for n ≤ 6.

## Totals (T4–T6) and comparison with CL-01

| | Lab | control | Lab − control | CL-01 (0.1.0) |
|---|---|---|---|---|
| agent tokens | 472,069 | 471,435 | **+0.1 %** | +19.3 % |
| tool uses | 114 | 110 | +3.6 % | +32 % |
| duration | 1,304 s | 1,183 s | **+10.2 %** | +68 % |
| Python authored | 1,220 lines | 1,223 lines | −0.2 % | −28 % (all code) |
| Lean written | 877 lines | 1,012 lines | −13 % | — |
| kernel-checked results | 3/3 tasks | 3/3 tasks | equal | 2 vs 1 task |
| onboarding (P0, separate) | 85,096 tokens, 100 s | 80,676 tokens, 84 s | +5 % | (not separated) |

- **No positive marginal saving was measured. Break-even is therefore not computed.** The rule requires a positive
  saving first.
- Most of CL-01's overhead is gone: tokens went from +19 % to +0.1 %, and time from +68 % to +10 %. This round had a
  practice task, notes carried forward and a repaired Lab, but the overhead was not replaced by a saving.
- Per task the sign changes: T4 Lab −20 % tokens and −9 % time; T5 about equal; T6 Lab +22 % tokens and +37 % time.
  In T6 the Lab arm did extra validation that the control skipped, encoding the Q2 witness over N. With one run per
  cell, these per-task differences cannot be separated from agent-to-agent variance.

## Why there was no saving: precise friction (from the Lab arms' `LAB_FRICTION.md`)

1. **The brief rules exclude the Lab's oracle as the independent method.** Rule 6 forbids porting N's procedures, and
   the oracle transcribes N's validation and the `member` algorithm (critique M10). In T4 the Lab arm wrote its own
   137-line enumerator anyway and used `book1-diff --rows` only as a secondary check (40/40). That was a reasonable
   choice by an independent brief author. It caps the Lab's Book I benefit at secondary evidence and convenience.
2. **No instrument for the setting.**
   - T5 asked through `askCellScoped` with listing markers. The Lab has no cell-scoped adapter (docket X-6), so the Lab
     arm hand-wrote everything, like the control.
   - T6 used a nondeterministic system. The Lab's `history` handles deterministic partial systems only, so the arm
     again wrote its own two methods.
   - In two of three representative tasks the Lab could contribute little beyond onboarding discipline.
3. **What did help, by the arms' own account:**
   - The capability index stated the Book I kernel boundary, so no Lean runs were wasted on it. In CL-01 this cost
     3 runs.
   - The P0 notes.
   - `book1-diff --rows` produced a 40-row table in one command.
4. **One Lab defect found.** `cascadelab lean` dropped theorems whose names contain a prime (`ext_S_S'`) from its
   parsed axiom map (T5-Lab). It is repaired in 0.2.1 with a test, and each declaration is now classified as
   kernel-checked, compiled or sorry.

**Smallest remedies:**
- Build X-6 or a nondeterministic `history` only when a mathematical commission needs them. The friction does not
  justify building them now.
- Treat the oracle as secondary evidence wherever a brief demands independence from N's procedures. CAPABILITIES
  already says this.
- Do not run a further benchmark campaign.

## Lean process overhead (measured; decides whether batching is warranted)

Three repetitions each, no other jobs running (`batch_overhead.txt`):
- `import Cascade.Ask` alone: 2.12–2.36 s.
- One relational kernel spec: 2.43–2.61 s.
- Ten specs in one file: 3.03–3.45 s. That is about 0.1 s per spec once loaded, **≈ 7.7× faster** than ten separate
  processes.

In this round no arm made more than 7 Lean runs per task, so batching would not have changed these results. CL-01's
T2-Lab arm made 156 asks at about 3.65 s each. That is the workload where docket X-11 (`relational --batch`, one file
with per-spec `LAB` lines and theorems) would pay. It is not built. No persistent Lean service is warranted.

## Costs that are not the investigation

| item | measure |
|---|---|
| brief author | 198,929 tokens, 45 tool uses, 596 s |
| independent critic (CL-02) | 191,871 tokens, 66 tool uses, 644 s |
| investigators (8 runs) | 1,109,276 tokens in total (practice 165,772; measured 943,504) |
| builder (this agent) | **not observable**; not estimated |
| runtime provisioning | separate, see `RUNTIME_REPORT.md`. Both arms were warm, so this round contains none of it |

## Limits

- **One run per cell, same model family throughout.** No human baseline, and the agents were not blinded to their arm.
- **Isolation was by instruction.** The agents share one shell working directory, and six of the eight reported that it
  drifted into other directories. Each of them reported that it read nothing there. It is stated here as a residual risk.
- **A symmetry correction was sent mid-run.** At 15:20:56Z the T4 Lab arm was told it could reuse its P0 code, as the
  control already could. The arm recorded this.
- **Contention.** The pairs ran concurrently on 2 cores and the builder ran no heavy jobs during the rounds. No arm
  reported material contention.
- **The briefs differ from CL-01's,** so per-task numbers are not comparable across rounds. Only the overall pattern is.
