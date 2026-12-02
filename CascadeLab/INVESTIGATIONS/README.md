# Paired investigations and economics (CL-01)

## Design (fixed before any run)

- **Briefs:** three tasks written by a separate agent with no access to the Lab, frozen 2026-12-01
  10:25:30Z and sealed by SHA-256 (`briefs/`, `briefs/SHA256SUMS`). The Lab builder did not read
  the briefs' contents before dispatch (only their one-line index). Acceptance criteria, adverse
  controls and budgets are in each brief and identical for both arms.
- **Protocol:** `PROTOCOL.md` (identical obligations; arm differences limited to Lab access).
- **Lab version under test:** CascadeLab 0.1.0, snapshot frozen 10:35:53Z, before dispatch
  (`../CascadeLab_0.1.0_investigation_snapshot.zip`, SHA-256 `f141ba7f…`); each Lab arm got a private copy.
- **Arms:** six independent agent instances (same underlying model as the builder), dispatched
  together at ~10:36Z on one 2-core machine. No-Lab arms were instructed not to read Lab paths
  (instruction, not an enforced sandbox). Both arms could use N's build, Lean and the recovered corpus.

## Results (all criteria checked by re-reading RESULT.md; all Lean deliverables re-executed — `reexecution/`)

| Task | Arm | Acceptance | Agent tokens¹ | Tool uses¹ | Duration¹ | Task code authored² | Lab code changed | Lean validation obtained (re-executed) |
|---|---|---|---|---|---|---|---|---|
| T1 Book I | no-Lab | all met | 130,957 | 29 | 334 s | 472 lines | – | 1 kernel theorem about meaning (V5 ⇒ no admissible interpretation; propext/choice/Quot.sound) |
| T1 Book I | Lab | all met | 172,993 | 43 | 487 s | ~547 lines | 0 | compiled evaluation only; 3 failed kernel attempts (undocumented: Book I `ask` not kernel-reducible) |
| T2 Book II | no-Lab | all met | 133,769 | 26 | 763 s | ~890 lines (py+Lean) | – | 15 `#guard`s, 2 theorems (propext) |
| T2 Book II | Lab | all met | 161,958 | 45 | 1,408 s | ~698 lines | +41 / ~8 edited | 27 `#guard`s, 3 theorems (propext, Quot.sound), 4 kernel-checked semantic verdicts via Lab |
| T3 transfer | no-Lab | 9/9 met | 123,864 | 38 | 343 s | 877 lines | – | `#guard` evaluation of encoded families (no kernel statement); negative file fails |
| T3 transfer | Lab | all met | 128,458 | 35 | 529 s | ~365 lines | +32 (+23 test) | kernel-checked `q.verdict family.denote` for witness and control (propext/choice/Quot.sound) |

¹ Measured by the agent harness (whole investigation incl. tool outputs as observed by the harness).
² Self-reported line counts from each MEASURE.json (generated Lean included where the arm counted it).

**Agreement:** in all six runs the arm's independent method agreed with N on every compared row
(T1 96/96 both arms; T2 140/140 cells and 972/972 tuple labels; T3 37 and 76 compared items). No
arm found an N defect. Mathematical content: `../docs/MATH_RETURN.md` O-3.

## Economics — honest non-result on savings

| | no-Lab (3 tasks) | Lab (3 tasks) | Lab − no-Lab |
|---|---|---|---|
| agent tokens | 388,590 | 463,409 | **+19.3 %** |
| tool uses | 93 | 123 | +32 % |
| duration | 1,440 s | 2,424 s | +68 % |
| task code authored | ~2,240 lines | ~1,610 lines | **−28 %** |
| kernel-checked results | 1 task (T1) | 2 tasks (T2, T3) | stronger validation in T2/T3, weaker in T1 |

- **No supported positive marginal savings** of tokens or time were measured, so **no break-even
  number is computed** (the commission requires positive savings first). The Lab arms wrote less
  task code and reached kernel-checked validation more often, but spent more tokens and time —
  partly first-use learning, partly Lab patches made during the task (T2 ~10 min; T3 1 patch), partly
  per-ask Lean process overhead (T2: 156 asks × ~3.65 s).
- **Limits:** one run per cell; same model family for all agents (no human baseline; not blinded to
  arm); concurrent runs on 2 shared cores (contention reported as immaterial by five arms, ~1.7×
  per-ask slowdown by T2-Lab); the briefs' tasks are small, which favours writing bespoke code; the
  builder's own construction tokens are not observable (below). Order effects: none between arms
  (parallel), but all six read the same N and recovered corpus.
- **What the evidence does support:** (i) the Lab transfers — investigators found and ran
  instruments from START_HERE/capabilities in a few tool calls (T1-Lab: "about 4"); (ii) it
  improved Lean validation where its kernel bridge applies (relational setting); (iii) its friction
  points were specific and are repaired in 0.1.1 (below), so a steady-state measurement needs a
  second paired round with experienced users — not run here.

## Construction and verification cost (separate from the investigations)

| Item | Measure |
|---|---|
| Builder (main agent) tokens | **not observable** to the builder; not estimated |
| Builder elapsed to first tested candidate | 10:13Z → 10:36Z (23 min; N scratch build 813 s overlapped) |
| Lab 0.1.0 source at freeze | 3,029 lines Python incl. 336 test lines (35 files) |
| Repairs after investigations + critique (0.1.1) | see `../CHANGES.md` (line counts there) |
| Brief author agent | 153,581 tokens, 42 tool uses, 346 s |
| Independent critic agent | 249,611 tokens, 60 tool uses, 960 s |
| Investigators (6) | 851,999 tokens total |
| N scratch build | 2,502 jobs, 813 s, Mathlib from the pinned cache |

## Lab changes the investigations produced (adopted into 0.1.1, with credit and repairs)

- T3-Lab: `history.key_classes_agree(group=…)` and `coarsest_partition` (Moore refinement) + test.
- T2-Lab: relational route trace — adopted **with a validation gate** after the same investigator
  reported an exec "answer" printed for an ill-typed input.
- T1-Lab friction → command line/cwd in every result, explicit transform maps, documented "no kernel
  route for Book I", UTC run directories, `normalize_answer`, `ask` entry for the relational adapter,
  encoding-vs-semantics independence caveat, strict `--lean` self-test.
