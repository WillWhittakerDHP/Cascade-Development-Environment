# CascadeLab 0.2.1 + CascadeRuntime 1.0.0 — owner assessment (CL-02)

**Returned for adoption, not adopted.** Both are separately versioned and neither is mathematics. Locked N, Books
I–II, the Book III registers and the separate N repair are untouched. Book III is not released.

## What CL-02 established (all of it run in this session)

- **Runtime (separate kit).**
  - Lean 4.35.0 is the *official* release: commit, target and Lake checked, SHA-256 `7289597a…` recorded. Mathlib
    `56a00585…` and every pin are exact.
  - N built from source with it: 2,502 jobs, 0 errors. The diagnostics are line-for-line identical to the closeout's
    source-built toolchain.
  - The bundle is 9 files, each ≤ 398 MB, 1.60 GB in total, with every digest pinned in the lock. From these files
    alone a fresh directory provisions **offline in 146 s** (`unshare -n`, paths with spaces, clean `$HOME`). Lake
    then compiles nothing, and the smoke checks pass: N's CLI, a relational kernel theorem, a negative control, and a
    new Mathlib import outside N's closure.
  - Tested refusals: relocation, a corrupt part, a missing part, wrong version, wrong commit, a failing binary, a wrong
    N source, a stale cache key, a consistent forgery, and a planted `lakefile.lean`. All 24 runtime tests pass (23 rerun on the shipped kit).
- **Lab (0.1.1 → 0.2.1).**
  - M9 is closed: N's own parser is the authority for every N-backed comparison.
  - One-command start: `bin/cascadelab up`.
  - Lean pins are enforced by commit and by Lake identity.
  - An independent critic found 0 blocking, 6 important and 10 minor defects. All are repaired, and each repair has a
    regression test.
  - One more defect was found by an investigator and repaired.
  - 66 tests pass with Lean.
- **F1 = O-1.** It is the same packaging property of N's archive. It was reproduced with controls, and the workaround
  is separated from the canonical repair. The logs show no effect on any CL-01 investigation arm
  (`EVIDENCE/f1/F1_O1_INVESTIGATION.md`).

## Economics (`INVESTIGATIONS/CL02/README.md`)

- **Design:** 3 new tasks spanning Book I, Book II and an unfamiliar transfer, written by an independent author.
  Matched practice. A frozen Lab. The same warm runtime for both arms.
- **Result:** both arms met every criterion. Lab − control on the measured tasks: **tokens +0.1 %, time +10 %**,
  Python −0.2 %, Lean −13 %. Both reached kernel-checked results in 3/3 tasks.
- **Against CL-01** (+19 % tokens, +68 % time): the Lab's overhead is essentially gone, but **no saving was
  measured**, so no break-even is claimed. The friction is precise:
  - The briefs' independence rule makes the Lab's oracle a secondary check only.
  - Two of the three representative tasks (cell-scoped replies, nondeterministic systems) fall outside the
    instruments that exist.
- **Runtime benefit is separate and measured.** A bundled cold start takes ~2.5 min. The closeout took 85+ min to
  build Lean from source.

## Recommendation

**Adopt CascadeRuntime 1.0.0, with the transport qualification below.** It removes the repeated provisioning cost
that motivated this commission. It never substitutes a mismatching artifact.

**Adopt CascadeLab 0.2.1 as the standing toolkit, with qualification.**
- What it is good for: correctness discipline (parse authority, classified failures, the kernel bridge for relational
  questions, the bank workflow).
- What it is not, on the evidence: a demonstrated saving of agent effort.
- Further adapters (X-6, X-11, X-12) belong in mathematical commissions that need them. No further benchmark campaign
  and no further dedicated development pass are recommended.

## Qualifications carried forward

- **Transport.** Bundles were produced and verified here. Whether a future session can *upload and consume* them was
  not testable from inside this one. The documented chat limit is 500 MB per file and 20 files per chat; projects are
  30 MB per file. If release assets and the Mathlib cache are reachable, `--network` works without uploads (measured:
  ~2.6 min plus an N compile).
- **Cached ≠ fresh.** A cached N restore does not re-run N's proofs. Use `provision --fresh` or `verify --replay`.
- **Lab smoke ≠ N closeout.** Nothing here closes N's qualified closeout.
- **Carried to the separate N repair:** C1–C5, D1 and F1, unchanged. O-2 (Book I certification) stays a mathematical
  opportunity.
- **Bank.** No live draw was made. 23 known uses and 80 exclusions. D1/D2, D3 and the Mac ledger are unresolved, so
  every draw is exploratory.
- **Independence.** The investigators and the critic are the same model family on the same machine, and isolation was
  by instruction. The builder's own tokens are not observable.
