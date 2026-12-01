# CL-02 paired round — protocol (fixed before dispatch, 2026-12-01 ~15:20Z)

- Briefs: written by an independent author agent with no access to the Lab. They were frozen at 15:04:16Z and
  sealed by SHA-256 (`briefs/SHA256SUMS`, digest of that file `aa66e442…5185`). Tasks: P0 (practice, counted
  separately), T4 (Book I), T5 (Book II) and T6 (unfamiliar state/history transfer, synthetic; settles no Book III
  question). They are new and share nothing with CL-01's T1–T3. The builder read only the README index before dispatch.
- Lab under test: CascadeLab 0.2.0, frozen at 15:17:56Z (`CascadeLab_0.2.0_frozen.zip`, SHA-256 `f69ea557…4833`) after
  the CL-02 critic repairs. Each Lab arm got a private unzip.
- Runtime: identical and warm for both arms. Both use the same provisioned toolchain (`/home/claude/rthome`, official
  Lean 4.35.0) and the same built N (`/home/claude/rt/work/N`, 374/374 + no unlisted files, read-only). Neither arm
  provisions anything, so the runtime's benefit is measured separately (RUNTIME_REPORT) and is not counted here.
- Historical resources: CL-01's recovered corpus is not supplied in CL-02, to either arm. That differs from CL-01,
  where both arms had it.
- Practice: P0 is run once per arm, Lab practice and control familiarization, as a concurrent pair. Each practice
  agent ends by writing NOTES.md (≤ 60 lines, for its future self). Each measured task agent is a fresh agent that
  receives its own arm's NOTES.md. This is the "experienced use" design: the experience transfers as notes, not as
  context. It is identical in form for both arms.
- Measured tasks: T4, T5 and T6, each as a concurrent pair (Lab arm + control arm) on the 2-core machine. Rounds are
  sequential. The builder runs no CPU-heavy work during a round. Contention is therefore matched within a pair and
  reported.
- Isolation: by instruction, not enforced; the agents run as the same user. Control arms must not read, list, search
  or execute any CascadeLab path, the critic, the runtime kit, the bundles, other arms, the earlier round's outputs or
  the brief author's probes. Lab arms have the same restrictions, except for their own Lab copy.
- Measures: harness-reported agent tokens, tool uses and duration (from the dispatcher); the agent's own MEASURE.json
  (lines authored or repaired, Lean runs, errors, coverage); acceptance verified by the builder re-reading RESULT.md;
  every Lean deliverable re-executed by the builder.
- Equal validation obligations: the minimum in each brief. Extra validation is reported separately.
