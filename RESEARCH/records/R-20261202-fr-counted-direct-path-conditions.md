+++
id = "R-20261202-fr-counted-direct-path-conditions"
kind = "obligation"
status = "open"
targets = ["Book I", "execution"]
sources = ["Foundation Register v6, Book I final stabilization return 2026-11-24 (archive sha256 f2354e6a…49ef7; REGISTER/FOUNDATION_REGISTER.json 4ed84d11…6a87, .md 8a287f48…6b22), obligations QP-5, SR-5, R3, PUB-1, PUB-4, PUB-6, PUB-7, OP-2, OP-7, OP-6.b, SUM-2, R9, R9-E; the 47 entries are identical in the Book II Phase A preparation copy (archive 2619add8…71a3)", "Version N (archive 023f045e…5e91, native manifest 554151c1…), declarations as cited; checked in CL-05: `Combined.Public.runT_answered`, `Combined.Public.publicT_work_le`, `Combined.Public.runCore_wordRange`", "CL-05 migration, PR #6, aba3ab3de51e8530b5d931f64f941f01a23e64be, RESEARCH/records/R-20261202-fr-counted-direct-path-conditions.md (historical and source-qualified recovery evidence; provisional research results are not adopted)"]
aliases = ["FR:QP-5", "FR:SR-5", "FR:R3", "FR:PUB-1", "FR:PUB-4", "FR:PUB-6", "FR:PUB-7", "FR:OP-2", "FR:OP-7", "FR:OP-6.b", "FR:SUM-2", "FR:R9", "FR:R9-E"]
related = ["R-20261202-n-live-x3-end-end-counted-cost", "R-20261202-n-obl-cost"]
+++
# Conditions of use of the counted bound on the direct path (`runT` / `publicT`)

The stabilization register's cost entries, reconciled with Version N (where `Combined.Public` is unchanged in
substance). The counted whole-run bound on the direct link path is real, and it holds **only** under these conditions.
Any efficiency claim that cites it must state them.
- **Relative to annotations, not machine cost** (QP-5, SR-5, OP-7). Answered runs have work ≤ C ≤ B, and every run costs
  ≤ max B (prefix bound). That is a theorem about assigned work in model P. Wall-clock time, allocation and reference
  counting are outside it; an instrumented semantics that derives each per-primitive charge is open (OP-7).
- **Reused annotations are not exhaustively re-audited** (R3, PUB-1). Model-P-derived counts cover organization
  admission and the combined cone. Other stages carry annotations, nine undercharges of which were found and topped up.
- **Word-size assumption** (PUB-4). Size parameters are plain `Nat` sums assumed to fit in a word (total input size
  < 2⁶²). Identifiers are only compared. This is stated, not checked.
- **Uncounted branches** (PUB-6, PUB-7, OP-2). The general core is reached only through the separate entry `generalT`,
  which is sound and uncounted, and is bounded by no allowance. The class-refusal fallback is not polynomial. The formula
  path's grounding and ordering have no work model.
- **The 62-variable mask limit** (OP-6.b). Answered runs have fewer than 62 unsettled variables or test no mask
  (`runCore_wordRange`). Bitmap masks would lift the limit.
- **Unmeasured fields and summary construction** (R9, R9-E, SUM-2). The corrected per-run record schema marks depth,
  shared descendants, ungatings, retained gate atoms and distinct gates *unmeasured* until a counted emitter exists;
  they must never be written as 0. Summary construction is not counted.

Standing in Version N: checked in CL-05 against N's source; it is a limitation of the stated route, not a correctness obligation, and binds only a claim that relies on that route. Live umbrella: N obligation COST; live residual X3.

Recovery evidence: [CL-05 reconciliation at aba3ab3](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/blob/aba3ab3de51e8530b5d931f64f941f01a23e64be/RESEARCH/records/R-20261202-fr-counted-direct-path-conditions.md). Historical source scope and residuals are retained.
