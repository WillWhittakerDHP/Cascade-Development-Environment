+++
id = "R-20261202-b3-pa-e03-correction-act-changes"
kind = "obligation"
status = "open"
targets = ["Book III"]
sources = ["Book III pre-Phase-A OPPORTUNITIES_AND_OBLIGATIONS.md (sha256 7cfe5b1c…100a; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PA-E03", "B3-A10 Phase A return, branch research/b3-a10-histories-work from base a55503a78af2507dab09d974972ab513afb0ce70, COMMISSIONS/B3-A10/histories (provisional, on N-r2; pinned in the return PR)"]
aliases = ["BookIII:PA-E03"]
requires = ["R-20261202-b3-pa-e01-acts-inquiry-their-classes", "R-20261202-b3-pa-e08-answers-recoverability-which-partition"]
+++
# Correction: what the act changes (Book III PA-E03)

**Original row:** Book III register `PA-E03` · Correction: what the act changes. **Standing in the source:** open. **Depends on:** PA-E01, PA-E08.

**Question.** When an entry is corrected, what did the correction change (the content of the observation, the policy connecting it to cases), and under what conditions does reinterpreting the entry preserve, widen, narrow or replace the previous answer field?

**Remaining obligation.** (a) A correction as a pair (target entry, replacement content) with an as-of semantics: before the correction the old content constrains; after it the new content constrains the same valid interval. (b) The four outcomes as a classification by the relation between the old and new compatible sets: preserved when equal on the live family; narrowed or widened by inclusion; replaced otherwise; with the Book I act class of each. (c) A correction is not a withdrawal followed by an independent new report: state what is lost if it is modelled that way (the link to the same observation occasion). (d) Order inside one record cut has a consumer in the inherited units; same-cut order is not modelled there. Targets other than content are PA-E04 and PA-E05.

**Discriminator.** An entry asserting a direct reading of condition P during an interval in which a different condition C already has independent support is corrected to 'a reading of an indicator of C'. After the correction no evidence of P may remain from this entry, the support for C is unchanged, and the answer about P as of before the correction stays recoverable.

**Source IDs (as given).** Whole-condition questions: RC; Child residual: G59, G08

Evidence: the source's 'Evidence and scope' list for this row (Lean anchors, generality labels, reported results) is not copied; read it in the original identified above. Not a new result.

## B3-A10 return, December 2, 2026 (provisional, on N-r2)

Correction keeps an entry's identity and changes its content; what happens to entries resting on it is a declared policy. Keeping a stale inference makes correction differ from withdraw-then-admit (`Correct.correction_not_withdraw_admit`); re-deriving the inference collapses the difference on the same example (critic's `RevisionProbe.rederive_eq_withdraw_admit`, AGM's Levi identity); reference against snapshot copies changes the answer (`Correct.reference_vs_snapshot`) ([Revision.lean](../../COMMISSIONS/B3-A10/histories/Revision.lean)). Bitemporal token-wise correction keeps unrelated settled answers ([Bitemporal.lean](../../COMMISSIONS/B3-A10/histories/Bitemporal.lean)). Open: the preserve/widen/narrow/replace classification per policy, and reinterpretation (policy change with fixed content). See the [return account](../../COMMISSIONS/B3-A10/histories/README.md) and its [critique](../../COMMISSIONS/B3-A10/histories/CRITIC.md). Nothing is adopted.
