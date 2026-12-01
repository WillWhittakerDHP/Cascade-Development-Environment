---
id: G9R-A-08
title: Transport of sameness and open identity across grain; alternative-dependent maps
kind: recovered-result
status: partially-resolved
classification: obtainable-from-N
books: [I, II]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["commissions/MathTest06/basis/returns/MathTest05/STEWARD_ACCOUNT.md:7-16,34,69-72", "series/MathTest/MathTest05/MathTest05.lean:74-212", "commissions/MathTest07/basis/returns/MathTest06/STEWARD_ACCOUNT.md:49-62,238", "series/MathTest/MathTest06/MathTest06.lean:297-372"]
recovery_records: [D02, D03, J03]
n_evidence: [Cascade.Answer.Field.comp, Cascade.Answer.Field.determined_iff, Cascade.Sufficiency.SuffOn, Cascade.fsem_constituency, Organization.Correspondence.transR_eq_iff_shareM, Organization.Correspondence.Seam.seam_relates]
recovery_lean: []
depends_on: [G9R-A-05, G9R-A-07]
importance: medium
---
## Historical observation (Gen 9)
MathTest05. Status is monotone in the question: if `φ → ψ` on `F` then entailed `φ` gives entailed `ψ`, excluded `ψ` gives excluded `φ`, mixed `ψ` gives mixed or excluded `φ`. For subjects `s₁, s₂ : W → X` and a fixed `π : X → Y`: fine sameness entailed ⇒ coarse sameness entailed; coarse excluded ⇒ fine excluded; fine sameness entailed and coarse identity open ⇒ fine identity open. Counter-witnesses: coarsening can close an open identity; coarse sameness entailed with fine excluded. The question `π s₁ = π s₂` is not of the form `κ ∘ q`.
MathTest06. For `π` varying with the alternative: `Stable F π s := ∀ w w′ ∈ F, s w = s w′ → π w (s w) = π w′ (s w′)`; then the downward transport of open identity holds. With record-specific maps, upward transport needs an agreement premise that restates the conclusion, so its content is an independent warrant. Counterexamples: one known body with its role open across alternatives; a witnessed role swap. A continuity convention (identity carried by one component or by another) flips "same assembly" with all physical facts fixed.
Explicitly open: "sharp necessary conditions for grain transport with varying maps".

## Present assessment against Version N (2026-12-01)
N's field is an image, so monotonicity in the question is immediate from `Cascade.Answer.Field.determined_iff`; N has no named lemma for implication between two yes/no questions (the trace law `Field.comp` covers only `κ ∘ q`, as Gen 9 noted for its own Book I). The fixed-map table is obtainable in a few lines each. N has no grain map on bearers in the reference layer: bearers are bare tokens and coarse "sameness" is expressed as constituency of one blob, preserved along `Cascade.ConstituencyCorrespondence` (`Cascade.fsem_constituency`). N's related general statement is "transport of identity is overlap" for correspondences (`Organization.Correspondence.transR_eq_iff_shareM`, `Seam.seam_relates`).
The alternative-dependent case is where N is thin: a family "may let the supplier vary" (Book I §3.3), but no N theorem relates co-reference verdicts across suppliers that vary with the interpretation. Gen 9's `Stable` condition and its counterexamples are the only results on that.

## Residual question and next discriminator
1. Small Lean target over N: `Cascade.Answer.Field` lemmas `determined_true_of_imp`, and the fixed-map table for `corefA` followed by "constituents of one blob".
2. Open (carried from Gen 9): necessary conditions for transporting open identity downward when the grain map depends on the alternative. `Stable` is sufficient. Candidate discriminator: is `Stable` equivalent to "the coarse subject is `SuffOn`-sufficient for the fine subject's fibre structure"? Untested.
3. The convention example belongs with G9R-A-07: which convention a record uses is evidence about the record.
