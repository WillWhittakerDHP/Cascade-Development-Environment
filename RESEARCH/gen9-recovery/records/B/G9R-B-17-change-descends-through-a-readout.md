---
id: G9R-B-17
title: A change descends through a readout iff the readout resolves its own post-change value
kind: recovered-result
status: resolved-by-recovery
classification: obtainable-from-N
books: [I, III]
origin: reviewer
origin_date: 2026-11-18
gen9_sources: ["work/1March04/lean_candidate/CascadeGen9/Books/I/Determination.lean:283-285", "work/1March04/STEWARD_ACCOUNT.md:55,68"]
recovery_records: [B-19]
n_evidence: [Cascade.Observation.Resolves, Cascade.Observation.resolves_iff_factor, Cascade.Agreement.respects_iff_descends, Cascade.Sufficiency.image_update_iff]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/FiniteSupport.lean", "RESEARCH/gen9-recovery/lean/Gen9Recovery/RepeatedChanges.lean"]
depends_on: []
importance: low
---
## Historical observation (Gen 9)
Reviewer-supplied proof inserted by the Steward (the earlier version's commuting premise "restated its conclusion"): for `F : σ → Prop`, `T : σ → σ`, `obs : σ → β`, `[Nonempty β]`:
`(∃ T' : β → β, ∀ s, F s → obs (T s) = T' (obs s)) ↔ ∀ c : β, DeterminesOn F obs (fun s => obs (T s) = c)`.
Companions: `change_not_descends_without_commute`; `same_visible_effect_different_change`. Compiled, never separately re-reviewed.

## Present assessment against Version N (2026-12-01)
N has the global form (`Cascade.Agreement.respects_iff_descends`: an operation on all situations respects agreement iff it descends to the joint view) and the evidence form (`Cascade.Sufficiency.image_update_iff`). The family-relative form of Gen 9 is one line from N: it is `resolves_iff_factor` at the question `obs ∘ T` (kernel-checked: `Gen9Recovery.EvalB2.change_descends_iff`). Gen 9's right-hand side (one yes/no question per value `c`) is the same statement cut into indicator questions. The lead's `RepeatedChanges.lean` covers sequences of changes.

## Residual question and next discriminator
None for Books I–II. For a state book: note that `T` here need not preserve the family (`T '' Γ ⊆ Γ` is not assumed), so the descended `T'` is defined on `obs '' Γ` only and iteration needs invariance of the family — the hypothesis the four-state cycle of `RepeatedChanges.lean` isolates.
