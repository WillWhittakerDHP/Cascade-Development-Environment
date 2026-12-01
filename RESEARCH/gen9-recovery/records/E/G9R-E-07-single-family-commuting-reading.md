---
id: G9R-E-07
title: Single-family criterion for a commuting source reading (two orders of qualification versus correspondence)
kind: recovered-result
status: resolved-by-recovery
classification: obtainable-from-N
books: [I, II]
origin: reviewer
origin_date: 2026-11-19
gen9_sources: ["coverage/BOOK_I_MATRIX.md:390", "coverage/checkpoints/CP-B1-02_CP-B2-02_joint.md:111", "commissions/Repeal_Checkpoints_Definitions01/basis/source/Orders.lean:138-316"]
recovery_records: [E-16, E-15, B-29, E-48]
n_evidence: [Organization.Grain.coarsen, Organization.Correspondence.allT, Organization.Correspondence.coarsen_allT_gc, Organization.Grain.Homog, Cascade.Family.restrict]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/Correspondences.lean (copy: RESEARCH/gen9-recovery/lean/Gen9Recovery/Correspondences.lean) — orders_eq_iff, exists_source_reading_iff, allT_is_reading_of_exists, uniform_not_necessary"]
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
`Orders` (Steward, 1March08): `img R F t := ∃ s, F s ∧ R s t`; `orderA R F q := img R (qualify F q)`; `orderB R F q' := qualify (img R F) q'`; `orders_eq_iff` (equal iff forward sound and survivor covered); `exists_dReading_iff` — a *uniformly* commuting source reading of `q'` exists iff `∀ s t t', R s t → R s t' → (q' t ↔ q' t')`. Reviewer I-1/I-2 (CP02): what a case application needs is commutation at one fixed family; characterize `∃ q, orderA R F q = orderB R F q'`. The matrix says a probe `Stage2Probe.exists_dReading_fixed_iff` stated and checked it and `constancy_not_necessary` showed the uniform criterion is not necessary; **that Lean is not in the folder**. Proposed as "a short Lean check" (CP02 §12 item 8), never issued. The phase-1 recoverer reconstructed a criterion on paper.

## Present assessment against Version N (2026-12-01)
N has no theorem about the two orders, but has both transports: `Organization.Grain.coarsen` (existential; equals Gen 9 `img` up to argument order) and `Organization.Correspondence.allT` (universal), adjoint by `coarsen_allT_gc`. Over these I proved (one Lean run, kernel-checked, axioms ⊆ {propext, Quot.sound}, no sorry):
- `orders_eq_iff` — Gen 9's theorem restated over `coarsen`.
- `exists_source_reading_iff`: `(∃ q, orderA R F q = orderB R F q') ↔ ∀ b, (∃ a, R a b ∧ F a) → q' b → ∃ a, R a b ∧ F a ∧ allT R q' a`. In words: every surviving target has a source in the family all of whose partners satisfy `q'`.
- `allT_is_reading_of_exists`: when any commuting reading exists, the universal transport `allT R q'` is one (the largest forward-sound record).
- `uniform_not_necessary`: on `Bool`, `R s t := s = false ∨ t = true`, `F = {true}`, `q' t := t = true` — a reading exists though `q'` is not constant on the partners of the excluded source `false`.
This confirms the recoverer's paper reconstruction and replaces the lost probe.

## Residual question and next discriminator
The "relative-uniform form (I-2)" stays unchecked: for a *class* 𝔉 of families (e.g. all subfamilies of a domain `D`, as in N's `Cascade.Sufficiency` fibre-uniformity), when does one `q` commute for every `F ∈ 𝔉`? Conjecture: for 𝔉 = all subsets of `D`, iff `∀ s ∈ D, ∀ t t', R s t → R s t' → (q' t ↔ q' t')` (the uniform criterion relativized to `D`); the dual question for target readings should come out as N's "recognizing evidence" theorem `Cascade.Sufficiency.recognizes_iff_factor` when `R` is the graph of a view. Placement: the statement uses only relations and predicates, so by N's own layering it belongs with `Cascade.Relational`, not in `Organization`.
