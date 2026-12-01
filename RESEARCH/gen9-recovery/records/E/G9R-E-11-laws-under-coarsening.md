---
id: G9R-E-11
title: Preservation of relations and named laws under coarsening or merging (B2-R30)
kind: open-question
status: partially-resolved
classification: obtainable-from-N
books: [II]
origin: reviewer
origin_date: 2026-11-19
gen9_sources: ["coverage/BOOK_II_MATRIX.md:381-387,458", "commissions/Repeal_Checkpoints_Definitions01/basis/source/book_ii/Relations.lean"]
recovery_records: [E-32]
n_evidence: [Cascade.Relational.push, Cascade.Relational.push_comp_exact_iff, Cascade.Relational.push_comp_eq_of_back, Cascade.Relational.MiddleExchange, Cascade.Relational.Back, Organization.Correspondence.transR_comp_exact_iff, Organization.Laws.adm_eq_inter, Organization.Laws.named_cannot_fix, Organization.Grain.Homog, Organization.Grain.incl_fine_to_coarse]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Reviewer B-8; narrowed by the Governor. Only negative controls existed: `coarsen_breaks_composes` (a `Composes` law fails after `Relation.Map` coarsening), `merge_breaks_functional` (merging relation names breaks `Functional`), `box_level_collapse`. Open: sufficient, ideally exact, conditions under which a named law (`Composes`, `Functional`, `Excludes`, `Converse`) or a relation is preserved by a coarsening or merge. Stated consequence: deciding whether a finer description is "in the declared vocabulary" presupposes an uncharacterized grain relation. Marked unresolved and consequential.

## Present assessment against Version N (2026-12-01)
N answers the question for composition exactly and says nothing law-by-law for the rest.
- `Composes` (a law `R ; S ⊆ T`): pushing along a vertex map `f`, `push f R ; push f S ⊆ push f T` follows whenever `push f R ; push f S ⊆ push f (R ; S)`, and N characterizes that inclusion: `Cascade.Relational.push_comp_exact_iff` (iff middle exchange for the pair), with the back condition sufficient (`push_comp_eq_of_back`). Along a correspondence with seams: `Organization.Correspondence.transR_comp_exact_iff`. So Gen 9's `coarsen_breaks_composes` is a failure of middle exchange, and middle exchange is a sufficient condition for preservation of `Composes`; it is exact for preservation of the *identity* `push(R;S) = push R ; push S`, not shown exact for the weaker law.
- `Converse`: push commutes with converse by symmetry of the definition of `push` (immediate; no N lemma named).
- `Excludes` (disjointness of two relations) and `Functional`: no N statement. A universal fine inclusion goes up under homogeneity (`Organization.Grain.incl_fine_to_coarse`), which covers `Excludes` when both relations are homogeneous along the correspondence; functionality under a merge needs injectivity-type premises and is not in N.
- N's own "laws" (Book II §3.6, `Organization.Laws`) are constraints on classifications of bearers, a different object from Gen 9's laws on relations; `named_cannot_fix` is about unnamed bearers, not coarsening.

## Residual question and next discriminator
Lean targets over `Cascade.Relational.push`: (1) `push f R` functional iff `R` is functional modulo `ker f` on both sides (`∀ a a' b b', f a = f a' → R a b → R a' b' → f b = f b'`) — expected exact; (2) `push f R` and `push f S` disjoint iff no `R`-pair and `S`-pair have `ker f`-equal ends — exact by unfolding; (3) is middle exchange *necessary* for preserving `R ; S ⊆ T` for every `T ⊇ R ; S`? (Take `T := R ; S`: yes — so exactness holds in the "for all T" form.) These three would close B2-R30 for maps; the correspondence versions follow the `transR` pattern.
