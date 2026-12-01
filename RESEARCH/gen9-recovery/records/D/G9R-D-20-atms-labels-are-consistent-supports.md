---
id: G9R-D-20
title: 'ATMS label members are exactly N supports with an inhabited family (Prop. 6.1)'
kind: recovered-result
status: resolved-by-recovery
classification: obtainable-from-N
books: [I]
origin: Steward
origin_date: 2026-11-15
gen9_sources: ["sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:387-415", "governing/CASCADE_NEXT_GENERATION_STRATEGY.md:363-369"]
recovery_records: [D-36]
n_evidence: [Cascade.Support.IsSupport, Cascade.Support.Excludes, Cascade.Support.fam_anti, Cascade.Support.Excludes.mono, Cascade.Support.conflict_excludes_everything, Cascade.Support.determined_of_support, Cascade.Support.exists_support, Cascade.Support.shrink_isSupport]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/LaterBooks.lean"]
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Book IV outline, prior-art test (paper). For premises (F_k) cutting a family of cases and a yes/no question φ, let
Lab(φ) be the minimal sets E with ⋂_{k∈E} F_k non-empty and contained in φ. Then φ is entailed over every
consistent superset of a member of Lab(φ), and Lab(φ ∧ ψ) is the set of minimal consistent unions E ∪ E′ (de Kleer's
label properties, for semantic entailment). Point of contact with rejoin: replacing two exclusive assumptions B₁, B₂
by their disjunction and pushing labels forward makes a conjunction look supported although {B₁, B₂} is a nogood.
Also noted: a Modelica connection set is the fibre of a bearer map over a shared bearer, and Modelica's
"unconnected flow is zero" is the completeness premise Cascade keeps explicit; bond-graph R versus C relations
differ in "which coordinate is a rate" (the bond-graph source was seen only as a search excerpt).

## Present assessment against Version N (2026-12-01)
Proved over N. Define a label member for the exclusion of an answer set X as: within the catalogue, admitted family
inhabited, excludes X, and minimal among inhabited excluding sets. Then
`Gen9Recovery.LaterBooks.isLabel_iff : IsLabel base prem q X C S ↔ IsSupport base prem q X C S ∧ (fam base prem S).Nonempty`.
The step that makes it work is that a subset of a consistent environment is consistent (`fam_anti`), so minimality
among consistent sets is minimality among all. Entailment over consistent supersets is `Excludes.mono` plus
inhabitation. N already states the ATMS caution: conflicting premises exclude everything
(`conflict_excludes_everything`), and a support explains a determination only with a member (`determined_of_support`).
`Gen9Recovery.LaterBooks.excludes_union_iff` gives exclusion of X ∪ X′ as the conjunction of exclusions; the
"minimal consistent unions" form of the conjunction rule follows from it with `exists_support` in a finite catalogue
and was not machine-checked. N computes a support by one pass (`shrink_isSupport`), not the full label.

N's `PRIOR_ART.md` has no ATMS entry (searched "ATMS", "de Kleer").

## Residual question and next discriminator
(1) Machine-check the conjunction rule for finite catalogues. (2) All supports (the full label) rather than one:
N has no enumeration; the hitting-set duality with essential premises (`essential_iff_forall_support`) is the
natural route. (3) The nogood remark as a statement about the lead's `rejoin` closure: pushing labels through a
disjunction is exact iff the fine environments are closed under rejoin.
