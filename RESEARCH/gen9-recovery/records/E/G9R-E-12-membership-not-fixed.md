---
id: G9R-E-12
title: Organization when membership is not fixed (B2-R20, X-12), and the factoring all-or-none rule (B1-R24)
kind: open-question
status: partially-resolved
classification: established-in-N
books: [I, II]
origin: reviewer
origin_date: 2026-11-18
gen9_sources: ["coverage/BOOK_II_MATRIX.md:285-296,449", "coverage/CROSS_BOOK_MAP.md:25,95-96", "work/InferenceCoverageSystem01/review/STAGE1_ANSWER.md:84-91", "coverage/BOOK_I_MATRIX.md:324-330"]
recovery_records: [E-23, E-10, E-48]
n_evidence: [Cascade.Reference.SupplierFamily, Cascade.Reference.semanticAnswerOver, Cascade.Reference.AtomInterval.possibleAnsOver_iff_members, Cascade.Family.restrict, Cascade.Supply.absence_not_negative, Cascade.Supply.completeness_closes, Organization.Laws.adm_eq_inter, Cascade.ConstituencyCorrespondence]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/Correspondences.lean — restrict_all_or_none"]
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Steward and reviewer B-1 independently: every accepted Book II result through R12 assumed `FixedMembership F M` and one identified whole. Which statements survive when membership becomes a family-level qualification (membership mixed across accounts, a whole of uncertain identity, membership revision)? `membership_record_all_or_none` is stated only for fixed membership. A desk check was proposed, never run. Related conjecture (B1-R24, Steward): if a qualification factors through an observation constant on the family, `qualify F q` is `F` or empty; only half existed (`Records.qualify_of_not_discriminates`).

## Present assessment against Version N (2026-12-01)
N never assumes fixed membership as a global hypothesis. "Participation is a relation within each situation, never a restriction of the family" (Book II §1.1). Concretely: structural relations are read through a supplier, and the supplier may vary across the family — `Cascade.Reference.SupplierFamily` (one table, a listed family, or an interval of entries known/possibly holding), with semantics over (supplier, interpretation) pairs (`semanticAnswerOver`, `AtomInterval.possibleAnsOver_iff_members`). An open membership gives an underdetermined answer, not a scoped negative (Book II §3.3); declaration/fact/absence/completeness are separated (`Cascade.Supply.absence_not_negative`, `completeness_closes`). So the *representation* question of B2-R20 is settled in N: mixed membership is an ordinary family.
What N does not contain is the audit Gen 9 wanted — a list of which organizational theorems need membership constant across the family. In N this takes the form: which Book II results are stated for one organization (most of Chapters 1–6: one incidence, one higraph, one correspondence) and which over families (classification laws `Organization.Laws.adm_eq_inter`, alternatives, intervals). The one-organization results apply memberwise; anything that concludes a *family* verdict from them needs the usual ∀-over-members argument and fails for "some particular" conclusions (G9R-E-18).
The all-or-none rule is proved here over N's restriction (kernel-checked): `restrict_all_or_none` — if `obs` is constant on `Γ` then `restrict Γ (p ∘ obs)` is `Γ` or `∅`. Gen 9's membership instance is the case `obs := membership of b in X`. It is elementary and needs no placement.

## Residual question and next discriminator
"A whole of uncertain identity" and "membership revision" are the genuinely open parts. Identity: N's blobs are fixed numbered wholes of a supplier; two suppliers in a family share the numbering by convention, so "the same whole across accounts" is stipulated exactly as bearer identity was in Gen 9 (G9R-E-13). Discriminator: a two-supplier family in which blob 3 has disjoint constituents in the two members; ask whether any N question can tell "one whole with uncertain members" from "two wholes under one number" — expected: none can, which makes the numbering convention a premise to state. Revision: N's widening (`Cascade.Reference.admissibleA_addCandidate`, intervals) covers adding possible members; a Book II statement of which constituency questions survive a supplier widening is a short corollary of `Cascade.Supply.restricting_iff`.
