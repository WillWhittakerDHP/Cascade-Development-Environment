---
id: G9R-A-17
title: Diagnoses as minimal hitting sets of conflicts; file update with shared indices
kind: opportunity
status: open
classification: conservative-extension
books: [I]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["series/MathTest/MathTest08/workers/B/ACCOUNT_B.md:43-65", "series/MathTest/MathTest08/lean/MT08_Reference.lean:1204-1209"]
recovery_records: [H07]
n_evidence: [Cascade.Support.IsSupport, Cascade.Support.Excludes, Cascade.Support.exists_support, Cascade.Support.essential_iff_forall_support, Cascade.Support.Relevant, Cascade.Support.Alternatives.alternatives, Cascade.Support.shrink_isSupport, Cascade.Reference.strictA_conflict_forbids_coref, Cascade.coref_merge_conflict]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Steward worker (MathTest08). Diagnosis (after Reiter): cases are models of a system description with a record `ab` of abnormal components. For an arbitrary set `M` of admissible abnormality sets, the minimal members of `M` are exactly the minimal hitting sets of the conflict sets, where `K` is a conflict when no admissible set avoids `K` (`diagnosis_iff_minimal_hitting`; a semantic proof with no finiteness assumption). Prediction is entailment; a measurement is a restriction and is not monotone on diagnoses (new diagnoses are bounded by supersets of old ones; needs finitely many components). The component list and the system description are premises not derivable from observation content. Only one direction of Reiter's Prop. 3.1 was done.
Files (after Heim): truth is non-inconsistency, update is restriction; incompatible evidence at one index makes the file false while the same evidence at two indices leaves it true: "whether two observations share an index is a premise with consequences, not bookkeeping" (worker's words).

## Present assessment against Version N (2026-12-01)
N's supports are the conflict side of this duality: a support is a minimal premise set that excludes a set of answers; every excluding subset of a finite catalogue contains one; essential = in every support; relevant = in some (`Cascade.Support.IsSupport`, `exists_support`, `essential_iff_forall_support`, `Relevant`); the deletion filter finds one (`shrink_isSupport`), and N notes that listing every support is a different, harder problem. N has no hitting-set theorem: nothing says that the minimal sets of premises whose *withdrawal* restores a possibility are the minimal hitting sets of the supports. That is the missing half, and Gen 9's proof is semantic and short. With N's supports in place the statement costs one definition.
This matters for N's own reply contract (Book I §15.5): for a premise that is not warranted the report says "what removing it alone does"; with alternative supports removing one premise does nothing (`Support.Alternatives.alternatives`), and the informative object is a minimal hitting set.
The file observation is in N as a consequence of strict reports: conflicting strict reports through co-referring descriptions leave nothing admissible, through distinct ones they are consistent (`strictA_conflict_forbids_coref`, `coref_merge_conflict`). Nothing further is owed there.

## Residual question and next discriminator
Lean target over `Cascade.Support`: for a finite catalogue `C` that excludes `X`, define a *repair* as `D ⊆ C` with `¬ Excludes (C \ D) X`; prove minimal repairs = minimal hitting sets of `{S | IsSupport … S}`. Hypotheses to check: finiteness of `C` (N's `Infinite.no_support` shows it is needed for the support side). Then decide whether the scope report should name a minimal repair when no single added premise is essential.
