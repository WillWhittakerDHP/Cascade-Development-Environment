---
id: G9R-A-16
title: Questions with overlapping alternatives: cover form, name-one versus exhaustive readings
kind: recovered-result
status: resolved-in-N
classification: established-in-N
books: [I, II]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["series/MathTest/MathTest08/lean/MT08_Reference.lean:899-960", "series/MathTest/MathTest08/workers/B/ACCOUNT_B.md:51-56,100-106"]
recovery_records: [H05, J03]
n_evidence: [Inquiry.Resolution.Issue, Inquiry.Resolution.IsIssue, Inquiry.Resolution.partition_iff_overlapClosed, Inquiry.Resolution.mentionSome_not_partition, Inquiry.which_not_partition, Inquiry.which_not_overlapClosed, Cascade.Answer.WhichCorrect, Cascade.Observation.resolves_iff_outcomes]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Steward worker (MathTest08), from inquisitive semantics. An issue is a nonempty downward-closed set of states; alternatives are maximal states. `determines_iff_resolves`: a record determines `q` on `F` iff every record-fibre settles the issue of `q`. `overlap_not_partition`: an issue with two distinct alternatives sharing a case is the issue of no function `q`. `states_eq_ofCover` / `ofCover_mem_iff_entailed`: every issue is the cover issue of its own states and is resolved exactly when some member of a family of yes/no questions is entailed. Reading distinction: "name a source" when two sources may both contribute has an *exhaustive* reading (an ordinary question with answer type `Bool × Bool`) and a *name-one* reading that needs the cover form; evidence can resolve the second and not the first. A question's origin: induced by content, supplied for a purpose, or carried by an interpretation index (forgetting the index turns a partition question into a cover issue). Declared the one genuine difference in form found among the rivals.

## Present assessment against Version N (2026-12-01)
N adopted this. `Inquiry.Resolution.Issue` represents a question by its resolving states; over a finite set of situations partition issues are exactly the overlap-union-closed ones (`partition_iff_overlapClosed`), which is a characterization where Gen 9 had the obstruction only; mention-some and `which` questions are not partitions (`mentionSome_not_partition`, `Inquiry.which_not_partition`, `which_not_overlapClosed`); `which` is answered per declared description (`Cascade.Answer.WhichCorrect`), which is Gen 9's exhaustive reading generalized.
Small residue: Gen 9's `ofCover_mem_iff_entailed` (an issue is resolved iff some member of a covering family of yes/no questions is entailed) and the name-one reading as something evidence can *resolve* have no named N theorem; N's `which` reply reports each verdict and leaves "is some description determined yes?" to the reader. The remark that forgetting an interpretation index turns a partition question into a cover issue is not in N.

## Residual question and next discriminator
Optional Lean target: for `I : Inquiry.Resolution.Issue W` with `IsIssue I`, a state `s` resolves `I` iff some `t ∈ I` has "membership in `t`" determined true on `s`; corollary for `which`: the mention-some reading is resolved on `Γ` iff some declared description has verdict determined *yes*. Low cost, closes the residue.
