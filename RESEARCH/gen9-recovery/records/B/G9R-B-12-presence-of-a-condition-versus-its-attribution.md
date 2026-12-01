---
id: G9R-B-12
title: Presence of a condition versus its attribution to a candidate
kind: open-question
status: partially-resolved
classification: established-in-N
books: [I]
origin: reviewer
origin_date: 2026-11-19
gen9_sources: ["work/BookI_Full_Checkpoint03/checkpoint/CP-B1-03_candidate.md:64,143", "work/BookI_Full_Checkpoint03/inspection/CP03Rival.lean", "work/BookI_Full_Checkpoint03/STEWARD_ACCOUNT.md:48-51,105"]
recovery_records: [B-31, B-30]
n_evidence: [Cascade.Policy, Cascade.reportHolds, Cascade.Reference.admissibleA_record_inert, Cascade.Reference.reportHolds_strict_imp_ifDenotes, Cascade.Reference.reportHolds_ifDenotes_not_strict, Cascade.Reference.strictA_forces_denotation, Cascade.Reference.CorefOpen.coref_certain_bearer_open, Cascade.Supply.Frame, Cascade.Supply.record_fam, Cascade.Answer.Status]
recovery_lean: []
depends_on: [G9R-B-05]
importance: high
---
## Historical observation (Gen 9)
CP03 reviewer objection, verified in Lean and adopted by the Steward: in Gen 9's Book I, `EachWitness` at the subject projection is equivalent to "inhabited ∧ Covered", so "condition present, bearer unresolved" is formally only "every admitted possibility assigns some listed candidate". "The occurrence `o` and its content are indices of the setting; presence is a premise." Hence the Owner's candidate definition of a witness as a description of a *real* physical condition, "not weakened to hypothetical existence", "cannot be stated distinctly … without a presence predicate or a provenance grade". Proposed smallest test: a world-relative presence predicate beside `subject`, separating a case where no condition is established from one where it is reported. Marked "unresolved and consequential" and "the first mathematical prerequisite" for the never-issued definition-construction commission.

## Present assessment against Version N (2026-12-01)
N's reference layer contains the separation Gen 9 lacked, by a different route: the condition is not an index of the setting but an *attribution* — a report by a source about whatever a description denotes — and how much it asserts is the source's policy.
* "Reported, nothing established": policy `record` — imposes nothing (`admissibleA_record_inert`; at family level `Cascade.Supply.record_fam`).
* "Present if there is a bearer": `ifDenotes`.
* "Present, and borne by something": `strict` (`strictA_forces_denotation`), strictly stronger (`reportHolds_ifDenotes_not_strict`).
* "Present, bearer unresolved": a strict report on a description with several candidates — the opening example of Book I (§1.2: "does the supply line leak?" determined *yes*; "is the supply line pipe A?" underdetermined), and `coref_certain_bearer_open`.
* Provenance grade: `Cascade.Answer.Status` (recorded / justified / convention / hypothetical / untagged) with scope reports — the grade is supplied, never established, which matches the CP03 finding that it cannot be derived.
So the reviewer's "smallest test" passes in N: the three policies give three different fields for one report (Book I §3.2 example).
This is my reading of how N meets the reviewer's requirement. Whether it meets the *Owner's* intention for "a real physical condition, not weakened to hypothetical existence" is not something I can settle: in N, as in Gen 9, nothing warrants that a strict report is true of a building (Book I §16.2). The Owner's candidate definitions themselves are evaluated under E.

## Residual question and next discriminator
(1) A condition present whose bearer is none of the listed candidates: not an admissible situation in N (strict forces a listed denotation) — this is G9R-B-05. (2) A condition with *no* bearer at all (e.g. "it is damp in here"): N attributes only to what descriptions denote; a bearerless condition has to be modelled by a description of a place or by a constraint. Whether that is adequate is a modelling question to test on cases. (3) The condition's own identity: Gen 9's CP03 noted a boundary choice can reclassify the *condition* (loss versus delivered quantity), not only its bearer; N's attributes are fixed Boolean attribute names, so the reclassification is a change of vocabulary (an expansion, Book I §4.4) and its conservativity premise would have to be proved case by case. No N theorem addresses it directly.
