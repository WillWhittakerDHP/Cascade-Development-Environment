---
id: G9R-B-06
title: The bears-on relation — how a record constrains bearers other than its subject through laws
kind: open-question
status: partially-resolved
classification: obtainable-from-N
books: [I]
origin: Steward
origin_date: 2026-11-18
gen9_sources: ["work/1March01/STEWARD_ACCOUNT.md:20-27,94-123,169-172", "commissions/1March04/BOOK_I_INVENTORY.md:22", "work/1March04/deliverables/BOOK_I_CANDIDATE.md:87-89", "work/1March01/lean_proposed/common/CascadeGen9/Books/I/Attribution.lean"]
recovery_records: [B-09, B-08]
n_evidence: [Cascade.Reference.AdmissibleA, Cascade.Reference.strictA_conflict_forbids_coref, Cascade.Reference.admissibleA_appendLaws_iff, Cascade.Supply.Frame.Matters, Cascade.Supply.report_matters_iff, Cascade.Supply.accepting_matters_iff, Cascade.Support.IsSupport, Cascade.Support.Relevant, Cascade.Support.Essential, Cascade.Support.recorded_iff_support, Cascade.Answer.suppliedCatalogue, Cascade.Answer.Field.determined_iff]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Steward's first formulation (1March01 r1) claimed a conclusion about a named bearer is warranted *exactly when* the observation is attributed to it. A reviewer defeated it on evaluation material (case IDs [case id withheld], [case id withheld]): a constraint along a series path `reading ≤ offer ≤ setting` entails a fact about a bearer's setting although the reading cannot be attributed to that bearer (`transfer_without_attribution`); and two series elements both closed in some world (overdetermination), where a single-subject model picks arbitrarily. Distinction named by the Steward: what an observation is *about* (at most one subject per possibility) versus the bearers it *bears on* through laws. Nearest question, in the Steward's words: "Characterize the bears-on relation: how an observation constrains the states of several bearers through stated laws (bounds, minima, series paths), with attribution as the special case where the law reads only the subject. A first target: transfer to `b` is entailed exactly when every member satisfies the indicated condition of `b`." Only sufficiency was ever proved (`bears_on_without_attribution`, `bears_on_needs_coverage`, `rival_gives_mixed_not_contrary`); "coverage is not claimed necessary".

## Present assessment against Version N (2026-12-01)
N never makes the failed claim: a report constrains whatever its description denotes, constraints restrict the whole family, and any question about any description is answered over that family. The Steward's "first target" is, in N, the definition of a determined field (`Cascade.Answer.Field.determined_iff`) and carries no content.
The substantive relation is definable in N without new primitives, in two strengths, and both have theorems:
* *report r bears on question q* := `Cascade.Supply.Frame.Matters` — accepting versus rejecting r changes q's field (`report_matters_iff`, `accepting_matters_iff`);
* within a catalogue of constraints and reports (`Cascade.Answer.suppliedCatalogue`), *r bears on the exclusion of X* := r is `Cascade.Support.Relevant` (lies in some support); it is indispensable when `Essential`. Attribution is the special case where a support consists of the report alone and the question reads the report's own description. The series-path example is a support {report, constraint, constraint}; the overdetermination example is `Cascade.Support.Alternatives.alternatives` (two supports, neither premise essential).
`Cascade.Reference.strictA_conflict_forbids_coref` is a stated instance in N of a report bearing on a description other than its own.
So the general characterization Gen 9 lacked is obtainable from Book I §9.1 and §9.4 by specialization. What N cannot express are the law shapes in the Gen 9 examples: bounds, minima and series inequalities need quantities (N: attribute values are Booleans; Book I §16.3).

## Residual question and next discriminator
(1) State and prove over N: for a strict report r about description d and a polar question q that reads only description d' ≠ d, r `Matters` to q only if some constraint or a shared candidate links d and d' (a locality/independence theorem; N's `Cascade.Reference.fsemA_local` and product locality suggest the form: if the admissible family is a product over the two descriptions' coordinates, r does not matter to q). This would be the exact "no bearing without a law" statement. Not in N as such. (2) Bounds/minima/series laws: later quantity layer (see G9R-B-16). (3) Gen 9's non-circularity requirement (`restrict_to_attribution`: restricting by the attribution itself only restates it) is N's "restating observation" (`Cascade.Observation.restates_iff_coarsest`) at the level of premises; a premise-level analogue ("a support consisting of the conclusion") is not stated in N and would be a useful audit lemma for scope reports.
