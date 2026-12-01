---
id: G9R-C-17
title: N's convention "an atom about a non-denoting name is false" is the totalisation Gen 9 proved faithful only when denotation holds throughout the family
kind: amendment-proposal
status: open
classification: possible-deficiency-in-N
books: [I, II]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March07/lean_candidate_changed/CascadeGen9/Books/I/Applicability.lean:128-194,328-363", "work/2March07/STEWARD_ACCOUNT.md:150-167,186-210"]
recovery_records: [C-31, C-33]
n_evidence: [Cascade.Language.not_sat_rel_of_none, Cascade.Language.Question.answer_inapplicable_iff, Organization.CellGen.Spec.unlisted_holds_nowhere, Organization.CellGen.CellScope, Form.LeafClaimCases.Idle.absent_no_inapplicable, Form.LeafClaim.presupposing_inapplicable_iff, Inquiry.Resolution.inapplicable_vs_no]
recovery_lean: []
depends_on: [G9R-C-16]
importance: medium
---
## Historical observation (Gen 9)
`totNo app φ := app ∧ φ` codes "does not apply" as "no". `totNo_faithful_iff`: for a family `G`, the entailed/excluded
verdicts of `totNo app φ` agree with the partial-question verdicts for every φ **iff** `∀ s ∈ G, app s`.
`appEntailed_totNo_mixed`: if the partial answer is entailed and some account is inapplicable, the totalised question
is mixed. `noneApplicable_dummy_decides`: if no account is applicable, `totNo` is excluded and `totYes` is entailed —
a determined verdict manufactured from nothing. `totalized_transport_spurious`: totalising before transport lets the
transfer theorem carry the manufactured verdict to the other side. The organizational controls
(`membership_inapplicable_vs_false`, `overlap_inapplicable_vs_false`) showed that link and membership encodings totalise
silently.

## Present assessment against Version N (2026-12-01)
This is a proposal for Owner adjudication, not a repair, and I hold it with moderate confidence.

N has two layers. At the **question** layer it is careful: a polar question carries a presupposition and answers
*inapplicable* where it fails (`Cascade.Language.Question.answer_inapplicable_iff`); Book I §2.2 warns against coding
that as *no*. At the **formula** layer it totalises: `Cascade.Language.not_sat_rel_of_none` — a non-denoting term makes
an atom false ("no fact is manufactured from a name", Book I §11.1). That is `totNo` with `app :=` "every term
denotes". Negation then turns it into `totYes`: `¬ R(c)` is *true* when `c` denotes nothing.

By the Gen 9 theorem, a body containing such an atom gives the partial-question verdict only if denotation holds in
every admissible interpretation, or if the asker has put denotation into the presupposition. N does not require the
second and does not report the first, except in one place: for organizations generated from a classification the
listing marker (`Organization.CellGen.CellScope`, `unlisted_holds_nowhere`) says exactly "this negative is about the
listing". Book II §3.3 states that an input whose organization is not generated "receives the plain reply". N's own
leaf-claim layer shows the authors met the issue and handled it locally
(`Form.LeafClaimCases.Idle.absent_no_inapplicable`: the bare claim answers *no*, its standard question *inapplicable*).

So the possible deficiency is narrow and specific: **outside generated classifications, a determined *no* (or a
determined *yes* to a negated atom) over a family in which a constant fails to denote in some member is a totalised
verdict, and nothing in the reply says so.** I have not constructed an N input exhibiting a misleading reply through
`Cascade.ask`; the reference language may always supply the presupposition for reference questions (Book I §3), in
which case the exposure is confined to the general language of Chapter 11 and to hand-written bodies. That check is the
discriminator and I did not run it.

What this is not: it is not a claim that `not_sat_rel_of_none` is wrong. A two-valued satisfaction relation has to
choose, and N's choice is the standard negative free logic one. The claim is that the *reply* can lose the distinction
N's own Book I §2.2 insists on.

## Residual question and next discriminator
(1) Discriminator: build the smallest general-language input with a constant denoting in one admissible interpretation
and not in another, ask `¬ R(c)` with trivial presupposition, and read the verdict. If it is *underdetermined {yes, no}*
or *determined yes*, compare with the same question under the presupposition "c denotes": Gen 9 predicts
*underdetermined {no, inapplicable}*-style reports that differ.
(2) If confirmed, two conservative options for adjudication: (a) a standing "standard question" construction for the
general language that adds denotation of every constant in the body to the presupposition, as `Form.LeafClaim.PQ.std`
does for leaf claims; (b) a marker, analogous to `CellScope`, naming the constants whose denotation is not determined
over the family.
(3) Lean target either way: the N form of `totNo_faithful_iff` (G9R-C-16, residual 1).
