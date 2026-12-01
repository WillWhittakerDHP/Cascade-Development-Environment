---
id: G9R-C-16
title: Partial questions across a correspondence; totalisation; absent, unnamed and negative
kind: recovered-result
status: partially-resolved
classification: obtainable-from-N
books: [I, II]
origin: Governor
origin_date: 2026-11-19
gen9_sources: ["commissions/2March07/COMMISSION.md:17-25", "work/2March07/lean_candidate_changed/CascadeGen9/Books/I/Applicability.lean:122-194,221-283,318-363,400-412,425-550", "work/2March07/lean_candidate_changed/CascadeGen9/Books/II/Applicable.lean:227-232,296-370,495-627", "work/2March07/STEWARD_ACCOUNT.md:9-34,146-167,186-210,235-262", "commissions/2March08/authority/2M07_GOVERNOR_ASSESSMENT.md:7", "work/2March09/STEWARD_ACCOUNT.md:21,227"]
recovery_records: [C-30, C-31, C-33]
n_evidence: [Cascade.Ans, Cascade.Answer.Field, Cascade.Language.Question.answer_inapplicable_iff, Inquiry.Resolution.inapplicable_vs_no, Cascade.Standin.presenceInap_iff, Cascade.Standin.interval_needs_independence, Organization.Language.addWhole_homEquiv, Organization.Language.EmptyWhole.added_whole_seen, Organization.CellGen.CellScope, Organization.CellGen.Spec.unlisted_holds_nowhere, Organization.CellGen.Spec.cellScope_unclassifiedAlong, Organization.CellGen.Spec.listing_changes_atom, Organization.Grain.co_not_lift, Form.LeafClaimCases.Idle.absent_no_inapplicable]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/Transfer.lean (scratch; `polar`, `polar_agree`, `report_of_related`)"]
depends_on: [G9R-C-13, G9R-C-17]
importance: high
---
## Historical observation (Gen 9)
**Transport (Governor question, 2March07).** A partial question is a pair (app, φ). On a family `G`:
`NoneApplicable`, `AppEntailed`, `AppExcluded`, `AppMixed` are the statuses of φ on `G ⊓ app`.
`report_of_related`: with both coverages, agreement of applicability on related pairs, and agreement of φ on related
pairs where applicable, all the statuses transfer both ways. `partialReadable_iff`: readable iff applicability and the
applicable answer are both cofibre-constant. Control `partial_presence`: drop applicability agreement and the reports
differ. The 2March09 draw did not exercise the premises (no drawn case had two partner descriptions with two-sided
coverage): "populated-untested".

**Totalisation.** `totNo app φ := app ∧ φ`, `totYes app φ := app → φ`. `totNo_faithful_iff`: the totalised verdicts agree
with the partial ones for every φ *iff* the question applies in every account. `appEntailed_totNo_mixed`;
`noneApplicable_dummy_decides` (none applicable ⇒ `totNo` excluded, `totYes` entailed);
`totalized_transport_spurious` (totalise first and the transfer theorem carries a manufactured verdict). Supported in
all five 2March09 cases examined for it.

**Unnamed is not absent** (reviewer F1). `NamedAt`, `AdmissibleFor`, `admissible_none_of_unnamed`,
`unnamed_blocks_transport`. Common versus per-account witnesses. **`separate_commute_joint_fails`**: a record and an
applicability condition each commute exactly with the correspondence on the full family, yet the family that is both
recorded and applicable is empty at the source and inhabited at the target.

**Organizational controls.** `mediator_inapplicable_vs_false` (a mediator absent in one account and present-isolated in
another, identical links); `whole_mediates_no_common_member`; `presence_not_membership` (a whole absent and a whole
present-and-empty have identical incidence); `membership_aggregates`. A first version derived presence from membership
and made the question a tautology. Presence remained a stipulated predicate.

## Present assessment against Version N (2026-12-01)
N's answer type already has the third value. A polar question is ⟨presupposition, body⟩ with answers *yes*, *no*,
*inapplicable* (`Cascade.Ans`, Book I §2.2), and the field is defined for any answer type. So:

- **`report_of_related` is not a new theorem over N.** Gen 9's two agreement premises are exactly agreement of the
  three-valued answers on related pairs (`polar_agree` in the scratch file), and the conclusion is
  `Field Γ (polar app body) = Field Δ (polar app' body')`, an instance of `field_eq_of_related` (G9R-C-13). Checked.
- **Totalisation is N's stated warning.** "Coding presupposition failure as *false* would merge a determined
  *inapplicable* with a determined *no*" (Book I §2.2); `Inquiry.Resolution.inapplicable_vs_no`;
  `Form.LeafClaimCases.Idle.absent_no_inapplicable`. N does not have the Gen 9 *iff* (`totNo_faithful_iff`), which says
  exactly when the coding is harmless.
- **Absent versus present-and-unrelated.** `Cascade.Standin.presenceInap_iff`: a route question whose endpoint is
  absent answers *inapplicable*, never *no*. That is `mediator_inapplicable_vs_false`, with an executable procedure.
- **Absent versus empty.** `Organization.Language.addWhole_homEquiv` with `EmptyWhole.added_whole_seen`: an added empty
  whole is invisible to every positive existential question and visible to extensionality. Gen 9's
  `presence_not_membership` is the first half. In N presence is the interpretation's domain, kept apart from extents
  (Book I §11.1), so it is not a stipulated extra predicate.
- **Unnamed versus not-in-the-class.** `Organization.CellGen.CellScope` with `unlisted_holds_nowhere`,
  `cellScope_unclassifiedAlong`, `listing_changes_atom`. N's distinctions are finer than Gen 9's (unlisted; listed and
  unclassified along a perspective; listed and classified elsewhere) but exist only for organizations generated from a
  classification.

What remains Gen 9's alone: `separate_commute_joint_fails`; the common/per-account witness lemmas in the family
setting; `admissible_none_of_unnamed` for a correspondence.

## Residual question and next discriminator
(1) Lean target over N: for `q : M → Cascade.Ans` and its Boolean coding `q̂` (inapplicable ↦ no),
`(∀ body, verdict of q̂ agrees with verdict of q on yes/no) ↔ ∀ m ∈ Γ, presupposition m`. This is `totNo_faithful_iff`
in N's vocabulary and would turn a prose warning into a criterion.
(2) `separate_commute_joint_fails` deserves a statement over N's `Cascade.Sufficiency`: two evidences each fibre-uniform
for a view need not have a fibre-uniform conjunction *relative to a relation*; for a map the conjunction is
fibre-uniform, so the failure is specific to relations. Whether that is right is exactly the conjecture in G9R-C-13,
residual (2).
(3) The applicability theorem is still untested on populated cases with two-sided coverage. Gen 9 recommended a draw
targeting paired descriptions; nothing in N replaces that.
(4) A consequence for N itself is recorded separately as G9R-C-17.
