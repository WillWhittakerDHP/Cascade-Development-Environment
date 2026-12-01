---
id: G9R-C-15
title: Carrying reach and particular routes from fine to coarse — common map versus per-pair maps; what a derived projection warrants
kind: conjecture
status: partially-resolved
classification: obtainable-from-N
books: [I, II]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March05/lean_candidate/CascadeGen9/Books/II/Redescription.lean:93-193,279-330,404-423", "work/2March05/review/STAGE2_REVIEW.md", "work/2March07/lean_candidate_changed/CascadeGen9/Books/II/Applicable.lean:123-185,249-281,419-460,641-654", "work/2March07/STEWARD_ACCOUNT.md:21-29,212-231", "commissions/2March08/authority/2M07_GOVERNOR_ASSESSMENT.md:9"]
recovery_records: [C-27, C-29, C-32]
n_evidence: [Cascade.Relational.push, Cascade.Relational.push_tc_le, Cascade.Abstraction.zoom_sound_unreachable, Cascade.Language.Hom.sat_of_posEx, Organization.Redescription.Gen.Coarsening.ans_coarsen, Organization.Redescription.Joint.Atomic.single_not_joint, Organization.Redescription.Joint.jointConservative_iff_lift, Organization.Correspondence.transR_tc_eq_of_cback, Organization.Correspondence.cback_graph_iff]
recovery_lean: []
depends_on: [G9R-C-08, G9R-C-13]
importance: medium
---
## Historical observation (Gen 9)
`StepSound π s s' := ∀ x y, s x y → π x = π y ∨ s' (π x) (π y)`; `StepMaps := ∀ x y, s x y → s' (π x) (π y)`.
- `reach_projects`: `StepSound` and a fine route give coarse reachability.
- `every_reach_transfers`: per-pair vertex maps, step-sound on related pairs, backward coverage, `G` inhabited, and a
  route in every fine account give coarse reach entailed.
- `particular_transfers`: a **common** map with `StepMaps` carries one particular route to its mapped list.
- Counterexamples: `per_pair_maps_no_particular` (per-pair `StepMaps`, a particular fine route, every coarse account
  reaches, no particular coarse route); `reach_without_particular` (the fine mediator varies by account).

**Reviewer conjecture, untested.** The weakest premise for particular-route transfer is per-pair maps that agree on the
endpoints and on the intermediates of the route across related pairs; and `StepSound` with a de-stuttered mapped list
would remove the no-collapse requirement.

**Derived versus stipulated relation (2March07).** `ProjStep π s s' := ∀ P ≠ Q, (s' P Q ↔ Relation.Map s π π P Q)`.
It warrants step soundness, off-diagonal directness at *some* representatives, uniqueness off the diagonal, and reach
transfer. It does not warrant `StepMaps`, the diagonal (`selfloop_undetermined`), the lift (`no_lift`), directness at
chosen endpoints, coverage, presence or identity. `merged_endpoints_vacuous`: if the endpoints merge, coarse reach holds
trivially. `stipulated_breaks`: with the account relation `⊤`, both coverages hold and the coarse conclusion is false.
A 1March08 negative result was found to rest on such a stipulated `⊤`.

**Placement debt.** These generic step lemmas sat in Book II and were owed to Book I (Governor item X-16); never moved.

## Present assessment against Version N (2026-12-01)
The placement debt is discharged by N's architecture: the generic relation-and-map lemmas live in Book I
(`Cascade.Relational`, `Cascade.Abstraction`), and Book II cites them. Nothing is owed.

`reach_projects` is `Cascade.Relational.push_tc_le` / `Cascade.Abstraction.zoom_sound_unreachable`. N's `push f R` is
Gen 9's `Relation.Map s π π`, so `ProjStep` says "the coarse relation is the push, off the diagonal". N defines the
coarse relation *as* the push, diagonal included, so `selfloop_undetermined` cannot arise and the list of things
`ProjStep` warrants is N's Book I §10.1 list. `particular_transfers` under a common map with `StepMaps` is the
route instance of `Cascade.Language.Hom.sat_of_posEx` (a homomorphism carries a positive existential sentence, and
"this list is a route" is one). For presentations, `Organization.Redescription.Gen.Coarsening.ans_coarsen` is the
exact two-way version with length bounds. For correspondences that are not maps,
`Organization.Correspondence.transR_tc_eq_of_cback` gives exactness under the correspondence back condition.

What N does not address is the Gen 9 setting itself: a *family* of fine accounts and a *family* of coarse accounts
joined by an account relation, with a vertex map per related pair. N's coarsening is one map applied to every
completion. The `∀∃` versus `∃∀` gap that `per_pair_maps_no_particular` exhibits appears in N only one level up, as
`Joint.Atomic.single_not_joint`.

`merged_endpoints_vacuous` has no N statement and should: a coarse reach verdict between merged endpoints is reflexive
and carries no information about the fine family. `stipulated_breaks` is an instance of G9R-C-13's vacuity warning.

## Residual question and next discriminator
(1) The reviewer's conjecture is a definite target. Over the Part A vocabulary of G9R-C-13: given `Rel` between
families, maps `π w v` for related pairs, `StepMaps` on each pair, and agreement of the maps on the vertices of a
particular fine route `x, ms, y`, conclude that the common image list is a route in every covered coarse account; then
show by `per_pair_maps_no_particular` that dropping agreement on any one vertex of the route breaks it. That would make
"agree on the route's vertices" exact rather than merely sufficient.
(2) De-stuttering: under `StepSound` the mapped list may repeat a vertex. The statement needs a list operation and a
lemma that a de-stuttered image of a route is a route; routine, unwritten.
(3) Add to any use of coarse reach: the guard `π x ≠ π y`.
