---
id: G9R-D-28
title: 'Composition through a retained middle; the back condition relative to a family'
kind: recovered-result
status: partially-resolved
classification: established-in-N
books: [I, II]
origin: unclear
origin_date: 2026-11-12
gen9_sources: ["sources/planning/Post_ASI_Pre_Gen9_Plan.md:768-776", "FUTURE_PLANNING.md:36", "sources/planning/FUTURE_PLANNING.md:98", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:308"]
recovery_records: [D-51, D-35, D-19]
n_evidence: [Cascade.Relational.MiddleExchange, Cascade.Relational.RightSat, Cascade.Relational.LeftSat, Cascade.Relational.Back, Cascade.Relational.push_comp_exact_iff, Cascade.Relational.push_comp_eq_of_back, Cascade.Relational.back_iff_rightSat, Cascade.Relational.me_of_rightSat, Cascade.Relational.spurious_not_exchange, Cascade.Relational.Separations.me_neither, Cascade.Abstraction.zoom_spurious_path, Cascade.Assembly.Unsaturated.amalg_without_saturation, Organization.Lift.UnmetWitnesses.witnesses_do_not_meet]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/LaterBooks.lean"]
depends_on: []
importance: high
---
## Historical observation (Gen 9)
Same handoff as G9R-D-26. For R : X → Y → Prop, input record r : X → B, output reading q : Y → A, the question at x
returns {q y | R x y}. Claim: r determines this set iff every step out of r x in the mapped relation has a witness
out of that very x. For two successive relations, exactness on the second step with the retained middle record
makes the pushforward of the composite equal the composite of the pushforwards. Failure: first step ends at y,
second is available only from y′, with y and y′ sharing a record; each coarse edge exists, the fine composite is
empty. Companion: for the lifting predicates, declared-codomain version ⇔ surjectivity ∧ realised-range version.
The Book IV outline proposed the keyed-middle criterion as "the general form of Book I's rejoin criterion".

## Present assessment against Version N (2026-12-01)
N has the composition theorem in sharper form than the plan: pushforward of a composite equals the composite of
pushforwards iff middle exchange (`push_comp_exact_iff`); the back condition is sufficient (`push_comp_eq_of_back`,
`back_iff_rightSat`) and not necessary (`me_neither`). The failure case is `zoom_spurious_path` /
`spurious_not_exchange`, and at wholes `witnesses_do_not_meet`. Book I §10.1 is titled for it: "a value is not a
witness".

The set-valued determination claim is not stated in N. Proved here:
- `Gen9Recovery.LaterBooks.resolves_outs_univ_iff_rightSat`: on the whole carrier, r resolves x ↦ {q y | R x y}
  iff `RightSat r` holds of the relation "x reaches reading a".
- `Gen9Recovery.LaterBooks.resolves_outs_iff`: on a family Γ, iff for members x, x′ of Γ with equal record every
  step out of x′ is matched by a step out of x with the same reading.

The companion does not arise: N's `push` and `zoom_exact_iff` speak only of realised points.

## Residual question and next discriminator
Possible deficiency (for adjudication, see `eval_D.md` §7.1): `RightSat`, `LeftSat` and `Back` quantify over the
whole carrier, so the sufficient conditions cannot be applied to a proper subfamily. N notes this itself at
`amalg_without_saturation`. Lean target: `RightSatOn Γ h S := ∀ m ∈ Γ, ∀ m' ∈ Γ, ∀ c, h m = h m' → S m' c → S m c`
and `me_of_rightSatOn` for relations restricted to Γ; then `resolves_outs_iff` is its instance. Whether middle
exchange should be presented as the general form of the rejoin criterion (the outline's question) is open; the
lead's rejoin closure operator is the other candidate.
