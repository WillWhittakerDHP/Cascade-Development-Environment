---
id: G9R-C-12
title: Disconnection versus "no known route" — the cut characterisation and what an excluded-route verdict needs
kind: recovered-result
status: partially-resolved
classification: obtainable-from-N
books: [I]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March05/lean_candidate/CascadeGen9/Books/I/Reach.lean:131-257,407-432", "work/2March04/review/STAGE2_REVIEW.md:94-106", "work/2March05/closeout/RELATION_LEDGER.md:37-38"]
recovery_records: [C-19]
n_evidence: [Cascade.Excursion.Sealed, Cascade.Excursion.route_iff_summary, Cascade.Excursion.sealed_enlarge, Cascade.Excursion.enlarge_least, Cascade.Excursion.possible_iff_top, Cascade.Excursion.absent_iff_bot, Cascade.Excursion.Unsealed.steps_not_summary, Cascade.Standin.presenceInap_iff]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
`Linked r := ReflTransGen (Connected r)` (connection in either direction; an equivalence).
`not_linked_iff_cut : ¬ Linked r a b ↔ ∃ S, Closed (Connected r) S ∧ a ∈ S ∧ b ∉ S`.
A record `k` against an account `r`: `Sound k r := k ≤ r`, `Complete k r := r ≤ k`; `route_of_known`,
`no_route_of_complete`. Over a family:
`excluded_linked_iff_cuts : Excluded F (fun w => Linked (acc w) a b) ↔ F inhabited ∧ ∀ w ∈ F, ∃ cut`.
Counterexamples: `unknown_not_disconnected` (a sound empty record, a route exists); `incomplete_record_no_route` (a
record missing a link, and still no route — completeness is sufficient, not necessary); `no_known_route_mixed`.
The first prose said "'no route' needs completeness"; reviewer R3 corrected it. In the case models the same point
appeared as `cut_strictly_stronger`: a cut premise is strictly stronger than the negated route query.

## Present assessment against Version N (2026-12-01)
N's treatment of the *epistemic* half is more developed than Gen 9's. Sound and complete records are N's inner and
outer families (Book I §7.3: "absence from the inner field is not impossibility") and, for relations, the known and
possible tuples of an interval supply (Book I §12.2: "missing supply is not known negation"). For routes:
`Cascade.Excursion.possible_iff_top` and `absent_iff_bot` — a route is possible iff the greatest member has it, absent
somewhere iff the least member lacks it. Route stand-ins with known, possible and excluded edges are the executable
form, and `Cascade.Standin.presenceInap_iff` adds a distinction Gen 9 lacked: "no route" versus "no such endpoint".

The *structural* half, the cut theorem, is not stated in N. It is close: a cut is a sealed split with empty interface.
`Cascade.Excursion.Sealed E In Face` says no step joins the inside to the rest; with `Face` empty and `a` inside, `b`
outside, `route_iff_summary` leaves no excursion to use. N proves the direction "sealed with empty interface ⇒ no
route" implicitly and never states the converse (take the inside to be everything linked to `a`).
`sealed_enlarge` / `enlarge_least` are the constructive cousins: the least enlargement that seals.

One difference in definitions matters. Gen 9's `Linked` symmetrises the step; N's `Sealed` forbids steps between inside
and rest in either direction, so it also certifies undirected disconnection. Directed non-reachability needs only a
forward-closed set, which is weaker than a sealed split; neither project states that version.

## Residual question and next discriminator
Lean targets over N: (a) `(¬ ∃ ℓ, Route E {a} {b} ℓ) ↔ ∃ In, In a ∧ ¬ In b ∧ ∀ x y, In x → E x y → In y` (directed
cut, forward-closed set); (b) its symmetric corollary through `Cascade.Excursion.Sealed E In (fun _ => False)`;
(c) the family statement: "no route" is determined over an inhabited family iff every member has a cut, and, when the
family has a greatest member, iff that member has a cut (by `possible_iff_top`). (c) is the form a
scope report could cite: a determined "no route" rests on a cut in the outer bound, never on the absence of a known
route.
