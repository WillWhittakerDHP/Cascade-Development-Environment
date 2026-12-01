---
id: G9R-C-08
title: Lifting a coarse route to a fine one — Gen 9's missing premise; N's exact criterion; entry-to-exit reachability proved sufficient
kind: recovered-result
status: partially-resolved
classification: obtainable-from-N
books: [I, II]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["work/2March05/lean_candidate/CascadeGen9/Books/I/Lifting.lean:278-385,496-515", "work/2March05/lean_candidate/CascadeGen9/Books/II/Routes.lean:173-241", "work/2March03/STEWARD_ACCOUNT.md:274-279", "work/2March04/plans/basis/2March03/GOVERNOR_ACCOUNT_2March03.md:13,35", "work/2March04/review/STAGE2_REVIEW.md:142-155,171-173,189-191"]
recovery_records: [C-14, C-20]
n_evidence: [Cascade.Abstraction.zoom_sound_unreachable, Cascade.Abstraction.zoom_exact, Cascade.Abstraction.zoom_spurious_path, Cascade.Abstraction.zoom_bounded_false_path, Cascade.Relational.zoom_exact_iff, Cascade.Relational.push_tc_exact_iff, Cascade.Relational.push_tc_le, Cascade.Relational.ExchangeInto, Cascade.Relational.Separations.closure_exact_without_ME, Organization.Lift.tc_of_tc_lift, Organization.Lift.Connected, Organization.Lift.UnmetWitnesses.region_route_fabricated]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/Transfer.lean (scratch; Part B; one clean run, standard axioms only)"]
depends_on: []
importance: high
---
## Historical observation (Gen 9)
`lift_of_fiberConnected`: if `FiberConnected π s` (inherited definition: `∀ x x', π x = π x' → ReflTransGen s x x'`) and
`TransGen (Relation.Map s π π) A A'`, then `Relation.Map (ReflTransGen s) π π A A'` — some members of the two end wholes
are joined, not preselected endpoints. Family forms `possible_lift` and `every_lift` need the premise in the same
account as the coarse route. Counterexamples: `second_join_obstructs` (the second join is the first obstruction),
`borrowed_link`, `lift_every_not_particular`, `membership_not_lift`. Stated limitation: the premise cannot hold for a
directed relation on a two-member whole. `route_iff_joinChain` showed the reviewer's "join chain" is only a
decomposition of a route, not a weaker premise.

**Open question (Steward and Governor, 2026-11-19).** Is there a lifting premise that is a property of the relation,
not of one route, weaker than global fibre connectivity and stronger than restating the route — for example per-whole
directional entry-to-exit reachability? 2March04 was meant to test it and developed something else. Reviewer gaps left
open: no strong connectivity; no account of a whole-route step that is an explicit whole link realised by no member
link.

## Present assessment against Version N (2026-12-01)
**Same theorem, same hypothesis.** Gen 9's `FiberConnected` is word for word the hypothesis of
`Cascade.Abstraction.zoom_exact`. N's conclusion is about chosen endpoints `a`, `b`; Gen 9's about some members of the
end fibres. `zoom_sound_unreachable` and `Cascade.Relational.push_tc_le` are the fine-to-coarse direction;
`zoom_spurious_path` is `second_join_obstructs`; `zoom_bounded_false_path` adds that even an exact zoom shortens walks.

**N answers the open question for both endpoint conventions.**
- Chosen endpoints: `Cascade.Relational.zoom_exact_iff` — zoomed reachability lifts for every pair *iff* the members of
  every fibre are mutually reachable. So for chosen endpoints no weaker premise exists.
- Existential endpoints (the Gen 9 conclusion): `Cascade.Relational.push_tc_exact_iff` — every coarse path is the image
  of a fine one *iff* `ExchangeInto (coR f (TransGen R)) f (Rco f R) (push f (TransGen R))`: whenever a fine path from
  `a` reaches `m`, `f m = f m'`, and a fine step leaves `m'` to `c`, some fine path joins the fibres of `a` and `c`.
  This is a property of the relation and the map, it is strictly weaker than fibre connectivity
  (`Separations.closure_exact_without_ME` separates it even from middle exchange), and a directed relation can satisfy
  it. Gen 9 did not have this.

**The premise Gen 9 named is now formulated and proved** (scratch file, Part B, over N's `push`):
`EntryExit f R := ∀ m m', f m = f m' → (∃ a, R a m ∧ f a ≠ f m) → (∃ c, R m' c ∧ f c ≠ f m') → ReflTransGen R m m'`.
`lift_of_entryExit`: under it every route of the off-diagonal pushed relation lifts,
`TransGen (pushOff f R) x y → push f (TransGen R) x y`. `entryExit_of_fibreReach`: N's fibre condition implies it.
`Chain.entryExit_not_fibreReach`: on the directed chain `0 → 1 → 2 → 3` with the two middle nodes merged it holds and N's
fibre condition fails. So it sits strictly between; it is per-fibre and local, which N's exact criterion is not.
It is not necessary: with `0 → 1`, `2 → 3`, `4 → 5 → 6` and fibres `{0,4}`, `{1,2,5}`, `{3,6}` every coarse route lifts
through `4 → 5 → 6` while entry `1` does not reach exit `2` (hand check, not run).

**Regions instead of a map.** `Organization.Lift.tc_of_tc_lift` is the overlapping-region form, under
`Organization.Lift.Connected` (every two points of every region reach each other, both directions). Book II §4.2 says it
is "proved separately, not derived" from the zoom theorem. No exact criterion and no directed-friendly premise is stated
for regions.

**Still open in N.** A whole-level step realised by no member step: Book II §2.4 reads edges as relations between blobs
and Reference 9 §9.4 question 3 ("What an edge says about elements") lists it as open. That is the reviewer's gap (3).

## Residual question and next discriminator
(1) Regions: state `EntryExit` for a family `𝒱` of possibly overlapping regions (entry: target of a step from outside the
region; exit: source of a step leaving it) and prove the analogue of `tc_of_tc_lift`. Overlap makes "outside" ambiguous
for a point in two regions; that is the obstruction to check first.
(2) The diagonal: `lift_of_entryExit` is stated for `pushOff`. A coarse route of `push f R` that uses a self-step is
either all self-steps at one fibre (then the single fine step witnesses it) or reduces to an off-diagonal route; the
reduction lemma is not written.
(3) Is there a *local* condition equivalent to N's exact `ExchangeInto` criterion? The seven-node example shows any such
condition must allow a different fine path to stand in, so it cannot be per-entry-per-exit.
(4) Family forms: Gen 9's finding that the premise must hold in the same account as the coarse route carries over
unchanged and has no N statement.
