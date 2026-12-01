---
id: G9R-E-10
title: Negative and family-level transfer across a redescription (B2-R39): coarse exclusion gives fine exclusion; directness and non-functional vertex correspondences remain
kind: recovered-result
status: partially-resolved
classification: obtainable-from-N
books: [II]
origin: reviewer
origin_date: 2026-11-19
gen9_sources: ["coverage/BOOK_II_MATRIX.md:465", "coverage/checkpoints/CP-B1-02_CP-B2-02_joint.md:112", "work/2March05/lean_candidate/CascadeGen9/Books/II/Redescription.lean:93-98,147-197"]
recovery_records: [E-37, E-35, E-48]
n_evidence: [Cascade.Abstraction.zoom_sound_unreachable, Cascade.Abstraction.zoomRel, Cascade.Abstraction.zoom_spurious_path, Organization.Redescription.new_grain_not_coarse, Organization.Correspondence.transR, Organization.Correspondence.transR_tc_eq_of_cback]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/Correspondences.lean — reach_projects, coarse_exclusion_gives_fine_exclusion"]
depends_on: [G9R-E-09]
importance: medium
---
## Historical observation (Gen 9)
Reviewer R-1, R-4, R-5, R-8 (CP02). (a) Fine cut ⇒ coarse cut is false (a coarse link can join what the fine graph separates). (b) Reviewer probe `closed_pullback` (Lean not preserved): under `StepRespect ρ sf sc` (`sf x y → ρ x = ρ y ∨ sc (ρ x) (ρ y)`) the preimage of an `sc`-closed set is `sf`-closed. (c) Open: the family form — coarse exclusion of reach ⇒ fine exclusion under totality/coverage ("a short Lean check", never issued). (d) Unexamined: family-level directness (every account realizes a coarse step ⇏ one fine pair direct in all accounts); non-functional vertex correspondence; order effects. Rule recorded: "no exclusion verdict carried across a redescription without a theorem".

## Present assessment against Version N (2026-12-01)
- (a) is N's `Cascade.Abstraction.zoom_spurious_path` (a quotient invents passage). (b) for one graph and a map is N's `Cascade.Abstraction.zoom_sound_unreachable` ("a coarse view never produces a false definite negative"), stated for `zoomRel`, i.e. the derived coarse relation; Gen 9's `StepSound` allows any coarse relation that is sound for the fine one.
- (c) N has no family-level statement over related account families. Proved in this recovery (kernel-checked, no axioms): `coarse_exclusion_gives_fine_exclusion` — families `F` (fine accounts), `G` (coarse), relation `Rel`, a vertex map `f`; if every `w ∈ F` has a related `v ∈ G`, and steps are sound along every related pair, then `(∀ v ∈ G, ¬ ReflTransGen (s' v) (f x) (f y)) → ∀ w ∈ F, ¬ ReflTransGen (s w) x y`. The recoverer's worry about merged endpoints dissolves: with reflexive reach, `f x = f y` makes the coarse hypothesis false in every coarse account. For N's verdict vocabulary add that `F` is nonempty (then so is the covered part of `G`).
- (d) directness: N has no directness/adjacency notion at all (Book II opening: "Membership is not adjacency"); `Organization.Redescription.new_grain_not_coarse` is the general negative ("a new-grain question is not determined by the coarse description"). Non-functional vertex correspondence: N's `Organization.Correspondence.transR` transports a relation along a correspondence with seams, and `transR_tc_eq_of_cback` gives closure exactness under the back condition and coverage — the positive direction; the *negative* direction along a correspondence (coarse unreachable ⇒ fine unreachable) is `transR_tc_le` under coverage, by contraposition. So the non-functional case is obtainable from N for reach; it was unexamined in Gen 9.

## Residual question and next discriminator
(i) Family-level directness: find the weakest premise under which "every coarse account has the step X→Y" yields one fine pair related in every fine account — expected to need a common witness (N: `Form.LeafClaim.holds_shared_imp_independent` separates common from independent witnesses) and to fail otherwise; write the two-account countermodel over `transR`. (ii) Restate `coarse_exclusion_gives_fine_exclusion` for a correspondence of vertices instead of a map, using `Organization.Grain.Covers` and `transR_tc_le`.
