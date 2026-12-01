---
id: G9R-E-09
title: Coarse route to fine route — fibre connectedness is exact for all pairs in N; the directional entry-to-exit premise and the self-loop reading (B1-R16, X-03)
kind: open-question
status: partially-resolved
classification: established-in-N
books: [I, II]
origin: Steward
origin_date: 2026-11-19
gen9_sources: ["coverage/BOOK_I_MATRIX.md:234-245,378", "coverage/CROSS_BOOK_MAP.md:31-32,133"]
recovery_records: [E-08, E-35]
n_evidence: [Cascade.Abstraction.zoom_exact, Cascade.Relational.zoom_exact_iff, Cascade.Relational.push_tc_exact_iff, Cascade.Relational.push_tc_le, Cascade.Relational.ExchangeInto, Cascade.Abstraction.zoom_spurious_path, Organization.Lift.tc_of_tc_lift, Cascade.Excursion.route_iff_summary, Cascade.Excursion.Sealed, Cascade.Relational.push]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
(a) `route_projects`; (b) the converse fails (`Grain.projected_join`); (c) `Lifting.lift_of_fiberConnected`: a finite coarse route lifts when each fibre is connected *in the same account* — sufficient, necessity not shown. (d) CP02 finding: under `FiberConnected` the lift reaches any named members of the end fibres, so the module's phrase "not between bearers a query names" misdescribes the lemma. (e) CP02 finding: `Coarse.route_projects` sends fine steps inside a fibre to coarse self-loops, so `TransGen` can yield a "positive" coarse self-route that must not be read as a route between distinct coarse ends. (f) Open (G-2M03): a useful *directional entry-to-exit* lifting premise weaker than full fibre connectedness. Trigger X-03: if a later book introduces interface incidence or contacts, "shared witness" becomes a different object and B1-R16, B1-R21, B2-R05 must be rechecked.

## Present assessment against Version N (2026-12-01)
- (a)–(c) are N's zoom: `Cascade.Relational.push_tc_le`, `Cascade.Abstraction.zoom_spurious_path`, `zoom_exact`. N adds what Gen 9 lacked: **the exact converse** `Cascade.Relational.zoom_exact_iff` — zoomed reachability lifts for *every* pair iff the nodes of every fibre are mutually reachable in the original graph. Two differences from Gen 9's premise: N's condition is reachability in the whole graph, not inside the fibre (weaker), and it is necessary. So "necessity not shown" is closed for the all-pairs statement, and (d) is confirmed as the right reading: the theorem is inherently about any members of the end fibres.
- (f) N's `push_tc_exact_iff` gives the exact condition for the closure of the image to equal the image of the closure: an exchange condition "a lifted path extended by one coarse step at the same fibre is again a lifted path" (`ExchangeInto …`), strictly weaker than middle exchange. That is a directional premise, but still quantified over all pairs of coarse endpoints. For *fixed* entry and exit there is a second N route: the excursion theorem (`Cascade.Excursion.route_iff_summary` under `Sealed`) — bounded routes between inside/interface endpoints are read off inside steps and whole excursions. Neither is a pair-specific lifting criterion, so (f) is narrowed, not closed.
- For overlapping regions (no vertex map), `Organization.Lift.tc_of_tc_lift` is the analogue, proved separately.
- (e) The hazard persists in N in the same form: `Cascade.Relational.push f R` contains a coarse self-step whenever `R` has a step inside a fibre, so `TransGen (push f R) x x` can hold with no fine cycle. N's theorems are correct as stated (N phrases zoom with `ReflTransGen`), but no N text warns against reading a pushed self-step as a positive route. A note, not a defect.
- X-03: N has not introduced interface incidence; its interfaces are sets of vertices (`Excursion`) or readouts (`Assembly`). The trigger is unfired and still meaningful.

## Residual question and next discriminator
Pair-specific lifting: for fixed fine `a, b`, characterize `ReflTransGen (zoomRel E f) (f a) (f b) → ReflTransGen E a b` by a condition on the fibres *along some coarse path only*. Candidate statement: it holds iff some coarse path `f a = x₀, …, x_n = f b` has, in each `x_i`, an entry point (reached from the previous step) that reaches an exit point (source of the next step) — i.e. the route decomposes into steps and within-fibre excursions; this is the excursion summary with fibres as "outside". Lean target: derive it from `Cascade.Excursion.route_iff_summary` by taking each fibre in turn as the complement of the inside; first check whether `Sealed` can be met.
