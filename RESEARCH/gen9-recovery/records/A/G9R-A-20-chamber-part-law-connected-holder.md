---
id: G9R-A-20
title: A route through one body with port identity open: part law in place of a one-point junction
kind: opportunity
status: open
classification: needs-new-construction
books: [I, II]
origin: Steward
origin_date: 2026-11-17
gen9_sources: ["series/MathTest/MathTest09/STEWARD_ACCOUNT.md:11-12", "series/MathTest/MathTest09/lean/MT09_Repair.lean:130-152,549-563", "series/MathTest/MathTest09/lean/MT09_Review2.lean:39-70", "series/MathTest/MathTest09/lean_REPAIR_REPORT.md:29-33"]
recovery_records: [I03, C03, J03]
n_evidence: [Cascade.Relational.zoom_exact_iff, Cascade.Abstraction.zoom_exact, Organization.Lift.Connected, Organization.Lift.tc_of_tc_lift, Form.Pres.isPoint, Cascade.Language.Completions.sandwich, Organization.Redescription.Joint.Atomic.single_not_joint]
recovery_lean: []
depends_on: [G9R-A-06, G9R-A-02]
importance: high
---
## Historical observation (Gen 9)
Worker and reviewer (MathTest09). `body : Cat → Body`. `oneBody P`: any two installed bearers at `P` have one body. `chamber` (a part law that names no bearer and no trace): any two installed bearers of one body communicate through installed bearers. Traces plus the body count give the composite "reach ; same body ; reach", and the law discharges the middle: the route is entailed while sameness of the two trace subjects is mixed, the identity of the joining node is mixed, and a compatible realization has the route with the installed fibre at `P` not a point (`Ch_route_entailed`, `Ch_same_mixed`, `Ch_id_mixed`, `Ch_fibre_not_point`). Deleting the law (divided body) or the count (two bodies) leaves the route mixed with unchanged trace contents. Reviewer: a count not exhaustive over installed bearers at `P`, or a law holding at a different stage, leaves no route. Wording fixed by the reviewer: "one chamber with port identity open". The law is "a physical model, not missing mathematics"; exhaustiveness and stage were "not yet separate tokens".

## Present assessment against Version N (2026-12-01)
N proves the underlying mathematics for a fixed carrier: reachability through a quotient is exact iff the members of every fibre are mutually reachable (`Cascade.Relational.zoom_exact_iff`, `Abstraction.zoom_exact`), and a route of regions lifts when every region is internally connected (`Organization.Lift.tc_of_tc_lift` with `Organization.Lift.Connected`). So the chamber law is the fibre-connectivity premise, and Gen 9's branch is obtainable on any single realization.
What N cannot express is the declaration. A presentation's referent is a point (one leaf), open (any leaves, no promise about their mutual reach) or a closed whole with parts (`Form.Pres` has fields `openI`, `closedB`, `unsettled` and connections only). There is no "open and internally connected" holder. The owned-middle example (`Organization.Redescription.Joint.Atomic.single_not_joint`) shows the only two options give *determined* (point) and *underdetermined* (open) for the through-route; MathTest09's case is a third: through-route determined, leaf identity open, count of leaves open. In N today one must either declare the body a point, which fixes an identity the evidence leaves open and changes leaf-count answers, or lose the route.
This is the place where a Gen 9 finding most clearly asks for a new N construct, and N's machinery makes it cheap to analyse: the family of completions in which a designated holder's leaves are mutually reachable is closed under the homomorphisms the sandwich uses? Not obviously: connectivity is a Horn-type closure condition on completions, and the bottom completion of an open holder (separate attachment leaves) violates it.

## Residual question and next discriminator
Construction to investigate: add to `Form.Pres` a list `connectedI` of holders whose leaves are mutually reachable within the holder. Questions, in order:
1. Does the family have a homomorphically least member? Conjecture: yes, the bottom with each connected holder's attachment leaves joined in a directed cycle; then the lower half of the sandwich survives for unbounded route questions.
2. For *bounded* route questions (N asks "within ℓ") no least member can exist, since the internal distance between two leaves of a connected holder is unbounded above; the verdict would need a stated internal-distance bound, i.e. the part law must carry a number. This is a prediction worth testing before any design.
3. Conservativity: with `connectedI = []` nothing changes (new vocabulary, no N answer altered).
4. Gen 9's reviewer premises become declarations to keep separate: exhaustiveness of the count, and the stage at which the law holds (the latter is Book III).
