---
id: G9R-C-02
title: Does a route through a shared bearer, with a collective law at that bearer, support joint attribution?
kind: open-question
status: open
classification: uncertain-placement
books: placement-open
origin: Steward
origin_date: 2026-11-18
gen9_sources: ["work/2March03/plans/basis/2March01/STEWARD_ACCOUNT.md:89-91", "work/2March05/lean_candidate/CascadeGen9/Books/II/Organization.lean:291-320", "work/2March05/lean_candidate/CascadeGen9/Books/I/Reach.lean:89-104"]
recovery_records: [C-04, C-05]
n_evidence: [Organization.Occurrence.SameSite.occurrence_witness_fitting, Organization.Incidence.shareM_tc_equivalence, Organization.Lift.ex_compVia_iff, Organization.Integrated.landing_determined]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
2March01 proved the positive half: two route-connected sets sharing a member `m` give a route between any `a ∈ S` and
`b ∈ T` (`route_of_overlap`; members-only form `Reach.routeVia_of_shared`, with control `global_not_local`). The Steward
then named the "exact next inference" and nobody took it up: given an organizational route between two event sites
through a shared bearer `m`, entailed across the family, and a collective law at `m` as a premise, is joint attribution
of the two events to `m` supported? Which record would make the attribution differ between rival accounts? The same
account noted the obstacle: a route entailed in every account cannot discriminate among the accounts.

This was the only stated bridge in the 2March line from Book II organization back to Book I attribution.

## Present assessment against Version N (2026-12-01)
The route half is trivial in N (transitivity of `Relation.TransGen`; chains of overlaps are
`Organization.Incidence.shareM_tc_equivalence`; composition through a middle region is
`Organization.Lift.ex_compVia_iff`, which insists the middle witnesses meet).

N has no "collective law". It does have the distinction the question needs.
`Organization.Occurrence.SameSite.occurrence_witness_fitting` separates one occurrence doing both things, one witness
having both done to it, and one fitting; "joint attribution of two events to `m`" is the one-witness relation. N's
landing case (`Organization.Integrated.landing_determined`) is a worked instance in which a shared portion is determined
by assembly premises that read a classification, and Book II's scope note says explicitly that the landing is fixed "not
by a law supplying a connection". So N answers a neighbouring question and declines the Gen 9 one by design.

The Steward's obstacle is correct in N's terms: a determined answer admits no splitting observation, so an entailed route
contributes nothing to choosing between attributions.

## Residual question and next discriminator
The open statement: over a family in which the route `a ⇝ m ⇝ b` is determined, which added supply makes "one bearer is
the site of both events" determined, and is a route needed at all once that supply is present? A discriminating pair of
families: both entail the route; in one the two events share the witness `m`, in the other they have distinct witnesses
on the same route. If every premise that separates them mentions the witness directly, the route is idle and the question
reduces to N's one-witness relation. Placement is open: the question needs an attribution vocabulary (Book I §3.2) and an
organizational route (Book II), and N has not joined them beyond the landing cases.
