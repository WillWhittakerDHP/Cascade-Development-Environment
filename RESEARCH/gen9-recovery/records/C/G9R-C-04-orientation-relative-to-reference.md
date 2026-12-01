---
id: G9R-C-04
title: Orientation relative to an organizational reference; position versus location — named by the Owner, never executed
kind: later-book-intention
status: open
classification: uncertain-placement
books: placement-open
origin: Owner
origin_date: 2026-11-18
gen9_sources: ["commissions/2March01/authority/OWNER_DIRECTION.md:13", "commissions/2March01/basis/RESEARCH_QUEUE_EXCERPT.md:9-10", "commissions/2March01/COMMISSION.md:124-126"]
recovery_records: [C-07]
n_evidence: [Organization.Occurrence.upstream_reverse_conv, Organization.Occurrence.forget_swap, Organization.Occurrence.routeP_swap_conv, Organization.Lift.ConverseRoute.converse_not_symmetric]
recovery_lean: []
depends_on: [G9R-C-05, G9R-C-19]
importance: medium
---
## Historical observation (Gen 9)
The 2March series was titled for membership, organization and orientation. The Owner's opening direction (2026-11-18)
and queue items 20 and 5 defined the third term: orientation is how a participant is situated relative to a specified
reference inside a known whole; "position" is the slot, "location" is placement in the actual house. The question posed:
does an established connection fix any aspect of orientation relative to the reference? Item 5 (history as evidence of
orientation) depended on item 20 and was placed in Book III.

No orientation mathematics was written. The only later contact is the 2March09 draw, which repeatedly needed sidedness
and directional relations (recovery record C-41).

## Present assessment against Version N (2026-12-01)
N treats orientation in one narrow sense: a *supplied* orientation of an occurrence, i.e. which end is upstream.
`Organization.Occurrence.upstream_reverse_conv` shows reversing it is the converse relation;
`Organization.Occurrence.forget_swap` shows forgetting argument positions loses it;
`Organization.Lift.ConverseRoute.converse_not_symmetric` keeps converse apart from symmetry. That is orientation *of a
connection*. The Owner's notion is orientation *of a participant relative to a reference within a whole*, and N has no
definition of it.

Book II's "Scope and limits" says "where" is not settled by design and that no role system is given. So N neither
establishes nor contradicts the Gen 9 intention; it leaves the place empty on purpose.

On the Owner's question as posed, N already supports one negative answer: an existential lift of a relation between two
wholes says nothing about a particular pair of their parts (Book II §4.1), so a bare connection between a participant's
whole and the reference's whole fixes no orientation of the participant.

## Residual question and next discriminator
Owner intention, my reading: the missing object is a relation `situated(p, ref, w)` whose values are slots, not places.
A first discriminator that uses only N's vocabulary: take an occurrence structure with ordered ends
(`ends : O → P × P`). Does "p is on the first-end side of o" follow from any combination of incidence, constituency and
reachability, or must it be supplied? `forget_swap` suggests it must be supplied whenever the structure has an
automorphism swapping the ends (compare G9R-C-18). Whether orientation belongs in Book II (as occurrence structure with
sides) or in a later book (with location) is the Owner's placement decision; the evidence bearing on it is in G9R-C-05.
