---
id: G9R-D-22
title: 'Direction from the connection or the operating conditions; confinement in time, space and direction'
kind: later-book-intention
status: open
classification: later-book
books: [IV, VI]
origin: unclear
origin_date: 2026-11-18
gen9_sources: ["CURRENT.md:174-175", "CURRENT.md:254", "commissions/1March03/placement/QUEUE_ENTRY.md:13", "commissions/1March04/BOOK_I_INVENTORY.md:44"]
recovery_records: [D-37, D-41, E-67]
n_evidence: [Organization.Occurrence.upstream_reverse_conv, Organization.Occurrence.routeP_swap_conv, Cascade.Excursion.steps_iff_summary]
recovery_lean: []
depends_on: [G9R-D-15]
importance: medium
---
## Historical observation (Gen 9)
Item 7, later-books lead (attributed in the 1March04 inventory to "1March02 Governor direction selection"): "Ask
whether direction comes from the connection, the operating conditions, or both." Controls: a directional allowance
for flow (check valve); a pressure difference loading a closed valve at zero flow; an open two-way connection whose
flow reverses when the driving difference reverses.

Item 23 (Governor-composed queue, "Book VI — laws and confinement"): for a specified participant and quantity test
persistence, variation, intermittency, triggering and temporal extent; confinement to a boundary, path or part
versus diffusion; cyclic or acyclic, branched or single; orientation and permitted direction. Comparison set: an
intermittent triggered pump sequence; a sustained beam load; a pressure difference across a closed valve; a voltage
across an open switch. Book I antecedent (item 14): to infer that a fine route is impossible from a forbidden whole
direction one needs the premise that every such fine route realises that direction at the whole's boundary.

## Present assessment against Version N (2026-12-01)
N treats direction as supplied orientation only: reversing it is the converse lift and "Converse is a different
question, not bidirectionality" (`upstream_reverse_conv`, `routeP_swap_conv`). So N has the "from the connection"
half as supply and nothing on operating conditions. The three controls are separated by the hold/slip vocabulary
(G9R-D-15): a check valve is a one-way law with threshold, Z = (−∞, θ]; a closed valve under load is v ∈ Z, i = 0;
a two-way connection is a resistive law with Z = F = {0}.

Spatial confinement to a part with an interface is N's sealed split (`steps_iff_summary`): what leaves the inside
passes the interface. Temporal confinement and confinement of a quantity are not in N.

## Residual question and next discriminator
Direction: for a sign-passive law, the sign of flow is the sign of drop wherever both are nonzero, so direction
comes from operating conditions unless the law's slip or hold set is one-sided, in which case the connection
contributes. State and prove that dichotomy over an ordered ring. Confinement: restate item 14's premise as the
back condition for the boundary-direction readout (`Cascade.Relational.RightSat`).
