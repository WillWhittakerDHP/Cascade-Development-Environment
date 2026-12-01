---
id: G9R-D-19
title: 'The storage bridge: a bracket law that glues; relaxation; hidden stores (P-STAB, P-HIDE-STORE)'
kind: conjecture
status: open
classification: needs-new-construction
books: [IV, V]
origin: Steward
origin_date: 2026-11-15
gen9_sources: ["sources/book_experiments/BookIV/FIRST_INVESTIGATIONS.md:136-183", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:328-340", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:419-427"]
recovery_records: [D-31]
n_evidence: [Cascade.Sufficiency.SuffOn, Cascade.Excursion.route_congr_summary]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/RepeatedChanges.lean"]
depends_on: [G9R-D-09, G9R-D-15]
importance: high
---
## Historical observation (Gen 9)
Inherited two-reservoir work has steady flow at a present and the effect of a level change on the drive, and
declares the link missing. Grade 1 (bracket law): for a store with area a, level z, net inflow q, a profile is
admissible on [s₀, t₀] when for all s ≤ t,
(t − s)·inf_{[s,t]} q ≤ a·(z(t) − z(s)) ≤ (t − s)·sup_{[s,t]} q.
Prop. S1 (paper): for bounded q this depends only on the profile on the interval, restricts to subintervals, and
glues. A bounded-oscillation condition restricts but does not glue. So storage can enter interval laws "with no
integral". Grade 2: a·ż = q. The inflow q is the assembled loop's operating point at the current levels, which is
why assemblies precede time in the outline.

Relaxation (discrete): with drive d > 0, a conserving step gives d′ = d − γ(x + y); if the branch law is
sign-passive and the step does not exceed the stored difference, 0 ≤ d′ < d whenever there is flow. Four premises of
different kinds: sign of flow; content law with conservation; no retained flow; step bounded by stored difference.
Adverse: with inertia, from rest with drive 2 a supplied recurrence reaches (−2, 2); a hidden middle store makes
outer levels not continuation-sufficient. Conjectures: P-STAB; P-HIDE-STORE (for tight branch laws the outer
(potential, flow) pairs of a chain of stores are continuation-sufficient). Author's note: "Chapters 7–8 are the
thinnest part of the outline."

## Present assessment against Version N (2026-12-01)
Nothing in N. Two N notions frame the conjectures. "Continuation-sufficient" is sufficiency of a view along change:
`SuffOn`, and over command sequences the lead's `SuffAlong`. "What survives hiding an interior" has N's excursion
theorem as its reachability analogue: two outsides with the same excursions answer every inside route question
alike (`route_congr_summary`). Neither proves anything about stores.

## Residual question and next discriminator
(1) Prop. S1 in Lean over ℝ: restriction is immediate; gluing needs additivity of z-increments and
inf over a subinterval ≥ inf over the whole. (2) The outline's decisive test for chapter order: can the bridge be
stated from the branch's two-terminal law alone, with stores in series composing pointwise? (3) P-HIDE-STORE as
`SuffAlong` of the outer-pair view, with the hidden middle store as the countermodel for the levels-only view.
This is the Book III/IV seam and the first hard boundary with Book V (content law, inertia).
