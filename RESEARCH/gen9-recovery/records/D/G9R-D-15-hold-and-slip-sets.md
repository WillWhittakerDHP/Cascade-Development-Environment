---
id: G9R-D-15
title: 'Hold sets and slip sets of port relations (Theorem 3.2 / P-HOLD); seat load at two boundaries'
kind: recovered-result
status: resolved-by-recovery
classification: needs-new-construction
books: [IV]
origin: Steward
origin_date: 2026-11-15
gen9_sources: ["sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:229-261", "sources/book_experiments/BookIV/FIRST_INVESTIGATIONS.md:15-66", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:375-377"]
recovery_records: [D-25, D-30]
n_evidence: []
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/LaterBooks.lean"]
depends_on: []
importance: high
---
## Historical observation (Gen 9)
K a linearly ordered commutative ring; a port relation L ⊆ K × K between drop v and flow i. Hold set
Z(L) = {v : L(v, 0)}; slip set F(L) = {i : L(0, i)}. Sign-passive: L(0, 0) and v·i ≥ 0 on L. Series: v = v₁ + v₂ at
common i. Parallel: i = i₁ + i₂ at common v.
(a) Z(series) = Z(L₁) + Z(L₂) and F(parallel) = F(L₁) + F(L₂), no hypothesis.
(b) If both are sign-passive, Z(parallel) = Z(L₁) ∩ Z(L₂) and F(series) = F(L₁) ∩ F(L₂).
(c) (b) fails without sign-passivity: L₁ = {(1, 1)}, L₂ = {(1, −1)} in parallel hold drop 1 by circulating flow.
Four predicates kept apart: passage possible; driving difference present (v ≠ 0); transfer occurring (i ≠ 0); load
sustained (v ≠ 0, i = 0, v ∈ Z(L)). Paper proof and finite checks; P-HOLD ("four Lean lemmas") never written.

Seat load (Prop. A.1): in a loop with drive D, seated valve, passing pipe and source of strength P the seat drop is
D + P, while a separately defined hydrostatic seat load is D; at D = 0, P = 5 they are 5 and 0. Missing premise:
source placement. Side finding: inherited `port_diff_eq_drive` has an unused mode hypothesis.

## Present assessment against Version N (2026-12-01)
Outside N (no quantities). Checked in this recovery over `[CommRing K] [LinearOrder K] [IsStrictOrderedRing K]`,
using no N declaration: `Gen9Recovery.LaterBooks.hold_series`, `slip_parallel` (a; these need only the ring),
`hold_parallel`, `slip_series` (b), `circulating_hold` (c, over ℤ). The outline's test, "(b) should need only
`L 0 0` and `0 ≤ v * i`", passes; the proof also uses absence of zero divisors, which the ordered-ring instance
supplies. Statements are in relation form (`parallel L₁ L₂ v 0 ↔ L₁ v 0 ∧ L₂ v 0`), not as set equalities.

The seat-load reconciliation concerns two Cascade 3.0.0 results and was not rechecked.

## Residual question and next discriminator
(1) Corollary I.3 (in a series chain at zero flow, member j's drop is determined iff every decomposition of the
total into held drops gives j the same share) is a determination statement: state it as
`Cascade.Observation.Resolves` of "member j's drop" by "total drop" on the family of held decompositions. That
would be the first theorem joining the port arithmetic to N. (2) The catalogue of Z and F for the five standard
laws. (3) Whether a commutative ordered semiring suffices for (a).
