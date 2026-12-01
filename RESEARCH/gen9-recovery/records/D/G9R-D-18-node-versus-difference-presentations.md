---
id: G9R-D-18
title: 'Node versus difference presentations; a "constructed participant" needs its loop laws (Prop. 3.1)'
kind: conjecture
status: open
classification: needs-new-construction
books: [IV]
origin: Owner
origin_date: 2026-11-04
gen9_sources: ["sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:129-141", "sources/migration/ASI_Sourcebook_V3Migration.md:472-486", "CURRENT.md:237"]
recovery_records: [D-29, D-10]
n_evidence: [Cascade.Supply.conservative_iff, Cascade.Supply.reopening_iff, Cascade.Family.expand_field]
recovery_lean: []
depends_on: [G9R-D-06]
importance: high
---
## Historical observation (Gen 9)
Origin of the hypothesis: an Owner directive of 2026-11-04 on a "constructed participant" (ΔAB + ΔBC = ΔAC). The
directive is not in the folder; it is known through the Book IV reuse map and the ASI sourcebook, where it is
"hypothesis, not adopted theory". The proposition is the Steward's.

Connected organization with n junctions and m storage-free two-terminal parts. Node presentation: n − 1 potentials
and m flows; m laws and n − 1 balances. Difference presentation: each drop is its own coordinate; m drops and m
flows; m laws, n − 1 balances, and m − n + 1 loop laws. Prop. 3.1 (paper): if every part law reads potentials only
through the drop, σ ↦ (σ(x) − σ(y)) is a bijection between admissible conditions up to choice of reference;
dropping one loop law lets the difference presentation admit conditions no potential assignment produces
(4 solutions against 1 in the test network). Proof idea: a family of drops is a coboundary iff it sums to zero
around every cycle. The reference-free premise fails for a drained pipe, whose seat load is an absolute level
against air.

## Present assessment against Version N (2026-12-01)
The algebra is outside N. N supplies the criterion for admissibility of a constructed participant. The map from
difference conditions back to node conditions (modulo reference) is the trace of an act in the sense of
`Cascade.Supply`. With all loop laws it is conservative: every question about node conditions keeps its field
(`conservative_iff`). With one loop law dropped the trace image is strictly larger than the node family for
questions that can see the extra conditions, a reopening act (`reopening_iff`). So Prop. 3.1 says: introducing
drops as coordinates is a conservative redescription iff the cocycle condition is imposed. This also gives item
15's "voltage across a pair of terminals" a precise status: a derived participant is legitimate when its
introduction is conservative.

## Residual question and next discriminator
Lean target: for a finite connected graph and an additive group of potentials, the set of drop assignments summing
to zero on every cycle equals the image of the difference map, and its fibres are the cosets of constants. Then
state the corollary in N terms: the act (difference family, trace to node family mod reference) is `Conservative`.
The four-against-one network is the reopening countermodel. Open beyond that: three-terminal parts and parts whose
law reads an absolute level.
