---
id: G9R-D-17
title: 'Junction line versus port-relation line; ℤ → ordered ring; interval test over families of assemblies'
kind: conjecture
status: open
classification: needs-new-construction
books: [IV]
origin: Steward
origin_date: 2026-11-15
gen9_sources: ["sources/book_experiments/BookIV/FIRST_INVESTIGATIONS.md:53-131", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:263-326", "governing/CASCADE_NEXT_GENERATION_STRATEGY.md:337", "sources/book_experiments/BookIV/SOURCE_AND_REUSE_MAP.md:109-123"]
recovery_records: [D-27, D-28, D-33, D-56]
n_evidence: [Cascade.Bracket.decides, Cascade.Bracket.twoSearch_iff, Cascade.Bracket.Tops.nonempty, Cascade.Language.interval_exists_iff]
recovery_lean: []
depends_on: [G9R-D-15, G9R-D-16]
importance: high
---
## Historical observation (Gen 9)
Two inherited developments never cite each other: a junction line (organized whole, shared assignment; over ℝ; has
existence and Lipschitz regularity) and a port-relation line (pair relations; over ℤ; has uniqueness under weaker
hypotheses, a maximum principle, comparison). B1: a junction whole has a formed present (P, f) iff f witnesses the
gated sum at P with total 0. B2: the whole is functional iff every gated law is right-unique in the flow; a
zero-drop member is not. Combined target: for monotone functional members with one strictly increasing conducting
member and a continuous pooled response of positive slope, a formed present exists, is unique, lies between the
references, and does not rise when a further branch conducts. Worked check: hot leg from 2 with flow 2 − T, cold leg
to 0 with flow T gives T = 1. Limits: one terminal per part, no storage, additive balance. Strategy standing: "a
research proposal, not an established universal reduction".

P-RING: every theorem of the pair-relation section using only order and ring axioms holds over any linearly ordered
commutative ring. Existence fails over ℤ: source 12 − v = i with parallel resistances 2 and 3 has its operating
point at v = 72/11.

Families: Book I's endpoint test transfers to gate settings when the terminal value is antitone in the setting and
operating points exist at both ends. With E = 12, r = 1 and two branches of resistance 2 the values at the four
settings are 12, 8, 8, 6; "≥ 7" is entailed over [FF, TF] and mixed over [FF, TT]. It fails outright for "the flow
is zero" with two opposed sources (not monotone in any of the four product orders); the signed load drop passes.
"The same family supports the interval operation for one question and refutes it for another."

## Present assessment against Version N (2026-12-01)
The bridge and the ring transfer are outside N. The families paragraph is N's bracket theorem read correctly.
`Cascade.Bracket.decides` needs the question monotone along the order and a top and bottom that are situations
related to members; `twoSearch_iff` says two-point search is exact for every monotone question iff the pair
brackets the family, and N says explicitly that for one question bracketing is sufficient, not necessary. Zero-flow
with opposed sources is a non-monotone question; the ℤ failure is a missing endpoint situation
(`Tops.nonempty` shows exactness forces inhabitation). So Gen 9's two findings are instances of N's hypotheses
failing, not of N's theorem failing.

## Residual question and next discriminator
(1) P-BRIDGE: one file unfolding B1 over an ordered field. (2) P-RING as an experiment: re-elaborate the 3.0.0
pair-relation section over a variable ring; "a theorem that breaks elsewhere than integer decision steps uses
discreteness, and that would be a finding". (3) Over N: gate settings as a `Cascade.Bracket` family, with the
antitone terminal value as the `Mono` hypothesis and existence of operating points as the premise that the ends
are situations.
