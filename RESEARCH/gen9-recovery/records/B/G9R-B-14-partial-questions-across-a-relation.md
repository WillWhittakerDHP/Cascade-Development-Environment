---
id: G9R-B-14
title: Carrying a partial question's answer or applicability across a relation between accounts; composing partial relations
kind: open-question
status: open
classification: uncertain-placement
books: placement-open
origin: reviewer
origin_date: 2026-11-19
gen9_sources: ["work/1March09/placement/staged/BOOK_I_MATRIX.md:322-328,387-390"]
recovery_records: [B-29]
n_evidence: [Inquiry.Resolution.presup_vs_false, Inquiry.Resolution.partial_presup, Cascade.Supply.Restricting, Cascade.Supply.conservative_iff, Cascade.ConstituencyCorrespondence, Cascade.Assembly.order_exact_iff, Cascade.Relational.MiddleExchange]
recovery_lean: []
depends_on: [G9R-B-02]
importance: medium
---
## Historical observation (Gen 9)
Rows of the staged Book I matrix (Governor-fixed schedule, reviewer derivations; the mathematics came from the Book II line). R29: "No claim may carry a partial question's answer or applicability across a relation; a dummy 'absent' value changes verdicts" — no transport was proved; a reviewer argued it fails without a bearer-respect premise ("a definitional argument, not a Lean countermodel"); later conditionally established with all premises as hypotheses, "premises unexercised". R32: neither branch composes partial relations or represents several candidate warranted relations; "readable along R;R′ ⇒ readable along R" fails under partiality (reviewer derivation, unchecked). R30: an exact single-family criterion for a commuting source reading exists only as a reviewer probe (`Stage2Probe.exists_dReading_fixed_iff`, with `constancy_not_necessary`). R31: equal families or verdicts do not carry the source witness — "A downstream use must carry the account pair, not the target verdict alone." R24: a qualification that factors through a predicate constant on the family keeps all accounts or none (half proved).

## Present assessment against Version N (2026-12-01)
Pieces of this are settled in N; the general question is not posed there.
* "A dummy absent value changes verdicts" is N's treatment of *inapplicable* as an answer (`Inquiry.Resolution.presup_vs_false`, `partial_presup`; Book I §2.2).
* For relations that are (spans of) function traces, transport of *every* question, partial ones included, is governed by restricting / conservative (G9R-B-02): a polar question with presupposition is just a three-valued question, so applicability is carried exactly when the act is conservative. That answers R29 for total traces.
* The bearer-respect premise the reviewer wanted is, in N, the "on a set of bearers `bs`" clause of `Cascade.ConstituencyCorrespondence` and its theorem's hypothesis that every denoting description denotes a bearer of `bs`.
* R31 is N's general rule that a verdict is not the family (Book I §4.1, restriction is not injective) — no record needed.
* R24: immediate (a condition constant on the family restricts to all or nothing).
Not in N as far as I verified: composition of *partial* correspondences with a statement of which questions remain readable along the composite (R32), and a single-family commutation criterion (R30). N's assembly-order theorem (`order_exact_iff`) and middle exchange are the nearest exact statements about composites.

## Residual question and next discriminator
State R32 over N: for relations `R ⊆ M × M'`, `R' ⊆ M' × M''` with domains of definition, and a question `q` on `M`, define "q is readable along R on Γ'" as: the span trace of `R` over `Γ'` is restricting for `q` (field inclusion). Conjecture to test: readability along `R ; R'` does not imply readability along `R` when `R'` is partial (the composite forgets the `M'`-situations with no `R'`-partner). A two-point countermodel should exist; none has been checked. Placement is open between Book I §4.5 (acts and traces) and Book II ch. 6 (correspondences).
