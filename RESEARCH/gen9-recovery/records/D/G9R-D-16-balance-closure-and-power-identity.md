---
id: G9R-D-16
title: 'Balance as accounting under a supplied closure premise; the power identity as a closure test (Prop. 2.1)'
kind: conjecture
status: open
classification: needs-new-construction
books: [IV]
origin: Steward
origin_date: 2026-11-15
gen9_sources: ["sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:55", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:199-221", "sources/planning/FUTURE_PLANNING.md:26-40", "work/2March09/STEWARD_ACCOUNT.md:206-227"]
recovery_records: [D-26, D-56, D-20]
n_evidence: [Cascade.Supply.completeness_closes, Cascade.Supply.known_members_open, Cascade.Observation.resolves_iff_factor]
recovery_lean: []
depends_on: []
importance: high
---
## Historical observation (Gen 9)
A junction is a tally of flows into it, total 0; one unresolved flow is identified exactly under completeness (every
attached part listed, each once, in the into-junction sign). Each clause has an inherited counterexample (with flows
3 and −5 observed and an unlisted branch, the third is 2 or 3). "Closure is supplied in every one of these
statements. Nothing in the source *establishes* it." Book I part: "at most one answer" is determination by a
constant record; the balance model adds that the family is a coset of a subgroup, so determination of an additive
question is a kernel inclusion.

Proposition 2.1 (paper): on a graph with potentials σ and part flows i,
Σ_parts (drop × flow) = Σ_junctions σ(x) × (net unaccounted outflow at x); under closure everywhere the left side
is 0. Corollary: if every element has v·i ≥ 0 and v·i > 0 whenever i ≠ 0, the sum vanishes only at i = 0. The
argument uses only the sign of v·i, so it applies where the product is not a power. Proposed use: a *derived* test
for closure.

Gen 8 audit, finding 1: `Balance.Admissible` permits an unaccounted term, `AdmissibleC` sets it to zero; what
warrants closing the list? 2March09: whole-to-member inference "by additivity of a conserved quantity, not reach"
has no home.

## Present assessment against Version N (2026-12-01)
The closure premise has an exact N counterpart without the arithmetic. N §9.2 separates declaration, fact, absence
and completeness: known members leave the question open (`known_members_open`); a completeness premise closes it
(`completeness_closes`). "Every attached part listed" is such a premise, and N agrees that it is supply. The
determination half is `Resolves` / `resolves_iff_factor`. The tally, the coset structure and Proposition 2.1 are
not in N.

## Residual question and next discriminator
(1) Proposition 2.1 over a commutative ring on a finite graph: an identity by regrouping; a suitable Lean target
(`Finset.sum_comm`). (2) The closure test: does a nonzero value of Σ drop × flow certify an unlisted branch, and at
which junction? The identity says the defect is Σ σ(x)·(unaccounted outflow at x), so one scalar does not localise
it; state what several potential assignments localise. (3) "Determination of an additive question is a kernel
inclusion" as an instance of `Cascade.Agreement.factors_iff` on a coset family.
