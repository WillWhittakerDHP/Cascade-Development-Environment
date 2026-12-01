---
id: G9R-D-11
title: 'Formation and gluing; the "middle known only by a key"; the formation/transition seam'
kind: limitation
status: partially-resolved
classification: later-book
books: [III, IV]
origin: Steward
origin_date: 2026-11-15
gen9_sources: ["governing/CASCADE_NEXT_GENERATION_STRATEGY.md:181", "governing/CASCADE_NEXT_GENERATION_STRATEGY.md:331-339", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:36-57", "sources/book_experiments/BookIV/BOOK_IV_OUTLINE.md:308", "sources/planning/Post_ASI_Pre_Gen9_Plan.md:815-923", "sources/planning/FUTURE_PLANNING.md:26-40"]
recovery_records: [D-19, D-35, D-55, D-56]
n_evidence: [Cascade.Relational.MiddleExchange, Cascade.Relational.ExchangeVia, Cascade.Relational.viaValue, Cascade.Assembly.amalg_iff_exchange, Cascade.Assembly.fieldEq_iff_amalg, Cascade.Assembly.EmptyJoin.no_admissible, Cascade.Assembly.CyclicMarginals.cyclic]
recovery_lean: []
depends_on: [G9R-D-28]
importance: medium
---
## Historical observation (Gen 9)
Findings of the Fable Book III first draft as reported in the strategy (the draft is not in the folder): (a) "Static
assembly does not by itself supply a lawful present or lawful history; formation and gluing need additional
premises." (b) Four constructions "share a comparison involving a middle known only by a key, while retaining
different sufficient premises"; a reuse lead with "a precise integration obligation". (c) Several examples with
matching endpoints were rejected as one theorem "because they concern different witnesses and questions". (d) A
possible gap between "a history's own ordered event list and a separately produced record". (e) A whole exists iff
one centre suits every member; with a real balance that is only necessary.

Book IV outline: composition through a port pair is another instance of (b). Laws v_a − v_m = i and v_m − v_c = 2i
with outer pair (6, 0): jointly realised only at interface potential 4 with flow 2, while potential-only matching
also "realises" it at potential 2 with flows 4 and 1.

ASI Steward note: formation is an acausal constraint sitting under a causal transition system; "The seam has no
off-the-shelf home… Expect the new mathematics there, and the hard bugs." Counterexample to keep: composing boundary
pieces manufactures a history no system had (`not_bRun_comp`).

## Present assessment against Version N (2026-12-01)
(b) and (c) are resolved in N, in the form the strategy asked for. `Cascade.Relational` states one shape and
refuses one theorem: the composite through values `R ; ker h ; S` (`viaValue`) contains the composite through
witnesses, and the converse is `MiddleExchange`; "The shape is common, the laws are not one theorem", with
`ExchangeVia` for other middle identifications. Amalgamation at an interface is an instance
(`amalg_iff_exchange`). The port-pair example is a failure of middle exchange for h = potential.

(a) has only its static half in N: locally satisfiable parts may glue to nothing (`EmptyJoin.no_admissible`) and
pairwise consistency on a cycle does not assemble (`CyclicMarginals.cyclic`). A lawful present under a balance and
gluing of interval laws are not in N. (d) and the seam are untouched.

## Residual question and next discriminator
The seam as a statement over N: let formation be a constraint family (a set of joint assignments) and transition a
contract `next`. Is the family of histories obtained by forming at each stage and then stepping equal to the family
obtained by stepping members and then requiring formation? This is the shape of `Cascade.Assembly.order_exact_iff`
(redescribe-then-assemble versus assemble-then-redescribe) with "step" in place of "redescribe"; that theorem's
back condition is the natural conjectured criterion. `not_bRun_comp` is the countermodel to recover.
