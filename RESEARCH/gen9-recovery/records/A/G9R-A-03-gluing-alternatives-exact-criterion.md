---
id: G9R-A-03
title: Existence of a whole from local alternatives: running intersection, separator product, n-record joint realization
kind: open-question
status: partially-resolved
classification: established-in-N
books: [I, II]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["commissions/MathTest05/reissue/basis/books/BOOK_II_Organization.md:92-116", "commissions/MathTest05/reissue/basis/books/SecondDraftFull.lean:314-337", "commissions/MathTest05/reissue/basis/books/BOOK_I_Records.md:244-248", "commissions/MathTest05/reissue/basis/books/SecondDraftFull.lean:447"]
recovery_records: [A05, A09, J03]
n_evidence: [Cascade.JoinTree.RelTree.fullJoin_of_fits, Cascade.JoinTree.RelTree.extends_of_consistent, Cascade.JoinTree.Triangle.no_join_tree, Cascade.Assembly.CyclicMarginals.cyclic, Cascade.Decomposition.odd_cycle_not_chain, Cascade.TreeFamily.Tree.feasibleAt_of_consistent, Cascade.TreeFamily.Forest.extend_complete, Cascade.Assembly.irect_iff, Cascade.Assembly.rect_iff_product]
recovery_lean: []
depends_on: []
importance: medium
---
## Historical observation (Gen 9)
Second-draft Book II §3. (3.1) descriptions `s_i` on blocks `B_i` glue to one `t` iff they agree on overlaps (Lean). (3.3) blocks `{a,b},{b,c},{c,a}` over `{0,1}` with "equal", "equal", "different": pairwise consistent, no whole. (3.4a) separator product: cover, multiplicity ≤ 2, port-wise matching ⇒ a whole exists (Lean against the inherited source). (3.4b) running intersection: parts ordered so each `B_i` meets the earlier union inside one earlier block `B_{p(i)}`, each alternative of the parent agrees on the overlap with some alternative of the child, `A_1 ≠ ∅` ⇒ a whole exists (paper + finite only). "Neither condition is necessary"; an exact criterion was left open.
Second-draft Book I 8.6: three records `f, g, h` with `(f,g)` keyed-mixing-closed and `(f,g)` keyed-mixing-closed with `h` have a common occurrence for any three same-key occurrences (Lean, n = 3); general n by induction on prefixes, paper only; pairwise closure does not suffice.

## Present assessment against Version N (2026-12-01)
N establishes the tree case in Lean, which Gen 9 had on paper: under running intersection every admissible assignment of a join tree glues to a tuple of the full join and edge consistency is global (`Cascade.JoinTree.RelTree.fullJoin_of_fits`, `extends_of_consistent`); the triangle of schemas has no join tree (`Triangle.no_join_tree`); pairwise consistent marginals without a joint (`Cascade.Assembly.CyclicMarginals.cyclic`, `Cascade.Decomposition.odd_cycle_not_chain`); trees with listed local values and backtrack-free extension (`Tree.feasibleAt_of_consistent`, `Forest.extend_complete`). Gen 9's (3.4b) hypothesis is one-directional (parent alternatives extend to the child) and concludes only non-emptiness; N's `Consistent` is two-directional and concludes that every local tuple extends. Gen 9's one-directional form is the top-down pass and follows from `Forest.extend_complete`-style reasoning but is not a named N theorem.
The n-record statement is the path-shaped case: sequential keyed mixing-closure is interface-indexed rectangularity at each step (`Cascade.Assembly.irect_iff`; one-point interface `rect_iff_product`). It is obtainable by induction over `irect_iff`; no N declaration states it for n records.
On the "exact criterion": for arbitrary block hypergraphs, existence of a whole is constraint satisfaction and has no structural characterization short of search; N says as much (Book I §5.4 limit; technical/09 §9.4 item 9, cyclic coupling). The open question should be narrowed, not carried as stated.

## Residual question and next discriminator
1. One-directional running-intersection lemma over `Cascade.JoinTree.RelTree`: root relation nonempty and every parent tuple has a child tuple agreeing on shared coordinates ⇒ `FullJoin` nonempty. Small, not in N.
2. n-fold joint realization: for a list of readouts over one key, sequential `IRect` of each prefix with the next ⇒ any same-key choice of values is jointly realized. Lean target over `Cascade.Assembly.IRect`.
3. Narrowed open question: bounded-width elimination with a proved bound (N technical/09 §9.4 item 9), instead of "a necessary and sufficient gluing criterion".
