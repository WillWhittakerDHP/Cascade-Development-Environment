# Lifts of a relation to selections, and matching

Some sources and some targets have been selected, and a relation says which source may be paired with which target. Every selected source can be given an allowed target of its own, no target used twice. Have the two selections been matched?

Not yet. One source and two allowed targets already separate the two readings: the source has a target of its own, and one target is left over. Giving every source its own target is an *assignment*. A *matching* also uses every target. On finite selections the difference is exactly the equation |U| = |V|, and Hall's condition decides the assignment and nothing more. The account states both readings, says what Hall's condition and equal size each contribute, and then asks what can be said about one pair: whether some whole matching uses it, and whether every one does. Both questions depend on which whole matchings are admitted, and a test that is exact for all allowed matchings can fail once a further law removes some of them.

## The lifts {#lifts}

### Four ways to lift a relation {#lifts-four}

A relation R : A → B → Prop relates members. Selections U ⊆ A and V ⊆ B are related through R in several different ways, adopted in `Organization.Lift`: some pair is related, every pair is related, every member of U reaches V (and the converse, every member of V is reached), and the two selections are matched.

{{lean Organization.Lift.Ex Organization.Lift.All Organization.Lift.Cov Organization.Lift.CovR Organization.Lift.Matching}}

The adopted `Matching` asks for a bijection of U onto V inside R. Two further conditions are named beside it: each member of U has exactly one partner in V, which strengthens coverage; and the same in both directions, which strengthens matching.

{{lean Organization.Lift.Func Organization.Lift.RelBij}}

### What follows from what {#lifts-implications}

The implications among some-pair, every-pair and coverage need a premise about emptiness. On an empty U every pair is related and every member is covered while no pair exists.

{{lean Organization.Lift.all_empty_left Organization.Lift.cov_empty_left Organization.Lift.not_ex_empty_left}}

Every-pair gives coverage when V is inhabited, and coverage gives some-pair when U is inhabited. Both premises are needed.

{{lean Organization.Lift.cov_of_all Organization.Lift.ex_of_cov Organization.Lift.Bicover.all_not_cov_empty}}

Exactly one partner gives coverage, and a relation that restricts to a bijection contains a matching.

{{lean Organization.Lift.func_cov Organization.Lift.relBij_matching}}

A matching covers in both directions, and an assignment covers its sources, with no further premise.

{{lean cov_of_assignment covR_of_matching}}

Converses fail. In the adopted example three sources and three targets cover each other in both directions and cannot be matched, because two of the sources are allowed only the same target. The same relation covers without giving each source exactly one partner, and two points with every pair allowed are matched by a relation that is not a bijection. The same three sources are covered and have no assignment (§hall-assignment).

{{lean Organization.Lift.Bicover.bicover_no_matching Organization.Lift.Bicover.cov_not_func Organization.Lift.Bicover.matching_not_relBij}}

> [!note] lifts-kept-with-the-card
> The rest of the calculus of the four lifts is adopted and is not restated here: variance, duality under converse and negation, distribution over unions and intersections, the image forms of some-pair and coverage, composition of some-pair, every-pair and coverage through a middle selection (the meeting theorem and its witnesses), that a converse route is not symmetry, routes between regions, and the reading of an edge between wholes, which does not say which lift is meant.
> The card `t28hjgfy` remains the account of those, with `pb5tb7x7`, `srt7j5nf`, `bhzkk762` and `ap98epcf` for passage through a middle whole and region routes. They form a subject of their own: what a lift of a composite says about the middle. This subject takes from them only what matching needs.
> from: t28hjgfy pb5tb7x7 srt7j5nf bhzkk762 ap98epcf

## Two readings of "matched" {#two-readings}

The relation restricted to the two selections is a relation between them, and the first reading asks for an injection inside it: every selected source gets an allowed selected target, and no target is given twice.

{{lean restr Assignment}}

The second reading is the adopted `Matching`. It is the stronger one.

{{lean assignment_of_matching}}

One source and two targets, every pair allowed: the source can be assigned a target, and the two selections cannot be matched.

{{lean assignment_not_matching}}

> [!premise] say-which-reading
> A text that says "matching" has to say which of the two it means before Hall's condition is used for it. The corpus keeps the name `Matching` for the adopted bijective lift and calls the injective reading an assignment.
> The adopted prose of Book II §4.1 describes the matching lift as an injective assignment and cites Hall for it, beside the bijective `Organization.Lift.Matching`. Whether the prose or the definition should change is for the release process; the objection `sh79jsfg` stays open on that point. The obligation `smqpg49a`, which first asked which matching Hall's condition characterizes, is retired and carried in `t28hjgfy`. Nothing below depends on how it is settled, because both readings are stated.
> from: sh79jsfg smqpg49a

## Hall's condition and equal size {#hall}

### What Hall's condition decides {#hall-assignment}

For a finite set s of sources, `nbhd R s` is the set of targets allowed to at least one of them. Hall's condition says that every finite set of sources has at least as many allowed targets as it has members. The adopted theorem, taken from Mathlib, is about two whole finite carriers and an injection: Hall's condition holds exactly when every source can be given an allowed target of its own.

{{lean Organization.Lift.nbhd Organization.Lift.matching_iff_hall}}

On the whole carriers an assignment is that injection.

{{lean assignment_univ_iff}}

For selections the condition is read on the restricted relation. On finite selections it holds exactly when an assignment exists.

{{lean assignment_iff_hall}}

So Hall's condition is the exact criterion for the first reading. It says nothing about targets left over. In the adopted example it fails; the proof takes the two sources that share their only target.

{{lean Organization.Lift.Bicover.hall_fails Organization.Lift.Bicover.no_injective_matching}}

### What equal size adds {#hall-equal-size}

On finite selections a matching is an assignment between selections of the same size: an injection between finite sets of equal size is onto.

{{lean matching_iff_assignment_card}}

Together, on finite selections: the selections can be matched exactly when Hall's condition holds and they have the same size.

{{lean matching_iff_hall_card}}

The two conditions do different work. Hall's condition is about the relation: it fails when some set of sources is short of targets, and that set is the obstruction. Equal size is about the selections alone and does not mention the relation. Neither implies the other. One source with two allowed targets has an assignment, hence Hall's condition, and unequal sizes (`assignment_not_matching`, in §two-readings). Two sources allowed only the same one of two targets have equal sizes and no assignment (the first factor in `composite_assignment_neither_factor`, in §composition).

> [!limit] equal-size-is-a-finite-criterion
> For infinite selections an assignment between selections of the same size need not give a matching. On the natural numbers, with n allowed only the target n + 1, the two selections are the same set, every source has its own target, and no matching exists because the target 0 is never used.
> grounds: assignment_equal_size_not_matching

{{lean assignment_equal_size_not_matching}}

> [!argued] hall-stated-for-finite-selections
> Hall's condition is stated here for finite selections only. For infinite selections the condition on finite sets of sources does not give an assignment without a further hypothesis.
> Witness: one source allowed every one of the targets b₁, b₂, …, and for each i a source allowed only bᵢ. Every finite set of sources has at least as many allowed targets as members. No assignment exists, because whichever target the first source takes is the only target of another source. The usual further hypothesis is that each source has finitely many allowed targets. Neither the witness nor that form is in Lean here.

## One pair {#pairs}

### The admitted matchings {#pairs-family}

A whole matching of U onto V is an equivalence between them. Those that use only allowed pairs form a family, and the selections can be matched exactly when that family is inhabited.

{{lean Allowed matching_iff_allowed_nonempty}}

An investigation may admit fewer than all of them. A further law on whole matchings (a parity, a count, a condition tying several pairs together) admits only some. The definitions take any family Γ of whole matchings of U onto V; in this section and the next two, Γ is a family of allowed matchings, Γ ⊆ `Allowed R U V`. What can be said about a single pair is said relative to the admitted family. A pair is *possible* when some admitted matching uses it, and *necessary* when there is an admitted matching and every one uses it.

{{lean Possible Necessary}}

A necessary pair is possible, a possible pair of a family of allowed matchings is allowed, and a source has at most one necessary target.

{{lean Necessary.possible Possible.allowed Necessary.unique}}

Allowed, possible and necessary are three different grades. With two sources and two targets and every pair allowed except one, the pair opposite the forbidden one is allowed and not possible, and the pair false ↦ true is necessary. A possible pair need not be necessary either: with every pair allowed, the identity uses the pair true ↦ true and the exchange of the two targets does not.

{{lean allowed_not_possible possible_not_necessary}}

> [!premise] the-empty-family
> When no matching is admitted, no pair is possible and no pair is necessary. "Every admitted matching uses the pair" is then true of every pair, which is why the definition of necessary asks for an admitted matching first.
> The inherited account calls the necessary grade "warranted" and makes the same choice.
> from: dc49m9zp smqpg49a

{{lean empty_family}}

### Testing a pair among all allowed matchings {#pairs-tests}

When every allowed matching is admitted, each grade has a test that asks only whether a matching exists: of smaller selections for possible, under a smaller relation for necessary.

Among all allowed matchings, a pair is possible exactly when it is allowed and the selections with its two endpoints removed can still be matched. One direction restricts a matching that uses the pair. The other adjoins the pair to a matching of the remainder.

{{lean matching_remainder_of_mem exists_allowed_of_remainder possible_iff_remainder}}

On finite selections the remainder is decided by Hall's condition and equal size, so among all allowed matchings a pair that is allowed and not possible has an obstruction that can be shown: a set of the remaining sources short of targets, or a difference in size.

{{lean possible_iff_hall_remainder}}

Among all allowed matchings, a pair is necessary exactly when the selections can be matched and cannot be matched once that one pair is no longer allowed. Forbidding the pair removes exactly the matchings that use it.

{{lean without allowed_without necessary_iff_deletion}}

## Further laws on whole matchings {#laws}

The tests of the last section are for the family of all allowed matchings, and each statement there names `Allowed R U V`. For an admitted family cut down by a further law, part of this survives and part does not.

Admitting fewer matchings makes fewer pairs possible, and keeps every necessary pair necessary as long as something is still admitted.

{{lean Possible.mono Necessary.anti}}

The remainder test still refutes: a pair that fails it is possible under no law.

{{lean Possible.remainder}}

It no longer confirms. Two sources, two targets, every pair allowed, and the law admits only the identity (read on two points as the even permutations). The pair that the identity does not use is allowed, its remainder can be matched, and it is not possible. In the other direction the law makes a pair necessary that was not necessary before.

> [!limit] remainder-test-under-a-law
> For a family restricted by a further law, passing the remainder test does not make a pair possible, and a pair can be necessary under the law without being necessary among all allowed matchings. The obstruction in the example is the law: the one matching that would complete the pair is not admitted. Read as parity, it is the sign of the completing matching; no statement here mentions sign. It is not a set of sources short of targets: the pair passes the remainder test, which on finite selections is Hall's condition with equal size, so no deficient set shows it.
> grounds: remainder_test_fails_under_a_law
> from: wj7yn3df

{{lean remainder_test_fails_under_a_law}}

The deletion test, run on the relation alone, changes the other way. While something is admitted it still confirms: a pair that passes it is necessary among all allowed matchings and so necessary under the law. It no longer refutes: in the example the pair the identity uses is necessary under the law, and the selections can still be matched without it.

What does hold for every admitted family is the statement of the two grades in terms of which sets of pairs carry an admitted matching, in the next section. It keeps the law inside the family and so gives no test that looks only at the relation. In that form the deletion test is exact again under every law: a pair is necessary exactly when the allowed pairs carry an admitted matching and no longer carry one once that pair is withdrawn.

> [!open] laws-keeping-the-pair-test
> For which further laws does a test of the Hall kind stay exact for a single pair: a pair is possible exactly when it is allowed and some condition on the remainder holds that a deficient set can refute? Candidates are laws expressible by flows or by matroid intersection. Under the even-permutation law, what is the complexity of deciding whether a pair is possible, and is there a readable obstruction in place of a deficient set?
> The inherited question has narrowed this. With every pair allowed, the parity law cannot be seen by any placement of at most n − 2 points, and the first placement realized only by odd permutations has n − 1 points; so the open case is a restricted relation. Its Lean (`Research.A008.Obstruct`) is recorded there as written with the check pending, and is not carried here. The card also records a survey of abstracts and secondary sources saying that deciding whether a bipartite graph has a perfect matching of prescribed sign is polynomial; whether that settles pair extension under the even law, and what readable certificate of failure it gives, is not known to the memory.
> from: j9ge9cfa

## Admitted matchings as grounds {#grounds}

This section is where the subject meets *Support, exclusion and withdrawal*. That subject asks which withdrawals a conclusion survives, for any upward-closed family of sufficient sets, in terms of the family's minimal members, its grounds. Here the stock is a set of pairs, and a set of pairs is sufficient when some admitted matching uses only pairs from it.

The words are that subject's. A ground is a minimal sufficient set. A stock is complete when every sufficient set inside it contains a ground. A family is compact when every sufficient set has a finite sufficient subset.

{{use IsGround Grounds MinComplete Compact}}

In this section the admitted family Γ may be any family of whole matchings of U onto V. The relation can sit in either of two places: in the family, when Γ contains only allowed matchings and the stock is all pairs; or in the stock, when Γ is whatever a law admits and the stock is the set of allowed pairs.

The graph of a whole matching is its set of pairs. Different matchings have different graphs, and no graph contains another, because each source has one target.

{{lean graph mem_graph eq_of_graph_subset isAntichain_graphs}}

A set of pairs *carries* the admitted family when it contains the graph of an admitted matching. The family of carrying sets is the upward closure of the graphs.

{{lean Carrying mem_carrying_iff}}

For the family of all matchings, the allowed pairs carry it exactly when the selections can be matched, and a graph lies inside the allowed pairs exactly when its matching is allowed.

{{lean edges graph_subset_edges matching_iff_edges_carrying}}

The upward closure of a family of sets none of which properly contains another is a construction of the withdrawal subject, and what is known about it is stated there once: its grounds are the generating sets, every member contains one, and what is left of a stock after a withdrawal is still a member exactly when some generating set inside the stock avoids what was withdrawn.

{{use Generated isGround_generated_iff minComplete_generated generated_survives_iff}}

So the grounds of the carrying family are the graphs of the admitted matchings, and every stock of pairs is complete for it. No finiteness is used, and the family may be restricted by any law.

{{lean isGround_carrying_iff minComplete_carrying}}

A set C of pairs still carries an admitted matching after the pairs Y are withdrawn exactly when some admitted matching lies inside C and uses no pair of Y.

{{lean carrying_survives_iff}}

The withdrawal subject's criterion for one premise says: for an upward-closed family and a stock complete for it, the stock without one premise fails to suffice exactly when the premise lies in every ground inside the stock. When nothing in the stock suffices, both sides hold of every premise; the existence clause in the definition of necessary removes that case.

{{use single_dies_iff}}

A pair is necessary exactly when there is an admitted matching and withdrawing that one pair leaves none: the criterion, together with existence. A pair is possible exactly when it lies in some ground, which uses only the description of the grounds.

{{lean necessary_iff_single_withdrawal possible_iff_mem_ground}}

Those two statements are on the stock of all pairs, with the relation in the family. With the relation in the stock, forbidding a pair is withdrawing it from the allowed pairs, and the allowed pairs carry an admitted family exactly when some admitted matching is allowed.

{{lean edges_without edges_carrying_iff}}

So the deletion test of §pairs-tests is this criterion on the stock of allowed pairs, and in that form it is exact under every law. Whatever family a law admits, a pair is necessary among the admitted allowed matchings exactly when the allowed pairs carry an admitted matching and the allowed pairs without that pair do not; equivalently, when an admitted matching is allowed and the pair lies in every ground inside the allowed pairs. With every matching admitted this is the deletion test as §pairs-tests states it.

{{lean necessary_iff_withdrawn_from_edges necessary_iff_in_every_allowed_ground}}

> [!note] what-the-two-subjects-share
> What matching takes from the withdrawal subject is its general part: grounds of an upward-closed family, completeness of a stock, and the survival criterion. It does not use the adopted exclusion objects of `Cascade.Support` (situations, premises, answers); a set of pairs carrying a matching is not presented here as an exclusion.
> The criterion costs little here, since a carrying set is by definition one that contains a ground, and the statements of this section are short for that reason. What they add is the identification: necessary is essential, possible is membership in a ground, and both hold for any admitted family. The deletion test for a necessary pair is the criterion itself, read on the stock of allowed pairs.
> What is particular to matching is elsewhere: Hall's condition with equal size, on finite selections and with every matching admitted, as a certificate that a ground exists inside the allowed pairs; and the remainder test for a possible pair, which removes both endpoints where a withdrawal removes only the pair. A law on whole matchings says nothing by itself about matchings of the remainders, and that test does not survive a law (§laws).

> [!limit] carrying-family-not-compact
> Completeness of the carrying family does not come from finite sufficient sets. For the family of all matchings of the natural numbers onto themselves, the carrying family is not compact (in the proof, every set that carries a matching is infinite), while every stock of pairs is complete for it.
> grounds: not_compact_carrying minComplete_carrying

{{lean not_compact_carrying}}

## Matching through a middle selection {#composition}

Two relations compose through a middle selection V: a is related to c when some member of V is related to both.

{{lean Organization.Lift.compVia}}

Matchings compose through the middle selection, and so do assignments. A matching followed by a coverage covers.

{{lean Organization.Lift.matching_compVia assignment_compVia Organization.Lift.cov_compVia_of_matching}}

Neither composition has a converse, in either reading. One point is matched to one point through a middle selection of two points, and neither factor is a matching.

{{lean Organization.Lift.MatchingComposition.composite_matching_no_factor composite_matching_neither_factor}}

For assignments: two sources both allowed only the first of two middle points, which is allowed both targets, while the second middle point is allowed none. The composite assigns the two sources different targets, the first factor cannot separate its sources, and the second has nothing for the second middle point.

{{lean composite_assignment_neither_factor}}

A matching followed by a coverage need not be a matching.

{{lean Organization.Lift.MatchingComposition.matching_cov_not_matching}}

Nor need an assignment followed by a coverage be an assignment, on the same two factors: the identity on two points, then a relation allowing every middle point only one of the two targets. The composite allows each source only that target, so no injective choice lies inside it. The composite still covers; what fails is that different sources get different targets.

{{lean assignment_cov_not_assignment}}

## Beyond this treatment {#beyond}

> [!note] counting-matchings
> For finite carriers of equal size the number of bijections inside a relation is the permanent of its 0–1 matrix, so there a matching of the whole carriers exists exactly when the permanent is positive. This is a research result (`Research.SpanMult.card_matchings_eq_permanent`) in the account of span multiplicity, about whole carriers and not connected to selections; it is not carried here and nothing above uses it.
> from: tdtx2qd2

> [!note] matching-outside-the-relational-calculus
> The inherited note argues that some-pair, every-pair and coverage can be written in the calculus of relations, with the selections as relations from a point, and that matching cannot, being a statement about number. The inherited finding on invariance says under which maps each lift is preserved, and a third reads the lifts as faces of the two Galois connections of a relation. None of the three is restated here.
> from: dpdy99y2 zc5q4spz sx9vtkb3

> [!open] matching-as-a-first-order-sentence
> The inherited obligation records that writing `Matching` as a first-order sentence about the relation is exact only for a restricted family (two-member regions, in the Lab's encoding). The record predates 1.0.1 and has not been rechecked here. A claim or experiment that uses such a sentence has to state that hypothesis or prove exactness for its family. The obligation is open.
> from: wn7twxf2

> [!note] readable-obstructions
> A deficient set of sources is a short, checkable reason why a pair is not possible among all allowed matchings (§pairs-tests). The inherited finding places this among extension problems in general: readable obstructions come from a duality of the class, deciding extension is NP-complete for general finite constraint systems, and the Hall violator is the readable case for the all-different constraint. That account stays with its card.
> from: bn6h2c67

> [!open] what-a-composite-forces-of-its-factors
> The passage on composition (§composition) shows that neither factor of a composite matching or assignment need itself be one. It does not ask which weaker property of a factor the composite does force. Raised by the Archivist's preservation return for CE-32; not examined here.
