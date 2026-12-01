# Cascade — Prior art and notation

The books build on several bodies of existing mathematics and borrow one representation of
questions.  This file states, source by source, what is taken, where it is formalized, how Cascade's
own notions relate to it, and where they do not.  The three bodies of mathematics (§1–§3, §5) are
formalized in modules of `Cascade.PriorArt`, which import only Mathlib and state the definitions in
the source's notation; every comparison with Cascade's notions is a separate theorem in
`Cascade.Correspondence`.  The borrowed representation of questions (§4) is used directly in
`Inquiry.Resolution`, with self-contained proofs.


## How each borrowed notion is used

| notion | source | standing here |
|---|---|---|
| higraph `(B, σ, π, E)`, `σ⁺`, cycle-freeness, orthogonal components, atomic blobs, models, the binary `⊗` | Harel 1988, appendix | **formalized as printed** (`Cascade.PriorArt.Harel`) |
| the clause defining `E_M` | Harel 1988, appendix | **formalized as printed**, as a property of a relation on the meanings of the set-of-entries reading below |
| reflexive descendants `σ*` and the reflexive disjointness clause | — | **a variant of this work**, proved strictly stronger than the printed clause; not required |
| the set-of-entries reading of the `kₓ`-fold and nested product | — | **one reading fixed here**: it takes the printed binary definition literally (`{s, s} = {s}`) and realizes by flattening the associativity stated in the discussion of Fig. 5; the notation does not force it |
| label-ordered, nested meaning `OrdMeans`; constituency; finite presentations | — | **Cascade's own**, related to the source by theorems (`Cascade.Correspondence.Harel`) |
| partitions and refinement | Stanley | **Mathlib's**, proved equal to the textbook definitions |
| a question as the partition its answer induces | Groenendijk and Stokhof 1984 | **used as stated**, for answer partitions on admissible worlds, with a presupposition block of Cascade's own |
| a question as the states that resolve it | Ciardelli, Groenendijk and Roelofsen 2018 | **used directly**, with self-contained proofs (`Inquiry.Resolution`) |
| semantics of an incomplete object, certain answers, information order | Libkin 2015 | **formalized as stated** (`Cascade.PriorArt.Incomplete`); Cascade's families may be empty, which Libkin's database domains exclude |
| answer fields, verdicts, refusals, families of completions and their algebra, readings and adequacy | — | **Cascade's own**; their relation to certain answers is a theorem, not an identification |

Two rival readings are kept apart rather than chosen silently: the printed disjointness clause and
the reflexive one (both decided, the second strictly stronger), and the relation `E_M` on meanings and
the tagged relation `EMtag` on blob–meaning pairs (the second always satisfies the clause; it is not a
relation on meanings).

---

## 1. Higraphs — D. Harel, *On Visual Formalisms* (1988)

D. Harel.  On visual formalisms.  *Communications of the ACM* 31(5) (1988) 514–530.  The formal
definitions are in the appendix "Formal Definition of Higraphs" (printed pp. 528–529); the reading
of products is discussed with Fig. 5 (p. 517).

### Formalized as printed (`Cascade.PriorArt.Harel`)

| Harel | Lean |
|---|---|
| higraph `H = (B, σ, π, E)`; `π(x)` an equivalence relation on `σ(x)` | `Higraph` (σ returns sets, π a `Setoid` on `σ x`) |
| `σ⁰(x) = {x}`, `σⁱ(x) = ⋃_{y ∈ σ^{i-1}(x)} σ(y)` (`i ≥ 1`) | `sigmaPow` (indexed from `σ⁰`) |
| `σ⁺(x) = ⋃_{i ≥ 1} σⁱ(x)`; restriction `x ∉ σ⁺(x)` | `sigmaPlus`, `CycleFree` |
| (not printed by Harel; notation of this work) reflexive variant `σ*(x) = ⋃_{i ≥ 0} σⁱ(x)` | `sigmaStar` (`sigmaStar_eq_insert`; `sigmaPlus_ne_sigmaStar`) |
| orthogonal components: classes of `π(x)`; `kₓ` | `SameComponent`, `components` (`components_isPartition`), `Partitioned` |
| no two subblobs in different components share strict descendants | `OrthogonalDisjoint` |
| atomic blobs `A = {x ∣ σ(x) = ∅}` | `atoms` (`atoms_nonempty`) |
| model `M = (D, μ)`, `μ : A → 2^D`, disjoint on distinct atoms | `Model` |
| unordered product `S ⊗ T = {{s, t}}` | `uprod` (`uprod_comm`, `uprod_diag`) |
| `E_M`, printed as: `(μ(x), μ(y)) ∈ E_M` iff `(x, y) ∈ E` | the clause as a property of a relation on meanings: `InducesEdges`; see "The relation `E_M`" below |

### The extension of μ, and the reading fixed here

The appendix extends μ to compound blobs by

  `μ(x) = ⊗_{i=1}^{kₓ} ( ⋃_{y ∈ πᵢ(x)} μ(y) )`  (for `kₓ = 1`: `μ(x) = ⋃_{y ∈ σ(x)} μ(y)`),

with `⊗` printed as a binary operation on sets; the body text calls the product unordered and
associative.  The formula does not fix what a `kₓ`-fold product of sets that contain tuples is, or
what happens to coinciding entries.  `SetMeans` fixes one reading, the **set-of-entries
reading**: a product element is the set of its entries, and nested products are flattened.  The
notation does not force it.  On regions without partitioned blobs it is the union of
μ over the atomic blobs below (`setMeans_atom_iff_of_unpartitioned`).

### Cascade's own, and how it relates (`Cascade.FinHigraph`, `Cascade.Correspondence.Harel`)

| Cascade | relation to the source |
|---|---|
| `FinHigraph n`: blobs `Fin n`, subblob lists, component labels, edge list | `toSource` gives a Harel higraph; σ⁺, σ* (`mem_sigmaPlus_iff`, `mem_sigmaStar_iff`), components (`sameComponent_iff`), partitioning (`partitioned_iff`), atoms (`mem_atoms_iff`) correspond exactly; the executable descendant list is σ⁺ under the acyclicity check (`mem_desc_iff_sigmaPlus`); every π arises from some labelling (`pi_presentation_complete`) |
| `acyclicCheck` | decides cycle-freeness exactly (`cycleFree_iff_check`; `FinHigraph.acyclicCheck_iff`) |
| `disjointSource`, `disjointStar` | under the acyclicity check, decide the printed clause and the reflexive variant (`orthogonalDisjoint_iff`, `reflexiveOrthogonalDisjoint_iff`); the reflexive one is strictly stronger (`reflexive_strictly_stronger`) |
| list models with disjoint atomic values | Harel models (`toModel`) |
| `OrdMeans`: label-ordered, nested tuples | flattening gives exactly the set-of-entries reading, for every presentation (`setMeans_iff_exists_ordMeans`); the flattening is not injective (`degenerate_pair_collapses`, `ordered_triples_identified`, `forget_not_injOn`); at the top level of a two-component blob, forgetting order gives `U₁ ⊗ U₂` (`binary_forget_image`), injectively exactly when the unions share at most one element (`means_forget_injOn_iff`) |
| constituency (`ConstituentOf`) | π-blind (`constituent_pi_blind`); differs from meaning membership on partitioned blobs (`not_means_atom_of_partitioned`) and under annihilation (`annihilation`) |
| bearers and descriptions | not Harel's notions; related to blobs only through μ |

### The relation `E_M`

Read as the definition of a relation on (untagged) meanings, the printed clause can hold only when
`E` is compatible with equality of meanings — blobs with equal meanings have equal edges
(`EdgeCompatible`).  Formalized:

| statement | Lean (`Cascade.PriorArt.Harel`) |
|---|---|
| `EM` is the image `{(μ(x), μ(y)) ∣ (x, y) ∈ E}`; every edge relates the meanings of its ends | `EM`, `em_of_edge` |
| under compatibility, `(μ(x), μ(y)) ∈ EM` iff `(x, y) ∈ E` | `em_iff_of_compatible` |
| `EM` satisfies the clause iff `E` is compatible; some relation does iff `E` is compatible | `inducesEdges_EM_iff`, `exists_inducesEdges_iff` |
| injectivity of `x ↦ μ(x)` suffices | `edgeCompatible_of_injective` |
| countermodel: blob 0 with atomic subblobs 1 and 2 in one component, only edge `0 → 1`, `μ(1) = {d}`, `μ(2) = ∅` — cycle-free, orthogonally disjoint, disjoint atomic model; blobs 0 and 1 mean the same in this model only (because `μ(2)` is empty, which the appendix allows); `EM` relates μ(1) to itself though `(1, 1) ∉ E`, and no relation on meanings meets the clause; there are no partitioned blobs, so this does not depend on the product reading | `CounterEM.cycleFree`, `CounterEM.orthogonalDisjoint`, `CounterEM.em_not_edge`, `CounterEM.no_induced_relation` |
| on blob-tagged meanings `(x, μ(x))` the clause always holds | `EMtag`, `emTag_iff` |

`EdgeCompatible` is stated for the meanings of `SetMeans`, the set-of-entries reading.  A finite
presentation of the same obstruction in Cascade is
`Cascade.FinHigraph.Separations.edge_not_function_of_meaning`, and its source admits no relation on
meanings satisfying the clause (`Cascade.Correspondence.Harel.hedge_no_induced_relation`).
Cascade reads edges as relations between blobs and never passes through `E_M`.

### Not taken, not decided

* No element-level meaning of `E` is assigned; link meanings are supplied separately.
* Other readings of the product for coinciding entries (for example multisets) are not formalized;
  which reading Harel intended is not decided.
* Whether candidate bearers should be blobs is open: identifying a bearer with an atomic blob would
  forbid two descriptions modeled as two atomic blobs from co-referring
  (`Cascade.Examples.Organization.alias_encoding_violates_disjointness`).

---

## 2. Partitions — R. P. Stanley, *Enumerative Combinatorics*

R. P. Stanley.  *Enumerative Combinatorics*, vol. 1, 2nd ed.  Cambridge University Press, 2012.

| Stanley | Lean (`Cascade.PriorArt.Partition`) |
|---|---|
| a partition of `N`: nonempty, pairwise disjoint blocks covering `N` | Mathlib's `Setoid.IsPartition`, proved equal (`isPartition_iff_blocks`) |
| `P ≤ Q`: every block of `P` lies in a block of `Q` (finer is smaller) | Mathlib's `≤` on setoids, proved equal (`refines_iff_blocks`); bottom = singletons (`bot_rel_iff`), top = one block (`top_rel`) |

## 3. Questions as partitions — J. Groenendijk and M. Stokhof (1984)

J. Groenendijk, M. Stokhof.  On the semantics of questions and the pragmatics of answers.  In
F. Landman, F. Veltman (eds.), *Varieties of Formal Semantics*, Foris, Dordrecht, 1984, 143–170.

A question denotes the partition of indices induced by its answer function
(`Cascade.PriorArt.Partition.answerPartition`, `answerPartition_isPartition`); a question whose answer
is a function of another's is coarser (`ker_le_ker_comp`).

Cascade's partitions (`Cascade.Correspondence.Partition`): the answer partition of a question is the
partition induced by its three-valued answer on admissible worlds
(`answerSetoid_eq_answerPartition`), with a presupposition block of its own; co-reference partitions
only the denoting descriptions (`corefSetoid_iff`, `coref_isPartition`), and grouping all descriptions
by reference value would not (`ker_ref_not_coref`); orthogonal components partition subblobs.  These
partitions live on different carriers and are never identified.

## 4. Questions as issues — I. Ciardelli, J. Groenendijk, F. Roelofsen (2018)

I. Ciardelli, J. Groenendijk, F. Roelofsen.  *Inquisitive Semantics.*  Oxford University Press, 2018.

A question is represented by the information states that resolve it (`Inquiry.Resolution.Issue`).
Proved here: polar questions are partition questions, the special case `partIssue f`
(`polar_eq_partIssue`); over a finite set of situations an issue (covering and downward closed,
`IsIssue`) is a partition issue exactly when its resolving states are closed under overlapping
unions (`partition_iff_overlapClosed`); a mention-some question on three situations with two
witnesses is not (`mentionSome_not_partition`), and neither is the core's `which` question on the
input `IB` (`Inquiry.which_not_partition`).

## 5. Certain answers — L. Libkin, *How to Define Certain Answers* (2015)

L. Libkin.  How to define certain answers.  *Proceedings of IJCAI 2015*, 4282–4287.  The terms
"possible" and "certain" answers go back to S. Abiteboul, P. Kanellakis, G. Grahne, *TCS* 78(1)
(1991) 159–187, and representation systems to T. Imieliński, W. Lipski, *JACM* 31(4) (1984)
761–791; these are cited bibliographically.

| Libkin | Lean (`Cascade.PriorArt.Incomplete`) |
|---|---|
| semantics `⟦x⟧` of an incomplete object | `Semantics` |
| answers `Q(⟦x⟧)` | `answers` |
| classical certain answer `cert∩(Q, x) = ⋂ Q(⟦x⟧)` (§1) | `certInter`, the intersection of the image (`certInter_eq_sInter_image`); `certInter_empty`: vacuous on an empty family |
| Boolean queries, `true = {()}` (§6) | `CertainB`, `certInter_bool_iff` |
| information ordering, written `x ⊑ y` here: `⟦y⟧ ⊆ ⟦x⟧` (§3) | `InfoLE`; certain answers grow along it (`certInter_mono_info`) |

Relation to Cascade (`Cascade.Correspondence.Incomplete`): with `⟦I⟧` the admissible family of an
input, Cascade's answer field is Libkin's set of answers (`field_eq_image`), and the verdict is a
function of it (`semanticAnswer_eq_ofField`).  For single-valued questions, *determined a* ↔ certain
answer `{a}`, *no admissible situation* ↔ certain answer = everything, *underdetermined* ↔ certain
answer empty (`semanticAnswer_determined_iff_certVal`, `semanticAnswer_noAdmissible_iff_certVal`,
`semanticAnswer_under_iff_certVal`); the certain answer forgets which answers occur
(`certVal_forgets`).  For polar questions without presupposition the verdict is the pair of certain
answers to the body and to its negation (`semanticAnswer_tt_iff`, `semanticAnswer_tt_under_iff`).

Not identified: Cascade's families may be empty and are not Libkin's database domains, which require
nonempty semantics and read inconsistency through repairs; an inconsistent input makes every answer
classically certain, while Cascade reports that nothing is admissible (`semanticAnswer_inconsistent`).
Verdicts are not certain answers as objects or as knowledge, not a representation system, and not a
closed- or open-world semantics.

---

## 6. Further sources used by the two books

Each row states what is taken, how it corresponds to the formalization, and what is this work's own.

| source | used in | taken | correspondence | this work's own |
|---|---|---|---|---|
| J. Riguet, *Relations binaires, fermetures, correspondances de Galois*, Bull. SMF 76 (1948) | Book I §10, `Cascade.Assembly.eqRep_iff_difunctional` | difunctional relations | proved: equality of single readouts represents exactly the difunctional relations | the interface reading; the shared-witness route |
| P. Freyd, A. Scedrov, *Categories, Allegories* (1990) | Book I §10, `Cascade.Relational` | relational composition, converse, maps, kernels | relations as predicates; no allegory is formalized | middle exchange, its shape and its instances; not claimed to be a Beck–Chevalley condition |
| J. van Benthem, bounded morphisms (back and forth conditions) in modal correspondence theory | Book I §10, `Back`, `RightSat`, `LeftSat` | the back condition | `back_iff_rightSat` | its role as a local sufficient condition of middle exchange |
| G. Birkhoff, *Lattice Theory* (polarities); B. Ganter, R. Wille, *Formal Concept Analysis* (1999) | Book II §1, `Organization.Incidence.polarity_gc` | the Galois connection of an incidence | proved | the separation of overlap, connection, same contents and identity |
| P. Hall, *On representatives of subsets*, J. London Math. Soc. 10 (1935) | Book II §4, `matching_iff_hall` | the marriage criterion | via Mathlib `Finset.all_card_le_biUnion_card_iff_existsInjective` | the lifts of relations and their composition through regions |
| N. N. Vorob'ev, *Consistent families of measures and their extensions*, Theory Probab. Appl. 7 (1962) | Book I §10 | marginals without a joint | an instance is proved | — |
| C. Beeri, R. Fagin, D. Maier, M. Yannakakis, *On the desirability of acyclic database schemes*, J. ACM 30 (1983) | Book I §10, `Cascade.JoinTree.RelTree.extends_of_consistent`, `projection_eq` | join trees: pairwise consistency on tree edges gives global consistency | **adapted and proved** for a given join tree with running intersection in a local rooted form; the equivalence of the characterizations of acyclicity is not formalized | the boundary countermodels `Gap.consistent_without_join`, `Triangle.no_join_tree` |
| E. C. Freuder, *A sufficient condition for backtrack-free search*, J. ACM 29 (1982) | Book I §5, `Cascade.TreeFamily.Forest.extend_complete`, `Tree.feasibleAt_of_consistent` | tree-structured constraint networks: directional/arc consistency gives backtrack-free search | **adapted and proved** for listed local values on a rooted tree, at every node by rerooting | separator at every node; counted messages; reuse along a path |
| M. Yannakakis, *Algorithms for acyclic database schemes*, VLDB (1981) | Book I §10 | semijoin reduction on join trees | **adapted**: the passes compute the reduced relations exactly; costs are counted compatibility evaluations, not the paper's bounds; the output join is not computed | — |
| C. C. Chang, H. J. Keisler, *Model Theory* (3rd ed. 1990): homomorphisms and isomorphisms of structures; preservation of positive existential sentences under homomorphisms (the easy direction of the classical preservation theorems); monotonicity of formulas in symbols occurring positively | Book I §11–12, `Cascade.Language.Hom.sat_of_posEx`, `Cascade.Language.Iso.sat_iff`, `Cascade.Language.sat_polarity` | the notions and the easy preservation direction | proved for the many-sorted language with partial constants of `Cascade.Language` | families, fields and verdicts over families of interpretations; interval supply.  Extremal decision is the bracket theorem (next row) for the homomorphism preorder, not new mathematics |
| elementary order theory: a predicate monotone along a preorder is an up-set; a relation and its reflexive–transitive closure have the same up-sets (see e.g. B. A. Davey, H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge University Press, 2002, on up-sets and down-sets) | Book I §7, `Cascade.Bracket` | the bracket theorem and its converse | proved for an arbitrary relation (`Cascade.Bracket.exists_iff`, `Cascade.Bracket.forall_iff`, `Cascade.Bracket.twoSearch_iff`, `Cascade.Bracket.mono_iff_closure`) | the reading as a decision principle for families — two evaluations in place of a search — and its instances (inclusion, homomorphism, polarity) |
| A. K. Chandra, P. M. Merlin, *Optimal implementation of conjunctive queries in relational data bases*, Proc. 9th ACM STOC (1977) 77–90: the canonical database of a conjunctive query; the query holds in a database iff its canonical database maps homomorphically into it | Book I §12, `Cascade.Language.Table.sat_canon_iff` | the canonical query of a finite structure | **adapted and proved** for tables whose domains are subsets of one carrier, with partial names and tuples possibly outside every domain: visibility and an inhabited carrier are needed, and both are necessary (`Cascade.Language.Table.canon_defines_iff`, `Cascade.Language.Table.canon_needs_inhabited`) | visibility and the visible part; definability of the homomorphism upset of a table (`Cascade.Language.Table.definable_iff`); the converse of extremal decision |
| A. Atserias, A. Dawar, P. G. Kolaitis, *On preservation under homomorphisms and unions of conjunctive queries*, J. ACM 53(2) (2006) 208–237: on finite structures, homomorphism preservation reduced to a bound on the size of the minimal models of a preserved sentence | Book I §12 *Limit* | — | **not formalized**; `Cascade.Language.upset_defined` would be the last step of that reduction where the minimal models are visible tables over a nonempty carrier | — |
| B. Rossman, *Homomorphism preservation theorems*, J. ACM 55(3) (2008): a first-order sentence preserved under homomorphisms on finite structures is equivalent there to an existential-positive one | Book I §12 *Limit* | — | **not proved**; cited only.  Finiteness of the minimal models is a consequence of the theorem, not its route | — |
| T. Imieliński, W. Lipski, *Incomplete information in relational databases*, J. ACM 31(4) (1984) 761–791: certain and possible answers over the worlds an incomplete database represents | Book I §7, `Cascade.Approximation` | possible answers are those of some represented world; certain answers those of every world | **related, not formalized**: the inner and outer fields of a bounded family are proved to be the least and greatest fields of the families between the bounds (`Cascade.Approximation.field_attained`) | bounds as families, the one-sided answer, and approximation as inquiry about the family |
| P. Cousot, R. Cousot, *Abstract interpretation: a unified lattice model for static analysis of programs*, POPL (1977) 238–252: sound over-approximation | Book I §7 | a sound outer approximation answers exclusions safely | **related, not formalized**: outer exclusion is safe and outer possibility may be spurious (`Cascade.Approximation.excluded`, `Cascade.Approximation.outer_possibility_spurious`) | the inner bound and the exact characterization of what a pair of bounds settles |
| J. W. Chinneck, E. W. Dravnieks, *Locating minimal infeasible constraint sets in linear programs*, ORSA J. Computing 3(2) (1991) 157–168: the deletion filter; U. Junker, *QuickXplain*, AAAI (2004) | Book I §9, `Cascade.Support.shrink` | drop each constraint whose removal keeps infeasibility, to obtain one minimal infeasible set | **adapted**: the filter for any monotone test, proved to return a minimal set (`Cascade.Support.shrink_minimal`); for exclusions of answers, not only infeasibility | supports of determinations with a witness; essential = in every support (`Cascade.Support.essential_iff_forall_support`) |
| P. Buneman, S. Khanna, W.-C. Tan, *Why and where: a characterization of data provenance*, ICDT (2001): minimal witnesses of a query answer | Book I §9, §12 | an answer explained by minimal sets of source facts | **related, not formalized**: supports are minimal premise sets of an exclusion; possibility is explained by witnesses, never by premises (`Cascade.Language.Listed.explain_sound`) | the three verdicts as exclusions, and the role of the witness for determinations |
| R. Fagin, P. Kolaitis, R. Miller, L. Popa, *Data exchange: semantics and query answering*, Theor. Comput. Sci. 336 (2005): universal solutions; certain answers of unions of conjunctive queries by evaluation on a universal solution | Book I §12, `Cascade.Language.extremal_decision` | the principle that a member mapping homomorphically into every member decides positive existential questions | a reading, not a formalization of data exchange: the theorem here is stated for arbitrary families with a bottom and a top | the top half, the verdict over a family, and the presentation sandwich as an instance |
| M. H. van Emden, R. A. Kowalski, *The semantics of predicate logic as a programming language*, J. ACM 23(4) (1976) 733–742: the least model of a set of Horn clauses, reached by forward chaining from the facts | Book I §12, `Cascade.Language.Rule.least_mem`, `Cascade.Language.Rule.least_le`, `Cascade.Language.Rule.guard_iff_nonempty`, `Cascade.Language.IntervalSpec.closure_iff` | the least model by forward chaining | **standard; adapted to the polarity order**: inside an interval family the least member along a positive orientation is the forward-chaining closure of the known tuples, and the family is nonempty iff that closure stays among the possible tuples; for implications the closure is computed by reachability (`Cascade.Language.Reach.mem_reach_iff`) | the interval family and its guard; necessity of oriented formulas decided at that member |
| A. Horn, *On sentences which are true of direct unions of algebras*, J. Symbolic Logic 16 (1951) 14–21: Horn sentences are preserved under direct products; T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th ACM STOC (1978) 216–226: the Horn ("weakly negative") and dual-Horn ("weakly positive") classes of Boolean relations, closed under componentwise conjunction and disjunction respectively | Book I §12, `Cascade.Language.Clause.meet_mem`, `Cascade.Language.Clause.horn_forall_iff`, `Cascade.Language.Clause.dualHorn_exists_iff`, `Cascade.Language.Implication.horn_toClause_iff`, `Cascade.Language.Implication.lower_eq_meet` | closure of the models of Horn clauses under meets, and of dual-Horn clauses under joins | **standard; adapted to the polarity order**: "at most one literal rises along `pol`" replaces "at most one positive literal", and the meet is taken pointwise along `pol` inside an interval family, where it is a member and decides necessity; for implications it is the constructed closure–interior member | the reading as which half of extremal decision a constraint keeps; the no-decider theorems (`Cascade.Language.no_possibility_decider`, `Cascade.Language.no_necessity_decider`) and the boundary countermodels of `Cascade.Language.Boundary` |
| B. Aspvall, M. F. Plass, R. E. Tarjan, *A linear-time algorithm for testing the truth of certain quantified Boolean formulas*, Inf. Process. Lett. 8(3) (1979) 121–123: the implication graph of a set of 2-clauses, a clause `a ∨ b` giving the arcs `¬a → b` and `¬b → a`, and satisfiability read off reachability | Book I §12, `Cascade.Language.Reach.mem_reach_iff`, `Cascade.Language.IntervalSpec.closure_iff`, `Cascade.Language.IntervalSpec.interior_iff`, `Cascade.Language.IntervalSpec.guardB_iff` | reachability along the implications of 2-clauses | **standard; adapted to the polarity order**: only implications between ground atoms (one negative and one positive literal) are admitted; forced tuples are those reachable forward from the known ones, excluded tuples those reachable backward from the impossible ones, and the guard is that no forced tuple is impossible; the strongly-connected-component algorithm and its linear time are not used (reachability iterates passes, at most `k + 1` passes of `k` examinations) | the class test on symbols (`Cascade.Language.IntervalSpec.fits_iff`) and the verdict by three evaluations at constructed tables |
| K. G. Larsen, B. Thomsen, *A modal process logic*, Proc. 3rd IEEE LICS (1988): modal transition systems with *must* and *may* transitions; G. Bruns, P. Godefroid, *Generalized model checking: reasoning about partial state spaces*, CONCUR 2000: a property of a partial model checked over all its completions, which can differ from checking it at the extreme completions | Book I §12 (interval supply), §15 (intervals of suppliers, `Cascade.Examples.Supplied.interval_mixed`) | — | **related, not formalized**: an interval of known and possible entries is a partial structure in their sense, and the verdict over all members is their "generalized" reading; no result of these papers is used or proved here | the exact verdict over an interval, its extremal decision under polarity, and the refusal of contradictory intervals |



---

## Notation conventions

* σ, π, E, μ, ⊗ are used only for Harel's notions.
* `≤` between partitions is refinement (finer is smaller); `⊑`, this work's symbol for Libkin's information ordering, is used only for it.
  They run in opposite directions with respect to "more information".
* `⟦I⟧` denotes the admissible family of an input, in Libkin's notation for the semantics of an
  incomplete object; unlike his, it may be empty.
* Everything else — descriptions, bearers, existence, constituency, the label-ordered meaning,
  attributed reports and policies, the admissible family, verdicts and refusals, listed families,
  stand-ins, presentations, typed accounts, joint families and every procedure — is Cascade's own.
