# Reference 2 — Families, answer fields and their operations

The general mathematics of Book I, Chapters 2 and 4–9, with every theorem: answer fields over arbitrary
families; listed families and guarded verdicts; conservative extension of vocabulary; decomposition,
products and coupled chains; tree-structured families with their counted work and the reuse of stored messages,
and join trees of relations; views, zoom and hub coupling; hulls; readings of an open parameter; and the
paired operation entries — each operation with its counterpart, its standing and what it loses.

## 2.1 Modules

<!-- BEGIN GENERATED: moduledoc Cascade.Verdict -->
### Cascade.Verdict — answers, possible-answer sets, semantic verdicts, procedure outcomes

* `Ans` — the answer to a *polar question with a presupposition*: `yes`, `no`, or
  `inapplicable` (the presupposition fails in that interpretation).  `inapplicable` is an
  answer value of one interpretation; it is **not** "false" and not "no admissible world".
* `Poss` — which answers occur over the admissible family (three Booleans).
* `Verdict` — the *semantic* classification of a `Poss`: `noAdmissible` (empty family, a
  guard, never an answer), `determined a`, or `underdetermined p` (≥ 2 answers occur).
* `Outcome` — what a *procedure* returned: a verdict, or `unsupported` / `exhausted`, which
  carry no semantic claim (distinct constructors from `verdict`).
<!-- END GENERATED: moduledoc Cascade.Verdict -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Field -->
### Cascade.Answer.Field — what an answer is: the possible answers over a family of completions

A question is read over a declared family `Γ` of admissible complete situations ("completions").
For a question `q : M → A` with an **arbitrary** answer type `A`, the exact answer is the
**answer field** `Cascade.Answer.Field Γ q = q '' Γ`: the set of answers the question takes in the
completions of the family.  This module states, at that generic level, what the field can be:

* empty, exactly when the family is empty (`Field.eq_empty_iff`) — *no admissible situation*,
  never a vacuous certainty;
* a single answer (`Field.Determined`, `Field.determined_iff`): the family is nonempty and every
  completion gives that answer;
* two or more answers (`Field.Underdetermined`, `Field.underdetermined_iff`): two **realized**
  completions give different answers;

and exactly one of the three holds (`Field.trichotomy`, `Field.determined_not_underdetermined`).
Being an image, the field obeys four laws — monotone, unions, the trace law, locality (`Field.mono`,
`Field.union`, `Field.comp`, `Field.congr`) — and comparing two families by every question is comparing
the families (`Field.subset_iff_forall`, `Field.eq_iff_forall`), while one fixed question is not enough
(`Field.fixed_question_blind`).
On explicitly listed finite families the field is what the listed evaluator computes
(`Field.mem_listedAnswers_iff`, `Field.listedEval_noAdmissible_iff`,
`Field.listedEval_determined_iff`, `Field.listedEval_underdetermined_iff`).

The polar answers `Cascade.Ans` and their classification `Cascade.Verdict` are the case
`A = Cascade.Ans` over the admissible interpretations of an input.  How operations on the family
change the field is `Cascade.Family`.
<!-- END GENERATED: moduledoc Cascade.Answer.Field -->

<!-- BEGIN GENERATED: moduledoc Cascade.Family -->
### Cascade.Family — operations on families of completions, and what they do to answer fields

The operations of a declared family `Γ` and their contracts on the answer field
(`Cascade.Answer.Field`), each next to its operation:

* **accept** evidence or a premise — `restrict`: the field can only shrink
  (`restrict_field_sub`), a determined answer survives unless the evidence empties the family
  (`restrict_determined`), and the family before cannot be recovered from the family after
  (`restrict_not_injective`);
* **split** on a case — the field is the union of the branches' fields (`split_field`), and the
  branches restore the family exactly (`split_merge`);
* **materialize** one completion — its answer is in the field (`materialize_mem`) but does not
  answer for the family (`materialize_not_exact`);
* **revise** a hypothesis — no monotone contract (`revise_not_monotone`);
* **expand** the description by added vocabulary — `expand`: conservative when every completion
  has an expansion (`expand_field`); that premise is necessary in general (`expand_needs_premise`),
  equivalent to preserving all questions (`expand_cover_iff`, `expand_all_questions_iff`), and not
  necessary for one fixed question (`expand_fixed_not_necessary`);
* **view** — a question that factors through a view is answered on the image (`field_view`);
* **pair** two questions — the joint field lies inside the product of the separate fields
  (`pair_field_sub`), can be strictly smaller (`pair_field_strict`), and is the product exactly for
  product families (`pair_field_product`): correlated alternatives are not their marginals;
* **hull** — the hulls of families of sets and the two-search theorem are `Cascade.Family.Hull`.

Nothing here constructs a family from physical evidence; the families are declared.
<!-- END GENERATED: moduledoc Cascade.Family -->

<!-- BEGIN GENERATED: moduledoc Cascade.Family.Hull -->
### Cascade.Family.Hull — hulls of families of sets, and the two-search principle

For a family whose members are sets, the **hull** is the pair of its intersection and its union, and the
**concretization** of a pair `(L, U)` is the interval of sets between them; they form a Galois connection
(`hull_gc`).  Searching only the intersection and the union decides a monotone question soundly in both
directions (`hull_sound_yes`, `hull_sound_no`), and exactly — for **every** monotone question — iff the
family contains both (`twoSearch_exact_iff`); intervals do (`interval_bot_top`, `interval_exact`).  The hull of
a correlated family is sound but not complete (`hull_not_complete`, `hull_closure_strict`).

These are the inclusion instance of the bracket theorem and its converse (`Cascade.Bracket.decides`,
`Cascade.Bracket.twoSearch_iff_of_preorder`): antisymmetry turns "equivalent to a member" into membership
of the intersection and the union.  The module is separate from `Cascade.Family`, whose operations do not
need the bracket theorem.
<!-- END GENERATED: moduledoc Cascade.Family.Hull -->

<!-- BEGIN GENERATED: moduledoc Cascade.Family.Fitting -->
### Cascade.Family.Fitting — generic consumers of declared families: future behaviour, restriction and expansion

* **Future behaviour.**  A consumer that wants future answers supplies a transition contract
  `next : M → Set M` (possible next situations).  The future question `q` is then answered over
  the expanded family (`future_field`).  Present answers survive if every present completion has a successor
  (`present_preserved`); without that premise a present answer can silently change
  (`Cascade.Family.expand_needs_premise`).  Different contracts give different future answers on the same
  present family (`future_needs_contract`; for a single present world with functional transitions,
  and a gate that holds after one transition and fails after the other, see
  `Combined.future_needs_transitions`).
* **Observations and laws** restrict the family (`Cascade.Family.restrict`; field shrinks,
  `Cascade.Family.restrict_field_sub`); **definitions** expand it, conservatively only under the
  every-completion-expands premise (`Cascade.Family.expand_field`).
* **Organization and present state are not orthogonal in general.**  With
  organization-free constraints the stand-in's (organization, world) family is a product
  (`product_of_orgFree`); an organization-dependent constraint can correlate them (this is not
  stated as a theorem here).
<!-- END GENERATED: moduledoc Cascade.Family.Fitting -->

<!-- BEGIN GENERATED: moduledoc Cascade.Listed -->
### Cascade.Listed — guarded verdicts over an explicitly listed finite family

A *listed family* is a finite list `ws : List W` of admissible situations, and a *question* is
any total map `q : W → A` into an arbitrary answer type `A`.  The guarded verdict of `q` over
`ws` is computed from the set of answers that actually occur:

* `noAdmissible` — the family is empty.  This is a guard, never an answer: an empty family
  certifies neither `a` nor its negation;
* `determined a` — the family is nonempty and every member answers `a`;
* `underdetermined l` — at least two different answers occur (`l` lists them, without
  repetition).

Two layers are kept apart:

* `Verdict A` is what the family semantically settles;
* `Outcome A` is what an evaluating *procedure* returned: a verdict, a one-sided answer
  (`a` *if* anything is admissible), or a refusal (`unsupported`, `exhausted`).  A refusal
  carries no semantic information (`unsupported_uninformative`).

Everything here is executable (`List`, `DecidableEq A`), and the evaluator is proved equal to
the declarative guarded semantics (`eval_noAdmissible_iff`, `eval_determined_iff`,
`eval_underdetermined_iff`).  The set-level counterpart, for families that need not be finite or
listed, is the answer field `Cascade.Answer.Field`; `Cascade.Answer.Field.listedEval_determined_iff` and its companions
prove that the two agree on listed families.
<!-- END GENERATED: moduledoc Cascade.Listed -->

<!-- BEGIN GENERATED: moduledoc Cascade.Listed.Extension -->
### Cascade.Listed.Extension — adding vocabulary to a listed family, and when old answers survive

An *expansion* interprets new vocabulary in every situation of a base family: each base
situation `w` is replaced by the pairs `(w, x)` with `x ∈ I w`.  The *reduct* forgets the new
vocabulary.  Old questions are asked of the expanded family through the reduct.

* **Expansion is conservative** for every old question — same determined answers, same possible
  answers, same emptiness — *provided every base situation has at least one expansion*
  (`conservative_expansion`).
* The premise is necessary: a *total* new name over a situation with no bearers has no
  expansion, and an open old question becomes determined (`empty_expansion_not_conservative`).
  A *partial* name (which may fail to denote) always has an expansion
  (`partial_name_conservative`).
* A **law** that restricts the expanded family may legitimately change old answers
  (`law_changes_old_answer`): conservativity is a property to prove, not a consequence of only
  adding vocabulary.

`Contract` bundles what an extension must supply: an interpretation of the new vocabulary, its
admissibility law, a question, an evaluator with a soundness proof against the semantic
evaluator, a cost function, and a declared conservativity status with its proof obligation.
(The pattern — one base signature, one
expansion, a satisfaction condition holding definitionally — is modelled on, but is not, an
institution in the sense of Goguen and Burstall.)
<!-- END GENERATED: moduledoc Cascade.Listed.Extension -->

<!-- BEGIN GENERATED: moduledoc Cascade.Decomposition -->
### Cascade.Decomposition — projections, products and coupled chains of listed families

When a family of situations is assembled from parts, some questions can be answered from a part
alone and some cannot.  All statements are about the generic listed evaluator
`Cascade.Listed.eval`; `Agree` compares verdicts up to the order in which possible answers are
listed.

**Projection and independent products.**

* **Exact projection** (`eval_proj`): for *any* joint family, coupled or not, a question reading
  one coordinate has the verdict it has over the projection of the family.
* **Product locality** (`eval_prod_fst`, `eval_prod_snd`, `eval_cartesian_coord`): over an
  independent product of nonempty factors, a question about one factor has that factor's verdict,
  computed without materializing the product.  The premise is necessary: an empty factor removes
  every situation (`prod_premise_needed`).
* **Marginal products** never produce a wrong *determined* answer on a nonempty joint family
  (`marginal_product_sound`); their failure is a false `underdetermined` verdict
  (`corr_cross_query`).  Evaluating one factor while ignoring the coupling fails differently: when
  the coupled family is empty, a factor alone can give a determined answer where the truth is that
  nothing is admissible (`emptyCoupling_local_vs_joint`, `emptyCoupling_interface`).
* **Under-approximation** (dropping admissible situations) can produce a wrong determined answer
  (`under_wrong_definite`); over-approximation can only hide one (`over_hides_definite`).

**Coupled chains.**  Subsystems `f₀, …, f_{m-1}` coupled by a constraint `c` between neighbours
form the joint family `{as ∈ f₀ × … × f_{m-1} | c(aᵢ, aᵢ₊₁)}` (`joint`), a proper subset of the
product.  A chain is a path, and a path is a tree (`Cascade.TreeFamily`): the chain's results are
the tree's, read on paths.  Backward messages are the exact feasible sets of the path read as a tree
(`heads_eq_feasible`, `mem_heads`); forward messages are the backward messages of the reversed chain
under the converse constraint (`fwd_eq_heads_reverse`, `mem_fwd`).  The chain seen from a position
is a tree with two subtrees, the prefix read backwards and the suffix (`sepTree`); the procedure
`proj` is the tree procedure on it (`proj_eq_feasible`), and the **separator theorem** (`mem_proj`)
— the exact feasible values at any position, from two sides that interact only through the separator
value — is the tree separator theorem (`Cascade.TreeFamily.Tree.mem_feasible`).  Any question about
that position has the verdict it has over this projection (`eval_chain_local`).  The backward pass costs at most `Σ |fᵢ|·|fᵢ₊₁|` constraint evaluations
(`headsCost_le`).  A cycle is not a chain: closing an odd cycle of "different" constraints leaves
no admissible situation, while the chain procedure, which cannot see the closing constraint,
reports an open question (`odd_cycle_not_chain`).
<!-- END GENERATED: moduledoc Cascade.Decomposition -->

**Counted work of a chain.**  The chain seen from a position is the tree `sepTree`, and the counted form of the tree
procedure on it computes the same list as `proj`, within the sum of the products of neighbouring list sizes
(`Cascade.Decomposition.proj_count`; the backward pass alone, `Cascade.Decomposition.headsCost_le`).  `proj` as written
evaluates the forward and backward messages inside its filter, once for every value of the position; its own
evaluations are not counted.

<!-- BEGIN GENERATED: moduledoc Cascade.TreeFamily -->
### Cascade.TreeFamily — tree-structured families of listed parts

Parts sit at the nodes of a finite tree; each part has a finite list of local values and each edge a
compatibility between the values at its two ends.  The **joint family** is the set of assignments of
one local value per node satisfying every edge compatibility (`Forest.Fits`, `Tree.Fits`), listed
explicitly by a reference enumeration (`Tree.joint`, `Tree.mem_joint`).  The tree is rooted and
given by children lists (`Forest`, `Tree`); a node is addressed by a path of child indices.

* **Upward messages** (`Forest.msgs`): each subtree's message is its exact set of feasible root
  values, computed bottom-up, each message once (`Forest.admits_msgs_iff`, `Forest.msgs_eq_trees`).
* **The separator theorem** at the root (`Tree.separator`, `Tree.separator_fits`): the exact
  feasible values at the root are its local values compatible, for each subtree, with that subtree's
  message; the subtrees interact only through the root's value (`Forest.exists_fits_iff`).
* **Every node is a root.**  Rerooting (`Tree.rotate`, `Tree.reroot`) preserves the family:
  the values a node takes over the admissible assignments are the feasible root values of the tree
  rerooted there (`Tree.reroot_fits`), whose subtrees are the node's own subtrees and the rest of the
  tree seen from the node (`Tree.reroot_kids`).  Hence the separator theorem at every node
  (`Tree.separator_at`, `Tree.mem_feasibleAt`) and **local fields** at every node: any question about
  one node has the verdict it has over that node's exact feasible values (`Tree.eval_local`,
  `Tree.eval_local_at`); the procedure `Tree.fieldAt` refuses exactly on paths naming no node.
* **Global consistency, constructively**: every surviving value extends to an admissible assignment
  by a top-down pass without backtracking (`Tree.extend_of_feasible`, `Tree.extendAt_of_feasibleAt`).
  Pairwise consistency on the edges is global consistency (`Tree.feasibleAt_of_consistent`); one
  direction of consistency is not enough (`downward_not_enough`).
* **Counted work**: the procedure carries a counter of the compatibility evaluations it actually
  performs (`Tree.feasibleCount`, `Tree.feasibleAtCount`); the counter is at most
  `Σ_{edges uv} |D_u|·|D_v|` (`Tree.feasibleCount_snd_le`, `Tree.feasibleAtCount_snd_le`; rerooting
  keeps the edges, `Tree.work_reroot`), and the bound is attained (`Star.bound_attained`).  The
  explicit joint family can be exponentially larger (`Star.large_family_small_messages`).
* **Reuse of stored messages** (`Forest.cache`): after the local values of one node change, refreshing
  only the messages on the path from that node to the root and reusing every other stored message
  gives exactly the messages of the changed family (`Forest.cache_updateIn`, `Tree.refreshFeasible_eq`);
  subtrees off that path are unchanged (`Tree.sub_update_of_not_prefix`); a stale message on the path
  gives a wrong answer (`Stale.stale_on_path`).
* Correlation: two nodes can be open separately and correlated jointly through a shared witness; the
  product of their exact local fields does not see it (`Witness.correlated`).

The coupled chains of `Cascade.Decomposition` are the paths of this theory: the chain seen from a
position is a tree with two subtrees (`Cascade.Decomposition.sepTree`), and the chain's separator
theorem is the tree's (`Cascade.Decomposition.mem_proj`).
<!-- END GENERATED: moduledoc Cascade.TreeFamily -->

<!-- BEGIN GENERATED: moduledoc Cascade.Assembly.JoinTree -->
### Cascade.Assembly.JoinTree — tree families as assemblies; join trees of relations

**Tree families amalgamate at every node.**  Cutting the family of a tree at a node, with the node's
value as interface value, the parts on either side of the node amalgamate (`Tree.amalg_cut`,
`Tree.amalg_at`): the family is the fibre product of the two halves over the node's value
(`Tree.cut_image`), so the field equation of `Cascade.Assembly.fieldEq_iff_amalg` holds for every
inside and outside evidence (`Tree.fieldEq_cut`).  An edge cuts the family into two halves that share
no node and are joined by the edge's compatibility (`Tree.fits_edge_join`); a single interface value
at an edge would require that compatibility to be difunctional (`Cascade.Assembly.eqRep_iff_difunctional`).

**Join trees of relations.**  Relations (lists of tuples `K → V` over named coordinates, with a
schema) are placed at the nodes of a tree (`RelTree`); neighbours must agree on their shared
coordinates (`RelTree.toTree`, a tree family).  The **full join** is the set of global tuples whose
restriction to each schema is a tuple of that relation (`RelTree.FullJoin`).  **Running
intersection** is stated at each node for its subtrees (`RelTree.RunningIntersection`).

* Every tuple of the full join comes from an admissible assignment of the tree family, without
  running intersection (`RelTree.fits_of_fullJoin`); under running intersection every admissible
  assignment glues into a tuple of the full join (`RelTree.fullJoin_of_fits`).
* Hence the reduced relation at any node — the node's exact feasible tuples, computed by the tree
  passes — is the projection of the full join (`RelTree.project_fullJoin`); under pairwise
  consistency on the tree edges every tuple of every relation extends to the full join, and the
  projection of the full join onto any relation is that relation (`RelTree.extends_of_consistent`,
  `RelTree.projection_eq`).
* **Without running intersection** these fail: three relations on a path, one coordinate, one tuple
  each, consistent on every edge, with an empty full join (`Gap.consistent_without_join`); the cycle
  of three inequalities on a path, likewise (`Triangle.path_consistent_without_join`, Vorob'ev's cyclic
  marginals `Cascade.Assembly.CyclicMarginals.cyclic`), and no tree whose three nodes carry the
  schemas `{0, 1}`, `{1, 2}`, `{2, 0}` has running intersection, for every shape, rooting and order
  of children (`Triangle.no_join_tree`, with `Triangle.shape3`).
<!-- END GENERATED: moduledoc Cascade.Assembly.JoinTree -->

<!-- BEGIN GENERATED: moduledoc Cascade.Abstraction -->
### Cascade.Abstraction — views, products of local families, zoom, and hub coupling

Four distinctions about answering a question through a coarser description:

1. **A sufficient view exists semantically** when `q = q' ∘ α` on the family; then the verdict
   of `q` equals the verdict of `q'` on the image family (`eval_view`).
2. **The view must be applied to the joint family.**  The product of the marginals of a
   correlated family is not that family and can lose a determined answer
   (`marginals_not_sufficient`).  A question about one factor of a product family keeps its local
   verdict only when the other factor is nonempty; an empty factor leaves no admissible
   situation, never a certain answer (`local_needs_global_guard`).
3. **Zooming a graph** along a map of its nodes (the quotient relation `zoomRel`) is sound for
   non-reachability (`zoom_sound_unreachable`), exact for reachability when every fibre is
   internally connected (`zoom_exact`), and can invent passage otherwise (`zoom_spurious_path`).
   A view that is sufficient for the current family need not remain sufficient after an update
   (`one_shot_not_update_stable`), and a zoom that is exact for unbounded reachability can still
   shorten walks (`zoom_bounded_false_path`).
   A proposition that differs between two observationally equal situations is not a function of
   the observations (`nonidentifiable`).
4. **Hub coupling.**  For a star — one hub value compatible with one value per leaf — the possible
   hub values are computed exactly by checking each leaf separately, without enumerating the
   joint family (`mem_hubPossible`, `star_consistent_iff`), at cost `|hubs| · Σ |leaf lists|`.
<!-- END GENERATED: moduledoc Cascade.Abstraction -->

<!-- BEGIN GENERATED: moduledoc Cascade.Answer.Readings -->
### Cascade.Answer.Readings — answer fields under readings of an open parameter

A **reading space** `Space X Sig A` describes a family whose admissibility and answers depend on
how an open parameter — a domain slot whose meaning a contract bounds but does not fix — is read
at each member:

* `base x` — the **stratum**: the members on which a reading is judged (for joint questions, the
  members some reading of the slots admits, `Form.Joint.JInput.Potential`);
* `within x σ` — the reading `σ` lies within the slot's contract at `x`;
* `cons x σ` — the constraints that read the slot hold at `x` under `σ`;
* `ans x σ` — the answer at `x` under `σ`.

Three kinds of reading are kept apart:

* a **completion-relative reading** (`Relative M`) chooses, for every member of the stratum, a
  reading within that member's contract; different members may be read differently;
* a **family-fixed reading** (`Fixed σ`) uses one value at every member;
* a reading **uniform through an observation** `π` (`Factors π M`) depends on a member only through
  what `π` shows of it — the shape of one rule (one formula) evaluated member by member, which can
  take different values at different members.

Faithfulness is judged on the stratum, never on the members a reading itself admits:
`selfFaithful_unsound` shows that the circular test certifies a false field.

#### The exact criterion

`invariant_iff`: all completion-relative readings give one answer field iff every answer that some
reading realizes at some member of the stratum (`Possible`) is **forced** at some member — every
reading within the contract there satisfies the constraints and gives that answer (`Forced`).  The
common field is then the set of possible answers (`field_eq_possible`).  An answer that is possible
but not forced is in the field of one relative reading and not in that of another (`contested`).
Both sides are computed member by member — which answers some reading realizes at a member, which
answers are forced at a member — and then pooled over the stratum; the criterion compares the two
pools, so an answer possible at one member may be forced only at another (`invariant_not_pointwise`).

If at some member of the stratum no reading lies within the contract, there is no relative reading
at all: invariance then holds vacuously, and so does every `Forced a`.  An adequacy standard built
on invariance must therefore also ask that some reading — in Cascade, the supplied one — be
relative (`Form.Joint.JInput.SuppliedRelative`).  A verdict shared by every relative reading is
invariance (`invariant_of_verdicts`), since a polar verdict determines its field
(`field_eq_of_verdict_eq`).

#### Inclusions and separations

* `pointwise_forced`: the pointwise fragment satisfies the criterion; `invariant_not_pointwise`:
  the converse fails.
* `invariant_fixedInvariant`: completion-relative invariance implies family-fixed invariance;
  `fixedInvariant_not_invariant`: the converse fails; `fixed_may_not_exist`: a contract may admit no
  family-fixed reading at all.
* `invariant_uniformInvariant`: completion-relative invariance implies invariance over the readings
  uniform through any observation; `fixed_factors`: family-fixed readings are uniform;
  `uniform_not_fixed`: a reading uniform through an observation that forgets part of each member,
  taking both values, where no family-fixed reading exists (`Factors id` alone would say nothing:
  every reading factors through the identity);
  `uniformInvariant_not_invariant`: every uniform reading gives one field while a non-uniform
  relative reading does not — refusing under the completion-relative standard is then conservative,
  not a proof that no uniform rule could answer.
* `exEmpty`, `exShift_differ`: an empty family under one faithful reading and a nonempty one under
  another; two nonempty families with different possible answers.

For polar answers, `verdict` classifies a field; under invariance every relative reading has the
verdict of the possible answers (`verdict_of_invariant`), and the three cases — no admissible
member, determined, underdetermined — are the same under every reading
(`verdict_noAdmissible_iff`, `verdict_determined_iff`).
<!-- END GENERATED: moduledoc Cascade.Answer.Readings -->

<!-- BEGIN GENERATED: moduledoc Cascade.Exact -->
### Cascade.Exact — the declarative answer from a finite list of interpretations

The admissible family of a core input is never finite (worlds are arbitrary functions), so the
declarative answer `semanticAnswer` is not computed by enumeration.  It *can* be computed from any
finite list of admissible interpretations that is **answer-exact**: every admissible
interpretation gives the answer of some listed one (`AnswerExact`, `semanticAnswer_of_exact`).
On such a list the declarative answer is the verdict of the generic listed evaluator
(`semanticAnswer_listedEval`).

A Boolean question over any listed model encodes a polar question when the encoded family is
answer-exact (`Translates`); then the model's verdicts are the core's
(`translate_determined`, `translate_underdetermined`).  `cover_tt` and `cover_tt_const` are the
usual ways to establish answer-exactness for presupposition-free questions.
<!-- END GENERATED: moduledoc Cascade.Exact -->


## 2.2 Information and possibility transformations

**How an operation entry reads.**  *Carrier* — the types the operation acts on.  *Relationship* — what it
does, stated against its counterpart (inverse, converse, dual, adjoint) when there is one.  *Standing* —
*proved* (a kernel-checked theorem); *refuted* (a countermodel shows the statement fails); *conditional*
(proved under the stated premises, refuted without them); *not provided* (the counterpart would be
meaningful but no operation is defined); *by inspection of the definition*.  *Premises* — what the proof
needs and whether a procedure checks it.  *Preserved / Lost* — what can and cannot be recovered.
*Consequence* — what a user of the operation must do because of the above.  *Lean* — the declarations;
*(countermodel)* marks a refutation.

### split / merge; restrict / (no inverse)

* **Carrier:** Set M → …
* **Relationship:** Merging a split restores the family exactly; restriction (accepting evidence) has no inverse from the result.
* **Standing:** proved
* **Lost:** excluded alternatives
* **Consequence:** Same pattern as at the abstract level.
* **Lean:** `Cascade.Family.split_merge`, `Cascade.Family.restrict_not_injective` (countermodel)

### expand / projection

* **Carrier:** Set M → (M → Set X) → Set (M × X)
* **Relationship:** Coverage (every old completion has an expansion) is equivalent to preservation of the separating identity question (expand_cover_iff) and to preservation of every old question (expand_all_questions_iff). For one fixed question it is sufficient, not necessary (expand_fixed_not_necessary).
* **Standing:** proved
* **Premises:** nonempty expansions
* **Lean:** `Cascade.Family.expand_field`, `Cascade.Family.expand_needs_premise` (countermodel), `Cascade.Family.expand_cover_iff`, `Cascade.Family.expand_all_questions_iff`, `Cascade.Family.expand_fixed_not_necessary` (countermodel)

### supplyPresent / supplyAbsent vs Widens (revision)

* **Relationship:** Supplies of an edge in known ∪ possible are restrictions (commuting, idempotent). The implemented revision is a widening: every old completion survives and answers may change. General hypothesis revision is broader (may remove and add possibilities) and is not claimed to widen.
* **Standing:** proved (family level)
* **Premises:** supplyPresent e needs e ∈ known ∨ e ∈ possible (not checked; for an edge outside known ∪ possible the supply is a revision, not evidence)
* **Preserved:** the declarations as data (the stand-in record keeps the change)
* **Lost:** from the restricted family alone, the excluded completions
* **Consequence:** Evidence and hypothesis revision are different operations, with different reuse rules.
* **Lean:** `Cascade.Standin.supplyAbsent_family`, `Cascade.Standin.supplyPresent_family`, `Cascade.Standin.Refine.supplyAbsent_comm`, `Cascade.Standin.Refine.supplyAbsent_idem`, `Cascade.Standin.Refine.widen_family`, `Cascade.Examples.Standin.revise_changes_answer`, `Cascade.Family.restrict_not_injective` (countermodel)

### expose / redC (reduct)

* **Carrier:** Pres → Pres; Comp → Comp
* **Relationship:** redC maps completions of the exposed presentation into completions of the old one and answers old questions identically; onto for parts of unsettled existence.
* **Standing:** proved
* **Premises:** ExposeOK (w open, parts fresh, mentions declared, struct, term)
* **Preserved:** identity of the whole; old referents
* **Lost:** which part a leaf belongs to
* **Consequence:** decomposition without rewriting old answers
* **Lean:** `Form.Pres.expose_red`, `Form.Pres.expose_ans`, `Form.Pres.expose_cover`

### attach / attachS vs the whole-level connection

* **Carrier:** Pres → Pres
* **Relationship:** resolving an attachment restricts; the per-part alternatives of a closed whole cover the old family exactly.
* **Standing:** proved
* **Premises:** struct; part declared
* **Preserved:** whole-level possibility
* **Consequence:** no attachment to every part
* **Lean:** `Form.Pres.attach_sub`, `Form.Pres.attach_split`, `Form.Pres.alts_exact`

### closeB / openBnd

* **Carrier:** Pres → Nat → Pres
* **Relationship:** closing restricts, opening widens; they are not inverse evidence operations: opening is a scope revision.
* **Standing:** proved
* **Consequence:** closure must be declared
* **Lean:** `Form.Pres.closeB_sub`, `Form.Pres.openBnd_sup`


## 2.3 Views, abstraction, refinement and information loss

### hull ⊣ conc

* **Carrier:** Set (Set E) ⇄ (Set E)ᵒᵈ × Set E
* **Relationship:** hull_gc with consumer Cascade.Standin.askHull; hull is not complete and its closure is strict.
* **Standing:** proved
* **Preserved:** bottom and top
* **Lost:** interior alternatives
* **Consequence:** One of two Galois connections with a consumer; the other is catalogue withdrawal, used by `Prep.prepare_mono`.
* **Lean:** `Cascade.Family.hull_gc`, `Cascade.Family.hull_not_complete` (countermodel), `Cascade.Family.hull_closure_strict` (countermodel), `Cascade.Standin.askHull`

### Combined.project / Combined.lift; materialize

* **Carrier:** CWalk ⇄ SW (summary)
* **Relationship:** project: hidden walk ⇒ summary connection; lift: summary connection ⇒ existence of a walk (Prop, not an executable materializer); summary is not adjacency. Materializing one alternative is sound, not exact.
* **Standing:** proved (existence); not provided (constructive witness materializer)
* **Premises:** known finite ungated interior
* **Preserved:** least hidden length per port pair
* **Lost:** interior structure
* **Consequence:** A witness-producing lift is not provided; `lift` is an existence theorem.
* **Lean:** `Combined.project`, `Combined.lift`, `Combined.summary_exact`, `Combined.summary_not_adjacency` (countermodel), `Cascade.Family.materialize_mem`, `Cascade.Family.materialize_not_exact` (countermodel)

### joint field / product of marginals

* **Carrier:** Set M → (M → A) → (M → B) → Set (A × B)
* **Relationship:** Joint ⊆ product of marginals, strict in general, equal for independent products; `which` statuses lose the joint family.
* **Standing:** proved
* **Premises:** independence for equality
* **Preserved:** marginals
* **Lost:** correlation
* **Consequence:** No Cartesian lifting without an approximation contract.
* **Lean:** `Cascade.Family.pair_field_sub`, `Cascade.Family.pair_field_product`, `Cascade.Family.pair_field_strict` (countermodel), `Inquiry.Examples.which_marginals_lose_joint` (countermodel)

### local component / whole problem

* **Carrier:** Problem
* **Relationship:** Separated component plus global feasibility guard = semantic answer; dropping the guard is unsound.
* **Standing:** conditional
* **Premises:** checked separation; guard
* **Lean:** `Inquiry.local_eq_semanticAnswer`, `Inquiry.Examples.drop_remote_unsound` (countermodel)

### Standin → port thresholds (entry) / (no inverse)

* **Relationship:** The thresholds determine the possible answers of every single-pair gate-free question with ℓ ≤ ℓmax.
* **Standing:** proved (projection exact for its contract)
* **Premises:** loOK (unguarded in entry), gate-free, ℓ ≤ ℓmax
* **Preserved:** two least bounds per port pair
* **Lost:** members, interior edges, witnesses; gated meanings; bounds above ℓmax
* **Consequence:** A summary substitutes for structure under an explicit question contract. Witnesses come from the stand-in (`yesW`), not from the summary.
* **Lean:** `Cascade.Standin.Summary.summary_exact`, `Cascade.Standin.Summary.thr_spec`

### Γ p → its edge lists (Prod.snd) / (no inverse)

* **Relationship:** Sufficient for every edge-only question over an already given family; not for member counts; and learning that a hidden member is absent changes the edge family and can change a route answer (presence_changes_answer).
* **Standing:** proved / refuted (inverse)
* **Preserved:** edge lists
* **Lost:** which potential members are present
* **Consequence:** Route questions on a stand-in need no member decision; count questions do.
* **Lean:** `Cascade.Standin.Abstraction.presence_view_sufficient`, `Cascade.Standin.Abstraction.presence_view_loses_count` (countermodel), `Cascade.Family.field_view`, `Cascade.Examples.Standin.Presence.presence_changes_answer`

### top / bot (homomorphism order)

* **Carrier:** Pres → Comp
* **Relationship:** every completion maps into top; bot maps into every completion (resolved); both are completions — the homomorphism-order analogue of twoSearch_exact_iff.
* **Standing:** proved
* **Premises:** resolved, struct (for bot)
* **Consequence:** exact answers without enumeration
* **Lean:** `Form.Pres.ans_top`, `Form.Pres.bot_ans`


## 2.4 Exposition: questions as partitions, certain answers, listed families, decomposition, abstraction, operation families

The exposition below states each procedure's contract in prose, with its theorems; the module documentation above is the authoritative summary of each module.

### Questions, presuppositions and qualification

A polar question is a pair ⟨presupposition, body⟩ (`Cascade.Question`).  In an interpretation
where the presupposition holds, the answer is *yes* or *no* according to the body; where it fails,
the answer is **inapplicable** — a third value, not *no* (`Cascade.answerOf`).  Coding
presupposition failure as *false* merges it with *no*
(`Inquiry.Resolution.inapplicable_vs_no`, `Inquiry.Resolution.presup_vs_false`).

The formula language (`Cascade.Fml`) has denotation, reference to a specific candidate,
co-reference, modeled existence and attributes; the structural atoms supplied by organizations (Book II, §2) and `PRIOR_ART.md`
(constituent, member, component, reachability); calls of definitional laws; the connectives; and
qualified quantifiers `someQ κ p` and `allQ κ p`.  It contains no plumbing, electrical or thermal
laws: those are supplied.

**Qualification is interpreted inside each interpretation.**  `someQ κ p` says: some declared
description satisfying κ *in this world* satisfies `p`.  A candidate that fails κ in one
interpretation does not delete that interpretation from the family, which matters exactly when it
is uncertain whether the candidate qualifies.  Admissibility never mentions the question
(`Cascade.possible_indep_question`); imposing the qualification as a constraint instead is a
different input, and it can change the answer (`Cascade.filter_changes_answer`).  For listed
families the same distinction holds: filtering situations by a qualification changes the answer
to an *unrelated* question (`Inquiry.Resolution.qualification_not_filter`), and two
qualifications can select overlapping candidate sets, which then form a cover rather than a
partition (the set-level fact is `Inquiry.Resolution.qualifications_overlap`).

#### Questions as partitions, and questions that are not

The three answer values partition the admissible interpretations (`Cascade.answer_partition`):
the answer partition lives on worlds, not on descriptions.  It is the partition of the admissible
worlds induced by the answer function, in the sense of Groenendijk and Stokhof
(`Cascade.Correspondence.Partition.answerSetoid_eq_answerPartition`), restricted to the admissible
family and with a third, presupposition block.  A question whose answer is a function of another's
is coarser (`Cascade.Correspondence.Partition.answerSetoid_le_of_factor`; generally
`Cascade.PriorArt.Partition.ker_le_ker_comp`).  The core's answer partition is the kernel of the
presupposition-carrying answer map `Ans → Option Bool` (`Inquiry.Resolution.answerSetoid_eq_ker`).

Not every question is a partition.  An **issue** is the set of information states that resolve
it (`Inquiry.Resolution.Issue`), following inquisitive semantics; a partition question is the
special case `partIssue f`.  Over a finite set of situations, an issue (covering, downward closed)
is a partition issue **exactly when** its resolving states are closed under overlapping unions
(`Inquiry.Resolution.partition_iff_overlapClosed`).  A *mention-some* question — resolved by a
state that establishes some witness — can fail this: on three situations with two witnesses it does
(`Inquiry.Resolution.mentionSome_not_overlapClosed`), so no total answer map, of any answer type,
has its resolution conditions (`Inquiry.Resolution.mentionSome_not_partition`).  The core's
`which κ p` questions can be of this kind: on the input `IB` the `which` issue is not a partition
(`Inquiry.which_not_partition`).  Because `which` questions are not partition questions in general, the polar
procedure refuses them rather than answering them as polar questions.  `technical/03_reference_and_evidence.md` gives the inquiry layer's own treatment of
`which`.

#### Five partitions, never identified

Partitions are Mathlib's, and Mathlib's are the textbook ones: nonempty, pairwise disjoint blocks
covering the carrier (`Cascade.PriorArt.Partition.isPartition_iff_blocks`), ordered by refinement
with the finer partition below (`Cascade.PriorArt.Partition.refines_iff_blocks`).  Five partitions
occur, on four kinds of carrier:

| partition | carrier | Lean |
|---|---|---|
| orthogonal components π(x) | immediate subblobs σ(x) of one blob | `Cascade.PriorArt.Harel.Higraph.π`; presented by `Cascade.FinHigraph.piRel` |
| co-reference in one world | the *denoting* descriptions of that world | `Cascade.Correspondence.Partition.corefSetoid` |
| answer partition of a question | admissible worlds | `Cascade.answerSetoid` |
| reference partition of a description | admissible worlds, by the description's referent | `Setoid.ker (fun W => W.1.ref d)` |
| polar cells of a question | all worlds (three formulas) | `Inquiry.polarIssue_partition` |

Co-reference partitions only the denoting descriptions (`corefSetoid_iff`, `coref_isPartition`);
grouping all descriptions by their reference value would put two non-denoting descriptions
together, and they co-refer with nothing (`ker_ref_not_coref`).  The reference partition refines
the answer partition of a question placing the description in a component
(`Cascade.inComponent_ker_le`): the answer of such a question is a function of the referent alone
(`Cascade.inComponent_answer_via_ref`).  Relabelling the components through a map transports the
question (`Cascade.inComponent_coarsen`).  π is not the answer partition: two situations over the
*same* higraph can be separated by "which Heater component?" while π is unchanged, and collapsing
π merges them (`Cascade.Examples.Listed.pi_not_answer_partition`).

### Possible answers, determined answers and certain answers

For an input `I` and a question `q`, the **possible answers** are those realized by some admissible
interpretation (`Cascade.PossibleAns`), and the **semantic answer** classifies that set
(`Cascade.semanticAnswer`, `Cascade.Verdict.ofPoss`).  Two characterizations fix what the outcomes
mean:

* the empty-family outcome holds exactly when no interpretation is admissible
  (`Cascade.semanticAnswer_noAdmissible_iff`);
* a determined answer *a* holds exactly when the family is nonempty and every admissible
  interpretation answers *a* (`Cascade.semanticAnswer_determined_iff`).

The semantic answer is defined from `Admissible`, never from a procedure, so the correctness
theorem of `technical/04_core_evaluation_and_relevance.md` is a bridge between two independently stated things.

A determined answer is **relative to the supplied possibilities and meanings**.  It says that,
given this input, no admissible interpretation answers otherwise.  It does not say that the input
describes the world correctly.

**Determined is not "certain".**  In the theory of incomplete information the *classical certain
answer* to a query over an incomplete object is the intersection of its answers over all
represented possible worlds [Libkin 2015] (`Cascade.PriorArt.Incomplete.certInter`).  Write `⟦I⟧`
for the admissible family of an input (`Cascade.Correspondence.Incomplete.rep`) — Libkin's notation
for the semantics of an incomplete object, not his framework: `⟦I⟧` may be empty.  Given the
family, Cascade's answer field is Libkin's set of answers (`field_eq_image`), the possible answers
are its members (`possibleAns_iff_mem_field`), and the verdict is a function of the field
(`semanticAnswer_eq_ofField`).  The comparison is then exact (all in
`Cascade.Correspondence.Incomplete`):

* for a single-valued question read as `m ↦ {q m}`, the certain answer is `{a}` exactly when the
  verdict is determined *a* (`semanticAnswer_determined_iff_certVal`), everything exactly when no
  interpretation is admissible (`semanticAnswer_noAdmissible_iff_certVal`), and empty exactly when
  the verdict is underdetermined (`semanticAnswer_under_iff_certVal`);
* the certain answer forgets which answers occur, which the verdict keeps (`certVal_forgets`);
* for a polar question without presupposition, the verdict is the *pair* of certain answers to
  the body and to its negation: *yes* when only the body is certain, *no* when only its negation
  is, no admissible situation when both are (`semanticAnswer_tt_iff`), and underdetermined when
  neither is (`semanticAnswer_tt_under_iff`).

Two differences matter in use.  An inconsistent input makes every answer classically certain, while
Cascade reports that no interpretation is admissible (`semanticAnswer_inconsistent`); Libkin's
database domains exclude empty semantics and treat inconsistent databases through repairs, so this
outcome lies outside them.  And a certain answer *false* means only "not certainly true", not
"determined no" (`not_certain_not_definite`).  Restricting the family is moving up the information
ordering `⊑`: the field can only shrink (`field_mono`), certain answers can only grow
(`Cascade.PriorArt.Incomplete.certInter_antitone`), and a determined answer survives unless the
family becomes empty (`determined_persists_or_empty`).

### Listed families and guarded verdicts

A **listed family** is a finite list `ws : List W` of admissible situations; a **question** is any
total map `q : W → A` into an arbitrary answer type (`Cascade.Listed`).  The guarded verdict
(`Cascade.Listed.Verdict A`) is computed from the answers that actually occur
(`Cascade.Listed.answers`, `Cascade.Listed.eval`):

* `noAdmissible` exactly when the family is empty (`eval_noAdmissible_iff`) — a guard, never an
  answer: the empty family certifies neither *a* nor its negation (`eval_nil`);
* `determined a` exactly when the family is nonempty and every member answers *a*
  (`eval_determined_iff`, with `Cascade.Listed.Determined`);
* `underdetermined` exactly when two members give different answers (`eval_underdetermined_iff`).

Asking `q ∘ α` of a family is asking `q` of its image (`eval_map`).  Determined verdicts depend
only on which situations are listed (`determined_congr`), and all verdicts agree up to the order of
listed answers whenever two lists have the same members (`eval_agree_of_mem_iff`, `Agree`).  The
set-level counterpart — for families that are not finite or not listed — is the answer field
`Cascade.Answer.Field Γ q = q '' Γ`, and the two agree on listed families
(`Cascade.Answer.Field.listedEval_determined_iff`, `Cascade.Answer.Field.listedEval_underdetermined_iff`,
`Cascade.Answer.Field.listedEval_noAdmissible_iff`).  Over the core's answer type the generic evaluator and the
classification `Verdict.ofPoss` agree (`Cascade.listedEval_determined_iff`,
`Cascade.listedEval_noAdmissible_iff`).

**Procedures and refusals.**  What a procedure returns (`Cascade.Listed.Outcome`) is kept apart from
what the family settles: a verdict; a **one-sided** answer *a* — "*a*, if anything is admissible" —
which is the honest result of evaluating on a superset family without certifying nonemptiness
(`oneSided_of_superset`), and which may not be upgraded to a verdict, because on an empty true
family the superset's answer is wrong (`oneSided_not_verdict`); or a refusal (`unsupported`,
`exhausted`).  A refusal is sound for every family and question and therefore carries no
information: the same `unsupported` outcome is consistent with a determined family and with an
underdetermined one (`unsupported_uninformative`).

#### Adding vocabulary (`Cascade.Listed.Extension`)

An **expansion** interprets new vocabulary in every situation of a base family: `w` is replaced by
the pairs `(w, x)` with `x ∈ I w` (`expand`); the reduct forgets the new vocabulary (`reduct`), and
old questions are asked through it.

* **Expansion is conservative** — same determined answers, same possible answers, same emptiness —
  *provided every base situation has at least one expansion* (`conservative_expansion`).
* The premise is necessary.  A *total* new name over a situation with no bearers has no
  interpretation, and an open old question becomes determined
  (`empty_expansion_not_conservative`); a *partial* name (which may fail to denote) always has the
  `none` interpretation (`partial_name_conservative`).
* A **law** restricting the expanded family may legitimately change old answers
  (`law_changes_old_answer`): conservativity is a property to prove, not a consequence of "only
  adding vocabulary".

A `Contract` bundles what an extension must supply: an interpretation of the new vocabulary, an
admissibility law, a question, an evaluator *with a soundness proof* against the semantic evaluator,
a cost function, and a declared conservativity status with its proof obligation.  The generic
enumerating evaluator is sound (`enumEvaluator_sound`).  An organizational qualification computed
from the Heater example and a supplied kind/response law inhabit the same structure and are queried
by the same evaluator (`Cascade.Examples.Listed.orgContract`, `Cascade.Examples.Listed.behContract`,
with `org_query` and `beh_query`).  The core's own extension interface (`technical/04_core_evaluation_and_relevance.md`) is the same idea
for formulas, with translations proved correct.

#### Inference patterns over listed families (`Cascade.Examples.Listed`)

| pattern | statement | what it shows |
|---|---|---|
| definite disjunction | `disjunction_certain_no_witness` | "below Gas or below Electric" is determined *true* while neither disjunct is: no fixed witness |
| joint versus pairwise | `pairwise_same_joint_differs` | two families with identical pairwise co-reference verdicts and opposite answers to "exactly two co-refer" |
| supplied laws | `law_changes_response_not_participation`, `law_can_resolve` | a response law changes or settles a response question without touching participation |
| definability | `response_not_participation_definable` | the response is not a function of participation alone |
| modality | `flattening_loses_modality` | folding within-situation possibility into the family loses the difference between "possible in one situation" and "possible in some situation" |
| correlated components | `orth_not_independence`, `linked_loses` | recombining the marginals of correlated components admits situations the joint family excludes |
| hardness | `orgRef_colouring`, `mem_admissible_iff` | conjunctive reference literals plus membership in one fixed unpartitioned blob encode graph 3-colouring (hardness in general is the NP-completeness of 3-colourability; that argument is not formalized) |

### Decomposition: projections, products and coupled chains

When a family is assembled from parts, some questions can be answered from a part alone and some
cannot (`Cascade.Decomposition`).

* **Exact projection.**  For *any* joint family — coupled or not — a question that reads one
  coordinate has the verdict it has over the projection of the family (`eval_proj`,
  `eval_proj_snd`).  No independence premise is needed.
* **Product locality.**  Over an independent product of nonempty factors, a question about one
  factor has that factor's verdict, computed without materializing the product (`eval_prod_fst`,
  `eval_prod_snd`, and for any number of factors `eval_cartesian_coord`).  The premise is necessary:
  an empty factor removes every situation (`prod_premise_needed`; also
  `Cascade.Abstraction.local_needs_global_guard`).
* **Marginal products** never produce a wrong *determined* answer on a nonempty joint family
  (`marginal_product_sound`); their failure is false underdetermination (`corr_cross_query`).
* **Ignoring the coupling** fails differently: when the coupled family is empty, one factor
  evaluated alone can give a determined answer where the truth is that nothing is admissible
  (`emptyCoupling_local_vs_joint`, `emptyCoupling_interface`).
* **Under-approximation** (dropping admissible situations) can produce a wrong determined answer
  (`under_wrong_definite`); over-approximation can only hide one (`over_hides_definite`).

**Coupled chains.**  Subsystems `f₀, …, f_{m-1}` coupled by a constraint `c` between neighbours form
the joint family `{as ∈ f₀ × … × f_{m-1} | c(aᵢ, aᵢ₊₁) for all i}` (`joint`, `mem_joint`) — a proper
subset of the product, not a product of marginals.  Backward messages compute the feasible first
values (`heads`, `mem_heads`) and forward messages the feasible last values (`fwd`, `mem_fwd`).  The
**separator theorem** computes the exact feasible values at any position from the two sides, which
interact only through the separator value (`proj`, `mem_proj`), and any question about that position
has the verdict it has over this projection (`eval_chain_local`).  The backward pass performs at
most `Σ |fᵢ|·|fᵢ₊₁|` constraint evaluations, against `∏ |fᵢ|` for enumeration (`headsCost_le`).  In
the parity example a locally open position becomes determined once the coupling is taken into
account (`chainFx_proj`).

**Hub coupling.**  For a star — one hub value compatible with one value per leaf — the possible hub
values are computed exactly by checking each leaf separately (`Cascade.Abstraction.mem_hubPossible`);
the star is consistent iff some hub value survives (`Cascade.Abstraction.star_consistent_iff`).  The
procedure performs `|hubs| · Σ |leaf lists|` compatibility tests; `Cascade.Abstraction.hubCost`
is this count, and no theorem relates it to a counter of the procedure.

**A cycle is not a chain.**  Three subsystems with values {0, 1} and "adjacent ones differ": as a
chain the first subsystem is open; closing the cycle (an odd cycle) leaves no admissible situation
(`odd_cycle_not_chain`).  A procedure that sees only chain coupling would report an open question
where the truth is that nothing is admissible.  The general core sees the closing constraint
(`Cascade.Examples.Inference.cycle_run`).  No exact procedure for cyclic coupling other than the
general core is claimed.

### Abstraction and information loss

A view `α` is **sufficient** for `q` on a family if `q = q' ∘ α` there (`Cascade.Abstraction.Sufficient`);
then `q` has the verdict `q'` has on the image family (`Cascade.Abstraction.eval_view`), and at the
level of fields the view preserves the exact answer field (`Cascade.Family.field_view`).
Sufficiency is relative, and four boundaries make that precise.

* **The view must be applied to the joint family.**  The product of marginals of a correlated
  family can lose a determined answer (`Cascade.Abstraction.marginals_not_sufficient`).
* **A view sufficient now need not remain sufficient after an update.**  A view that identifies two
  situations is sufficient for the current family; after evidence removes one situation and admits
  the other, the same view gives the wrong verdict, because the question does not factor through
  the view on all situations (`Cascade.Abstraction.one_shot_not_update_stable`).
* **Zoom.**  Zooming a graph along a map of its nodes gives the quotient relation
  (`Cascade.Abstraction.zoomRel`).  It is sound for non-reachability: if the zoomed graph says
  "unreachable", so does the original (`zoom_sound_unreachable`).  It is exact for reachability when
  every fibre is internally connected (`zoom_exact`, instance `roomAir_exact_reach`), and it can
  invent passage otherwise: merging the sink and the ceiling of a room into one summary connects an
  inside and an outside that are not connected (`zoom_spurious_path`).  Even with connected fibres,
  zoom shortens walks: it reports reach within 2 where the original needs 4
  (`zoom_bounded_false_path`), so bounded questions need distance-labelled summaries.
* **Forgetting presence.**  For a route stand-in, forgetting which slots are present is a sufficient
  view for every route question (`Cascade.Standin.Abstraction.presence_view_sufficient`), but not for
  member-count questions: two completions with the same edges and different numbers of members
  form an information-loss pair, so the projection has no inverse
  (`Cascade.Standin.Abstraction.presence_view_loses_count`).

**Non-identifiability.**  If two situations agree on every observation but disagree on a
proposition, no function of the observations computes the proposition on both
(`Cascade.Abstraction.nonidentifiable`).  This is the general reason why a determined answer to one
question (co-reference, say) can coexist with an underdetermined answer to another (which bearer)
over the same observations (`Cascade.Examples.Inference.coref_certain_bearer_open`).

The same hazard appears at two scopes: the quotient of one graph can invent passage
(`zoom_spurious_path`), and the hull of a declared family can invent completions
(`Cascade.Family.hull_not_complete`).  The stand-in procedures of `technical/06_incomplete_structure.md` expose the hull's result as
*inconclusive*, never as an answer.

### Families of operations and their contracts

An operation acts on one of four kinds of thing, and the kind decides what "preserves the answer"
can mean.

| acts on | examples | what a contract states |
|---|---|---|
| the **input record** (descriptions, candidates, reports, constraints, laws, supplies) | `Inquiry.cond`, `Inquiry.addReport`, `Inquiry.retractSource`, `Inquiry.addCandidate`, catalogue `introduce`/`withdraw`/`replace` | the effect on the admissible family; whether a record-level inverse exists |
| the **family of situations** | `Cascade.Family.restrict`, `Cascade.Family.split_merge`, `Cascade.Family.expand`, `Cascade.Listed.expand`, `Form.Pres.closeB`/`openBnd` | restriction, widening or expansion; which answers survive |
| the **representation** of a fixed question | `Reduce.ctxEdges` (settlement), `Combined.tcone`, `Reduce.reduceView`, `Reduce.simpR` | the same answer in every admissible situation; what cannot be reconstructed |
| a **view** of the family | `Cascade.Abstraction.Sufficient`, `Cascade.Abstraction.zoomRel`, `Cascade.Standin.Summary.summarize`, the presence-forgetting projection | for which questions the view is sufficient; what it loses |

Six families organize the repertoire:

1. **Description, reference and evidence.**  Conditioning on a formula restricts the family
   exactly (`Inquiry.admissible_cond_iff`) and keeps determined answers unless the family empties
   (`Inquiry.determined_persists`); it forgets which situations it removed
   (`Inquiry.accept_forgets`), so undoing it is done on the record (`Inquiry.uncond_cond`).
   Retracting a source restores the family exactly when that source had no other report
   (`Inquiry.retract_addReport_fresh_answer`) and not otherwise
   (`Inquiry.retract_addReport_not_inverse`).  Revision is not conditioning: it may reopen a
   determined verdict (`Inquiry.Examples.revision_reopens`, `Inquiry.Examples.revision_not_conditioning`).
   Adding a candidate enlarges the family (`Inquiry.addCandidate_superset`) and commutes with
   conditioning as an edit of the record (`Inquiry.cond_addCandidate_comm`).
2. **Organization and supply.**  Constituents below a blob and regions above a bearer are converse
   readings of one relation (`Ops.Region.constSet_iff_regC`); regions do not determine the
   bearer (`Ops.Region.region_not_injective_bearer`).  Withdrawing a supply is the greatest
   catalogue below the given one without that name (`Prep.Catalogue.keeps_withdraw_iff`), so
   requests that did not use it survive (`Prep.Catalogue.prepare_survives_withdraw`).  Replacing a
   supply forgets the displaced meaning at the lookup (`Prep.Catalogue.replace_forgets`); recording
   the displaced entry makes restoration exact (`Prep.Catalogue.restore_replace`).  Changing the
   descent rule of a link meaning changes the meaning (`Prep.Descent.descent_converse_fails`).
3. **Information and possibility.**  Splitting a family and merging the parts restores it
   (`Cascade.Family.split_merge`); restriction has no inverse (`Cascade.Family.restrict_not_injective`); an expansion
   preserves every old question exactly when every old situation has an expansion
   (`Cascade.Family.expand_all_questions_iff`), while for one fixed question that condition is sufficient but
   not necessary (`Cascade.Family.expand_fixed_not_necessary`).  Exposing the parts of a whole and resolving
   an attachment act on open presentations with proved effects (`Form.Pres.expose_ans`,
   `Form.Pres.attach_split`); closing a boundary restricts and opening it widens
   (`Form.Pres.closeB_sub`, `Form.Pres.openBnd_sup`).
4. **Views, abstraction, reduction and loss.**  The general theory is this chapter.  On route
   questions: settlement and the combined cone T absorb each other, T(D(T E)) = T(D E), and do not
   commute as representations (`Combined.tcone_settle_absorb`, `Combined.settle_noncommute`); T is
   idempotent (`Combined.tcone_idem`) while the simple cone is not (`Combined.cone_not_idem_chain4`).
   The hull of a family and the concretization form a Galois connection (`Cascade.Family.hull_gc`) whose
   closure is strict (`Cascade.Family.hull_closure_strict`).  A summary of an unknown interior is exact for
   its stated question class (`Cascade.Standin.Summary.summary_exact`) and determines no witness.
5. **Paths, converses, assembly and handoffs.**  `technical/06_incomplete_structure.md`.
6. **Preparation, admission, computability, cost and refusal.**  `technical/05_requests_reduction_public.md`.  A checker that rejects
   is not a semantic verdict: settlement is sound and incomplete (`Reduce.Settlement.gEval3_taut_unsettled`),
   the unate plan check rejects a constant gate (`Reduce.Settlement.unate_rejects_constant`), and
   admission refuses a meaningful transposed supply (`Cascade.Reversal.transpose_refused`).

## Bounds, supports and explanations

**Listed bounds** (`Cascade.Approximation.evalBounds`).  Input: an inner list `Ls`, an outer list `Us`, a question.
A membership check — *inconsistent* exactly when some inner situation is not an outer one
(`Cascade.Approximation.evalBounds_inconsistent_iff`) — then two listed evaluations (`Cascade.Listed.answers` of each
list).  Output and contract (`Cascade.Approximation.Bounded.Sound`,
proved for every target family between the lists by `Cascade.Approximation.evalBounds_sound`):
*exact no admissible situation* when the outer list is empty; *exact verdict of the outer list* when the inner list is
nonempty and every outer answer is an inner one; *one-sided `a`* when every outer situation answers `a` and the inner
list does not settle nonemptiness; otherwise the **established** answers (inner) and the **possible** answers (outer).
The verdict is exact iff the bounds settle the field (`Cascade.Approximation.evalBounds_exact_iff`); every other
outcome comes with two families between the lists whose fields differ (`Cascade.Approximation.evalBounds_unsettled`,
`Cascade.Approximation.evalBounds_between_unsettled`).  Nothing here checks that the lists are warranted bounds.

**The deletion filter** (`Cascade.Support.shrink`).  Input: a monotone test on premise lists that holds of the whole
catalogue.  One pass over the catalogue; one test per premise, counted by the twin `Cascade.Support.shrinkC`
(`Cascade.Support.shrinkC_fst`, `Cascade.Support.shrinkC_snd`).  Output: a sublist on which the test holds and from
which no premise (with its repetitions) can be removed (`Cascade.Support.shrink_sound`, `Cascade.Support.shrink_minimal`).
It returns one minimal set; which one depends on the order of the catalogue; enumerating every minimal set is not
attempted.  Over a listed background with Boolean premises, `Cascade.Support.excludesB` decides exclusion exactly
(`Cascade.Support.excludesB_iff`) at `|background| · (|S| + 1)` premise evaluations per test, so a support costs at most
`(n + 1) · |background| · (n + 1)` evaluations for `n` premises (`Cascade.Support.shrink_isSupport`; the test count
is proved, the per-test evaluation count is by inspection).  Finiteness of the catalogue is needed for supports to
exist (`Cascade.Support.Infinite.no_support`).

**Explaining a listed relational verdict** (`Cascade.Language.Listed.explain`).  One pass over the tables to find the
admitted ones; a scan of the admitted tables for a second answer; then the deletion filter with the constraints as
premises (`Cascade.Language.Listed.excludes`): for a conflict, of the exclusion of every answer; for a determination,
of the exclusion of every other answer; for an underdetermined verdict, of the exclusion of every answer that no
admitted table gives, together with one witness per possible answer.  Contract: `Cascade.Language.Listed.explain_sound`;
a worked instance `Cascade.Language.Examples.Correlation.explained`.  Cost, by inspection (there is no counted twin): `n` exclusion tests for `n` constraints; each test evaluates the
selected constraints on every table and the question on every table they admit.  Finding the admitted tables costs
`|tables|·n` constraint evaluations; the witnesses cost at most `3·|admitted|` question evaluations; and the
excluded-answer test of an underdetermined verdict rebuilds the witness list at each call (it is not hoisted).
No other route returns an explanation; a route whose verdict is certified for every premise subset can be wrapped the
same way at one call per premise, but none is wrapped here.

**Whether an observation restates a question** (`Cascade.Observation.restatesB`).  Over a listed family of `n`
situations, `n²` comparisons of outcomes and answers; exact (`Cascade.Observation.restatesB_iff`).
