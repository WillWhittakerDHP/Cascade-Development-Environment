# eval_D — Later books (D-01…D-60 and Owner later-book hypotheses from B, C, E) against Version N

Evaluator: file D. Date 2026-12-01. Version N root `~/.cascade/lab-work/N/NATIVE` (read-only). Every N name below was
checked with `cascadelab dir show`. Gen 9 sources are cited relative to the Gen 9 folder.

Lean check made in this evaluation (2 runs, second clean, `exec_class ok`, axioms only propext / Classical.choice /
Quot.sound, kernel-checked): `RESEARCH/gen9-recovery/lean/Gen9Recovery/LaterBooks.lean`, namespace `Gen9Recovery.LaterBooks`:
`field_coarse_iff` (D-48), `resolves_outs_iff`, `resolves_outs_univ_iff_rightSat` (D-51), `isLabel_iff`,
`excludes_union_iff` (D-36), `hold_series`, `slip_parallel`, `hold_parallel`, `slip_series`, `circulating_hold` (D-25).
The first run failed on one proof step of `field_coarse_iff` only (a rewrite under a binder); nothing else failed.

Limits of this evaluation. I read Book I §§3, 4.4, 6.3–6.4, 7.1, 7.3, 9.6, 10.1, 11.2, 12.5, 15.4, 16; Book II §§1.1–1.2,
2.3–2.4, 3.1–3.2, 3.5–3.6, 4.2, 5, 7, 8.2 and "Scope and limits"; `BOOK/technical/09`; and the Lean modules
`Cascade.Observation`, `Sufficiency` (signatures), `Agreement`, `Relational` (key definitions), `Assembly`, `Excursion`,
`Excursion.Seal`, `Support`, `Supply`, `Approximation`, `Bracket`, `Family`, `Family.Fitting`, `Family.Hull` (headers and
the statements cited). I did not read `Organization.Redescription`, `Form.*` or `Inquiry.*` beyond what the books say of
them; claims about those rest on the book prose and are marked.

---

## 1. Disposition table

Classification vocabulary as in the brief. "LB" = `later-book`. Record ids are `G9R-D-nn`.

| id | classification | N evidence (verified) | reason | record |
|---|---|---|---|---|
| D-01 | later-book (III–VI) | Book I §16.4; `BookI.Families` (module) | Six-title architecture is intention; N fixes only I–II and a hand-forward rule | 01 |
| D-02 | later-book (method) | Book I §16.4 | N adopts forward construction in effect ("later work defines its own situations… inherits"); the v4 "later books test earlier ones" rationale is unrefuted | 01 |
| D-03 | later-book (III, IV) | `Cascade.Family.expand`, `Cascade.Reference.CorefOpen.coref_certain_bearer_open` | Three capability targets; none built in N | 01, 05, 06 |
| D-04 | later-book (IV) / needs-new-construction | none | Release ladder refuted on paper; nothing in N has quantities | 13 |
| D-05 | uncertain-placement | Book I §3.4; Book II §3.6; `Cascade.Support.recorded_iff_support` | "Law" used in four senses; N separates two of them exactly, says nothing of the other two | 02 |
| D-06 | genuine-obligation | none found | Owner direction; no correspondence to Cascade 3.0.0 found in N `BOOK/` or `README.md` | 04 |
| D-07 | uncertain-placement | see D-45 | Same subject as D-45 | 24 |
| D-08 | later-book (IV/V) with part established-in-N | Book I §3.1; `Cascade.Reference.CorefOpen.coref_certain_bearer_open`; technical/09 §9.4 q.1, q.12 | N has description / candidate list / bearer / existence; cross-interpretation identity and presence are named open | 05 |
| D-09 | later-book (III, IV) | Book II "Scope and limits" ("No temporal identity… role") | Bearer / location / role separation not in N | 05 |
| D-10 | obtainable-from-N (family layer) + LB III | `BookI.Families`; `Cascade.Family.expand_field` | Family algebra is parametric in the situation type; reference layer is not | 06 |
| D-11 | obtainable-from-N (static half) | `Cascade.Family.Fitting.product_of_orgFree` | In N the world already varies with the organization fixed; temporal half remains | 08 |
| D-12 | genuine-opportunity | technical/09 §9.4 q.9, q.10; `Cascade.TreeFamily.Tree.feasibleAt_of_consistent` | N names coupled-family cost as open; recovery `RepeatedChanges.lean` gives the summary test | 10 |
| D-13 | established-in-N (obstruction) + LB III (candidate states) | `Cascade.Agreement.Separating.marginals_not_joint`, `Cascade.Assembly.rect_iff_product`, `Cascade.Assembly.irect_iff`, `Cascade.Family.pair_field_strict` | Marginal ≠ joint and the rectangularity criterion are N theorems; the state layer is not | 07 |
| D-14 | later-book (III) / needs-new-construction | `Cascade.Family.Fitting.future_field`, `future_needs_contract` | N has one-step successor pairing only; no order, iteration or recurrence | 09 |
| D-15 | later-book (III) | `Cascade.Family.expand_field`, `Cascade.Supply.conservative_iff` | Owner's "new variable fact" is an expansion in N's sense; structure unbuilt | 07 |
| D-16 | later-book (III); static precondition trivially established-in-N | `Cascade.Answer.Field` (image of a set) | N families are sets, so order-blindness holds by construction; ordered observation is new | 09 |
| D-17 | genuine-obligation (Owner constraint on Book III entry) | Book I §16.3 first bullet | Not contradicted by N; N's transition contract is supply, not a definition of state | 07 |
| D-18 | genuine-opportunity (LB III) | Book II §2.1 (higraphs only) | Statecharts absent from N prior art; pending intake item never reached the queue | 07 |
| D-19 | later-book (III/IV); (b) established-in-N | `Cascade.Relational.MiddleExchange`, `Cascade.Relational.ExchangeVia`, `Cascade.Assembly.amalg_iff_exchange` | The "middle known only by a key" is N's middle exchange; formation and gluing are not in N | 11 |
| D-20 | later-book (III; b unplaced) | Book I §16.3 ("No graded evidence, quantities…") | Time-indexed presence and additive inference both outside N | 09, 12 |
| D-21 | later-book (III–V) | Book I §16.3 | Gen 9 hand-forward list agrees with N's own "not established" list | 12 |
| D-22 | later-book (III/IV) | Book II "Scope and limits" | Role is explicitly outside N | 12 |
| D-23 | uncertain-placement | Book II "Scope and limits" first bullet; `Cascade.Substitution.indispensable_univ_iff` | N leaves "where" open by design; the reviewer's adequacy trigger is N's profile criterion | 12 |
| D-24 | later-book (IV) / needs-new-construction | `Cascade.Assembly.PreSurgery`, `Cascade.Assembly.fieldEq_iff_amalg` (analogy only) | Not an instance of N: N has no summed quantity | 14 |
| D-25 | needs-new-construction; Theorem 3.2 resolved by recovery Lean | none | Proved over a linearly ordered commutative ring, no N declaration used | 15 |
| D-26 | needs-new-construction (IV); Book I part obtainable-from-N | `Cascade.Observation.resolves_iff_factor`; `Cascade.Supply.completeness_closes` | Closure premise is N's completeness supply; the power identity is new | 16 |
| D-27 | needs-new-construction (IV) | none | Bridge between two inherited 3.0.0 developments, neither in N | 17 |
| D-28 | needs-new-construction (IV) | `Cascade.Bracket.Tops.nonempty` | Endpoint failure over ℤ is a failure of N's bracket hypothesis, not of its theorem | 17 |
| D-29 | needs-new-construction (IV) | `Cascade.Supply.conservative_iff`, `Cascade.Supply.reopening_iff` (framing) | Cocycle condition is new; "constructed participant" is a conservative act iff loop laws are kept | 18 |
| D-30 | later-book (IV) | none | Reconciliation of two 3.0.0 results | 15 |
| D-31 | needs-new-construction (IV, boundary V) | `Cascade.Sufficiency.SuffOn` (framing for P-HIDE-STORE) | Interval law from a present law; nothing in N | 19 |
| D-32 | later-book (IV) | Book II "Scope and limits" | Roles/occupants; N has no role | 06 |
| D-33 | obtainable-from-N (Book I part) + LB IV | `Cascade.Bracket.decides`, `Cascade.Bracket.twoSearch_iff` | "Interval test works for one question, fails for another" is N's monotonicity hypothesis | 17 |
| D-34 | later-book (IV) | none | Outline and hard divisions with V | 13 |
| D-35 | conservative-extension (a); established-in-N (b); uncertain (c) | (a) `Cascade.Supply.fact_vs_completeness`, `Cascade.Supply.missing_not_union`; (b) `Cascade.Relational.viaValue`, `Cascade.Relational.MiddleExchange` | (a) N has declaration/fact/absence but no default-in-use; (b) is value-versus-witness | 21, 11 |
| D-36 | obtainable-from-N (Prop. 6.1) | `Cascade.Support.IsSupport`, `Cascade.Support.Excludes.mono`, `Cascade.Support.conflict_excludes_everything` | Label member = support with inhabited family (proved) | 20 |
| D-37 | later-book (IV/VI) | `Organization.Occurrence.upstream_reverse_conv` | N: converse is a different question, orientation is supplied | 22 |
| D-38 | later-book (IV, III) | Book I §4.4 remark; `Cascade.Family.Fitting.present_preserved` | Premise (v) "an order of situations" is the only one N touches | 13 |
| D-39 | later-book (IV, V) | none | Owner's physical agenda | 13 |
| D-40 | obtainable-from-N (form) + LB (histories) | `Cascade.Support.recorded_iff_support`, `Cascade.Support.essential_iff_forall_support` | Two-source exclusion is a premise catalogue split; histories are not in N | 03 |
| D-41 | later-book (VI) | `Cascade.Excursion.steps_iff_summary` (space/path only) | Confinement needs time and quantity | 22 |
| D-42 | superseded (specific slots) ; principle established-in-N | Book I §16.2 | `LawA`, `ClosureLaw`, `HostLaw`, `ReadingLaw` are Gen 9 declarations absent from N | 02 |
| D-43 | later-book (III–V) limitation | `Cascade.Supply.missing_not_union`, `Cascade.Supply.absence_not_negative` | N has the non-quantitative half ("a missing meaning is not a value") | 02 |
| D-44 | later-book (VI) | none | No norm, function or requirement in N | 23 |
| D-45 | obtainable-from-N (determination and lifting parts) + uncertain-placement (location, time) | `Cascade.Observation.Resolves`, `Cascade.Relational.zoom_exact_iff`, `Cascade.Substitution.replaceable_univ_iff`, `Cascade.Excursion.Detour.route_differs` | Visibility = resolving; legibility = lifting with an exchange premise | 24 |
| D-46 | needs-new-construction (probability) ; set-level part obtainable-from-N | Book I §16.3 ("No… probabilities") | Lead's `KnowledgeDeterioration.lean`; N excludes probabilities by declaration | 25 |
| D-47 | obtainable-from-N | `Cascade.Observation.resolves_iff_factor`, `restates_iff_coarsest`, `Cascade.Agreement.respects_iff_descends`, `image_of_descends` | Content present as kernel inclusions; quotient-type packaging and composition law absent | 26 |
| D-48 | established-in-N | `Cascade.Observation.resolves_iff_outcomes`, `Cascade.Answer.Field.trichotomy` | Sections are fields of restricted families; coarsening-union lemma added in recovery | 27 |
| D-49 | obtainable-from-N (done by lead) | `Cascade.Support.shrink_minimal` | See `NecessaryObservations.lean` | none (lead's file; residual in 24) |
| D-50 | obtainable-from-N (done by lead) | `Cascade.Agreement.respects_iff_descends` | See `RepeatedChanges.lean`; tension with D-17 kept in 07 | none (lead's file; cross-ref 07, 10) |
| D-51 | established-in-N (composition); obtainable (set-valued form) | `Cascade.Relational.push_comp_exact_iff`, `push_comp_eq_of_back`, `back_iff_rightSat`, `spurious_not_exchange` | Family-relative back condition is the residual | 28 |
| D-52 | obtainable-from-N (done by lead) | `Cascade.Agreement.Separating.marginals_not_joint` | See `FiniteViews.lean` | none (lead's file) |
| D-53 | needs-new-construction (language) | `Cascade.Approximation.field_attained`, `Cascade.Family.hull_gc` (different object) | N bounds families, not definable sets of requirements | 29 |
| D-54 | (a) genuine-opportunity, low; (b) superseded | `Cascade.Observation.resolves_iff_factor` (uses choice) | (a) N does not calibrate its logic; (b) `defW`/`defDec` are 3.0.0 objects | 29 |
| D-55 | uncertain-placement | `Cascade.Relational.back_iff_rightSat` | Crosswalk partly realised in N prior-art notes; "seam" unaddressed | 04, 11 |
| D-56 | later-book (III/IV) | none | Audit of 3.0.0 declarations not in N | none (covered by 11, 16, 17) |
| D-57 | superseded (navigation) | none | Inherited ASI baseline, not in N | none (navigation only) |
| D-58 | later-book (consumer); withdrawal part established-in-N | `Cascade.Supply.no_withdraw_on_families`, `Cascade.Supply.withdraw_field_sup` | "A withdrawn ground reopens rivals" is N §9.3; rest is consumer work | 23 |
| D-59 | uncertain-placement (method, not adopted) | none | Proposed Note L; an open reversal test only later books can run | 01 |
| D-60 | later-book (stance) | Book I §16.2 | N matches: inference first, referents supplied | 01 |
| B-04 | as D-13 | as D-13 | Owner's state-lifting hypothesis and its obstruction | 07 |
| B-07 | split | — | Items 32–35 → 30; 36 → 08; 37 → 10; 20/5/24 → 12, 24 | 30, 08, 10, 12 |
| C-34 | as D-08 | as D-08 | Owner correction: candidate bearers only | 05 |
| C-38 | genuine-opportunity (II) | `Organization.Perspectives.joint_in_one_org`; technical/09 §9.4 q.3 | Emergence of adjacency open in N too | 31 |
| C-44 | genuine-opportunity (II) | `Cascade.Assembly.rect_iff_product` | Four formulations untested; missing-corner control is non-rectangularity | 30 |
| C-46 | as D-11…D-17 | — | Owner Book III sequence | 07, 08, 09, 10 |
| C-47 | as D-01 | — | Stub titles | 01 |
| E-62 | as D-01 | — | Sequence as the coverage system saw it | 01 |
| E-63 | genuine-opportunity (I/II) | `Cascade.Assembly.rect_iff_product` | Record/distinction/account alternatives | 30 |
| E-64 | genuine-opportunity (II) | Book II §1.1 | Adjacency/connection, composites, presence in some accounts | 30 |
| E-65 | as D-11…D-18 | — | Owner Book III hypotheses | 07, 08, 09, 10 |
| E-66 | as D-10 | `Cascade.Supply.introduce_reopens` | Candidate participants; regularity observation | 06 |
| E-67 | split | — | Items 22 → 03; 23 → 22; 24 → 24; 25 → 25; 15 → 06; 6 → 12 | 03, 22, 24, 25, 06, 12 |

Counts over the 60 D records (first-listed classification): later-book 26; obtainable-from-N 10;
needs-new-construction 8; uncertain-placement 5; established-in-N 3; genuine-obligation 2; genuine-opportunity 2;
superseded 2; conservative-extension 1; split between genuine-opportunity and superseded (D-54) 1. No record is
classified invalidated, unnecessary or possible-deficiency-in-N; the four proposals of §7 arise from the comparison,
not from a single Gen 9 record. The 13 records taken over from files B, C and E are folded into register records and
are not counted. Register records written: 31 (`records/D/G9R-D-01` … `G9R-D-31`).

---

## 2. Book-by-book evaluation against Version N

What N hands forward, stated once. Book I §16.4: the family algebra (Chapters 2, 4–9) is stated for arbitrary situation
and answer types and imported alone by `BookI.Families`; later work "defines its own situations and questions", states
settings as values asked through `Cascade.askIn`, proves conservativity of added vocabulary, and "supplies whatever
meanings — structure, definitional laws and constraints, types, time — its questions need". Book I §16.3 and Book II
"Scope and limits" list what is not established: no theory of state and change, no identity over time, no quantities,
units, tolerances or probabilities, no role or type system, no causal law, no physical fact. `technical/09` §9.4 lists
eighteen open questions, of which q.1 (candidate bearers as blobs), q.3 (element-level meaning of an edge), q.5
(directional refinement of organizations), q.9–10 (coupled families) and q.12 (distinct bearers, presence, existence)
bear on the later books.

**What "families paired with successors under a supplied transition contract" actually is.** It is one module,
`Cascade.Family.Fitting`, plus a remark in Book I §4.4. A contract is `next : M → Set M`. The future family is
`Cascade.Family.expand Γ next`, the set of pairs (m, m′) with m ∈ Γ and m′ ∈ next m. Three theorems:
`future_field` (the future field of q is {q m′}), `present_preserved` (present fields are unchanged when every member
has a successor, an instance of `Cascade.Family.expand_field`), and `future_needs_contract` (two contracts give two
future fields on one present family; `Combined.future_needs_transitions` is the same for a gate). It is a single step.
There is no iteration, no history object, no order on steps, no identification of bearers across the step, and no
relation between the contract and any law. Book I says so: "Book I proves no more than that about change, and claims
no theory of state."

### Book III — time, states, histories

*Already substantially addressed in N.*
- The static preconditions Gen 9 proved for Book III. Order-blindness of families (D-16, `status_swap`) holds in N by
  construction, since `Cascade.Answer.Field` is the image of a set. Marginal versus joint (D-13, the 1March09
  obstruction) is `Cascade.Agreement.Separating.marginals_not_joint` and `Cascade.Family.pair_field_strict`, and the
  exact condition under which marginals suffice is `Cascade.Assembly.rect_iff_product` (indexed form `irect_iff`).
- The static half of "a whole has a degree of freedom more than routes and organization" (D-11). N's situations
  already pair an organization with a world of attribute values, and `Cascade.Family.Fitting.product_of_orgFree`
  states when the two vary independently. So two descriptions can agree on organization and routes and differ on a
  condition; no Book III is needed for that. The temporal half (persistence, permitted futures) is not addressed.
- One-step change as vocabulary expansion (above).

*Remains a distinct mathematical subject.* Histories as objects; order of observations; recurrence; a candidate-state
family and its relation to candidate bearers; identity of a bearer at two stages; formation of a lawful present and
gluing of interval laws (D-19); time-indexed presence and a state index on link records (D-16, D-20).

*Might integrate into another book.* The first Book III construction may be a chapter of Book I rather than a book.
Will's last formulation (intake P) is "sets of candidate bearers and some other new set that will become something
like state". In N that is literally an expansion: `expand Γ I` with I(m) the candidate states at situation m. N then
answers two of his separating questions without new mathematics. "Independent candidate sets or a joint relation" is
whether I is constant (a product, `pair_field_product` applies) or depends on m. "Does the new layer leave Books I–II
alone" is `expand_field` with its converse through `Cascade.Family.fst_image_expand` and
`Cascade.Supply.conservative_iff`: exactly when every situation has at least one candidate state. This is my reading,
not Will's; he placed state degrees of freedom in Book III because they are "a new variable fact, which is not
dependent on anything in book one or book two", and that is compatible with an expansion.

*Depends on mathematics not yet developed.* Iterating a contract into path families; a correspondence between the
carriers of two stages (function, partial function or relation); interval laws that restrict and glue; a directional
refinement of organizations (N open question 5), which "state as organization at different times" (D-14) needs if
time is to be one-way.

*N machinery it could inherit.* `BookI.Families` with situations := histories; `Cascade.Family.expand` iterated;
`Cascade.Sufficiency` (three sufficiencies of a view under update) and, over it, the lead's `RepeatedChanges.lean`
(`SuffAlong`, `suffAlong_iff_refines`) for "what a record must retain through change"; `Cascade.Supply` acts with
traces, whose trichotomy `Cascade.Supply.act_trichotomy` (conservative / properly restricting / reopening) is a
candidate formal reading of Will's three-way question in intake O (changed description / improved knowledge / changed
relational fact); `Organization.Correspondence` and `Organization.Redescription` for comparing the organization at
two times (book prose only; not opened).

*New investigations suggested.* (1) Iterated expansion: is the n-step family conservative over present questions iff
the contract is serial on reachable situations, and what replaces `expand_field` when the contract depends on
elapsed steps? (2) The D-17 / D-50 tension as a theorem: the kernel of "all future readings" is the coarsest view
stable under commands (lead's `suffAlong_iff_refines`), so any independently specified candidate-state family can be
tested by whether its view refines that kernel, without being defined by it. (3) Rectangularity of the
bearer–state candidate relation as the exact condition for treating candidate bearers and candidate states
separately.

### Book IV — interfaces and interaction

*Already substantially addressed in N.* Only the relational skeleton.
- Composition through an interface when only a value is shared: `Cascade.Relational.MiddleExchange`,
  `Cascade.Assembly.fieldEq_iff_amalg`, `amalg_iff_exchange`. The Book IV port-pair example (D-35b: outer pair (6, 0)
  realised at interface potential 4 with flow 2, spuriously "realised" at potential 2 with flows 4 and 1 when only
  potential is matched) is a failure of middle exchange for the potential-only readout.
- Which interfaces can be single-valued: `Cascade.Assembly.eqRep_iff_difunctional`. A two-sided port matched on the
  pair (potential, flow with opposite sign) is a single-valued interface; matched on potential alone it is not the
  compatibility the physics has.
- Hiding an interior for route questions: `Cascade.Excursion.steps_iff_summary`, `route_congr_summary`,
  `Cascade.Excursion.sealed_enlarge`, and for families of outsides `Cascade.Excursion.Correlated.union_not_exact`.
  This is reachability only.
- Premise supports: `Cascade.Support` is the semantic core of ATMS labels (D-36; proved here).

*Remains a distinct mathematical subject.* Everything with an amount: junction balance and closure, port relations
with hold and slip sets, operating points (existence, uniqueness, bounds), the junction-versus-port-relation bridge,
node versus difference presentations, storage, relaxation, transitions. N declares "No graded evidence, quantities,
units, tolerances or probabilities". None of D-24…D-33 is an instance of an N theorem. Three precise contacts exist
and are recorded: closure of a tally is N's completeness supply (`Cascade.Supply.completeness_closes`,
`known_members_open`); the endpoint test over gate settings is `Cascade.Bracket.decides` and fails over ℤ because the
bracket's top need not be a situation; a "constructed participant" (a drop as its own coordinate) is a conservative
act in the sense of `Cascade.Supply.conservative_iff` exactly when the loop laws are kept, and a reopening act when
one is dropped.

*Might integrate into another book.* The readout coupling (D-24) is an N interface and could live in Book I §10 as
its physical reading. `ValueInUse` (D-35a) belongs in Book I beside §9.2. The time-free chapters 1–6 of the Book IV
outline do not need Book III, which supports the outline's own ordering over the "parent" ordering.

*Depends on mathematics not yet developed.* Ordered-ring arithmetic of port relations (begun here: hold/slip theorem
checked); coboundary/cocycle condition on a graph; existence of operating points (needs an ordered field or
completeness, not ℤ); interval laws from present laws (needs Book III); a typed distinction between readout and flow
connectors.

*N machinery it could inherit.* `Cascade.Assembly` for interfaces and amalgamation, including `CyclicMarginals.cyclic`
(pairwise-consistent parts need not assemble) for indeterminate assemblies; `Cascade.Excursion` and `Excursion.Seal`
as the pattern for "what the outside contributes is a relation among interface points", to be redone with
(potential, flow) pairs in place of walk lengths; `Cascade.Bracket` and `Cascade.Approximation` for families over
settings; `Cascade.Support` for which premises (closure, law, source placement) a determined operating point rests
on; settings as values with `Cascade.askIn` for a "junction" or "port" setting with its own correctness relation.

*New investigations suggested.* (1) An excursion theorem for port relations: for a sealed split, is the outside's
whole contribution to every inside question the relation it induces on interface (potential, flow) tuples, and is
that relation exactly what P-HIDE-STORE calls continuation-sufficient? (2) Is every readout coupling an
`Cascade.Assembly.PreSurgery` whose amalgamation holds, and every conserving junction one where it fails for the
potential-only readout? The thermal pair (75/19 and 15/19 against 5 and 1) is the test case.

### Book V — materials, laws, deterioration

*Already addressed.* Nothing material. N's "law" is two things only: a definitional law (a named formula; appending
one changes no family) and a constraint (restricts the family; "its warrant is the supplier's"), Book I §3.4; and in
Book II a classification law, a constraint on admissible classifications with deletion-stable semantics (§3.6).

*Remains distinct.* Particular material relations, their applicability, and deterioration of a capacity. Gen 9 itself
left this book without a single queued question; its content is known only through the three "hard divisions" of the
Book IV outline (D-34).

*Might integrate.* "Deterioration" splits. Deterioration of a capacity is material (V). Deterioration of knowledge
(D-46) is a records-and-histories subject and does not belong here.

*Depends on.* Book IV's objects (a load split needs a stiffness law; storage needs a content law) and Book III's
intervals.

*Inherits.* The constraint/definitional-law split; `Cascade.Supply.missing_not_union` and `absence_not_negative` as
the non-quantitative form of Note D's "a zero value is not interchangeable with… an unknown quantity, or an absent
coordinate" (D-43).

### Book VI — "performance, norms, failure" versus "laws and confinement"

The two Gen 9 headings are different subjects and N helps to separate them.
- "Laws qualify histories" (D-40) is not a Book VI subject in N's terms. Its form, law-based exclusion and
  evidence-based exclusion kept apart with the remaining alternatives, is a premise catalogue split into two classes,
  and `Cascade.Support.recorded_iff_support` already says when an exclusion rests on one class alone. What it lacks is
  the family of histories, which is Book III. I would place it at Book III as an application of Book I §9.
- "Confinement" (D-41) in space and along paths has an N antecedent in sealed splits; in time and direction it needs
  Books III and IV.
- "Performance, norms, failure" (D-44) has no antecedent in N: no function, requirement or criterion appears. It
  remains a distinct subject. The two "experimental dimensions" of the strategy correspond to two N operations
  (vary the observation with the family fixed: `Cascade.Observation`; vary the family with the observation fixed:
  the field itself), so the evaluation layer can be stated over N without new foundations once a requirement is a
  question with a designated set of acceptable answers. That last step is my suggestion, not a Gen 9 statement.

The Book V / Book VI inconsistency in Gen 9 (D-05) is therefore best resolved by not having a "laws" book: abstract
law forms are Book I (already there), laws on histories are Book III, material relations are V, norms are VI.

### Placement open — visibility, legibility, knowledge of condition

*Already substantially addressed in N.* This is the later subject N covers most.
- Visibility as determination by a projection: `Cascade.Observation.Resolves`, `resolves_iff_factor`,
  `resolves_iff_outcomes`, `restates_iff_coarsest`; over a language `Cascade.Agreement.factors_iff`.
- The queue's starting case, "two fine accounts may produce the same coarse picture even though only one has a fine
  route": `Cascade.Abstraction.zoom_spurious_path`, with the exact lifting condition `Cascade.Relational.zoom_exact_iff`
  and, at interfaces, `Cascade.Excursion.Detour.route_differs`.
- What a retained view can still settle after evidence: `Cascade.Sufficiency.updated_field_recoverable_iff`.
- When a fact about a view can stand in for lost information: `Cascade.Substitution.replaceable_univ_iff`,
  `indispensable_univ_iff` (the profile criterion).
- Which observations are needed: lead's `NecessaryObservations.lean` over N.

*Remains distinct.* A record's continuing ability to settle a condition over time (needs histories); probability
(D-46; N excludes it); actual location (Book II: "'where' is not settled by design").

*Integration.* On this evidence the subject does not warrant a book. Its static part is Book I §6 and §9.6 as they
stand; its temporal part is a chapter of Book III; its probabilistic part is a conservative layer over families
(a measure on a family, entropy of the pushed-forward measure on the field), which changes no N answer.

---

## 3. Group F — precise status of D-47, D-48, D-51, D-53, D-54

**D-47 (quotient descent).** N has the content as kernel statements and not as quotient maps.
- "Determination ⇔ a map from record classes to answer classes exists": `Cascade.Observation.resolves_iff_factor`
  (on a family, needs `Nonempty A`, uses choice).
- "ker a is the coarsest sufficient partition": `Cascade.Observation.restates_iff_coarsest`, stated for observations
  (every resolving observation resolves a restating one) rather than for setoids.
- "Maps between record classes of the original and changed family": `Cascade.Agreement.respects_iff_descends` and
  `image_of_descends`, for an endo-operation on one situation type and a language view.
- Residual: (i) the canonical map `Quotient (ker r) → Quotient (ker a)` with computation on representatives,
  surjectivity onto realised classes, and injectivity of the answer-value map; (ii) the composition law for the
  descended maps of successive changes U, V; N has no such lemma, the lead's `respects_run` covers iterates of a
  command set; (iii) the heterogeneous case where the change maps one family to another carrier, which in N goes
  through `Cascade.Supply` traces instead. All three are routine; none changes an N answer. The distinction FP:33
  wants kept ("a determined question and a live fiber answering the current observation are different jobs") is
  kept in N: `Resolves` quantifies over all outcomes, `Field (restrict Γ (obs · = o)) q` is the live fibre.

**D-48 (answers at a record value).** Established. answersAt(b) is `Field (restrict Γ fun m => obs m = b) q`.
Empty / singleton / several is `Cascade.Answer.Field.trichotomy`. "Determines ⇔ all sections subsingleton" is
`Cascade.Observation.resolves_iff_outcomes` verbatim. "Undefined in every compatible case" versus "varying" is N's
treatment of *inapplicable* as an answer (Book I §2.2): a singleton field {inapplicable} is not a mixed field.
"Answers at a coarse value are the union over the fine values" was not found as an N lemma; proved here as
`Gen9Recovery.LaterBooks.field_coarse_iff`. "Pair coverage preserves all sections" is `Cascade.Answer.Field.comp`
with `Cascade.Agreement.field_eq_of_image`. Residual: none of substance.

**D-51 (retained middle).** Mostly established.
- Pushforward of a composite equals composite of pushforwards iff middle exchange:
  `Cascade.Relational.push_comp_exact_iff`; the back condition suffices: `push_comp_eq_of_back`,
  `back_iff_rightSat`. Neither saturation is necessary: `Separations.me_neither`.
- The failure case (first step ends at y, second leaves y′, same record): `Cascade.Abstraction.zoom_spurious_path`,
  `Cascade.Relational.spurious_not_exchange`; at wholes `Organization.Lift.UnmetWitnesses.witnesses_do_not_meet`.
- "r determines {q y | R x y} iff the back condition": not stated in N. Proved here in two forms.
  `resolves_outs_univ_iff_rightSat`: on the whole carrier it is exactly `Cascade.Relational.RightSat`.
  `resolves_outs_iff`: on a family Γ it is the back condition quantified over members of Γ only.
- Residual: N's `RightSat`, `LeftSat` and `Back` quantify over the whole carrier. N itself notes the consequence
  (`Cascade.Assembly.Unsaturated.amalg_without_saturation`: "saturation quantifies over every situation, not only
  over the family"). A family-relative saturation, with `me_of_rightSat` re-proved for it, is the missing piece and
  is what the physical uses need. The "declared codomain versus realised range" companion does not arise in N:
  `Cascade.Relational.push` and `zoom_exact_iff` speak only of realised points.

**D-53 (tightest definable bounds).** Not in N. `Cascade.Approximation` bounds a *family* between an inner and an
outer family and shows the pair of fields is exact information (`field_attained`, `settled_iff`); `Cascade.Family.hull_gc`
is a Galois connection between families of sets and intervals. D-53 bounds a *target profile* by definable profiles
in a sentence language ordered by a transfer preorder. The nearest N material is Book I §12.5 (canonical queries,
`Cascade.Language.Table.sat_canon_iff`) and `Cascade.Language.Ghost.no_defining_sentence`, and Book I §16.3 says the
general preservation theorem is not proved. Residual and a statable target: for a finite family of visible tables and
positive existential sentences, are the definable sets of members exactly the homomorphism-upward-closed sets, so that
the greatest definable set inside P and the least containing P are the upward interior and upward closure? The
B ⊆ Q ⊆ L side conditions of D-53 come from its two readings (truth, non-falsity) and need N's three answer
conditions to restate.

**D-54.** (a) `BackwardSchema ⇔ EM ∧ UC`. N does not calibrate its logic; `resolves_iff_factor` and
`respects_iff_descends` use `Classical.choice` and N's axiom set is the classical one. The statement is about
Cascade 3.0.0's `BackwardSchema`; its N analogue is "for every family, `Resolves` implies a factor exists", whose
constructive strength is the same question. Nothing in N or a later book relies on it. Low-priority opportunity.
(b) Checked sentence synthesis concerns `defW`/`defDec` of 3.0.0, which N does not contain. N's counterpart is the
canonical query, which is "a sentence, not a procedure" (Book I §12.5). Superseded as stated; the underlying wish
(a synthesis that returns a formula iff the target is definable) survives inside the D-53 residual.

D-49, D-50, D-52 were formalised by the lead. D-50 carries a caution from this file: Will ruled (intake P) that
future response may not be the entry point into state. `RepeatedChanges.lean` should be presented as a test of an
independently specified state family, never as its definition.

---

## 4. Book IV records: is any piece already an instance of N?

- **ATMS labels (D-36): yes, exactly.** With premises as a catalogue and the question's unwanted answers as X, a
  label member (consistent, entailing, minimal among consistent entailing environments) is an N support whose
  admitted family is inhabited: `Gen9Recovery.LaterBooks.isLabel_iff`, over `Cascade.Support.IsSupport`. The reason
  is that a subset of a consistent environment is consistent (`Cascade.Support.fam_anti`). "Entailed over every
  consistent superset" is `Cascade.Support.Excludes.mono`. N already carries the ATMS caution in its own words: "A
  support must not prove a determination through emptiness" (`conflict_excludes_everything`,
  `determined_of_support`). The conjunction rule reduces to `excludes_union_iff` (proved here); "labels of a
  conjunction are the minimal consistent unions" follows in a finite catalogue with `exists_support` and was not
  machine-checked. The nogood remark (replacing exclusive assumptions by their disjunction) is the lead's rejoin
  closure, not a support fact.
- **Port relations versus `Cascade.Assembly` (D-24, D-27, D-35b): partly.** A port pair is an N interface when both
  sides read the same tuple; then amalgamation is the question. N's interface is binary (inside/outside); a junction
  of multiplicity above two has to be read as one part against the rest. N has no additive balance, so the
  conserving junction is not an N object.
- **Hiding an interior versus `Cascade.Excursion.Seal` (D-34 ch. 5, D-31 P-HIDE-STORE): pattern only.** The excursion
  theorem is about walks and their lengths. The claim that outer port pairs are continuation-sufficient has the same
  shape and would need its own proof.
- **Readout versus conserving junction, hold/slip, balance closure, junction/port bridge, ℤ→ring, node/difference,
  storage bridge:** none is an N instance. Hold/slip Theorem 3.2 (a), (b), (c) is now Lean-checked (P-HOLD
  discharged; the test "(b) should need only `L 0 0` and `0 ≤ v * i`" passes, plus no zero divisors).

---

## 5. Origin of queue items 1–26

Evidence found in the Gen 9 folder; no Owner quotation for any of items 1–26 was found.

1. `CURRENT.md`:332 (consolidation record): items 1–25 were placed 2026-11-18 by a Steward executing
   `Gen9_CURRENT_Consolidation1.zip`; "The Governor verified the complete contents of
   `Gen9_Research_and_Governance_Notes.md` version 2… against the returned `CURRENT.md`"; the note was then retired.
   So the immediate source of the consolidated text is a Governor-held note.
2. `commissions/1March04/BOOK_I_INVENTORY.md`:42–48 names the upstream packets item by item:
   `1March_Research_Queue_Placement.zip` "and 1March02 Governor direction selection" — "Original six leads and the
   directional addition" (items 1–6, and 7); `Gen9_BookI_Candidate_Sets.zip` — items 8–11;
   `Gen9_Record_Qualifications.zip` — items 12–15; `Gen9_BookII_Organization_Lead.zip` — "its added lead" (by
   elimination item 16; the file does not give the number); `Gen9_Joint_Possibilities_and_Confinement.zip` —
   "Cumulative numbering through 23".
3. The same file calls these "the later Owner-directed packets" (line 42) and "Owner-directed material" (line 3);
   `commissions/1March04/placement/PLACE.md`:6 says "The standing Owner-directed queue extends through item 23 in the
   Joint Possibilities packet"; `commissions/1March04/COMMISSION.md`:3 is headed "Owner-directed".
4. Item 7 is attributed to "1March02 Governor direction selection" (inventory line 44).
5. Items 24–25: `CURRENT.md`:287 says only "Visibility, legibility, and deterioration in knowledge are research
   leads", in a paragraph about the 1March04 governance assessment. The Owner later *amended* item 24
   (intake 2026-11-18-C, "actual location") and `commissions/HypothesisIntakeSetup/authority/OWNER_DIRECTION.md`:7
   speaks of "the open visibility-and-legibility question about actual location" as existing.
6. Item 26 was moved from the legacy queued-work list at the consolidation closeout (`CURRENT.md`:334); its content
   originates in the Steward's Book IV outline and strategy v4.

What this supports. Items 1–23 were composed in Governor-prepared packets that the Governor's own documents describe
as Owner-directed. None of the packets is in the folder (they are provider library links), so the wording cannot be
attributed to Will and the extent of his direction per item cannot be established. Item 7 was a Governor selection.
Items 24–25 have no stated origin beyond "research leads" in a Governor-maintained note. Item 26 is Steward-originated.
The phase-1 label "unclear (Governor-maintained queue)" should be refined for items 1–23 to
"Governor-composed, described by the Governor as Owner-directed; packets not in folder". It should stay "unclear" for
24–25. Whether the pre-Gen 9 discussion (PASI:598–698, where Will's own emphasis is "pressure and elevation, passage
conditions, resistance, and possible accumulation") is the root of items 4–6 is plausible from content and is not
documented.

---

## 6. Significance increased under N

1. **Will's intake P is an N expansion.** "Sets of candidate bearers and some other new set" is `expand Γ I`. N's
   expansion theorem decides when the new layer is conservative over Books I–II and whether bearer and state
   candidates may be treated separately (rectangularity). This turns an open Owner formulation into a statable first
   construction for Book III (record 07).
2. **D-11 is half answered.** N's situations already separate organization from world, so the "extra degree of
   freedom" exists statically; the hypothesis sharpens to its temporal half (record 08).
3. **D-36 becomes a theorem about N.** ATMS label members are N supports with inhabited families (record 20). N's
   prior-art file does not mention de Kleer; this is a prior-art addition N could carry.
4. **D-51's set-valued form identifies a real gap in N's saturation conditions** (carrier-wide quantification), which
   N itself flags at `amalg_without_saturation` (record 28).
5. **D-40 needs no new theory of laws.** With `Cascade.Support.recorded_iff_support`, "law-based versus
   evidence-based exclusion" is a two-class premise catalogue; only the history family is missing (record 03).
6. **D-45 (visibility/legibility) is largely N §6, §9.6 and §10.** The proposed further book is not warranted on
   present evidence (record 24).
7. **D-25 is cheap.** The proposed primary object of Book IV has its first theorem checked in forty lines without N,
   which suggests Book IV's arithmetic core can start as an independent module and meet N only at interfaces
   (record 15).
8. **D-12 (growth) meets N's own open questions 9 and 10** on coupled families; a state layer is a coupling
   (record 10).
9. **D-29 gains a criterion from N:** a constructed participant is admissible when its introduction is a
   conservative act; dropping a loop law is detectable as a reopening act (record 18).

## 7. Possible deficiencies in N (for Owner adjudication)

These are proposals. None is a repair and none shows an N theorem false.

1. **Family-relative saturation.** `Cascade.Relational.RightSat`, `LeftSat`, `Back` quantify over all elements of the
   carrier. The sufficient conditions for middle exchange therefore cannot be applied to a family that is a proper
   subset, although `MiddleExchange` for the family-restricted relations is what `amalg_iff_exchange` uses. N records
   the gap as a remark. `resolves_outs_iff` shows the family-relative form is the one that characterises resolving.
   Proposal: add relativised saturations and re-derive `me_of_rightSat`.
2. **No running correspondence to Cascade 3.0.0.** The Owner's Cascade 4.0.0 direction (CUR:311–315) asks for a
   correspondence recording where the newer account "preserves them, changes the premises, or changes what can be
   inferred". I found none in N's `BOOK/` or `README.md` (search for "3.0.0" and "inherited"); I did not search
   `LEAN/` comments or `tools/`. If none exists, this is an unmet Owner direction rather than a mathematical defect,
   and Will may regard it as superseded by N's adoption.
3. **The transition remark is one step only.** Book I §4.4 and §16.3 say "families can be paired with successors".
   Read literally that is what `Cascade.Family.Fitting` proves. A reader could take it to cover histories; it does
   not. No change is needed if the wording is read strictly. Noted because the later-book account will lean on it.
4. **Prior art.** N's `PRIOR_ART.md` has no entry for assumption-based truth maintenance beside §9.4 supports
   (searched for "ATMS", "de Kleer": no hit). Given `isLabel_iff` this is an omission of attribution, not of
   mathematics.
