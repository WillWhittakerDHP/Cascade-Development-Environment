# Cascade — Case atlas

Every case below is a Lean fixture whose stated result is a kernel-checked theorem (or, where marked,
an executed `#guard`), and most also appear in the case bank `tests/CaseBank.lean`, which recomputes
them through the public entry or the named procedure and prints `CASE BANK: n/n`.  Cases are indexed by
the **distinction** each one establishes or refutes, not by its story.  A case demonstrates a
distinction on one input; it does not prove a general theorem, and each entry names the general theorem
it instantiates where there is one.

Entry format: **setup** · **question** · **result** (exact) · **distinction** · **refutes** (the
tempting alternative it rules out) · **general theorem** · **limits** · **Lean** (fixture) · **case
bank** (group of `tests/CaseBank.lean`).  The case modules are imported by `Cascade.Cases` and listed in
`INDEX.md` under *Cases*.

## Contents

* **A.** Bearers, descriptions and organization
  * A1 A place's parts are new constituents; the bearer stays a constituent (the furnace)
  * A2 An orthogonal decomposition keeps constituency and changes membership
  * A3 Replacement is not refinement; reports follow the description
  * A4 Identity and distinctness evidence
  * A5 Co-reference determined, bearer open
  * A6 Modeling descriptions as blobs forbids co-reference
  * A7 Harel's edge clause has no relation on meanings
  * A8 Annihilation
* **B.** Families and correlation
  * B1 Correlation through admissibility (the leaking pipe)
  * B2 Identical pairwise verdicts, opposite joint answers
  * B3 Per-description `which` statuses lose a joint answer
  * B4 Marginals of a correlated listed family
  * B5 An empty coupling, a confident local answer
  * B6 A cycle is not a chain
  * B7 Definite disjunction without a witness
  * B8 Messages of a tree family keep the correlation; a stale message misleads
* **C.** Answers, *inapplicable* and refusal
  * C1 Three policies, three fields (testimony)
  * C2 No admissible situation is not *inapplicable*
  * C3 A refusal carries no information
  * C4 Qualification is not a filter
  * C5 A `which` question is not a partition
* **D.** Evidence, revision and views
  * D1 Revision reopens; conditioning cannot reproduce it
  * D2 Same verdict, different observation field
  * D3 A view sufficient now, wrong after an update
  * D4 A quotient invents passage
  * D5 The hull of correlated alternatives is inconclusive
  * D6 Replacing deleted information: one fact against the entailed theory
* **E.** Supplied meanings, adequacy and the supply a question needs
  * E1 Packaging the constraints does not change the answer
  * E2 An idle unsupplied slot is not needed
  * E3 A needed supply that is missing or unusable is refused
  * E4 Fidelity is question-relative (two slots)
  * E5 An unfaithful idle slot: entitled answer, unfaithful data
  * E6 Self-filtering: the circular test certifies a false field
  * E7 The hypothetical readings must be unrestricted
  * E8 The response-invariance theorem needs its two hypotheses
  * E9 Contested answers and latitude
  * E10 Neededness is not contract-relative: a conservative unfaithful refusal
  * E11 A missing law is refused, not false
* **F.** Typed accounts and joint membership
  * F1 A supported classification whose criterion can fail
  * F2 Membership as an interpreted coordinate
* **G.** Execution: what a procedure may set aside, and where it stops
  * G1 The remainder must be shown consistent
  * G2 Locality is not containment
  * G3 An apparent coupling that is genuine
  * G4 A limit of a routine, not of the family
  * G5 Resource refusals on genuinely coupled inputs
  * G6 Answers do not depend on the registry
* **H.** Assembly through interfaces and gluing
  * H1 A non-difunctional compatibility; shared witnesses
  * H2 The product guard is wrong on a non-rectangular family
  * H3 Two satisfiable parts, an empty join
  * H4 Gluing through an open, unsettled interface: coupling, empty compatibility, anchoring
  * H5 A route that leaves and re-enters the inside
  * H6 Join trees need running intersection
  * H7 Evidence that destroys an extreme
  * H8 Splits: a straddling whole does not recombine; stale summaries answer wrongly
* **I.** Organization
  * I1 Overlap is not transitive; empty wholes are not extensional
  * I2 Perspectives as cells, not orthogonal components
  * I3 Pairwise possibility is not joint possibility
  * I4 Lifts: bicoverage without matching; witnesses that do not meet
  * I5 Occurrences: parallel occurrences; parity
  * I6 Redescription: part-level scope is new supply; conservativity without a section
  * I7 Product meaning and the listed-cell isomorphism
* **J.** Integrated cases
  * J1 The landing case and its deletions, through laws
  * J2 Two perspectives genuinely needed; the combination fact
  * J3 The presentation rival: bridge and separation
  * J4 The rival on one signature: certain answers agree, possible answers and counting separate
  * J5 The landing over varying cell-organization suppliers, through the public entry
* **K.** The general language of inquiry (K1–K11)
  * K11 Which half a constraint keeps: implications, cardinality and Horn rules on two open tuples
* **L.** Sameness and identity (L1–L3)
  * L3 The map of identifications of completions: every inclusion strict
* **M.** Questions of the public entry in the added settings of Book I
  * M1 Implications among open tuples carry exclusions and facts; a crossing goes to enumeration
  * M2 Leaf claims through the entry: witnesses, restricted tops, resolved alternatives, a named gap
  * M3 A split changes where the work lies, not the answer
  * M4 Suppliers declared as a family; an allowance on open entries
  * M5 One node of a tree family
* **N.** Partial presentations: the extremes and claims about unnamed leaves
  * N1 The bottom transfer needs sound containment
  * N2 Shared and independent witnesses; universal claims and the extremes
* **P.** Bounds, supports and what an answer rests on
  * P1 Bounds on a family: what they settle and what they do not
  * P2 Alternative and synergistic supports
  * P3 Added supply determines what the record leaves open
  * P4 An observation that restates the question
  * P5 An added vocabulary keeps old answers only under coverage

## A. Bearers, descriptions and organization

### A1. A place's parts are new constituents; the bearer stays a constituent (the furnace)

* **Setup.**  A room containing the furnace's place, atomic, holding the furnace (`Cascade.O1`).
  Refined: the place gains blower, heat exchanger and controls as atomic parts; the furnace as a unit
  stays at one atomic part (`Cascade.O2`).
* **Question.**  Every question about the furnace that reads the organization through constituency.
* **Result.**  The two organizations correspond for constituency on the furnace with the old blobs kept,
  and every such question keeps its answer; the blower is a new constituent of the place.
* **Distinction.**  Constituency correspondence versus identity of organizations.
* **Refutes.**  "Adding detail changes what the old questions mean."
* **General theorem.**  `Cascade.semanticAnswer_constituency`.
* **Limits.**  Constituency atoms only; every candidate of every description among the corresponding
  bearers; laws that do not read the organization (law bodies are not renamed).
* **Lean.**  `Cascade.furnace_constituency`, `Cascade.furnace_answers_kept`, `Cascade.furnace_new_parts`.

### A2. An orthogonal decomposition keeps constituency and changes membership

* **Setup.**  `Cascade.O2π`: the refined place with components heat path {blower, heat exchanger, unit} ∣
  controls.
* **Question.**  Is the furnace a constituent of its place?  An element of its meaning?
* **Result.**  A constituent in `O1`, `O2` and `O2π`; an element of the meaning in `O1` and `O2`, not in
  `O2π`, whose meaning is pairs.
* **Distinction.**  Constituency (π-blind) versus meaning membership (π-sensitive).
* **Refutes.**  "A constituency correspondence preserves every organizational question."
* **Limits.**  Membership and component questions need a theory of refinement that is not defined here.
* **Lean.**  `Cascade.furnace_member_changes`; the same σ and μ with and without π:
  `Cascade.member_pi_sensitive`; the heater `Cascade.Examples.Organization.element_vs_constituent`.

### A3. Replacement is not refinement; reports follow the description

* **Setup.**  `Cascade.O3`: the place holds a replacement furnace.  "The furnace in its place"
  (candidates: either furnace; constraint: a constituent of the place) and "the old furnace"; a strict
  report that the furnace leaks, attached to one or the other.
* **Result.**  No blob map makes `O1`, `O3` correspond for the old furnace.  A report on the place
  description forces the old furnace to leak before and the new one after; a report on the anchored
  description stays with the old furnace.
* **Distinction.**  A continuing bearer versus a bearer replaced at a continuing place.
* **Refutes.**  "Attributions belong to places."  A replacement can still correspond on other bearers
  (`Cascade.wall_stud_replaced`).
* **Lean.**  `Cascade.replace_no_correspondence`, `Cascade.location_report_follows_place`,
  `Cascade.anchored_report_stays`, `Cascade.reanchor_report`.

### A4. Identity and distinctness evidence

* **Setup.**  "The furnace" and "the unit with the red tag", each able to denote either of two bearers,
  with conflicting reports.
* **Result.**  Under identity evidence no situation is admissible; under distinctness evidence the reports
  are consistent.
* **Distinction.**  Co-reference is decided by evidence, not by the organization.
* **Lean.**  `Cascade.coref_merge_conflict`, `Cascade.coref_split_consistent`.

### A5. Co-reference determined, bearer open

* **Setup.**  Two descriptions constrained to co-refer, each able to denote bearer 0 or 1.
* **Result.**  "Do they co-refer?" determined *yes*; "which bearer?" underdetermined.
* **Distinction.**  A determined relation between descriptions versus an open identification of bearers.
* **General theorem.**  `Cascade.Abstraction.nonidentifiable`.
* **Lean.**  `Cascade.Examples.Inference.coref_certain_bearer_open`.

### A6. Modeling descriptions as blobs forbids co-reference

* **Setup.**  Two descriptions encoded as two atomic blobs of the organization.
* **Result.**  Atomic disjointness forbids them to denote one bearer, which the reference layer allows.
* **Distinction.**  Bearer versus place.
* **Lean.**  `Cascade.Examples.Organization.alias_encoding_violates_disjointness`,
  `Cascade.Examples.Organization.coref_legal`.

### A7. Harel's edge clause has no relation on meanings

* **Setup.**  Blob 0 with atomic subblobs 1 and 2 in one component; one edge `0 → 1`; `μ(1) = {d}`,
  `μ(2) = ∅` — every restriction of the source met.
* **Result.**  Blobs 0 and 1 mean the same set; no relation on meanings satisfies the clause.
* **Distinction.**  Edges between blobs versus a relation between their meanings.
* **Lean.**  `Cascade.PriorArt.Harel.CounterEM.no_induced_relation`,
  `Cascade.Correspondence.Harel.hedge_no_induced_relation`.

### A8. Annihilation

* **Setup.**  The heater (Fuel ∣ Vent) with the vent emptied.
* **Result.**  Gas is still a constituent; the heater has no configuration.  Constituency and atom
  membership give identical verdicts on the full and annihilated models; configuration membership
  separates them, and the formula language has no atom to ask it.
* **Lean.**  `Cascade.FinHigraph.annihilation`, `Cascade.Examples.Listed.annihilation_example`,
  `Cascade.Examples.Inference.annihilation_run`.

---

## B. Families and correlation

### B1. Correlation through admissibility (the leaking pipe)

* **Setup.**  Pipe A drains only; pipe B, of unsettled existence, drains or goes elsewhere; the furnace
  is open.  "The leaking pipe" is A or B.  Constraint: B does not both drain and reach the furnace.  A
  strict source: the leaking pipe drains.
* **Question.**  Does the leaking pipe reach the furnace?
* **Result.**  Determined *no*; recorded instead of strict, underdetermined.  The leaking pipe may be B,
  and B may reach the furnace, never together.
* **Distinction.**  The joint family versus the product of possible reference and possible structure.
* **Refutes.**  Pairing marginal possibilities.
* **General theorem.**  `Cascade.Family.pair_field_sub`, `Cascade.Family.pair_field_strict`.
* **Lean.**  `Form.JointDemo.leak_may_be_B`, `Form.JointDemo.B_may_reach_furnace`,
  `Form.JointDemo.not_jointly`; asked as a joint leaf question, the answer is unchanged
  (`Form.LeafClaimJointCases.LeakingPipe.conservative`).  **Case bank.**  `formCases` ("leaking pipe reaches the furnace?").

### B2. Identical pairwise verdicts, opposite joint answers

* **Setup.**  Three descriptions; two different constraints giving identical pairwise co-reference
  verdicts.
* **Result.**  "Do exactly two co-refer?" is *yes* under one and *no* under the other.
* **Lean.**  `Cascade.Examples.Inference.pairwise_joint_run`,
  `Cascade.Examples.Listed.pairwise_same_joint_differs`.

### B3. Per-description `which` statuses lose a joint answer

* **Setup.**  `IA`: exactly one of two descriptions denotes bearer 0.  `IB`: at least one does.
* **Result.**  The same statuses and the same determined disjunction; only in `IB` can both be answers
  together.
* **Lean.**  `Inquiry.Examples.which_marginals_lose_joint`.

### B4. Marginals of a correlated listed family

* **Setup.**  The family `{(0,0), (1,1)}`.
* **Result.**  "Are the coordinates equal?" determined over the family, underdetermined over the product
  of its marginals.
* **Lean.**  `Cascade.Abstraction.marginals_not_sufficient`, `Cascade.Decomposition.corr_cross_query`.

### B5. An empty coupling, a confident local answer

* **Setup.**  Two factors whose coupling admits nothing.
* **Result.**  One factor alone gives determined *true*; the joint family is empty.
* **Refutes.**  Ignoring the coupling.
* **Lean.**  `Cascade.Decomposition.emptyCoupling_local_vs_joint`.

### B6. A cycle is not a chain

* **Setup.**  Three subsystems with values {0, 1}, "adjacent ones differ".
* **Result.**  As a chain the first subsystem is open; closed into an odd cycle nothing is admissible.
* **Lean.**  `Cascade.Decomposition.odd_cycle_not_chain`; through the core:
  `Cascade.Examples.Inference.cycle_run`.

### B7. Definite disjunction without a witness

* **Setup.**  A description denoting the Gas bearer or the Electric bearer of the heater.
* **Result.**  "Below Gas or below Electric?" determined *yes*; each disjunct open.
* **Lean.**  `Cascade.Examples.Inference.disjunction_run`, `Cascade.Examples.Listed.disjunction_certain_no_witness`.

### B8. Messages of a tree family keep the correlation; a stale message misleads

* **Setup.**  Parts at the nodes of a finite tree, each with a list of local values, edges with compatibilities
  (`Cascade.TreeFamily`): a root carrying a shared witness `{0, 1, 2}` with two leaves that must equal it; a root
  `{0}` and a leaf `{0, 1}` under equality; a star of six leaves; a path root — middle — leaf with values `{0, 1}` and
  equal neighbours, whose leaf is then restricted to `{1}`.
* **Result.**  Each leaf of the shared witness is open over `{0, 1, 2}`, the two are always equal, and evidence at
  the witness determines both; the product of their exact local fields does not see the equality.  The root and leaf
  under equality are consistent downwards, yet the leaf value `1` extends to no assignment.  The star's joint family
  has 65 members while every message has two values; under a compatibility that always fails, every pair is
  evaluated and the counted bound is attained.  On the path, reusing the stored messages after the leaf changes leaves
  the root open; refreshing the messages on the path from the leaf to the root determines it, as the changed family
  does.
* **Distinction.**  The exact field of one node, from messages, versus the product of node fields; consistency in
  both directions versus one; refreshing the changed path versus reusing it.
* **Refutes.**  "Node fields determine questions about two nodes"; "downward consistency suffices"; "stored
  messages stay valid after a change".
* **General theorem.**  `Cascade.TreeFamily.Tree.separator_at`, `Cascade.TreeFamily.Tree.feasibleAt_of_consistent`,
  `Cascade.TreeFamily.Tree.feasibleAtCount_snd_le`, `Cascade.TreeFamily.Tree.refreshFeasible_eq`.
* **Limits.**  Reuse is proved for questions at the root.  Through the public entry: M5.
* **Lean.**  `Cascade.TreeFamily.Witness.correlated`, `Cascade.TreeFamily.downward_not_enough`,
  `Cascade.TreeFamily.Star.large_family_small_messages`, `Cascade.TreeFamily.Star.bound_attained`,
  `Cascade.TreeFamily.Stale.stale_on_path`.

---

## C. Answers, *inapplicable* and refusal

### C1. Three policies, three fields (testimony)

* **Setup.**  One description that may fail to denote; a report that its attribute holds.
* **Question.**  Does the attribute hold, presupposing denotation?
* **Result.**  `record`: {yes, no, inapplicable}; `ifDenotes`: {yes, inapplicable}; `strict`: determined
  *yes*.
* **Distinction.**  *Inapplicable* is an answer a policy can remove.
* **Lean.**  `Cascade.Examples.Inference.testimony_run`.

### C2. No admissible situation is not *inapplicable*

* **Setup.**  A joint input whose constraints admit nothing under any reading, and the same declarations
  with a consistent constraint.
* **Result.**  With a question whose presupposition fails everywhere: the consistent input gives
  determined *inapplicable*; the inconsistent one gives no admissible situation.
* **Lean.**  `Form.JointPotentialDemo.noAdmissible_not_inapplicable`,
  `Form.JointPotentialDemo.inconsistent_routes`; presupposition coded as false:
  `Inquiry.Resolution.inapplicable_vs_no`.

### C3. A refusal carries no information

* **Result.**  The same `unsupported` outcome is consistent with a determined and an underdetermined
  family; a one-sided answer on a superset is wrong on an empty family.
* **Lean.**  `Cascade.Listed.unsupported_uninformative`, `Cascade.Listed.oneSided_not_verdict`.

### C4. Qualification is not a filter

* **Result.**  Filtering situations by a qualification changes the answer to an unrelated question;
  imposing the qualification as a constraint changes the input.
* **Lean.**  `Inquiry.Resolution.qualification_not_filter`, `Cascade.filter_changes_answer`.

### C5. A `which` question is not a partition

* **Result.**  On `IB` the `which` issue is not closed under overlapping unions; no total answer map has
  its resolution conditions.
* **Lean.**  `Inquiry.which_not_partition`, `Inquiry.Resolution.mentionSome_not_partition`.

---

## D. Evidence, revision and views

### D1. Revision reopens; conditioning cannot reproduce it

* **Setup.**  A strict source reports "the motor is not energized".
* **Result.**  Determined *no*; relaxing the source to `record`, underdetermined; no list of accepted
  formulas turns the first input into the second.
* **Lean.**  `Inquiry.Examples.revision_reopens`, `Inquiry.Examples.revision_not_conditioning`.

### D2. Same verdict, different observation field

* **Setup.**  The blower motor, with and without the constraint "not (energized and free)".
* **Result.**  Both underdetermined; the outcome "shaft spins freely" excludes *yes* only with the
  constraint.  The voltage test resolves; the spin test splits without resolving; the thermostat display
  restricts the family without changing the answers.
* **Lean.**  `Inquiry.Examples.same_verdict_different_field`, `Inquiry.Examples.volt_resolves`,
  `Inquiry.Examples.spin_splits_two_live`, `Inquiry.Examples.thermo_neutral_but_restricts`.

### D3. A view sufficient now, wrong after an update

* **Lean.**  `Cascade.Abstraction.one_shot_not_update_stable`.

### D4. A quotient invents passage

* **Setup.**  A room's sink and ceiling merged into one summary node.
* **Result.**  An inside and an outside become connected; with connected fibres walks still shorten.
* **Lean.**  `Cascade.Abstraction.zoom_spurious_path`, `Cascade.Abstraction.zoom_bounded_false_path`.

### D5. The hull of correlated alternatives is inconclusive

* **Setup.**  Two correlated stand-in alternatives, in neither of which the receptacle is fed.
* **Result.**  The union answers determined *no*; the hull, joining edges of different alternatives, is
  inconclusive.
* **General theorem.**  `Cascade.Family.hull_not_complete`, `Cascade.Family.twoSearch_exact_iff`.
* **Lean.**  `Cascade.Examples.Standin.hull_inconclusive_example`.

### D6. Replacing deleted information: one fact against the entailed theory

* **Setup.**  (a) Inside `ℕ`, the family `{0}`, the grammar of facts "the view avoids this finite set" (closed under
  conjunction, infinite), the question "is it `0`?"; (b) the bare clause "some entailed fact determines the question"
  on an empty family, and on a family not contained in the relaxed family.
* **Result.**  (a) The entailed theory determines the question over the relaxed family, while no single entailed
  fact does.  (b) On an empty family every fact is entailed; outside the relaxed family an entailed fact can determine
  an answer the family does not have.
* **Distinction.**  Replacement by one fact versus by the entailed theory; the definitional conditions `Γ ⊆ Rest`
  and `Γ` nonempty versus the bare clause.
* **Refutes.**  "If the observations jointly replace the deleted information, one of them does"; "an entailed fact
  that determines the question gives the family's answer".
* **General theorem.**  `Cascade.Substitution.replaceable_iff_jointly_of_finite`,
  `Cascade.Substitution.replaceable_univ_iff`, `Cascade.Substitution.indispensable_univ_iff`,
  `Cascade.Substitution.Replaceable.answer`.
* **Lean.**  `Cascade.Substitution.Cofinite.jointly_not_replaceable`, `Cascade.Substitution.FactDetermines.empty`,
  `Cascade.Substitution.FactDetermines.outside`.  Instances over organizations: J2.

---

## E. Supplied meanings, adequacy and the supply a question needs

### E1. Packaging the constraints does not change the answer

* **Setup.**  `Form.JointSlotsDemo.Jpack`: one referent, one attribute, a slot `S` read as the attribute
  under a contract fixing it true (the attribute meets it wherever the constraint can hold); the
  constraint written split, joined, as the clauses `A ∨ S`, `A ∨ ¬S`, `S`, in De Morgan form, reordered, with a repeated conjunct.
* **Question.**  Is the attribute true?
* **Result.**  One adequate answer, determined *yes*, for every listing; the listed standard certifies
  only some listings.
* **Distinction.**  The meaning of a constraint list versus its syntax.
* **General theorem.**  `Form.Joint.JInput.crSpace_agreeOn`, `Form.Joint.JInput.slotAdequacy_repackage`.
* **Lean.**  `Form.JointPotentialDemo.packaging_classes`, `Form.JointSlotsDemo.packaging_routes`.

### E2. An idle unsupplied slot is not needed

* **Setup.**  `Jpack` with the conjunct `T ∨ ¬T` added for a slot `T` that has a contract and no meaning.
* **Result.**  The two lists are equivalent; `T` is needed at no instance (the needed instances are
  exactly `S` at referent 0); both are answered determined *yes*.  The written gate of the listed
  standard refuses the second for want of `T`'s meaning.  The same idle mention in De Morgan, repeated
  and reordered forms is answered alike; the empty family and *inapplicable* survive it.
* **Distinction.**  The supply the question needs — instances essential under some reading — versus every
  textual mention.
* **General theorem.**  `Form.Joint.JInput.neededSupplied_of_supplied`, `Form.Joint.JInput.supply_congr`.
* **Lean.**  `Form.JointPotentialDemo.supply_needed_not_written`,
  `Form.JointPotentialDemo.supply_needed_presentations`,
  `Form.JointPotentialDemo.supply_needed_empty_inapplicable`, `Form.JointPotentialDemo.discard_idle_supply`.
  **Case bank.**  `supplyCases`.

### E3. A needed supply that is missing or unusable is refused

* **Setup.**  `Jpack` without `S`'s meaning; without its contract; with a contract naming an argument
  position the instance lacks.
* **Result.**  Blocked (missing meaning), no contract, unusable contract — refusals, none answered.  The
  supplied verdict, which reads the missing meaning as false, is no admissible situation
  (`Form.JointPotentialDemo.missing_meaning_reads_false`): answering from it would be wrong.
* **Distinction.**  A genuine missing supply versus an idle mention.
* **General theorem.**  `Form.Joint.JInput.slotAdequacy_needs_supply`.
* **Lean.**  `Form.JointPotentialDemo.needed_supply_refused`, `Form.JointPotentialDemo.needed_supply_not_false`.

### E4. Fidelity is question-relative (two slots)

* **Setup.**  `S` open (false … true) and supplied as the attribute; `T` fixed true by its contract; the
  constraint `S ∨ T`.
* **Result.**  `T` is essential at every member of the stratum (some reading makes `S` false there).
  Supplied false, it is refused as unfaithful, naming `T` at referent 0 alone, although its supplied
  verdict is determined *yes* while every faithful reading gives underdetermined.  Supplied true: adequate, underdetermined.  Written `S ∨ (T ∨ ¬T)`: nothing is essential,
  adequate whatever well-formed meaning `T` is given; the listed standard refuses.
* **Distinction.**  Where an instance matters, versus where it is mentioned.
* **General theorem.**  `Form.Joint.JInput.exists_adequate_iff`, `Form.Joint.JInput.slotAdequacy_unfaithful`.
* **Lean.**  `Form.JointPotentialDemo.two_slots`, `Form.JointPotentialDemo.culprits_two_slots`.

### E5. An unfaithful idle slot: entitled answer, unfaithful data

* **Setup.**  `Jpack` with `T` supplied false against a contract fixing it true, `T` idle.
* **Result.**  Answered determined *yes*; the data is provably not globally faithful
  (`GloballyFaithful` is a proposition, decided here by proof, not by a procedure).
* **Distinction.**  Question-relative fidelity versus global data integrity.
* **Lean.**  `Form.JointPotentialDemo.idle_routes`, `Form.JointPotentialDemo.idle_rival_refuses`;
  `Form.Joint.JInput.GloballyFaithful`.

### E6. Self-filtering: the circular test certifies a false field

* **Setup.**  `Form.JointSlotsDemo.Jself`: the contract fixes `S` true; the constraint requires `S`; the
  supplied meaning reads `S` as the attribute.
* **Result.**  On every member the supplied meaning admits, it is within its contract, and its verdict is
  determined *yes*; every reading faithful on the stratum gives underdetermined {yes, no}; the analysis
  refuses as unfaithful.  Agreement of the supplied verdict with every faithful reading does not make an
  unfaithful meaning adequate either.
* **Distinction.**  Judging fidelity on the stratum versus on the members a reading admits.
* **General theorem.**  `Cascade.Answer.Readings.selfFaithful_unsound`.
* **Lean.**  `Form.JointSlotsDemo.self_filtering_rejected`, `Form.JointSlotsDemo.self_routes`,
  `Form.JointPotentialDemo.pack_unfaithful`, `Form.JointPotentialDemo.agreement_not_faithfulness`.
  **Case bank.**  `jointSlotCases`.

### E7. The hypothetical readings must be unrestricted

* **Setup.**  The contract fixes `S` true; the constraint requires it false; the supplied meaning is
  false.
* **Result.**  The members some reading *within the contracts* admits form an empty set, so every
  faithful reading there gives no admissible situation, while the supplied verdict is determined *yes*.
* **Refutes.**  A contract-respecting stratum.
* **Lean.**  `Form.JointPotentialDemo.restricted_projection_misses`.

### E8. The response-invariance theorem needs its two hypotheses

* **Setup.**  Equivalent lists that add an idle conjunct naming an undeclared description; an idle
  membership in a type without type content; an idle role reading without its binding, and a role
  reading outside its type.
* **Result.**  Each changes no semantic answer, and each is refused as a defect of the declarations.
* **Distinction.**  Malformed or uninterpreted declarations versus readings a contract bounds.
* **General theorem.**  `Form.Joint.JInput.slotAdequacy_repackage` (hypotheses: equal well-formedness;
  agreement on the needs from no slot).  The first countermodel violates only the first hypothesis, the
  membership countermodel only the second.
* **Lean.**  `Form.JointPotentialDemo.malformed_written_form` (idle undeclared description),
  `Form.JointPotentialDemo.membership_written_form` (idle uninterpreted membership),
  `Form.JointPotentialDemo.role_written_form` (idle role reading without its binding, and a role reading
  outside its type).

### E9. Contested answers and latitude

* **Setup.**  A contract leaves the reading of `S` open where it matters.
* **Result.**  Unresolved meaning, naming the contested answers and the open instances; different
  completion-relative readings give different fields.
* **Conservative refusal.**  In `Form.JointSlotsDemo.Jrv` every rule — every reading uniform through what
  the situation shows — gives one field, and the input is still refused, because a reading that depends on
  which candidate a description denotes does not (`Form.JointSlotsDemo.rv_conservative`).
* **General theorem.**  `Cascade.Answer.Readings.uniformInvariant_not_invariant`,
  `Form.Joint.JInput.slotAdequacy_unresolved`.
* **Lean.**  `Form.JointSlotsDemo.rv_routes`, `Form.JointSlotsDemo.jc_routes`,
  `Form.JointSlotsDemo.jc_not_invariant`, `Form.JointSlotsDemo.jb_not_pointwise`.

### E10. Neededness is not contract-relative: a conservative unfaithful refusal

* **Setup.**  `S` fixed true by its contract and supplied true; the constraint `S ∨ T`; `T` fixed true by
  its contract and supplied false; the question "is the attribute true?".
* **Result.**  `T` is needed (some reading makes `S` false, and then `T` decides admission), and the input is
  refused as unfaithful at `T` — although, whenever `S` is read within its contract, the reading of `T`
  changes nothing, and the supplied verdict is the verdict of every completion-relative reading.
* **Distinction.**  Essential under some reading versus essential under readings respecting the other
  contracts.
* **Limits.**  Shows that the fidelity requirement is conservative; it never produces a wrong answer.
* **Lean.**  `Form.JointPotentialDemo.needed_not_contract_relative`,
  `Form.JointPotentialDemo.conservative_unfaithful`.

### E11. A missing law is refused, not false

* **Setup.**  "There is a leak here": an unsupplied law slot applied to the stain.
* **Result.**  The need list is exactly that law; supplying any law of the right arity removes it.
* **Lean.**  `Inquiry.Examples.leak_needs`, `Inquiry.Examples.leak_supplied`.  **Case bank.**  `coreCases`
  ("a call of an unsupplied law: refused as out of scope").

---

## F. Typed accounts and joint membership

### F1. A supported classification whose criterion can fail

* **Result.**  The classification policy returns *supported* while the observations admit a completion
  in which a criterion fails; one negative fact refutes a type whose criteria hold everywhere.
* **Distinction.**  A stated evidence policy versus a membership predicate.
* **Lean.**  `Form.ContractChecks.supported_yet_criterion_can_fail`,
  `Form.ContractChecks.refuted_yet_criterion_holds`.

### F2. Membership as an interpreted coordinate

* **Result.**  With the nameplate's source recorded, the policy says *supported* and membership is
  unresolved; trusted, membership is established; against contrary observations nothing is admissible.
* **Lean.**  `Form.JointDemo.policy_supported_membership_open`, `Form.JointDemo.trusted_nameplate_establishes`,
  `Form.JointDemo.trusted_contradiction_empty`.

---

## G. Execution: what a procedure may set aside, and where it stops

### G1. The remainder must be shown consistent

* **Setup.**  A self-contradictory record about a remote description.
* **Result.**  The local variables stay satisfiable; dropping the remainder turns no admissible situation
  into a determined answer.  The closure's separated guard finds the remainder unsatisfiable.
* **Lean.**  `Inquiry.Examples.drop_remote_unsound`; executed: `Cascade.Answer.Examples.IremoteOpen`,
  `Cascade.Answer.Examples.answerBlockAlone` (`#guard`).  **Case bank.**  `closureCases`.

### G2. Locality is not containment

* **Setup.**  A breaker outside the furnace hierarchy, tied to the motor by a supplied law and reported off
  by a strict source.
* **Result.**  The motor question is determined; a slice keeping only the furnace side leaves it open.
* **Lean.**  `Inquiry.Examples.slice_drops_supply_path`.

### G3. An apparent coupling that is genuine

* **Setup.**  "Does bearer 0 exist?" — the existence bit read with both polarities.
* **Result.**  The certificate refuses the fixing; the answer is underdetermined, since bearer 0 may exist
  without being denoted.
* **Lean.**  `Cascade.Answer.Examples.IexOpen` (`#guard`).

### G4. A limit of a routine, not of the family

* **Setup.**  `Form.ContractChecks.Pd`: a settled closed whole with two parts of unsettled existence.
* **Result.**  The route and alternatives procedures refuse at every fuel and positive budget; the exact
  presentation procedure returns underdetermined.
* **Distinction.**  A procedure's refusal versus the family's verdict.
* **Lean.**  `Form.ContractChecks.Pd_unsupported_all`, `Form.JointDemo.Pd_exact`.

### G5. Resource refusals on genuinely coupled inputs

* **Setup.**  Cliques of `K` descriptions with "adjacent ones differ"; questions reading every attribute.
* **Result.**  Answered exactly while the closure's frontier stays within the allowance; beyond it,
  refused with the stage and the allowance named — never an answer.  Measured behaviour:
  `technical/09_limits_and_open_questions.md`.
* **Lean.**  `Cascade.Answer.closure_declines_resource`.  **Case bank.**  Part C and D (execution cases).

### G6. Answers do not depend on the registry

* **Result.**  Any two registries in any orders that both answer agree; appending a route changes no
  answer already given.
* **Lean.**  `Cascade.Answer.answers_agree`, `Cascade.Answer.dispatch_append`.  **Case bank.**
  `entryCases`.

---

## H. Assembly through interfaces and gluing

### H1. A non-difunctional compatibility; shared witnesses
* **Setup.**  Two inside parts, two outside parts, compatibility `{(x₀,y₀),(x₀,y₁),(x₁,y₁)}`.
* **Result.**  Not difunctional, so no single interface value represents it; shared witnesses do.
* **General theorem.**  `Cascade.Assembly.eqRep_iff_difunctional`, `Cascade.Assembly.setRep_always`.
* **Lean.**  `Cascade.Assembly.NonDifunctional.not_difunctional`, `Cascade.Assembly.NonDifunctional.not_eqRep`,
  `Cascade.Assembly.NonDifunctional.setRep`; reused across point evidences it needs shared witnesses
  (`Cascade.Assembly.NonDifunctional.no_single_valued_for_points`).
* **Organizational reading.**  Two outside records naming overlapping zones `{p₁, p₂}` and `{p₂, u}`: the
  shared-witness route agrees with the joint list for every outside evidence, the two records together determine `p₂`
  while each alone leaves it open, and no single-valued interface serves both evidences.  The modelled costs of the
  two routes on this inference are 11 for the shared witness and 12 for the joint list; each counts its own
  operations, so the figures are not one measure.  The interior is one listed portion `u`.
  **Lean.**  `Organization.Indispensable.OverlappingZones.route_agrees`,
  `Organization.Indispensable.OverlappingZones.two_records_determine`,
  `Organization.Indispensable.OverlappingZones.no_single_valued_for_overlap`,
  `Organization.Indispensable.OverlappingZones.cost_instance`.

### H2. The product guard is wrong on a non-rectangular family
* **Result.**  "The local field whenever the outside evidence is satisfiable" gives a wrong answer when the family is
  not rectangular; the listed route keeps the correct verdict.
* **General theorem.**  `Cascade.Assembly.fieldEq_iff_amalg`.  **Lean.**  `Cascade.Assembly.ProductGuard.guard_wrong`, `Cascade.Assembly.ProductGuard.route_determined`.

### H3. Two satisfiable parts, an empty join
* **Result.**  Each side satisfiable, interfaces incompatible: the join is empty and the route reports *no admissible
  situation*.  **Lean.**  `Cascade.Assembly.EmptyJoin.no_admissible`, `Cascade.Assembly.EmptyJoin.route_noAdmissible`; marginals without a
  joint `Cascade.Assembly.CyclicMarginals.cyclic`; amalgamation without saturation `Cascade.Assembly.Unsaturated.amalg_without_saturation`.

### H4. Gluing through an open, unsettled interface
* **Setup.**  A point inside a closed boundary, an open unsettled interface holder, a point outside.
* **Result.**  Coupling, empty compatibility and anchoring on actual presentations.
* **General theorem.**  `Form.Pres.Open.Cut.recomb_completes`, `Form.Pres.Open.Cut.field_local`.
* **Limits.**  Semantic cases: `Form.Pres.ask` declines them (an endpoint is unsettled).  **Lean.**  `Form.Pres.Open.Unsettled.coupled_field_changes`, `Form.Pres.Open.Unsettled.empty_compatibility`,
  `Form.Pres.Open.Unsettled.anchored_forces_face`; isolated `Form.Pres.Open.Isolated.isolated_instance`; premise deletions
  `Form.Pres.Open.CutPremises.sealing_broken`, `Form.Pres.Open.CutPremises.settled_forces_face`.

### H5. A route that leaves and re-enters the inside
* **Result.**  Two completions with the same inside part and interface value answer a route question between two
  inside referents differently; the excursion summaries of their outside parts differ in exactly one excursion, and the
  excursion theorem reads the answer off the inside part and that summary.  **Lean.**
  `Form.Pres.Open.Reentry.inside_route_not_inside_question`, `Form.Pres.Open.Reentry.excursion_differs`,
  `Form.Pres.Open.Cut.ans_inside_iff`; generic `Cascade.Excursion.Detour.route_differs`; a correlated family of outsides
  `Cascade.Excursion.Correlated.union_not_exact`.

### H6. Join trees need running intersection
* **Setup.**  Relations over named coordinates at the nodes of a tree, neighbours agreeing on shared coordinates:
  (a) three relations on one coordinate, one tuple each, on a path whose middle schema is empty; (b) the cycle of
  three inequalities placed on a path; (c) the schemas `{0, 1}`, `{1, 2}`, `{2, 0}` on any three-node tree.
* **Result.**  (a) and (b) are consistent on every tree edge and their full join is empty.  (c) No tree of either
  shape, under any rooting or order of the children, has running intersection on these schemas, whatever the
  relations.
* **Distinction.**  A join tree (running intersection) versus a tree of relations; consistency on the tree edges
  versus global consistency.
* **Refutes.**  "Pairwise consistency along some tree gives a joint."
* **General theorem.**  `Cascade.JoinTree.RelTree.fullJoin_of_fits`, `Cascade.JoinTree.RelTree.extends_of_consistent`;
  marginals without a joint `Cascade.Assembly.CyclicMarginals.cyclic`.
* **Limits.**  The rooted running-intersection form is not proved equivalent to the other characterizations of
  acyclicity.
* **Lean.**  `Cascade.JoinTree.Gap.consistent_without_join`, `Cascade.JoinTree.Triangle.path_consistent_without_join`,
  `Cascade.JoinTree.Triangle.shape3`, `Cascade.JoinTree.Triangle.no_join_tree`.

### H7. Evidence that destroys an extreme
* **Setup.**  Sealed cuts of presentations with an outside that is (a) known to be one of two scopes, each allowing
  one of two excursions needed by an inside route; (b) known to connect the interface point `4` to the closed whole
  `7`, whose parts lead to different interface points.
* **Result.**  (a) Every completion of either scope answers *no*; both scopes lie in the scope allowing both
  excursions, whose top answers *yes*, and the union of the two alternatives' top excursions answers *yes* as well.
  (b) No completion's outside excursion summary lies below every completion's: there is no bottom.  "The route to `2`"
  and "the route to `3`" can each fail, yet "the route to `2` or to `3`" is determined *yes*; `Form.Pres.ask`
  declines.
* **Distinction.**  Extremal pairs taken from one completion versus unions or intersections over members; evidence
  beyond the presentation versus the presentation as the only evidence.
* **Refutes.**  "The top of an enclosing scope, or the union of the alternatives' tops, decides a disjunction of
  scopes."
* **General theorem.**  `Form.Pres.Open.Cut.qVerdict_extremal`, `Form.Pres.Open.Cut.top_pair_max`,
  `Form.Pres.Open.Cut.bot_pair_min`; generic `Cascade.Excursion.Correlated.union_not_exact`.
* **Limits.**  That the family of (a) has no dominating member is not proved as a theorem.
* **Lean.**  `Form.Pres.Open.Alternatives.top_destroyed`, `Form.Pres.Open.Alternatives.union_answers_yes`,
  `Form.Pres.Open.Unresolved.no_minimal_member`, `Form.Pres.Open.Unresolved.determined_yes_or`,
  `Form.Pres.Open.Unresolved.ask_declines`.

### H8. Splits: a straddling whole does not recombine; stale summaries answer wrongly
* **Setup.**  Splits of small presentations (`Form.Pres.Open.Straddle`, `Form.Pres.Open.LocalCases`): a whole with one
  part sealed inside and one on the interface; stored outside summaries reused after a change of the guard, of the
  outside evidence or of the outside scope; an endpoint with a part placed outside; an endpoint of unsettled
  existence.
* **Result.**  Two completions with the same interface value, a known connection at the straddling whole realized
  inside in one and outside in the other, do not recombine: no completion has the inside piece of the first and the
  outside piece of the second, also when the whole is nested.  Unchanged
  summaries with a changed guard, a stale bottom summary after new outside evidence and a stale top summary after an
  outside scope change each give a wrong answer; a stored top summary serves a new inside with a different exterior
  hub.  With a part placed outside, `Form.Pres.ask` answers and the local procedure declines.  An endpoint of
  unsettled existence is declined: without presupposition the route atom is determined *no*, with it the verdict is
  underdetermined between *no* and *inapplicable*.
* **Distinction.**  Sealing decided on licences (any split) versus recombination (sealed cuts with the naming
  discipline); reuse with the guard re-run and the agreement check versus reuse without them.
* **Refutes.**  "Equal local summaries make every stored answer reusable"; "the local procedure answers wherever the
  global one does".
* **General theorem.**  `Form.Pres.Open.Split.askLocal_sound`, `Form.Pres.Open.Split.askLocal_eq_ask`,
  `Form.Pres.Open.Split.askWith_stored`, `Form.Pres.Open.Split.topSumm_agree`.
* **Limits.**  Recombination for containment-coherent splits, local alternatives for unresolved outsides and reuse of
  a stored inside piece are not treated.  Counted licence evaluations: `technical/06_incomplete_structure.md`.
* **Lean.**  `Form.Pres.Open.Straddle.no_recombination`, `Form.Pres.Open.Straddle.nested_no_recombination`,
  `Form.Pres.Open.LocalCases.Reuse.guard_rechecked`, `Form.Pres.Open.LocalCases.Reuse.stale_bottom`,
  `Form.Pres.Open.LocalCases.Reuse.stale_top`, `Form.Pres.Open.LocalCases.Reuse.top_reused`,
  `Form.Pres.Open.LocalCases.OuterPart.local_declines`, `Form.Pres.Open.LocalCases.AbsentEndpoint.declined`.
  Through the public entry: M3.

## I. Organization

### I1. Overlap is not transitive; empty wholes are not extensional
* **Lean.**  `Organization.Incidence.OverlapChain.not_transitive`, `Organization.Incidence.OverlapChain.closure_adds`,
  `Organization.Incidence.EmptyWholes.not_extensional`; co-membership is not adjacency
  (`Organization.Incidence.CoMembership.same_incidence_different_links`).

### I2. Perspectives as cells, not orthogonal components
* **Lean.**  `Organization.Perspectives.orth_const_disjoint`, `Organization.Perspectives.PrintedClause.printed_admits_shared`,
  `Organization.Perspectives.joint_in_one_org`, `Organization.CellGen.cells_vs_product`.

### I3. Pairwise possibility is not joint possibility
* **Lean.**  `Organization.Perspectives.ParityAllowed.pairwise_not_joint`; statuses `Organization.Perspectives.ThreeStatus`.

### I4. Lifts
* **Lean.**  `Organization.Lift.Bicover.bicover_no_matching`, `Organization.Lift.UnmetWitnesses.witnesses_do_not_meet`,
  `Organization.Lift.MatchingComposition.composite_matching_no_factor`, `Organization.Lift.MatchingComposition.matching_cov_not_matching`,
  `Organization.Lift.ConverseRoute.converse_not_symmetric`.

### I5. Occurrences
* **Lean.**  `Organization.Occurrence.Parallel.parallel_not_iso`, `Organization.Occurrence.Parity.parity`,
  `Organization.Occurrence.SameSite.occurrence_witness_fitting`.

### I6. Redescription
* **Lean.**  Part-level scope is new supply: `Organization.Redescription.Gen.PartScope.not_route_conservative`,
  `Organization.Redescription.Gen.PartScope.no_section`, `Organization.Redescription.Gen.PartScope.lic_premise_needed`;
  conservative without a section: `Organization.Redescription.WithoutSection.conservative_without_section`; one isolated leaf
  flips a count: `Organization.Redescription.isolated_leaf_flips_twoLeaves`.

### I7. Product meaning and the listed-cell isomorphism
* **Setup.**  Finite classifications of listed bearers by perspectives and classes (`Organization.CellGen`): the
  instance `UntaggedClass`, with a class tagged with no existing perspective; `spec3`, in which every listed bearer has
  a class; the three-perspective classification of `Org3`; the product presentations `Px` and the nested `Nx`; and
  classifications that put a bearer in no class, in two classes of one perspective, or in a class with no perspective.
* **Result.**  Under `UntaggedClass` the orphan class separates generated cells that the cell organization merges,
  and there is no isomorphism at all — six blobs against four.  Over all of ℕ, `spec3` has exactly one cell more than
  its listed organization: the empty-signature cell, where every unlisted number is placed.  On `Org3`'s
  classification the cell organization is well formed and the product one is not.  A bearer in no class, a bearer in
  two classes of one perspective and a class tagged with no existing perspective each leave the product well formed:
  the boundary is drawn by perspective tags.  `Px` instantiates the root meaning, a
  constituent that is not a member, and annihilation; `Nx` derives nested tuples, with component participation at
  both levels.  The interpreter lists a computed meaning once per class it is reached through, so list multiplicity is
  not a count.
* **Distinction.**  The cell organization (overlap carried) versus the product meaning (tuples of disjoint aspects);
  being listed versus being classified.
* **Refutes.**  "The generator agrees with the cell organization whatever the tags"; "overlap within a perspective
  breaks the product".
* **General theorem.**  `Organization.CellGen.Spec.listedIso`, `Organization.CellGen.Spec.listed_meaning_iff`,
  `Organization.CellGen.Spec.prod_wellFormed_iff`, `Organization.CellGen.Spec.root_meaning`,
  `Organization.CellGen.Spec.root_meaning_empty_iff`, `Cascade.FinHigraph.ordMeans_partitioned_iff`.
* **Limits.**  That every specification violating `WellTagged` lacks an isomorphism is not proved; only the root of a
  product presentation is partitioned.
* **Lean.**  `Organization.CellGen.UntaggedClass.no_iso`, `Organization.CellGen.UntaggedClass.cellSig_not_injective`;
  the listed isomorphism and the extra cell over ℕ in detail: `Organization.CellGen.Spec.cls_sub_persp_iff`,
  `Organization.CellGen.Spec.source_meaning_listed`, `Organization.CellGen.Spec.cellOrg_empty_cell`,
  `Organization.CellGen.Spec.embedBlob_sub_iff`, `Organization.CellGen.Spec.embedBlob_model`;
  `Organization.CellGen.spec3_cells_nonempty`, `Organization.CellGen.spec3_extra_cell`,
  `Organization.CellGen.cells_vs_product`, `Organization.CellGen.Boundary.unclassified`,
  `Organization.CellGen.Px.overlap_within_perspective`, `Organization.CellGen.Boundary.untagged_class`,
  `Organization.CellGen.Px.root_meaning`, `Organization.CellGen.Px.const_not_member`,
  `Organization.CellGen.Px.annihilated`, `Organization.CellGen.Nx.nested_meaning`,
  `Organization.CellGen.Nx.in_components`.

## J. Integrated cases

### J1. The landing case and its deletions, through laws
* **Lean.**  `Organization.Integrated.landing_determined` and its `drop_*` witnesses; `Organization.IntegratedLaws.landing_by_laws`,
  `Organization.IntegratedLaws.drop_cross_law`, `Organization.IntegratedLaws.interiorLaw_not_pointwise`.

### J2. Two perspectives genuinely needed; the combination fact
* **Lean.**  `Organization.Indispensable.two_perspectives_needed`, `Organization.Indispensable.landing_fact_eliminates`,
  `Organization.PerspectiveCells.two_perspectives_needed_cells`, `Organization.PerspectiveCells.combination_replaces`,
  `Organization.PerspectiveCells.combination_not_A`, `Organization.PerspectiveCells.combination_not_B`.
* **Equal deletions.**  Deleting only the supplied facts, each perspective's are indispensable over the other's view
  (`Organization.Indispensable.B_supplied_indispensable`, `Organization.Indispensable.A_supplied_indispensable`, with
  the witnesses `Organization.Indispensable.witnessBsupplied`, `Organization.Indispensable.witnessAsupplied`), and over
  the joint view they are replaced at once by themselves (`Organization.PerspectiveCells.joint_restores`), and by the
  strictly weaker combination fact (`Organization.PerspectiveCells.combination_weaker`).  Deleting a whole perspective
  — its facts, its record and the record's assembly — each is indispensable over the joint view too
  (`Organization.PerspectiveCells.joint_not_replace_B`, `Organization.PerspectiveCells.joint_not_replace_A`).
* **General theorem.**  `Cascade.Substitution.indispensable_univ_iff`, `Cascade.Substitution.underdetermined_of_witness`
  (D6).

### J3. The presentation rival
* **Setup.**  The landing case presented as a presentation with alternatives `PB`, its perspective facts translated
  by a supplied law into connection exclusions, the region declared a closed whole.
* **Result.**  `PB` determines the landing.  Each of the sixteen premise sets, translated into a variant of `PB` that
  declares the exclusions it derives, gives "lands on `p₂`?" the same field — agreement by construction on one
  Boolean question.  No assignment of exclusions to single premises, combined by union, reproduces the fields.
  Situations translate soundly and injectively into completions, forgetting perspective memberships; with the cross
  law deleted some completion reaches two portions while every integrated occurrence lands on exactly one, and the
  alternatives route refuses where the completion semantics is open.
* **Lean.**  `Organization.Rival.PB_determined`, `Organization.Rival.bridge_landing` (agreement by construction),
  `Organization.Rival.J_completes`, `Organization.Rival.completes_addEdge`, `Organization.Rival.multiple_landings`,
  `Organization.Rival.single_landing`, `Organization.Rival.no_additive_translation`,
  `Organization.Rival.refusal_not_open`.

### J4. The rival on one signature: certain answers agree, possible answers and counting separate
* **Setup.**  Both families of J3 read as interpretations of the completion signature (a situation by its
  translation), then of that signature extended by unary attribute symbols, the integrated family carrying its
  perspectives as attributes and the rival any attributes.
* **Result.**  Every completion of a translated presentation receives a homomorphism from some translated situation:
  its known connection from `q` lands at a holder the translation licenses, and some situation lands there.  So the
  positive existential sentences certain over the two families are the same.  With the cross law deleted, "`q`'s
  connection reaches `p₂` and the open interior" holds in a completion and in no translated situation.  "At most one
  connection leaves each leaf" holds in every translated situation and fails in a completion with a licensed loop at
  `q`'s leaf; adding a connection breaks it, though it preserves every positive existential sentence.  Over the
  extended signature "`q`'s connection lands on a leaf in `S`" is certain over the integrated family and not over the
  rival, which leaves attributes unconstrained.
* **Distinction.**  Certain answers of the shared positive existential vocabulary versus possible answers, counting
  and attributes.
* **Refutes.**  "Agreement on certain answers is agreement of the families."
* **General theorem.**  Preservation along homomorphisms, `Cascade.Language.Hom.sat_of_posEx`;
  `Organization.Language.RivalTranslation.certain_posEx_iff`.
* **Limits.**  No constraint language for the rival's attributes is built.
* **Lean.**  `Organization.Language.RivalTranslation.homInto`, `Organization.Language.RivalTranslation.possible_not_agree`,
  `Organization.Language.RivalTranslation.atMostOne_separates`, `Organization.Language.RivalTranslation.shared_certain_iff`,
  `Organization.Language.RivalTranslation.shared_separates`, `Organization.Language.RivalTranslation.attribute_not_shared`,
  `Organization.Language.addEdge_hom`, `Organization.Language.AtMostOne.broken_by_addition`.

### J5. The landing over varying cell-organization suppliers, through the public entry
* **Setup.**  `Cascade.Examples.SuppliedLanding`: portions `p₁, p₂, p₃`, an outside `q`, an interior portion `u`; a
  supply class and a body class, the class blobs of the cell organization of a two-perspective classification; two
  strict records of one occurrence's landing, each assembled with one class; licensing and identification as
  constraints; the perspectives' three laws as an interval of suppliers (`family`), nothing known.
* **Question.**  Does the occurrence land on `p₂`?
* **Result.**  Determined *yes* over the family (`landing_determined`), returned by the evaluator and the route
  (`landing_run`, `landing_route`) and by `Cascade.ask` (executed; `landing_ask_sound`); the same over the 128 listed
  cell organizations of the admissible classifications (`orgs_eq`, `orgs_landing`), and, with all premises present,
  over the base organization (`polar_landing`; with a premise deleted the base organization still answers *yes* while
  the family is open).  Every selection of premises with one missing leaves it open (`verdict`, `drop_each`).
* **Distinction.**  A determined answer over a family of structures none of which is supplied; laws on
  classifications as the declared family rather than as constraints.
* **Refutes.**  Reading the family by the intersection of its members (*no admissible situation*,
  `intersection_differs`); asking the perspectives apart (`perspectives_apart`); presenting the perspectives as
  orthogonal components (refused as malformed, `product_refused`).  It does **not** refute the union reading: the
  upper-end supplier gives the family's verdict for every selection of premises (`union_agrees`); it fails only once
  the laws are replaced by the combination fact (`combination_same`, `combination_union_differs`).
* **General theorem.**  `Cascade.Reference.possibleAnsOver_iff`, `Cascade.Reference.possibleAnsA_congr`,
  `Organization.Supplier.alternatives_eq_over`, `Organization.CellGen.Spec.const_cls_iff`,
  `Cascade.Substitution.indispensable_of_witness`, `Cascade.Substitution.replaceable_univ_iff`.
* **Limits.**  An illustrative inference, not a general theorem; the open interior is one candidate portion; the
  public entry's answers are executed checks, their meaning fixed by the soundness theorems.
* **Lean.**  `Cascade.Examples.SuppliedLanding.landing_determined`, `Cascade.Examples.SuppliedLanding.verdict`,
  `Cascade.Examples.SuppliedLanding.orgs_eq`, `Cascade.Examples.SuppliedLanding.union_agrees`,
  `Cascade.Examples.SuppliedLanding.fixed_member`, `Cascade.Examples.SuppliedLanding.B_indispensable`,
  `Cascade.Examples.SuppliedLanding.laws_replaceable`, `Cascade.Examples.SuppliedLanding.toSit_mem`,
  `Cascade.Examples.SuppliedLanding.member_of_determined` (a determined verdict over any family is that of each
  member admitting a situation), `Cascade.Examples.SuppliedLanding.combination_not_interval`.
* **Case bank.**  Part G, `landingCases`.

## K. The general language of inquiry

### K1. Overlap, inclusion and supply variation in an incidence signature
* **Result.**  Overlap (positive existential) is decided by the extremal procedure and by enumeration alike; inclusion
  (mixed polarity) is refused by the extremal procedure and answered by enumeration; a constraint, a supply change and
  an allowance each change the outcome as stated.
* **Lean.**  `Cascade.Language.Examples.Incidence.overlap_extremal`, `Cascade.Language.Examples.Incidence.overlap_enumerated`,
  `Cascade.Language.Examples.Incidence.included_refused_then_enumerated`, `Cascade.Language.Examples.Incidence.constrained_overlap`,
  `Cascade.Language.Examples.Incidence.supply_variation`, `Cascade.Language.Examples.Incidence.over_allowance`.
* **Case bank.**  Part E.

### K2. Pairwise projections do not determine a ternary relation
* **Lean.**  `Cascade.Language.Examples.Ternary.projections_do_not_determine`.

### K3. Equal atomic fields, different joint answers; fixed readings fail
* **Lean.**  `Cascade.Language.Examples.Correlation.atomic_fields_equal_joint_differs`,
  `Cascade.Language.Examples.Correlation.fixed_readings_fail`.

### K4. Mixed polarity defeats the two extremes
* **Lean.**  `Cascade.Language.MixedPolarity.mixed_polarity_counterexample`.

### K5. An isolated addition is invisible to positive existential questions and visible to counting
* **Lean.**  `Cascade.Language.Interp.addIsolated_homEquiv`, `Cascade.Language.isolated_addition_counted`.

### K6. A tuple on an unreachable element: agreement on every sentence without homomorphic equivalence
* **Setup.**  One unary symbol; `R` holds of an element that lies in no domain and has no name; the empty table.
* **Result.**  The two agree on every sentence, positive or not, yet the first maps into the second by no
  homomorphism, and no sentence defines the interpretations into which the first maps.
* **Distinction.**  Homomorphic equivalence is strictly finer than agreement on positive existential sentences in
  this semantics; canonical queries need visibility.
* **General theorem.**  `Cascade.Language.Interp.sentence_visiblePart_iff`, `Cascade.Language.Table.definable_iff`.
* **Lean.**  `Cascade.Language.Ghost.sentence_iff`, `Cascade.Language.Ghost.no_hom`,
  `Cascade.Language.Ghost.no_defining_sentence`.

### K7. The canonical query needs an inhabited carrier and a visible table
* **Result.**  Nothing maps into an interpretation over an empty type, where the canonical query of the empty table is
  true.  A table that is not visible fails its own canonical query although the identity maps it into itself: a tuple
  on an unreachable element contributes an atom whose variable no quantifier binds (the table of K6 is an instance).
* **General theorem.**  `Cascade.Language.Table.sat_canon_iff`, `Cascade.Language.Table.canon_defines_iff`.
* **Lean.**  `Cascade.Language.Table.canon_needs_inhabited`, `Cascade.Language.Table.not_sat_canon_of_not_visible`,
  `Cascade.Language.Table.sat_canon_self_iff`, `Cascade.Language.Ghost.not_visible`.

### K8. A lower bound equivalent to no member decides an infinite family "everywhere"
* **Setup.**  (a) One-element tables, each naming its element by a different name, and the anonymous one-element
  table; (b) one binary symbol, the cycles of odd length, and a single edge.
* **Result.**  The candidate maps into every member and decides "everywhere" for every positive existential
  sentence over the family, yet no member maps into it: it is a lower bound equivalent to no member.  The family has
  no least member, and no positive existential sentence defines the interpretations into which a member maps.
* **Why.**  (a) A sentence true throughout the family leaves some name unmentioned, and satisfaction depends only on
  the names mentioned, so it is true in the anonymous table.  (b) A positive existential sentence with `k`
  existential quantifiers that holds in an interpretation holds in its restriction to the named elements and at most
  `k` further ones; a sentence true in every odd cycle holds in a part of a long cycle that misses a vertex, which is
  two-coloured, so it is true in a single edge.  Infinitely many names are not the reason, and infiniteness of the
  family is not either: the finite directed paths form an infinite family with the one-vertex path as least member.
* **Distinction.**  The "everywhere" half of the converse of extremal decision holds whenever such a sentence exists —
  for finite families of visible supported tables, and for families, finite or not, with a least member that is a
  visible supported table (the infinite family of finite directed paths is one) — and fails here; the "somewhere" half
  needs no condition on a family of visible supported tables.
* **General theorem.**  `Cascade.Language.bottoms_iff_posEx_of_upset`, `Cascade.Language.bottoms_iff_posEx_of_least`,
  `Cascade.Language.bottoms_iff_posEx`, `Cascade.Language.tops_iff_posEx`, `Cascade.Language.posEx_small_model`.
* **Lean.**  `Cascade.Language.sat_congr_names`, `Cascade.Language.Formula.exists_fresh_name`,
  `Cascade.Language.NameFamily.sentence_of_forall`, `Cascade.Language.NameFamily.forall_iff`,
  `Cascade.Language.NameFamily.not_bottoms`,
  `Cascade.Language.NameFamily.no_least`, `Cascade.Language.NameFamily.upset_not_definable`,
  `Cascade.Language.OddCycle.infinite_family_counterexample`, `Cascade.Language.OddCycle.no_least`,
  `Cascade.Language.OddCycle.upset_not_definable`, `Cascade.Language.OddCycle.sentence_of_forall`,
  `Cascade.Language.OddCycle.no_hom`; the infinite family where the half holds:
  `Cascade.Language.Ray.bottoms_iff_posEx`, `Cascade.Language.Ray.path_injective`, `Cascade.Language.Ray.point_le`.

### K9. An infinite candidate top decides "somewhere" without being equivalent to a member
* **Setup.**  One binary symbol; the finite directed paths and the infinite ray.
* **Result.**  Every path maps into the ray, and a positive existential sentence true in the ray holds in a finite
  path, its small model compressed by rank; so the ray decides "somewhere" for every positive existential sentence
  over the paths, yet it maps into no path.
* **Distinction.**  The "somewhere" half of the converse of extremal decision needs a finite candidate (a table), not
  a finite family.
* **General theorem.**  `Cascade.Language.tops_iff_posEx`, `Cascade.Language.posEx_small_model`.
* **Lean.**  `Cascade.Language.Ray.infinite_candidate_counterexample`, `Cascade.Language.Ray.sentence_of_ray`,
  `Cascade.Language.Ray.exists_iff`, `Cascade.Language.Ray.no_hom`, `Cascade.Language.Ray.not_tops`.

### K10. Exactness of two searches is a property of the closure of the order, not of the order
* **Lean.**  `Cascade.Bracket.converse_needs_refl`, `Cascade.Bracket.converse_needs_trans` (general theorem
  `Cascade.Bracket.twoSearch_iff`).

### K11. Which half a constraint keeps: implications, cardinality and Horn rules on two open tuples
* **Setup.**  Interval supply with two open tuples and one constraint: (a) `R(0) → S(1)` with `R` read positively and
  `S` negatively; (b) "at most one of `R(0)`, `R(1)`"; (c) "exactly one"; (d) the rule `R(0) ∧ R(1) → R(2)` with
  `R(2)` impossible; (e) an empty family; (f) `R(0) ↔ R(1)` with both tuples open.
* **Result.**  (a) and (b) keep necessity of the formulas oriented as read, decided at the least member along that
  orientation, and lose possibility: no interpretation decides it.  (c) loses both, for either orientation.  (d) is closed under meets and not under joins;
  its least member is the forward-chaining closure of the known tuples, so necessity survives and possibility does
  not.  (e) The yes condition of the question with true presupposition and body holds at every upper member, so three
  evaluations without the guard would answer determined *yes*.  (f) A correlation that forces no tuple and excludes
  none leaves the verdict of every question of the implication class as over the unconstrained interval.
* **Distinction.**  Horn constraints along an orientation (a least member, necessity) and dual Horn (a greatest
  member, possibility) versus constraints that keep neither; a global guard versus extreme evaluations alone.
* **Refutes.**  "Any constraint between open tuples leaves two deciding extremes"; "three evaluations suffice
  without checking nonemptiness".
* **General theorem.**  `Cascade.Language.Clause.meet_mem`, `Cascade.Language.Clause.horn_forall_iff`,
  `Cascade.Language.Clause.dualHorn_exists_iff`, `Cascade.Language.no_possibility_decider`,
  `Cascade.Language.no_necessity_decider`, `Cascade.Language.Implication.verdict_eq`,
  `Cascade.Language.Implication.verdict_eq_interval`.
* **Limits.**  Under Horn rules with several premises nonemptiness is decided by forward chaining
  (`Cascade.Language.Rule.guard_iff_nonempty`); no procedure evaluates at the least member.
* **Lean.**  `Cascade.Language.Boundary.crossing_forall`, `Cascade.Language.Boundary.crossing_no_decider`,
  `Cascade.Language.Boundary.atMostOne_forall`, `Cascade.Language.Boundary.atMostOne_no_decider`,
  `Cascade.Language.Boundary.exactlyOne_no_possibility_decider`,
  `Cascade.Language.Boundary.exactlyOne_no_necessity_decider`, `Cascade.Language.Rule.polInf_mem`,
  `Cascade.Language.Boundary.twoPremise_not_join_closed`, `Cascade.Language.Rule.least_mem`,
  `Cascade.Language.Boundary.twoPremise_forall`, `Cascade.Language.Boundary.twoPremise_no_decider`,
  `Cascade.Language.Boundary.guard_needed`; the invisible correlation
  `Cascade.Language.Examples.Implication.Invisible.consistent_unchanged`.  Through the public entry: M1.

## L. Sameness and identity

### L1. A finer observation; marginals are not the joint
* **Lean.**  `Cascade.Agreement.Separating.finer_observation`, `Cascade.Agreement.Separating.marginals_not_joint`,
  `Cascade.Agreement.Separating.not_respects`.

### L2. Renaming and isolated-leaf identification are incomparable; counting separates
* **Lean.**  `Form.Pres.OneHolder.rename_not_isoLeaf`, `Form.Pres.OneHolder.isoLeaf_not_rename`,
  `Form.Pres.OneHolder.counting_separates`.

### L3. The map of identifications of completions: every inclusion strict
* **Setup.**  Completions read as interpretations of the completion signature; five relations: renaming, the
  equivalence generated by renaming and isolated-leaf identification, homomorphic equivalence, route agreement
  (equal distance profiles) and counting agreement.
* **Result.**  An added isolated leaf changes the leaf count, which renaming keeps.  A loop on one leaf and loops on
  two leaves of one holder are homomorphically equivalent and not generated-equivalent (one and two connections).  A
  two-step route through an owned middle leaf and one through an exterior leaf have the same distance profile and no
  homomorphism from the first into the second: one leaf of the middle referent is entered and left in the first, and
  none is in the second.  With every referent unsettled, a completion with one exterior leaf and the empty completion
  are identified up to isolated leaves and are not homomorphically equivalent.  Counting is kept by renaming and by no
  larger relation, and equal counts do not give equal routes.
* **Distinction.**  Identifications relative to a question language: route agreement sees distances only;
  homomorphic equivalence sees which roles one leaf carries at once; counting sees multiplicity.
* **Refutes.**  "There is one natural identity of completions."
* **General theorem.**  `Form.Pres.renamed_le_generated`, `Cascade.Language.Completions.homEq_of_generated`,
  `Cascade.Language.Completions.agree_route_of_homEq`, `Cascade.Language.Completions.identification_map`.
* **Limits.**  The position of isomorphism of interpretations relative to the generated equivalence is not settled.
* **Lean.**  `Form.Pres.renamed_lt_generated`, `Cascade.Language.Completions.TwoLoops.homEq_not_generated`,
  `Form.Pres.TwoLoops.route_agree_not_generated`, `Cascade.Language.Completions.Middle.route_agree_not_homEq`,
  `Cascade.Language.Completions.Middle.no_hom_AB`, `Cascade.Language.Completions.EmptyCompletion.generated_not_homEq`,
  `Cascade.Language.Completions.OneHolder.homEq_not_count`, `Form.Pres.TwoLoops.counting_not_route`.

## M. Questions of the public entry in the added settings of Book I

Each case is asked through `Cascade.ask` and compared as a whole reply — the answer with the route that gave it, or the
refusal with every registered route and its reason — in Part F of `tests/CaseBank.lean`.

### M1. Implications among open tuples carry exclusions and facts; a crossing goes to enumeration
* **Setup.**  One sort with elements `0, 1, 2`; unary `R` and `S`; open tuples; constraints that are implications
  between ground atoms (`Cascade.Language.Examples.Implication`, coded with numbered symbols).
* **Question.**  "`R(0)`?" under `R(0) ↔ R(1)`, `R(1) → S(2)` with `S(2)` impossible; the same with `S(2)` known and
  `S(2) → R(1)`; anything with `R(0)` known, `R(0) → R(1)` and `R(1)` impossible; "`R(0) ∧ ¬S(1)`?" under
  `R(0) → S(1)`.
* **Result.**  Determined *no*, determined *yes* and *no admissible situation*, each by `relational/implication`; the
  crossing question fails that route's class test and is determined *no* by `relational/enumerated`; under an
  open-tuple allowance of one it is refused, every registered route listed with its reason and enumeration at its
  allowance.  Without constraints `relational/extremal` answers first.
* **Distinction.**  A correlation among open tuples carried by implications, against independent open tuples; the
  class of a route against the class of the setting.
* **Refutes.**  "Constraints among open tuples force enumeration"; "three evaluations decide every question whose
  conditions are polarity-consistent" under constraints.
* **General theorem.**  `Cascade.Answer.relationalImplication_agree`,
  `Cascade.Answer.relationalImplication_noAdmissible_iff`, `Cascade.Answer.extremal_within_implication`,
  `Cascade.Language.IntervalSpec.implicationWork_le`.
* **Counter.**  On a chain of implications listed from its end each pass forces one tuple: four links need five
  passes and 41 counted steps, and for `n = 1, …, 12` links the counter is exactly `n² + 6n + 1` (computed at these
  lengths; no formula is proved for every length).  The counter is the same for two and six open tuples while the
  evaluated table holds all of them: it bounds the reachability part, not the running time.
* **Lean.**  `Cascade.Language.Examples.Implication.Excluded.carries_exclusion`,
  `Cascade.Language.Examples.Implication.Forced.carries_fact`, `Cascade.Language.Examples.Implication.Guard.no_admissible`,
  `Cascade.Language.Examples.Implication.Crossing.refused_rightly`, `Cascade.Language.Examples.Implication.OneSided.answered`,
  `Cascade.Language.Examples.Implication.Excluded.agrees`; counter `Cascade.Language.Examples.Implication.chain_work`,
  `Cascade.Language.Examples.Implication.chain_work_formula`, `Cascade.Language.Examples.Implication.wide_counter`;
  `tests/ImplicationRoute.lean`.
* **Case bank.**  Part F, `implicationCases`.

### M2. Leaf claims through the entry: witnesses, restricted tops, resolved alternatives, a named gap
* **Setup.**  The presentations of `Form.LeafClaimCases`.
* **Result.**  A shared witness is underdetermined where independent witnesses are determined *yes*; a universal claim
  over a holder of unsettled existence is *yes*, *no* or *inapplicable* (yes or no without the presupposition); a
  restricted top decides a universal claim neither extreme decides; an unresolved presentation is decided through its
  resolved alternatives; a presentation with no completion gives *no admissible situation*.  A negated claim is
  refused as unsupported; ill-declared presentations, undeclared holders and unbound leaf variables are refused by
  validation.
* **Distinction.**  An answer, *no admissible situation*, a refusal outside the procedure's class (the named gap
  `leaf-body`), and a validation refusal.
* **General theorem.**  `Cascade.Answer.leafClaim_agree`, `Cascade.Answer.leafClaim_answers`,
  `Cascade.Answer.leafClaim_declines_unsupported`.
* **Lean.**  `Form.LeafClaimCases.Supply.witnesses_separate`, `Form.LeafClaimCases.Idle.std_verdict`,
  `Form.LeafClaimCases.Absent.verdict`, `Form.LeafClaimCases.Mislead.bottom_misleads`,
  `Form.LeafClaimCases.Mislead.negation_refused`.
* **Case bank.**  Part F, `leafClaimCases`.

### M3. A split changes where the work lies, not the answer
* **Setup.**  The presentations of `Form.Pres.Open.LocalCases` and `Form.Pres.Open.Unresolved`, with splits.
* **Result.**  `split/inside` answers on resolved presentations — *yes*, *no*, underdetermined, *no admissible
  situation*.  It declines an endpoint of unsettled existence, which `split/whole` answers in the setting's
  presupposition-free reading (with the presupposition, *inapplicable* would be possible too).  On an unresolved
  presentation where *yes* is possible it declines, and `split/whole` answers determined *yes*; with an endpoint
  outside the split its class test fails, and `split/whole` answers.
* **Distinction.**  A decline of one route against a refusal of the setting: every validated question is answered.
* **Refutes.**  "A bad split gives a wrong or missing answer."
* **General theorem.**  `Cascade.Answer.splitInside_agree`, `Cascade.Answer.splitWhole_agree`,
  `Cascade.Answer.split_answers`.
* **Lean.**  `Form.Pres.Open.LocalCases.Sequence.both_known`, `Form.Pres.Open.LocalCases.Remote.no_admissible`,
  `Form.Pres.Open.LocalCases.UnsettledEndpoint.local_declines`, `UnsettledEndpoint.exact_eq`, `Form.Pres.Open.Unresolved.determined_yes_or`,
  `Form.Pres.Open.LocalCases.Reentry.global_eq`.
* **Case bank.**  Part F, `splitCases`.

### M4. Suppliers declared as a family; an allowance on open entries
* **Setup.**  The inputs, atom tables, listed families and intervals of `Cascade.Examples.Supplied`.
* **Result.**  An incidence table leaves the room open; over a listed family of two suppliers the extended question is
  open while the extending table alone determines it; an interval with two relevant open entries is answered within an
  allowance of two and refused at an allowance of one; an empty listed family and an inconsistent constraint give
  *no admissible situation*; a family that fails admission is malformed, an unsupplied law is a missing meaning, an
  undeclared whole is out of scope.
* **Distinction.**  A verdict over declared suppliers against the verdict under one fixed supplier; a refusal at an
  allowance against an answer.
* **General theorem.**  `Cascade.Answer.supplied_agree`, `Cascade.Answer.supplied_declines_resource`,
  `Cascade.Answer.supplied_answers`.
* **Lean.**  `Cascade.Examples.Supplied.room_run`, `Cascade.Examples.Supplied.varying_run`,
  `Cascade.Examples.Supplied.extended_differs`, `Cascade.Examples.Supplied.interval_run`,
  `Cascade.Examples.Supplied.empty_answered`, `Cascade.Examples.SuppliedRoute.refusals`.
* **Case bank.**  Part F, `suppliedCases`.

### M5. One node of a tree family
* **Setup.**  The shared-witness tree and the star of `Cascade.TreeFamily`, values and answers numbered.
* **Result.**  A leaf of the shared witness is open over `{0, 1, 2}` and determined by evidence at the witness; a leaf
  of a star of six leaves is open, and determined by evidence at the root; nonempty local values with no admissible
  assignment give *no admissible situation*; a path that names no node is refused by validation.
* **Distinction.**  The local field of one node, computed without listing the joint family; a question about two
  nodes together is not a question of this setting.
* **General theorem.**  `Cascade.Answer.treeLocalField_agree`, `Cascade.TreeFamily.Tree.fieldAt_correct`.
* **Lean.**  `Cascade.TreeFamily.Witness.correlated`, `Cascade.TreeFamily.Star.evidence_at_root`,
  `Cascade.TreeFamily.Witness.empty_detected`, `Cascade.Answer.treeLocalField_witness`.
* **Case bank.**  Part F, `treeCases`.

## N. Partial presentations: the extremes and claims about unnamed leaves

### N1. The bottom transfer needs sound containment
* **Setup.**  A resolved presentation whose chain of declared wholes passes through undeclared numbers.
* **Result.**  The ancestor walk, bounded by the number of declared referents, stops short of a declared whole, and
  computed containment is not transitive.  A completion lacks a route that the bottom has, no homomorphism of the
  bottom into it exists, and the lower half of the sandwich fails.  The presentation is declined as malformed.
* **Distinction.**  Sound containment (what the transfer of the bottom uses) versus resolution of the known
  connections (what makes the bottom a completion).
* **Refutes.**  "Resolution alone makes the bottom decide *no*."
* **General theorem.**  `Cascade.Language.Completions.ans_of_ans_bot_struct`, `Form.Pres.struct_of_mentionsOK`,
  `Cascade.Language.Completions.sandwich`.
* **Limits.**  Not a limit of the sandwich on well-declared presentations.
* **Lean.**  `Cascade.Language.Completions.NonTransitive.undeclared_whole`,
  `Cascade.Language.Completions.NonTransitive.whole_beyond_fuel`, `Cascade.Language.Completions.NonTransitive.not_transitive`,
  `Cascade.Language.Completions.NonTransitive.no_bot_hom`, `Cascade.Language.Completions.NonTransitive.possNo_fails`,
  `Cascade.Language.Completions.NonTransitive.declined`.

### N2. Shared and independent witnesses; universal claims and the extremes
* **Setup.**  The presentations of `Form.LeafClaimCases`: a supply run with a drain and a furnace; a closed whole with
  declared parts that must reach the drain; holders with idle leaves and holders of unsettled existence; an unresolved
  presentation.
* **Result.**  "Some leaf of the run reaches the drain and the furnace" (one shared witness) is underdetermined while
  "some leaf reaches the drain and some leaf reaches the furnace" (two independent witnesses) is determined *yes*.  A
  leaf of the closed whole is forced to reach the drain while for each declared part it stays open whether a leaf of
  that part does.  A universal claim is decided by neither extreme: both say *yes* while *no* is possible through an
  idle leaf, and both say *no* while *yes* is possible because a holder present in the top may be absent; the idle
  leaves, added for one holder at a time, and the top restricted to the largest self-consistent set of holders decide
  it.  The bottom of an unresolved presentation misleads.  A vacuous *yes* and an absent *no* are both *inapplicable*
  under the presupposition that the quantified holders exist.
* **Distinction.**  Shared versus independent witnesses; extremal decision for positive existential claims versus
  universal claims; *inapplicable* versus a vacuous answer.
* **Refutes.**  "The top and the bottom decide every claim about unnamed leaves"; "one structure carrying idle leaves
  for all holders decides possible *no*".
* **General theorem.**  `Form.LeafClaim.holds_shared_imp_independent`,
  `Cascade.Language.Completions.Claim.possYes_iff_top`, `Form.LeafClaim.possYes_all`, `Form.LeafClaim.Claim.possNo_all`,
  `Form.LeafClaim.Claim.possNo_alts`, `Form.LeafClaim.Claim.ask_eq`.
* **Limits.**  Negation, alternating quantifiers and counting leaves have a semantics and no procedure (the named
  gap `leaf-body`); the resolved alternatives can be exponentially many.
* **Lean.**  `Form.LeafClaimCases.Supply.witnesses_separate`, `Form.LeafClaimCases.Forced.leaf_forced`,
  `Form.LeafClaimCases.Forced.identity_open`, `Form.LeafClaimCases.Idle.not_decided_by_extremes`,
  `Form.LeafClaimCases.Absent.not_decided_by_extremes`, `Form.LeafClaimCases.OneAtATime.idle_one_at_a_time`,
  `Form.LeafClaimCases.Mislead.bottom_misleads`, `Form.LeafClaimCases.Idle.vacuous_yes_inapplicable`.  Through the
  public entry: M2.

## P. Bounds, supports and what an answer rests on

### P1. Bounds on a family: what they settle and what they do not

* **Setup.**  Families of `Bool` with an inner family `L`, a target `Γ` and an outer family `U`, `L ⊆ Γ ⊆ U`.
* **Result.**  With `L = ∅`, `Γ = {false}`, `U` everything: *true* is possible over the outer family and not over
  the target.  With `L = {false}` and `Γ = U` everything: *true* is absent from the inner family and possible over
  the target.  With `L = Γ = ∅`: every outer situation answers *true*, the target's field is empty, and nothing is
  determined.
* **Distinction.**  Outer exclusion against outer possibility; inner witnesses against inner absence; a one-sided
  answer against a determined one.
* **Refutes.**  "What the outer family allows is possible"; "what no inner witness shows is impossible"; "agreement
  of a sound over-approximation determines the answer".
* **General theorem.**  `Cascade.Approximation.field_bounds`, `Cascade.Approximation.field_attained`,
  `Cascade.Approximation.determined_of_bounds`, `Cascade.Approximation.possible_iff`.
* **Limits.**  Which families bound the warranted one is supply.
* **Lean.**  `Cascade.Approximation.outer_possibility_spurious`, `Cascade.Approximation.inner_absence_not_impossible`,
  `Cascade.Approximation.outer_agreement_empty_target`.

### P2. Alternative and synergistic supports

* **Setup.**  Situations `{0, 1, 2}`, two premises each saying "not 2", the question "is it 2?"; and situations
  `Bool × Bool`, premises "the first is true" and "the second is true", the question "are both true?".
* **Result.**  In the first, `{0}` and `{1}` are both supports of the exclusion of *yes*; neither premise is
  essential; removing both loses the exclusion; removing the member of the support `{0}` from the catalogue keeps
  it.  In the second, the whole catalogue is the only support, both premises are essential, and neither alone
  excludes *no*.
* **Distinction.**  Essential (in every support) against relevant (in some support); removal from a support against
  removal from the catalogue.
* **Refutes.**  "A premise whose single removal changes nothing is irrelevant"; "removing a member of a support
  changes the verdict".
* **General theorem.**  `Cascade.Support.essential_iff_forall_support`, `Cascade.Support.excludes_relevant`,
  `Cascade.Support.isSupport_iff_single`.
* **Limits.**  Finite catalogues for existence of supports; the deletion filter finds one support.
* **Lean.**  `Cascade.Support.Alternatives.alternatives`, `Cascade.Support.Alternatives.member_removal_keeps`,
  `Cascade.Support.Synergy.synergy`.

### P3. Added supply determines what the record leaves open

* **Setup.**  The base family `Bool`, no recorded premise, one added premise "it is true".
* **Result.**  Under the added premise the identity question is determined *true*; under the record alone it is
  underdetermined.  The family under the added premise is an inner family of the recorded one.
* **Distinction.**  An answer under added supply against an answer under the record.
* **Refutes.**  "A determined answer computed with extra supply is an answer of the record".
* **General theorem.**  `Cascade.Approximation.famOf_bounds`, `Cascade.Support.recorded_iff_support`.
* **Lean.**  `Cascade.Approximation.added_supply_determines_not_record`.

### P4. An observation that restates the question

* **Setup.**  `Bool × Bool`, the question "first coordinate", the observations "first coordinate" and "both
  coordinates".
* **Result.**  Both observations resolve the question, each outcome leaving one answer; only the first restates it.
* **Distinction.**  Resolving against restating; a score by answers left against information beyond the question.
* **Refutes.**  "An observation that resolves the question is informative".
* **General theorem.**  `Cascade.Observation.resolves_iff_outcomes`, `Cascade.Observation.restates_iff_coarsest`.
* **Lean.**  `Cascade.Observation.Example.same_score`.

### P5. An added vocabulary keeps old answers only under coverage

* **Setup.**  A reference input with one description whose candidates are `0` and `2`; two base suppliers, one the
  tabulation of a cell organization; a marking vocabulary (the constituents of one fresh whole) varying over two
  alternatives.  The setting is defined in `tests/ExtensionProbe.lean`, outside both books.
* **Result.**  A question that reads no key of the fresh whole has the same verdict over the marked family as over
  the base suppliers; the question "is the described bearer marked?" is underdetermined; with no marking alternative
  every question has no admissible situation.  The condition is that the list of marking alternatives be nonempty,
  not that each alternative be nonempty: an empty alternative is harmless.
* **Distinction.**  Conservative extension under coverage against an extension that silently empties the family.
* **General theorem.**  Locality of reference semantics, `Cascade.Reference.possibleAnsA_congr`.  The coverage
  condition has the shape of that of Book I's conservative expansion (`Cascade.Family.expand_cover_iff`), but no
  expansion is constructed: the statement is proved directly.
* **Limits.**  The setting is asked through `Cascade.askIn`; the library's convenience entry does not enumerate it.
* **Lean.**  `tests/ExtensionProbe.lean`: its theorems of conservativity under coverage, of the need for coverage, of
  soundness through the generic entry, and its account.

### P6. An explanation that fixes an underdetermined verdict

* **Setup.**  One binary relation on `{0, 1}`; three listed tables — both tuples, only `(0,1)`, neither; the polar
  question with presupposition `R(0,1)` and body `R(1,0)`; once without constraints and once under the constraint
  `R(0,1)`.
* **Result.**  Without constraints the verdict is underdetermined among *yes*, *no* and *inapplicable*, and rests on
  no constraint; under the constraint it is underdetermined between *yes* and *no*, and the exclusion of
  *inapplicable* rests on the constraint.
* **Distinction.**  What is possible (witnessed by tables) against what is excluded (resting on constraints), within
  one underdetermined verdict.
* **Refutes.**  "Two admitted tables with different answers explain an underdetermined verdict": the first two tables
  are admitted in both families and answer *yes* and *no* in both, yet the verdicts differ (`explained`).
* **General theorem.**  `Cascade.Language.Listed.explain_sound`.
* **Limits.**  Listed families only; one support among possibly several.
* **Lean.**  `Cascade.Language.Examples.Correlation.explained`.

### P7. An exclusion with no support

* **Setup.**  Situations `ℕ`; for each `n` a premise "at least `n`"; every answer excluded.
* **Result.**  The whole catalogue excludes every answer, yet no subset is a support: dropping any one premise still
  excludes.  Every premise lies, vacuously, in every support, and none is essential; the relevant premises (none) do
  not exclude.
* **Distinction.**  Finite catalogues, where supports exist and essential means in every support, against infinite
  ones.
* **Refutes.**  "Every exclusion rests on a minimal premise set."
* **General theorem.**  `Cascade.Support.exists_support`, `Cascade.Support.essential_iff_forall_support`,
  `Cascade.Support.excludes_relevant` (each for finite catalogues).
* **Lean.**  `Cascade.Support.Infinite.catalogue_excludes`, `Cascade.Support.Infinite.no_support`,
  `Cascade.Support.Infinite.none_essential`,
  `Cascade.Support.Infinite.relevant_fails`.

## Q. What a reply rests on, and what it speaks of

### Q1. Duplicated hypotheses: rests on added supply, no single hypothesis needed

* **Setup.**  Three listed situations — `R(0)` holds in the first, `S(0)` in the second, neither in the third; the question
  "`R(0)`?".  Premises: two hypothetical copies of `¬S(0)` and the recorded `R(0) ∨ S(0)`.
* **Result.**  Determined *yes*; the scope report says it **rests on added supply** (without the hypotheses the answer is
  underdetermined), while removing either copy alone keeps *yes*.
* **Distinction.**  Single removals against the joint removal — alternative supports (P2) in a reply.
* **Refutes.**  "An answer that rests on added supply has an essential added premise."
* **Lean.**  `LEAN/tests/ReplyScope.lean`; the contract `Cascade.Answer.Setting.scope_restsOnAdded`,
  `Cascade.Answer.Setting.ablation_dispensable`; planted false claims `LEAN/controls/FalseScopeWarranted.lean`,
  `LEAN/controls/FalseScopeEssential.lean`.

### Q2. A hypothesis that empties the family

* **Setup.**  The same situations; a recorded `R(0)` and a hypothetical `¬R(0)`.
* **Result.**  The reply is *no admissible situation*; the scope report says the emptiness **rests on added supply** —
  without the hypothesis the answer is determined *yes* — and the single removal of the hypothesis is needed.
* **Refutes.**  "Added supply that conflicts with the record yields a confident answer."
* **Lean.**  `LEAN/tests/ReplyScope.lean`; `LEAN/controls/FalseEmptyDetermined.lean`.

### Q3. A premise whose status was not supplied

* **Setup.**  An untagged `R(0)` and a recorded tautology.
* **Result.**  The warranted premises alone leave the question open; with the untagged premise it is *yes*: the report
  says the dependence **turns on unclassified premises**, and claims neither warrant nor added supply; the untagged
  premise's single removal is reported **needed**.  With an untagged `R(0) ∨ S(0)` and a conventional `¬S(0)`, the scope
  is **rests on added supply** (decided first) and both single removals are reported needed.
* **Lean.**  `LEAN/tests/ReplyScope.lean`; `Cascade.Answer.Setting.scope_dependsOnUnclassified`.

### Q4. A refused comparison run

* **Setup.**  A setting whose route refuses questions with fewer than two premises (as at an allowance); a question
  with one recorded and one hypothetical premise.
* **Result.**  The reply is kept; the scope is **not analysed** and the single removal is **not run**: a refused comparison
  proves no dependence.
* **Lean.**  `LEAN/tests/ReplyScope.lean`; `Cascade.Answer.Setting.scope_notAnalysed`.

### Q5. Unlisted and unclassified: the same negative, different scopes

* **Setup.**  A classification with perspectives fuel (gas, electric) and venting (atmospheric) listing bearers `10`
  (gas, atmospheric), `11` (electric) and `12` (no class); the classification also puts the unlisted `13` in gas.
* **Result.**  "Is it gas?" is *determined no* for `12` and for an unlisted, unclassified `14`, and for the classified but
  unlisted `13`; the marker says `listed` for `12` and `unlisted` for `13` and `14`.  Listing `13` turns its answer to
  *yes*, marked `listed`.
* **Distinction.**  A determined negative about the supplied classification against a negative that only reflects the
  listing.
* **Refutes.**  "A generated organization's *no* says the bearer is not in the class."
* **Lean.**  `LEAN/tests/CellScope.lean`; `Organization.CellGen.Spec.emptySignature_agree`,
  `Organization.CellGen.Spec.listing_changes_atom`, `Organization.CellGen.Spec.listing_invariant`; planted false claims
  `LEAN/controls/FalseCellListed.lean`, `LEAN/controls/ListingHypothesisNeeded.lean`.

### Q6. Classified along one perspective, unclassified along another

* **Setup.**  The classification of Q5; bearer `11` is electric (fuel) and in no venting class; bearer `12` is in no
  class at all.
* **Result.**  "Is `11` atmospheric?" is *determined no*, marked **unclassified along venting** (`unclassifiedAlong
  [(1, [11])]`); "is `11` gas?" is *determined no*, marked `listed` (it is classified along fuel); "is `12` gas?" is
  *determined no*, marked unclassified along fuel.  No verdict differs from the unmarked reply.
* **Distinction.**  A negative about a bearer the classification places along the perspective asked, against a
  negative about a bearer it places in none of that perspective's classes — which a record may mean as "not
  classified there".
* **Refutes.**  "`listed` means every candidate bearer is classified along every perspective the question reads" was
  false before this repair; the marker now makes it true (`Organization.CellGen.Spec.cellScope_listed_covered`).
* **Lean.**  `LEAN/tests/CellScope.lean`; `Organization.CellGen.Spec.cellScope_unclassifiedAlong`,
  `Cascade.askCellScoped_unclassifiedAlong`; planted false claim `LEAN/controls/FalseUnclassifiedListed.lean`.
