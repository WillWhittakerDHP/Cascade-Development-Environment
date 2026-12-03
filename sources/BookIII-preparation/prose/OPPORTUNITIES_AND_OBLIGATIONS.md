# Book III · Opportunities and obligations

The register contains 46 questions on meaning, organization, time, observation, revision of inquiry, empirical adequacy and related work. Each entry gives its standing, dependencies, source IDs, evidence and a case that could distinguish possible answers. The 34 historical crosswalk parents have entries in §2.12 of the source ledger. Section 2.13 identifies the 67 open-obligation children, including the two from outside those parents.

**Standing.** Open (24), partial (15), pending (1) and downstream (6). General and scoped proofs, finite separations, computations, empirical observations and results reported by a source carry distinct evidence labels.

**Source abbreviations.** III denotes the Book III Lean project, III-H the associated historical results, A2 the inquiry and organization library used by those sources, L the 27 November Book I text, STAB the 24 November Book I register and results, ATT the Book II attachment results, G9 the historical Gen 9 sources, and REV a review calculation. Historical document titles and source IDs identify evidence. They do not change the standing of a question.

## Research questions

### Group A · Meaning and reference

#### PA-A01 · The subject of the claim: candidate referents and co-reference

**Standing:** partial · **Depends on:** none

**Question.** Which thing, or which candidate things, does the inspection description pick out as the bearer of the whole-level claim, and when may two descriptions be treated as being about one subject?

**Sources.** Foundation Register §8: OPP-01; Foundation Register §4: FORM-8, FORM-12, XW-2, FORM-15; Organizational dispositions: OPP-01

**Evidence and scope.**

- A description has a closed list of candidate referents or none; denotation implies existence; co-reference is a partial equivalence inside one interpretation and can be certain while the bearer stays open. — *Evidence:* `corefA_symm` (inquiry and organization library, `Cascade/Reference/Consequences.lean`); `corefA_trans` (inquiry and organization library, `Cascade/Reference/Consequences.lean`); `corefA_refl_iff` (inquiry and organization library, `Cascade/Reference/Consequences.lean`); `admissibleA_addCandidate` (inquiry and organization library, `Cascade/Reference/Consequences.lean`); `coref_certain_bearer_open` (inquiry and organization library, `Cascade/Examples/Inference.lean`). *Source:* A2. *Generality:* general (the reference semantics, for every atom supplier; the open-bearer statement is a separation by one model).
- Descriptions with alternative referents and co-reference over one open presentation are provided; identity (merge or split) of two declared referents is not. — *Evidence:* Foundation Register v6 §8 OPP-01 with FORM-8 (claims BI-71, BI-72). *Source:* STAB. *Generality:* reported (register entry; the stabilization Lean is not in this packet).
- The inquiry and organization library left this unchanged: no native co-reference construct for presentations. — *Evidence:* basis/assembly/DETACHED/EXTRACTED_HISTORY/DISPOSITIONS.md §1, OPP table. *Source:* A2. *Generality:* read.

**Remaining obligation.** State the subject of a whole-level claim when the candidate referents differ in organization: (a) what the family is when a description may denote any of several differently organized candidates; (b) whether bearer-scoped questions (a question about 'the bearer of d', whichever it is) need a quantifier the reference language lacks; (c) a merge/split contract for two declared referents later found to be one, or one found to be two.

**Discriminator.** Two descriptions that are certainly co-referent while the referent is open between two candidates whose organizations give the whole-level question different answers: the field must contain both answers, and learning co-reference alone must not shrink it.

#### PA-A02 · Whole-level meaning: what makes the claim true under each organization

**Standing:** open · **Depends on:** PA-A01, PA-B01, PA-B05

**Question.** What has to be supplied for a whole-level condition word to have a truth value on an admissible configuration or history of a given organization, and which of the rival readings (some participant, every specified participant, a designated participant in a given mode, a quantity at a boundary inside a supplied band, a separately supplied whole coordinate) is in force?

**Sources.** Whole-condition questions: OQ, Q1, F3; Later Book Obligations: OM-04; Formal obligations: OM.4; Foundation Register §4: OM.4, QP-7, FORM-16; Foundation Register §8: OPP-09; Attachment review: Q1

**Evidence and scope.**

- A missing meaning is not a value: reading it as the union of its possible meanings manufactures an underdetermined field, and supplying a meaning can move a field outside the old one. — *Evidence:* `missing_not_union` (inquiry and organization library, `Cascade/Supply.lean`); `meaning_change_not_restriction` (inquiry and organization library, `Cascade/Supply.lean`). *Source:* A2. *Generality:* separation (each by one small model; refutes the universal readings).
- A domain word enters a joint question as a slot with a supplied meaning and a contract; some verdict is adequate exactly when the reading space is invariant; a missing needed supply is refused. — *Evidence:* `invariant_iff` (inquiry and organization library, `Cascade/Answer/Readings.lean`) (with Book I §19, Form.Joint adequacy results). *Source:* A2. *Generality:* general within the joint language of Book I §19 (no quantification over undeclared portions).
- The law connecting a bearer-level attribute to existential or universal support by parts is supplied, not derived from organization. — *Evidence:* Attachment review §B (ExistLaw, AllLaw). *Source:* ATT. *Generality:* reported (Lean not in packet; review did not rerun it).
- Detection of missing formal vocabulary is delivered; inferring an adequate domain meaning from an uninterpreted word is not. — *Evidence:* Foundation Register v6 §4 QP-7, OM.4 (BI-15, BI-80). *Source:* STAB. *Generality:* reported.

**Remaining obligation.** A supply format in which each admissible organization carries its own interpretation of the whole-level word, with the rival readings stated as distinct questions on the same cases. For each pair of readings, either a proof that they agree on a stated class of organizations or a pair of admissible cases on which they disagree. State which readings need a law (aggregation, designation) beyond the organization, and who supplies it. Normative significance of a supplied type or criterion stays outside this row (PA-G05).

**Discriminator.** One admissible case on which 'some participant active' holds and 'every specified participant active' fails; one on which a boundary quantity is in band while no designated participant is in its mode. If no such pair exists on the supplied organizations, the readings are not rivals there.

#### PA-A03 · Unsupplied meaning, inapplicability, emptiness, underdetermination and refusal across organizations

**Standing:** open · **Depends on:** PA-A02, PA-B01

**Question.** When the same question is put to differently organized candidates, how are these kept apart: no interpretation has been supplied for some candidate; the question presupposes something a candidate lacks; no admissible case remains; several answers survive; a procedure declined?

**Sources.** Whole-condition questions: T2b, P5c; Attachment review: C-v; Child residual: G3-0291; Foundation Register §4: QP-1

**Evidence and scope.**

- Empty family, determined answer and underdetermined field are exhaustive and exclusive for a total question; an empty family certifies nothing. — *Evidence:* `trichotomy` (inquiry and organization library, `Cascade/Answer/Field.lean`); `eq_empty_iff` (inquiry and organization library, `Cascade/Answer/Field.lean`). *Source:* A2. *Generality:* general.
- Presupposition failure is a third answer value ('inapplicable'), realized by cases, and is different from 'no'; a refusal is a fact about a procedure and carries no information about the family. — *Evidence:* `Ans` (inquiry and organization library, `Cascade/Verdict.lean`); `unsupported_uninformative` (inquiry and organization library, `Cascade/Listed.lean`). *Source:* A2. *Generality:* general (definitions) with one separation.
- The historical four findings on a record are exactly: empty fibre, field {true}, field {false}, underdetermined. — *Evidence:* `findings_trichotomy` (Book III return, `Records/Statuses.lean`); `impossible_iff_empty` (Book III return, `Records/Statuses.lean`). *Source:* III. *Generality:* general (any carrier).
- An earlier evaluation met a fourth situation, 'applicable and named but not known', which a three-status reading collapsed to 'no'. — *Evidence:* CROSSWALK/CHILDREN.tsv, N-rest.E2-2.2. *Source:* III. *Generality:* read (case-level finding, no theorem).

**Remaining obligation.** (a) Define a partial whole-level question on a family of differently organized cases: where each candidate's interpretation is defined, where it is inapplicable by presupposition, and where it is simply not supplied. (b) Show that 'not supplied' cannot be coded as a value without changing fields (extend the Book I separation to the sum-over-organizations family). (c) Decide whether Book III's history-valued questions need the 'inapplicable' value, which the Book III return does not carry. (d) Keep 'undefined' apart from 'empty' for records read as partial functions on cases.

**Discriminator.** A family with two organizations where the question is supplied on one and (i) inapplicable, (ii) unsupplied, on the other. Under (i) the field has two values and an answer partition exists; under (ii) no partition exists until the meaning or the scope of the question is supplied. A treatment that returns the same status for (i) and (ii) fails.

#### PA-A04 · The same subject at another time: identity, replacement and continuity

**Standing:** open · **Depends on:** PA-A01, PA-C03

**Question.** What warrants treating two dated claims as claims about one subject, and how do learning (reclassification), reorganization of a continuing subject, and replacement of one subject by another differ in what they do to earlier claims?

**Sources.** Book III open mathematics: O2; Organizational open docket: 16; Foundation Register §8: OPP-10; Foundation Register §4: FORM-18; Bearer–blob study: B; Gen 9 queue: 15; Book III crosswalk: B-A16, E-G3-45, E-G3-U9C8; Child residual: G3-0456, M07d-16; Whole-condition questions: B2d; Organizational dispositions: OPP-10

**Evidence and scope.**

- Under a constituency correspondence a constituency question keeps its answer; a question that does not read the organization keeps its answer under every organization put in place of its own. — *Evidence:* `semanticAnswer_constituency` (inquiry and organization library, `Cascade/Reorganization.lean`); `semanticAnswer_withOrg` (inquiry and organization library, `Cascade/Reorganization.lean`). *Source:* A2. *Generality:* general (for inputs meeting the stated conditions).
- Replacement is not refinement; a report follows a description fixed by place and stays with a description anchored to the old bearer. — *Evidence:* REG-19. *Source:* A2. *Generality:* instance (one worked reorganization example).
- Two records at one position concern one occupant exactly when there was no replacement between; without dated evidence the answer is open; a latest-only summary does not answer what an earlier record referred to. — *Evidence:* REG-07. *Source:* III. *Generality:* instance (two-element sorts; total laws assumed without being declared, per the ledger note G3-0456).
- Stepwise continuity and material overlap are different criteria and select different claimants; identity over time is not a function of position and description. — *Evidence:* REG-07. *Source:* III. *Generality:* separation.
- 'The same bearer, later' has no definition in Books I–II; transitions appear only as supplied expansion contracts. — *Evidence:* basis/assembly/DETACHED/OPEN_MATHEMATICS.md item 16; CROSSWALK/OPEN_MATHEMATICS.md O2. *Source:* A2. *Generality:* read (open item).

**Remaining obligation.** (a) A statement of continuity as a supplied criterion (a stage-indexed relation between occupants), under which 'same position, later' and 'same body, later' become two questions on one history. (b) Contracts that separate learning, reorganization and replacement by what each preserves: learning changes no observation's subject; reorganization relates presentations by a declared correspondence; replacement retires one referent and introduces another with provenance. (c) A subject-valued question that can answer 'none' or 'several'. (d) The readings under replacement that leave a predication undefined rather than false. (e) What must persist when a participant is identified by a relation, a passage or an interval rather than by material.

**Discriminator.** One history with a replacement between two dated reports of the same condition at the same position. A treatment is adequate only if the earlier report stays attributed to the earlier occupant, the question 'is it still so?' is open without evidence about the new occupant, and a correction of the replacement date (PA-E05) moves the boundary without rewriting either report.

### Group B · Organization and joint admissibility

#### PA-B01 · Organization alternatives inside one inquiry

**Standing:** open · **Depends on:** PA-A01

**Question.** How does one inquiry hold several candidate organizations of its subject at once, each with its own parts, interfaces, coordinates and admissible configurations, so that every assignment stays with the organization that licenses it and an absent coordinate is never read as a coordinate with a null value?

**Sources.** Whole-condition questions: T2a, F1, P1c; Later Book Obligations: O2-05; Formal obligations: O2.5, B4; Foundation Register §4: O2.5, B4, SI-5, SI-10, SI-11, SI-22, QP-11.d; Organizational dispositions: O2.5; Organizational open docket: 2; Gen 9 intake: G; Foundation Register §7: FIT-II-HIER

**Evidence and scope.**

- A family may be any set of situations of any type, so a family of (organization, case) pairs is a Book I family and every Book I result on fields applies to it once it is built. — *Evidence:* `Field` (inquiry and organization library, `Cascade/Answer/Field.lean`). *Source:* A2. *Generality:* general (definition); the sum-over-organizations family itself is not constructed anywhere in the packet.
- One organization is not a list of alternatives: a bearer can be in two classes at once in one organization and in neither jointly across a list of single-class alternatives. — *Evidence:* `joint_in_one_org` (inquiry and organization library, `Organization/Perspectives.lean`). *Source:* A2. *Generality:* separation.
- Realized, allowed, excluded and not-yet-supplied are distinct statuses of a combination; pairwise possibility is not joint possibility. — *Evidence:* `pairwise_not_joint` (inquiry and organization library, `Organization/Perspectives.lean`). *Source:* A2. *Generality:* separation.
- With organization-free constraints the (organization, present-state) family is a product; an organization-dependent constraint correlates them. Time, location and role pairs were not investigated. — *Evidence:* Foundation Register v6 §4 QP-11.d (BI-43). *Source:* STAB. *Generality:* reported.
- The reference semantics fixes one supplier of structural relations per family; the general language would allow them to vary between members. — *Evidence:* basis/assembly/DETACHED/OPEN_MATHEMATICS.md item 2; NATIVE/BOOK/BookI.md §18 limit. *Source:* A2. *Generality:* read (stated limit).

**Remaining obligation.** Construct the family whose members carry their own organization: a sum over candidate organizations of that organization's admissible cases, with joint admissibility stated on the pair. Prove that restricting it to one organization recovers the single-organization family (so existing single-organization results are regressions, PA-C09). State the difference between 'this organization has no such coordinate' and 'the coordinate is present with a stated value' as a difference of carriers, and show a view that reads the coordinate is undefined, not negative, on the organization without it.

**Discriminator.** Two organizations that agree on every shared coordinate value in two cases, one lacking a coordinate the other has. A representation that pads the missing coordinate with a default value merges or splits answer classes that the organizations keep apart; exhibit the question that tells the two representations apart.

#### PA-B02 · Comparing presentations of one subject

**Standing:** partial · **Depends on:** PA-B01, PA-A02

**Question.** When two organizational descriptions are offered as views of one subject, what correspondence on subject, time and the quantities used makes it the same question in both, which whole-level answers are invariant under the change of presentation, and which need an internal distinction only the finer one has?

**Sources.** Whole-condition questions: P1a, P5b; Foundation Register §8: OPP-03; Organizational dispositions: OPP-03, O2.1, OM-2, OM-14, N-5; Bearer–blob study: A; Attachment review: A, Q3, C-iv; Later Book Obligations: O2-01; Formal obligations: O2.1; Foundation Register §4: O2.1, QP-6; Organizational open docket: 10, 11, 14; Child residual: G44, G60

**Evidence and scope.**

- A change of presentation given by a map is a supply act with a trace; it is conservative for every old question exactly when the image of the new family is the old family. — *Evidence:* `field_trace` (inquiry and organization library, `Cascade/Supply.lean`); `conservative_iff` (inquiry and organization library, `Cascade/Supply.lean`); `act_trichotomy` (inquiry and organization library, `Cascade/Supply.lean`). *Source:* A2. *Generality:* general.
- Coarsening a presentation under five checked premises preserves every old-grain route question; with a licensing-respecting section the old-grain route fields are equal; a new-grain question is not determined by the coarse description. — *Evidence:* `ans_coarsen` (inquiry and organization library, `Organization/Redescription.lean`); `route_fields_equal` (inquiry and organization library, `Organization/Redescription.lean`); `new_grain_not_coarse` (inquiry and organization library, `Organization/Redescription.lean`). *Source:* A2. *Generality:* scoped (Book I presentations; route, existence and count questions only).
- Exactness of a relation transported along a correspondence is Book I's exchange shape with co-participation as the middle identification. — *Evidence:* `transR_comp_exact_iff` (inquiry and organization library, `Organization/Correspondence.lean`). *Source:* A2. *Generality:* general.
- Exposing unsettled parts of a whole preserves earlier verdicts, for old formulas, with descriptions and candidate tables frozen. — *Evidence:* Attachment review §A (jVerdict_expose_eq). *Source:* ATT. *Generality:* reported.
- No translation from presentations to Harel organizations with a route correspondence exists; the inquiry and organization library records evidence against identifying presentation holders with blobs. — *Evidence:* Foundation Register v6 §8 OPP-03; DISPOSITIONS.md OPP table. *Source:* STAB / A2. *Generality:* reported / read.
- Four descriptions of one small world are related by projections, each equivalent to a richer one under a named condition. — *Evidence:* REG-06. *Source:* III. *Generality:* instance (one position, two occupants, three stages).

**Remaining obligation.** (a) A general invariance statement for condition questions, not only route questions: given a correspondence between the case sets of two presentations that is total in both directions on admissible cases and along which the two interpretations of the question agree, the answer fields are equal (elementary; unformalized; ABSTRACT_OPENING §2.2). (b) The failure side: a criterion for when the coarser presentation identifies cases on which the question differs, so that the answer needs the finer distinction. (c) Whether a lifting law for conditions exists analogous to route lifting (none found, none refuted). (d) Whether route agreement is the equivalence generated by renaming and isolated-leaf identification. (e) The Harel bridge for a closed fragment, or a proved obstruction.

**Discriminator.** A whole-level condition that is a function of a boundary quantity (invariant under any re-partition of the interior) against one that is 'every participant in mode m' (changes when one participant is split into two with different modes). The first must come out invariant, the second must not, on the same pair of presentations.

#### PA-B03 · Interacting systems and a common history

**Standing:** partial · **Depends on:** PA-B01, PA-C05

**Question.** When the question concerns two or more connected systems present together, what is the family of joint cases, what interface conditions and what common time make a pair of separately admissible histories one joint history, and what is lost by reasoning from each system's possibilities separately?

**Sources.** Whole-condition questions: P1b; Foundation Register §8: OPP-02, OPP-11; Organizational dispositions: OPP-02, OM-1, OM-4, OM-5; Bearer–blob study: D; Foundation Register §4: FORM-10, SI-15, SI-16, SUM-4, QP-8; Organizational open docket: 6, 7, 8; Book III open mathematics: O15; Gen 9 intake: F; Attachment review: Q4, C-iii; 34-parent reconciliation: D02e, D17b, C10; Child residual: G46, C31-formation-question; Book III research summary: R4; Gen 9 coverage row named but not supplied: B1-R33

**Evidence and scope.**

- The joint field of two questions lies inside the product of their fields, possibly strictly; two locally satisfiable parts may glue to nothing; pairwise-consistent pieces can have no global assignment. — *Evidence:* `pair_field_sub` (inquiry and organization library, `Cascade/Family.lean`); `pair_field_strict` (inquiry and organization library, `Cascade/Family.lean`); `no_admissible` (inquiry and organization library, `Cascade/Assembly.lean`); `cyclic` (inquiry and organization library, `Cascade/Assembly.lean`). *Source:* A2. *Generality:* general inclusion; separations for strictness, empty join and cycles.
- The inside field under outside evidence is the union of inside fields over the interface values left possible exactly when the family amalgamates; amalgamation is a middle exchange. — *Evidence:* `fieldEq_iff_amalg` (inquiry and organization library, `Cascade/Assembly.lean`); `amalg_iff_exchange` (inquiry and organization library, `Cascade/Assembly.lean`). *Source:* A2. *Generality:* general (characterization; whether a constructed family amalgamates must be proved for it).
- Correlated assembly through an open, unsettled interface is derived for presentations; open interface holders have no executable route. — *Evidence:* DISPOSITIONS.md OPP-02; DETACHED/OPEN_MATHEMATICS.md items 6–8. *Source:* A2. *Generality:* read.
- Agreement at the two ends of an interval does not make two profiles one joint segment; the joint condition must hold at every instant of the closed interval. — *Evidence:* REG-15. *Source:* III. *Generality:* instance (one native two-body model; the source theorem elaborates unchanged on the historical tree).
- An inherited statement that compatible families are global assignments is false when a centre is read by no member and holds when every component has a member. — *Evidence:* `restr_not_injective` (Book III return, historical tree, `HistPresents.lean`); `restr_bijective` (Book III return, historical tree, `HistPresents.lean`). *Source:* III-H. *Generality:* scoped (proved against the unchanged historical tree, not on the inquiry and organization library).

**Remaining obligation.** (a) Joint histories of two connected systems in the library’s native types: both component laws and the interface condition at every time of a common scope. (b) The common-time premise stated as supply: an alignment of the two systems' time structures, without which 'at the same time' has no meaning (PA-C05). (c) Whether the interface condition 'one potential, flows summing to zero' can hold along a segment. (d) An extremal family of interface summaries for open holders, excluding the correlated case. (e) Derivation of a jointly admissible family from stated physical relationships rather than as a supplied predicate (hands to PA-G02 where it needs balance laws). (f) One participant shared by two wholes.

**Discriminator.** Two systems each with two admissible histories, coupled so that only the two 'matched' pairs are jointly admissible. A question about both sides is determined on the joint family and open on the product of marginals; a question about one side is unchanged. Then decouple the clocks: with no alignment supplied the joint family is not defined, which must show as missing supply and not as an empty or a full family.

#### PA-B04 · Joint admissibility of internal configurations: the candidate layer as a relation

**Standing:** partial · **Depends on:** PA-B01

**Question.** What is the further candidate family that stands beside candidate bearers (possible internal configurations of an organization), what admits a joint assignment, and what can be derived about it from records alone, without using a future response to define it?

**Sources.** Later Book Obligations: OS-01; Formal obligations: OS; Gen 9 queue: 38, 40, 42; Gen 9 intake: L, N, P, Q, K; Book III open mathematics: O1a, O1b, O1c; Book III crosswalk: Q38, Q40, Q42; 34-parent reconciliation: E-G8-b; Child residual: Q38-reading, Q40-reading, N-rest.INTAKE-L, N-rest.INTAKE-N, C30-admissibility-vs-step; Whole-condition questions: B2c; Book III research summary: ADV3

**Evidence and scope.**

- States derived from records are observational classes: two cases have one record profile exactly when no record tells them apart; with joint coherence and a contrary for every record, the maximal coherent record sets are exactly the realized profiles; a profile may be read as a state of the family exactly when the records separate its cases. — *Evidence:* `profile_eq_iff_agree` (Book III return, `State/Accounts.lean`); `profile_maximal_of_negations` (Book III return, `State/Accounts.lean`); `maximal_is_profile` (Book III return, `State/Accounts.lean`); `profile_injective_iff_separates` (Book III return, `State/Accounts.lean`). *Source:* III. *Generality:* general (arbitrary case and record types).
- With only pairwise distinctions kept, the construction derives a candidate that no case realizes. — *Evidence:* `unrealized_candidate` (Book III return, `State/Accounts.lean`). *Source:* III. *Generality:* separation.
- Candidate bearers and candidate configurations are jointly restricted: a family can support both bearers and both values and neither crossed pairing; admission couples coordinates, so admitted configurations are not a product. — *Evidence:* `bearer_state_not_product` (Book III return, `State/Present.lean`); `admitted_not_product` (Book III return, `State/Accounts.lean`). *Source:* III. *Generality:* separation.
- Time-indexed occurrences are marginals of histories: two families with the same field of configurations at every stage can answer a cross-stage question oppositely; no order on configurations survives a return. — *Evidence:* `occurrences_do_not_give_sameBody` (Book III return, `State/Accounts.lean`); `no_order_on_states` (Book III return, `State/Accounts.lean`). *Source:* III. *Generality:* separation / general (the order statement holds for any three-stage sequence that leaves a configuration and returns to it, and any antisymmetric relation).
- Against two-valued modes on links: a mode with more values, a mode that is not on a link, and one control constraining two links jointly (6 admitted of 18). — *Evidence:* REG-13. *Source:* III. *Generality:* instance (a finite transcription written for the Book III return, not the earlier generation's own source).

**Remaining obligation.** (a) What the description of a present retains is a research question. Compare candidate descriptions by the questions they answer, their projections and their conditions for agreement. Identify the weakest information each question needs and exhibit the distinctions lost under projection. (b) A lifting law for derived states analogous to route lifting: none found, none refuted. (c) Whether Book I's four-value inferences survive the members/entry/order structure beyond the finite tests, and under which premises. (d) Whether admissibility of a configuration can be fixed independently of a law on stages (an adverse finite case says a same-instant constraint need not be invariant under a step). (e) Prior art on hierarchical state formalisms is to be consulted only after the candidate layer stands on its own.

**Discriminator.** Two record languages on one family, one that separates all cases and one that does not. The derived candidates must coincide with the cases under the first and be strictly coarser under the second, with an explicit question that is free beyond the coarser candidates. A construction that returns the same candidates for both is not reading the records.

#### PA-B05 · Reach between a whole and its parts: some, all, designated, remainder

**Standing:** partial · **Depends on:** PA-B01, PA-A02

**Question.** When does a claim about a whole reach its parts and a claim about parts reach the whole: existentially (some part), universally (every part, including what has not been named), through a designated part, or through a quantity at the boundary; and what does an open remainder do to each?

**Sources.** Attachment review: B, C, D, RIVAL, SPLIT, Q2, C-i, C-ii; Organizational open docket: 5; Organizational dispositions: OM-8, O2.2, O2.3; Later Book Obligations: O2-02, O2-03; Formal obligations: O2.2, O2.3; Foundation Register §4: O2.2, O2.3, QP-3, QP-11.b; Foundation Register §7: FIT-II-REL; Child residual: G39; Whole-condition questions: B2a

**Evidence and scope.**

- For an open whole, existential support splits as support in a named part or in the unnamed remainder; universal support requires every named part and all of the remainder; closing the interior removes the remainder and is informationally consequential. — *Evidence:* Attachment review §B (someSup_split, allSup_split, closeI_iff). *Source:* ATT. *Generality:* reported (on a supported fragment of presentations with a leaf-feature layer; Lean not in packet).
- The existential support-fact language is already expressible in canonical Book I by holder-level remainder attributes; holder-level flags do not record whether two features occur at the same portion. — *Evidence:* Attachment review, 'The rival' (rival_exact, colocation_not_holder_level). *Source:* ATT. *Generality:* reported.
- A whole-level edge does not entail a relation between all members; a lift from wholes to members needs a supplied rule. — *Evidence:* `named_cannot_fix` (inquiry and organization library, `Organization/Laws.lean`) (laws on unnamed bearers); Book II §4 lift calculus. *Source:* A2. *Generality:* general for the law statement; the lift calculus was read at the level of the book text.
- An aggregate over two parts can have several realizations, exactly one under a further law, or none. — *Evidence:* REG-05. *Source:* III. *Generality:* instance.
- The joint language does not quantify over undeclared portions. — *Evidence:* DETACHED/OPEN_MATHEMATICS.md item 5; NATIVE/BOOK/BookI.md §19 limit. *Source:* A2. *Generality:* read (stated limit).

**Remaining obligation.** (a) A joint claim form whose quantifier ranges over a holder's portions, with semantics on completions. (b) Feature transport when a supporting portion is itself split: coarse co-membership, one witness within an interpretation, and identity-preserving co-location are three statements to separate with countermodels. (c) The temporal versions: support at a time, and a whole-level condition over an interval when the supporting part changes. (d) Aggregate-minus-disclosed-others with a cover premise as a statement about a whole and its parts. (e) Participation, non-participation and non-denotation kept distinct inside one interpretation.

**Discriminator.** An open whole with one named part whose value is known negative. 'Some part is positive' stays open (the remainder); 'every part is negative' stays open; closing the interior settles both. Then split the named part: the answers to the two old-grain questions must not change, and a new 'same portion' question must be open.

#### PA-B06 · Which internal distinctions a whole-level answer depends on

**Standing:** partial · **Depends on:** PA-B01, PA-D01

**Question.** For a given whole-level question on a given family, which internal distinctions does the answer depend on: what is the coarsest internal view through which it factors, and when is a particular view or perspective indispensable?

**Sources.** Gen 9 queue: 36; Gen 9 intake: E; Book III crosswalk: Q36; Organizational open docket: 12; Organizational dispositions: OM-15, O2.4; Later Book Obligations: O2-04, OP-02; Formal obligations: O2.4; Foundation Register §4: O2.4

**Evidence and scope.**

- A question has a degree of freedom beyond a view exactly when it does not factor through that view on the family, exactly when it is underdetermined on some fibre of the view; where the view separates the cases no question has one; the weakest addition that answers the question is the question's own value on each fibre. — *Evidence:* `freeBeyond_iff_not_suffOn` (Book III return, `State/Present.lean`); `freeBeyond_iff_fibre` (Book III return, `State/Present.lean`); `not_freeBeyond_of_injOn` (Book III return, `State/Present.lean`); `pair_suff_self` (Book III return, `State/Present.lean`); `refines_of_pair_suff` (Book III return, `State/Present.lean`). *Source:* III. *Generality:* general (arbitrary case, view and answer types).
- A question is answered by a set of observations exactly when it is constant on their agreement classes. — *Evidence:* `factors_iff` (inquiry and organization library, `Cascade/Agreement.lean`). *Source:* A2. *Generality:* general.
- Indispensability of two perspectives is proved for one family under a substitution grammar. — *Evidence:* DETACHED/OPEN_MATHEMATICS.md item 12. *Source:* A2. *Generality:* instance.

**Remaining obligation.** (a) The dependence statement for the sum-over-organizations family: the answer partition restricted to one organization, and the internal coordinates that partition reads. (b) A criterion over a class of families for when a perspective is indispensable. (c) A reusable coordinate, as opposed to the question's own value: when does one added coordinate serve a stated class of questions. (d) Relevance of a part to a whole-level phenomenon under a supplied law (the causal content of that law is PA-G04).

**Discriminator.** Two questions on one family with the same organization view: one factors through it and one does not. Adding a single coordinate must make the second factor and leave the first unchanged; if no single coordinate does, the freedom is not one-dimensional for that question.

### Group C · Values and temporal scope

#### PA-C01 · Value types, and coordinates that vary with the organization

**Standing:** open · **Depends on:** PA-B01

**Question.** What may a value be (two values, named modes, an ordered grade, a quantity with a unit, a tuple, a constrained range), and how is a configuration typed when different organizations have different coordinates?

**Sources.** Whole-condition questions: F2, F6; Foundation Register §4: QP-10, QP-10.a; Foundation Register §7: FIT-III-PRESENT; Book III open mathematics: O1d

**Evidence and scope.**

- A question may take answers in any type, and every result on fields, restriction and sufficiency is stated for arbitrary answer types. — *Evidence:* `Field` (inquiry and organization library, `Cascade/Answer/Field.lean`); `field_view` (inquiry and organization library, `Cascade/Family.lean`). *Source:* A2. *Generality:* general.
- Present conditions are static condition-dependence, not state change (discharged at the register's scope); present attribute values are available with supplied meanings. — *Evidence:* Foundation Register v6 §4 QP-10.a (BI-31); §7 FIT-III-PRESENT. *Source:* STAB. *Generality:* reported.
- An ordered grade does not come from an order of occurrence, and readings are comparable only relative to the version of the law that bands them. — *Evidence:* REG-11; `comparable_relative_to_banding` (Book III return, `Ports/Gen2Standing.lean`). *Source:* III. *Generality:* separation.
- Two-valued modes are insufficient for some inherited cases. — *Evidence:* REG-13. *Source:* III. *Generality:* instance.

**Remaining obligation.** (a) A typing of configurations as dependent on the organization (each organization declares its coordinates and each coordinate its value type). (b) Quantities with units: what a unit adds to a real number for comparison across dates and across candidates (scale agreement is a premise of PA-C02). (c) Ordered grades: the order, and whether adjacent grades are distinguishable by the available observations. (d) Constrained ranges as values (a range as the value, against uncertainty about a point value). (e) Modes with more than two values and modes that are not attached to a single link, in each account of a present. No universal whole-state type is assumed.

**Discriminator.** A value reported as a range. Read as the value, 'is it inside band B' is determined when the range sits inside B. Read as uncertainty about a point, the same holds, but 'is the value the same as last time' differs between the two readings. A typing that cannot say which reading is meant fails.

#### PA-C02 · A criterion applied to a value: equality, order, threshold, band, comparison across dates

**Standing:** partial · **Depends on:** PA-C01, PA-D01

**Question.** How is a criterion separated from the value it is applied to and from the evidence that settles it, so that evidence can settle the criterion while leaving the value open, and what makes values at two dates comparable?

**Sources.** Whole-condition questions: F4; Book III open mathematics: O4, O11; Book III crosswalk: G21a; 34-parent reconciliation: M02d; Child residual: M02d-08, G58

**Evidence and scope.**

- A criterion is a question that factors through the value, so its field is the image of the value's field: it is determined exactly when the family is non-empty and the criterion is constant on the values that survive. — *Evidence:* `field_view` (inquiry and organization library, `Cascade/Family.lean`) (instance with the value as the view). *Source:* A2. *Generality:* general (the instance is immediate; it is not a named theorem).
- On a monotone piece the status of a threshold at each instant is read from the two endpoint values, and the answer switches once; 'crosses at one instant' needs continuity and strictness as premises. — *Evidence:* `threshold_switches_once` (Book III return, `Time/Threshold.lean`); `existsUnique_equality` (Book III return, `Time/Threshold.lean`). *Source:* III. *Generality:* scoped (real-valued profiles on an interval, with the stated monotonicity or continuity premises).
- Endpoints do not give durations; an attained rate bound does; cut readings answer 'reached the threshold' when the level is monotone between cuts, and a rate bound alone does not suffice. — *Evidence:* `reach_iff_cut` (Book III return, `Time/CutBridge.lean`); REG-10. *Source:* III. *Generality:* scoped (stated premises) with separations in one model.
- A finite set of thresholds can fail to separate two profiles that the full set separates; the full set does not separate two profiles that are rearrangements of each other. — *Evidence:* REG-10. *Source:* III. *Generality:* separation.

**Remaining obligation.** (a) The general statement, in the sum-over-organizations family, that the answer partition of a criterion coarsens that of its value, with the evidence-sufficiency consequence stated for band membership. (b) Comparison across dates as a criterion on a pair of values: the premises are a common subject (PA-A04), a common scale or version (PA-C01) and comparable regimes (PA-C04); state each as supply and exhibit what fails without it. (c) For which families of profiles a finite set of thresholds determines every level-duration. (d) A premise weaker than monotonicity that a field record could supply for samples taken at another process's events. (e) The three case facts an inherited test assumed and no Lean derives (positive duration above a threshold from a cut value; injectivity of the cut record; a clamp model).

**Discriminator.** Evidence that confines a value to an interval lying wholly inside the band: the verdict 'within specification' is determined and the value is open. Move one end of the interval across the band edge: the verdict opens. The same evidence, two criteria (band, equality with a nominal value), two different statuses.

#### PA-C03 · Temporal scope: instant and side, interval, transition; occurrences sharing an instant

**Standing:** partial · **Depends on:** PA-C09

**Question.** At what instant (and on which side of an occurrence at that instant), over what interval, or across which transition is a whole-level condition claimed, and what convention governs occurrences that share an instant?

**Sources.** Whole-condition questions: P3a; Formal obligations: OT; Foundation Register §4: QP-10.b, QP-10.c, SR-9, OP-8.c, XW-5; Foundation Register §9: QP-10.c; Foundation Register §7: FIT-III-FUTURE; Book III open mathematics: O8; Book III crosswalk: E-G3-46, N-F1, N-F2; Child residual: FUT-46, M07d-15, C31-dominating-vs-persist, G40, G51/consumers; 34-parent reconciliation: D04, D11f, C06, M07d; Gen 9 coverage row named but not supplied: B2-R40, B2-R41

**Evidence and scope.**

- The presents a history visits at one clock reading are the entries of a column: with m occurrences at that reading there are m+1 places, so a place is a position and not a present. — *Evidence:* `visits_iff_mem_column` (Book III return, `History/Places.lean`); `column_length` (Book III return, `History/Places.lean`). *Source:* III. *Generality:* scoped (histories of the Book III carrier: one linear time, point occurrences).
- A positive reading at a named instant inside a window entails the existential reading. An existential reading alone need not locate the condition at that instant, and its absence at that instant can leave occurrence elsewhere in the window open. — *Evidence:* `reading_imp_sometime` (Book III return, `Records/Constraint.lean`); REG-09. *Source:* III. *Generality:* scoped entailment; the two failures are separations in one two-valued model.
- Links true at their own stages can compose, with the stage forgotten, into a route that exists at no stage; with linearly ordered stages and persistence of links the spliced route exists at the latest stage used, and read earlier the conclusion is false. — *Evidence:* `oneStage_of_persist` (Book III return, `State/Stages.lean`); `reach_persists` (Book III return, `State/Stages.lean`); REG-08. *Source:* III. *Generality:* general (any stage order and node type, under the persistence premise); the failures are separations.
- A law gives nothing beyond its interval: any admissible behaviour on an interval can be continued to any present at a later time. — *Evidence:* `forecast_free_beyond_domain` (Book III return, `Time/Ladder.lean`). *Source:* III. *Generality:* general (any interval law).
- A present interpretation does not determine future answers; a supplied transition relation preserves present answers when no completion is blocked. (The register's §9 says 'exactly when'; the earlier disposition text of QP-10.b records that an 'iff' in the source was corrected to 'if'. The two were not reconciled here.) — *Evidence:* Foundation Register v6 §4 QP-10.b, SR-9 and §9 QP-10.c (BI-37). *Source:* STAB. *Generality:* reported.
- Everything in the Book III return about same-instant occurrences is relative to one convention: they are ordered, and presents between them are visited for zero time. — *Evidence:* CROSSWALK/OPEN_MATHEMATICS.md O8. *Source:* III. *Generality:* read (stated dependence).

**Remaining obligation.** (a) Scope as part of the question: the same condition word with an instant scope, an interval scope ('throughout', 'at some time in'), and a transition scope are different questions; state each for the sum-over-organizations family. (b) Rival conventions for simultaneity (an unordered set with a joint guard; a minimal separation) and whether inherited results survive either. (c) Temporal re-graining: the coarse-window record is a function of the fine one, and the fine one factors through the coarse exactly when the family makes it so; neither is a named result. (d) Presence at a time: a family with onset and removal between an event and a later look. (e) Persistence of the absence of a route. (f) A common statement for 'a route spliced from links each of which persists to stage s is a route at s'.

**Discriminator.** A condition that holds on one side of an occurrence and fails on the other, queried 'at' the instant of the occurrence. Under the ordered convention both readings are satisfiable at that instant by different places; under an unordered-set convention the question is ill-posed or needs a joint reading. A treatment must say which.

#### PA-C04 · Regime: a scope given by a condition rather than a clock

**Standing:** open · **Depends on:** PA-C03, PA-C08

**Question.** What does it mean to claim a condition 'while' or 'when' another condition holds, when are two readings taken under different operating conditions comparable, and what licenses carrying a parameter measured in one configuration into another?

**Sources.** Later Book Obligations: OS-02; Book III open mathematics: O10, O14; Child residual: N-rest.E1-1.2, FUT-68, FUT-86; 34-parent reconciliation: E-G2-VII-e; Gen 9 coverage row (repealed): B2-R23, X-08

**Evidence and scope.**

- A reading holds on a set of occasions and is silent outside it; comparability of readings is an equivalence relative to a banding of regimes and changes with the banding. — *Evidence:* `holdsOn_mono` (Book III return, `Ports/Gen2Standing.lean`); `comparable_equivalence` (Book III return, `Ports/Gen2Standing.lean`); `comparable_relative_to_banding` (Book III return, `Ports/Gen2Standing.lean`). *Source:* III. *Generality:* general for the definitions and the equivalence (native restatements of an earlier generation's text); the dependence on banding is a separation.
- A change of reading with the band held fixed implies a change of state; a change of banding can change a reading with no change of state. — *Evidence:* `state_change_of_reading_change` (Book III return, `Ports/Gen2Standing.lean`); `cover_reading_change_no_state_change` (Book III return, `Ports/Gen2Standing.lean`). *Source:* III. *Generality:* general / separation.
- Nothing formal exists for behaviour indexed by a condition, or for a parameter carried between configurations. — *Evidence:* CROSSWALK/OPEN_MATHEMATICS.md O10, O14. *Source:* III. *Generality:* read (open items).
- State-dependent organization questions were declared outside Book II and deferred to Book III with two earlier rows to be tested first. — *Evidence:* history/collection_v2/gen9/coverage_historical (B2-R23, X-08; repealed, no standing). *Source:* G9. *Generality:* read (historical).

**Remaining obligation.** (a) A regime as a scope: the set of times or occasions on which a stated condition holds, itself possibly unknown, so that the scoped question quantifies over a set that varies across cases. (b) Whether histories should carry a regime coordinate, and what a law's domain becomes when it is a regime. (c) A persistence premise for a parameter across configurations, with its regime index. (d) 'Stabilised' as a regime constant on a window, and the statement that a point reading inside a transition does not fix the window reading. (e) Persistence of a subject over a decision interval as an admission premise. (f) The two deferred organization rows: which state record separates surviving organizations.

**Discriminator.** Two readings of one coordinate under two operating conditions, with different values. Read at one common condition they conflict and empty the family; read as scoped to their own conditions both are admitted. Then ask the cross-condition question 'did it change': it is open unless a law relates the two regimes.

#### PA-C05 · Clocks: one, several, unanchored; dating relative to occurrences

**Standing:** open · **Depends on:** PA-C09

**Question.** Which results need all times to lie on one known clock, what replaces that when a record dates things relative to other occurrences or to an undated 'now', and what must be supplied before two systems or two sources share a time?

**Sources.** Book III open mathematics: O9b-clock; Book III research summary: ADV1

**Evidence and scope.**

- Clock-tied clause forms take real clock times; a duration between two named occurrences admits every date and any encoding by two exact stamps excludes histories the record allows; the extension by four occurrence-anchored forms is conservative over the clock-tied ones. — *Evidence:* `asat_base_iff` (Book III return, `Records/Anchored.lean`); REG-09. *Source:* III. *Generality:* scoped (conservativity, for every history of the carrier); the date-freedom statement is an instance in one two-valued model.
- Durations are invariant under translation of the clock, so a missing calendar origin is harmless for duration questions. — *Evidence:* `Dur.translate` (Book III return, `Time/Menus.lean`). *Source:* III. *Generality:* scoped (time-in-condition over real windows).
- In **[PUBLICATION OMISSION: protected draw attribution.]** no record gave a point time on one stated clock for each thing it reported; in **[PUBLICATION OMISSION: protected draw attribution.]** every record had an undated present, and the return's finding was that records date things relative to other occurrences and not to a clock. — *Evidence:* REG-16; REG-17. *Source:* III. *Generality:* empirical (**[PUBLICATION OMISSION: protected exposure count.]**; no estimate of frequency).
- Earlier generations rejected a single global clock as a modelling premise. — *Evidence:* history/collection_v2/RESEARCH_DIRECTION.md §6. *Source:* G9 and earlier. *Generality:* read (direction, not a result).

**Remaining obligation.** (a) A shift-invariance theorem: for reports all of whose windows are relative, every question invariant under a common shift has the same field whatever origin is chosen. (b) Two clocks with an unknown offset or drift as supply: which questions survive. (c) Time alignment between interacting systems (needed by PA-B03) and between sources (needed by PA-E05). (d) Which existing results use the real line essentially and which need only a linear order.

**Discriminator.** A record consisting only of relative clauses, and two questions: an elapsed time and a calendar date. The first must have the same field under every choice of origin; the second must be reported as lacking supply, not as underdetermined over all dates.

#### PA-C06 · Order, change and recurrence

**Standing:** partial · **Depends on:** PA-C03, PA-A04

**Question.** What does ordering two observations establish about change, when is a return to an earlier configuration significant, and what separates a changed fact from a changed description or improved knowledge?

**Sources.** Gen 9 queue: 39, 41; Gen 9 intake: M, O; Book III crosswalk: Q39, Q41, N-F3, E-G3-47; Gen 9 coverage row (repealed): B2-R33; Gen 9 coverage row named but not supplied: B1-R34

**Evidence and scope.**

- Ordering two records does not establish a change: 'related one way, then another' is compatible with no change unless the first record excludes the second relation. — *Evidence:* `ordered_records_do_not_give_change` (Book III return, `State/Present.lean`); `change_of_exclusion` (Book III return, `State/Present.lean`). *Source:* III. *Generality:* separation and its repair (two-stage model).
- A return is two occurrences; it forces repetition only under a stationary deterministic law on full configurations, not under a mere step relation and not for a return of an observation class. — *Evidence:* `periodic_of_return` (Book III return, `State/Present.lean`); `return_without_repetition` (Book III return, `State/Present.lean`); `class_return_without_repetition` (Book III return, `State/Present.lean`). *Source:* III. *Generality:* general (the positive statement, any type); separations for the two failures.
- Book II's occurrence structure over endpoints does not carry the order of its occurrences. — *Evidence:* REG-01 (same occurrences, different order). *Source:* III. *Generality:* separation.
- Two entries about one valid time with different values leave no admissible case; the same two claims at different valid times are jointly admissible; a 'latest entry wins' reading gives opposite answers for the two append orders. — *Evidence:* `conflicting_entries_empty` (Book III return, `Time/Ladder.lean`); `change_is_not_conflict` (Book III return, `Time/Ladder.lean`); `laterWins_reads_order` (Book III return, `Time/Ladder.lean`). *Source:* III. *Generality:* separation (two-entry model).

**Remaining obligation.** (a) The case in which a different distinction becomes available along an observation sequence, as opposed to a changed verdict under a fixed distinction: not treated. (b) Continuity of subject and of reading between the two observations as explicit premises of any change claim. (c) What a present configuration does and does not allow one to reconstruct about the past, as a statement on histories.

**Discriminator.** Two dated records of one relation under one distinction, first 'A', then 'B', where A does not exclude B. 'Did it change' must be open. Add evidence that A excluded B: determined yes. Replace the second record's distinction by a finer one: the question changes, and the old verdict must not be reused.

#### PA-C07 · The time-like property an ordinary condition word expresses

**Standing:** open · **Depends on:** PA-C02, PA-C03, PA-C04

**Question.** For condition words in ordinary use ('now', 'working', 'getting worse', 'was called for and did not respond'), which time-like property is meant: passage across a boundary at an instant; one achieved episode against a capacity under stated conditions; a comparison of the same portion at two comparable dates against a trend through an interval; a trigger with an expected response, an opportunity or deadline, and evidence separating failure from an unobserved or still-pending response?

**Sources.** Whole-condition questions: Q3, B2e; Child residual: FUT-83b

**Evidence and scope.**

- With an order of severity supplied, overlapping sets of possible earlier and later readings do not establish certain worsening; for point readings 'worse' is the supplied order itself. — *Evidence:* `certainWorse_singleton` (Book III return, `Ports/Gen2Standing.lean`); REG-11. *Source:* III. *Generality:* general (the point-reading statement); separation (the overlap).
- After a permitted attempt both success and failure are lawful in the worked single-organization model, so being called, attempting and responding are three conditions. — *Evidence:* REG-01. *Source:* III. *Generality:* instance.
- 'No occurrence of a kind in a window' is expressible as evidence by one of the four anchored clause forms; silence is not that evidence. — *Evidence:* `none_of_kind_separates` (Book III return, `Records/Anchored.lean`); `omission_leaves_open` (Book III return, `Records/Recorder.lean`). *Source:* III. *Generality:* instance in one two-valued model; separation for silence.

**Remaining obligation.** For each of the four families of words: state the rival readings as distinct scoped questions; exhibit two admissible histories on which two readings disagree; and name the added observation or law that settles each. In particular (a) capacity against episode: one successful episode is a witness for the episode claim and not for the capacity claim; state what a capacity claim quantifies over. (b) Worsening: a law or a record coupling the two dates can turn an open comparison into a determined one; state that coupling as supply. A wider field today with no material change must remain available as an explanation. (c) Failure to respond: an entry for 'the owed response did not occur by its window', with the conditions under which it follows from positive entries (completeness on the window). Keep changed framing, changed equipment and actual change of condition as distinct explanations (PA-E09).

**Discriminator.** Possible earlier grades {1,3} and later grades {2,4} on a severity order: certain worsening fails across the pairings. Add a law that the grade never decreases: the pair (3,2) is excluded and the comparison is determined 'not better', still not 'strictly worse'. Each added premise must move the answer exactly this far.

#### PA-C08 · Law, evidence and silence: which restricts what

**Standing:** partial · **Depends on:** PA-C03

**Question.** How are a definition, a law asserted of the subject, a report of an observation, and the absence of a report kept apart when all of them change which histories are admitted?

**Sources.** Later Book Obligations: OP-01; Formal obligations: OP; Foundation Register §4: QP-11.c; Foundation Register §7: FIT-IV; Gen 9 queue: 22; Book III open mathematics: O3; 34-parent reconciliation: E-C3-X; Child residual: G3-0489; Organizational dispositions: OM-7

**Evidence and scope.**

- In the Book III recorder the law is the family, the evidence is the report, and the question belongs to neither; more clauses admit fewer histories for every question. — *Evidence:* `field_admits_antitone` (Book III return, `Records/Constraint.lean`); `admits_nil` (Book III return, `Records/Constraint.lean`). *Source:* III. *Generality:* scoped (every history of the carrier, any dynamics; reports without revision acts).
- The same record determines a question on a family whose law holds a condition fixed between observations and leaves it open on the family without that law; a persistence that made an older statement true belonged to the model and not to the record. — *Evidence:* REG-06; REG-09. *Source:* III. *Generality:* separation.
- Moving from endpoint pairs to histories is conservative for endpoint questions exactly under a label-coverage premise; without it a possibility disappears with no evidence against it. — *Evidence:* `endpoints_image` (Book III return, `Records/Forgetting.lean`); `expand_endpoints_field` (Book III return, `Records/Forgetting.lean`); `coverage_fails` (Book III return, `Records/Forgetting.lean`). *Source:* III. *Generality:* general (any dynamics with the stated premises); separation for the failure.
- Constraints restrict a family; definitional laws name formulas and change no family; laws on admissible classifications have a deletion-stable semantics. — *Evidence:* `adm_eq_inter` (inquiry and organization library, `Organization/Laws.lean`); NATIVE/BOOK/BookI.md §18. *Source:* A2. *Generality:* general.
- Under a tracked contract the field of a record after a step is the image of the field before, when every case has a successor; the premise is needed. — *Evidence:* `future_record_field_eq` (Book III return, `Ports/FittingBridge.lean`); `nonempty_premise_needed` (Book III return, `Ports/FittingBridge.lean`). *Source:* III. *Generality:* general (stated contract) with a separation for the premise.

**Remaining obligation.** (a) Histories as iterated expansions under the inquiry and organization library's fitting contracts, compared with the three-way separation in the inherited 3.0.0 text (a record tracks a change; the record before determines the answer after; the record determines the answer on the changed family): not started. (b) A family formed from a three-valued law (holds, fails, unsettled) under its two readings, and the separation between them. (c) Law-based exclusion, evidence-based exclusion and remaining alternatives reported separately in one answer. (d) The substantive content of physical laws is PA-G04.

**Discriminator.** One record, two families that differ only by a persistence law. The question about the unobserved interval must be determined on one and open on the other, and the report of the result must say that the difference came from the law. If the law is later withdrawn (PA-E01), the open field must return.

#### PA-C09 · Scope audit of inherited assumptions in the history carrier

**Standing:** open · **Depends on:** PA-B01

**Question.** Which results depend on assumptions inherited from the single worked model (one subject; a fixed set of components; two-valued activation; a designated controlling part; one clock; fully point-stamped occurrences; an external output taken to define the condition), and what is the justified scope of each?

**Sources.** Whole-condition questions: P5a, B1; Register supplements: scrutiny

**Evidence and scope.**

- The history carrier has one type of present, one linear time and occurrences at instants; several results name a further premise that segments do not move the present. — *Evidence:* `stepChain_ops` (Book III return, `History/Log.lean`); `transportData_iff_keySim` (Book III return, `History/TransportCriterion.lean`). *Source:* III. *Generality:* scoped (the premise is stated in each theorem).
- The earlier stamped recorder is a special case of the constraint recorder with equal answer fields for every question; this uses nothing about the worked model. — *Evidence:* `field_sound_eq` (Book III return, `Records/Stamped.lean`); `field_complete_eq` (Book III return, `Records/Stamped.lean`); `field_exact_eq` (Book III return, `Records/Stamped.lean`). *Source:* III. *Generality:* scoped (all histories of the carrier over real time).
- The definition of a degree of freedom uses no response. Defining a condition by an exercised role that already presupposes it would be circular. — *Evidence:* `FreeBeyond` (Book III return, `State/Present.lean`); queue item 42. *Source:* III / G9. *Generality:* general (definition) / read.
- The worked model's whole-level predicate is one coordinate, tied to another by a formation law; its field results are theorems of that model. — *Evidence:* REG-01. *Source:* III. *Generality:* instance.

**Remaining obligation.** Produce, for each of the seven assumptions, the list of results that use it and the weakest replacement under which each result still holds, or a countermodel. Recover the worked model's field results as the special case of the sum-over-organizations family with one organization, one referent and the original recorder assumptions (a regression, not a new claim).

**Discriminator.** Restate one worked-model result with the designated-part reading replaced by 'every specified participant'. If the proof goes through unchanged the assumption was idle; if the field changes, the result was about that reading and must be labelled so.

### Group D · Observation and partition

#### PA-D01 · The answer partition, the observation partition, and settlement

**Standing:** partial · **Depends on:** PA-B01, PA-C03

**Question.** For a defined, single-valued question on the case family, what are the answer classes; for a deterministic view, what are the observation classes; and when does the view, or one reported reading, warrant a definite answer?

**Sources.** Whole-condition questions: F5, P2, P3b, P4, B2b; Formal obligations: S0; Gen 9 coverage row (repealed): B1-R08; Foundation Register §4: XW-6; 34-parent reconciliation: D03; Child residual: G3-0532

**Evidence and scope.**

- A question is answered by a set of observations exactly when it is constant on their agreement classes; agreement is the kernel of the joint view and so an equivalence; the field of an answered question depends only on the image of the family. — *Evidence:* `factors_iff` (inquiry and organization library, `Cascade/Agreement.lean`); `agree_equivalence` (inquiry and organization library, `Cascade/Agreement.lean`); `field_eq_of_image` (inquiry and organization library, `Cascade/Agreement.lean`). *Source:* A2. *Generality:* general.
- If two cases agree on every observation and disagree on a proposition, no function of the observations computes it on both. — *Evidence:* `nonidentifiable` (inquiry and organization library, `Cascade/Abstraction.lean`). *Source:* A2. *Generality:* general.
- A readout is determined over every inhabited observation value exactly when it is constant across the hidden cases over each value. — *Evidence:* `determinedOnExposed_iff_constOver` (Book III return, `Ports/PortG54G55.lean`). *Source:* III. *Generality:* general (arbitrary case, exposure and answer types).
- 'Determined on a description' in the current sense is the historical 'fixed by the description' together with realizability of the description. — *Evidence:* `determined_iff_realizable_detOn` (Book III return, `Ports/PresentsBridge.lean`). *Source:* III. *Generality:* general.
- A sufficient view must be applied to the joint family; sufficiency now need not survive an update. — *Evidence:* `marginals_not_sufficient` (inquiry and organization library, `Cascade/Abstraction.lean`); `one_shot_not_update_stable` (inquiry and organization library, `Cascade/Abstraction.lean`). *Source:* A2. *Generality:* separation.

**Remaining obligation.** (a) Instantiate both partitions on the sum-over-organizations family with a time-scoped question and a view indexed by the observer's location and time; the theorems above then apply, but the instantiation is not built. (b) The partition characterization on infinite admissible subtypes (an inherited open item). (c) A predicate separating 'answered by the record' from 'already confined by the family with no record', which the current 'determined' does not separate. (d) Settlement when readouts are themselves time-indexed or state-dependent.

**Discriminator.** One observation class that meets two answer classes: the view does not settle the question, and learning which organization obtains settles it on one branch and not on the other. A treatment that reports 'settled' for a reading whose class is empty has confused an empty family with a determined answer.

#### PA-D02 · Which observations suffice: separating sets, indispensability and the next observation

**Standing:** open · **Depends on:** PA-D01

**Question.** Given a catalogue of feasible observations, which sets separate every pair of live cases with different answers, is any single observation indispensable or do several different sets suffice, and how is the next observation chosen from the alternatives still live?

**Sources.** Whole-condition questions: Q2, B3; Foundation Register §8: OPP-04; Bearer–blob study: C; Foundation Register §4: SI-7, SI-13, OM.3; Later Book Obligations: OM-03; Formal obligations: OM.3; Gen 9 coverage row (repealed): B2-R24; Child residual: N-rest.COV-B2-R24, FUT-91, FUT-43

**Evidence and scope.**

- In the worked single-organization model, of the 32 sets of its five coordinates read exactly and together, 24 determine the designated coordinate and 8 do not: a set suffices exactly when it contains that coordinate or the one tied to it by the formation law. — *Evidence:* REG-02. *Source:* REV. *Generality:* calc (Will's review calculation; recomputed in the source inventory by enumeration of a transcription of the formation law; not Lean).
- Inclusion-minimal and minimum-cardinality sufficient observation sets differ. — *Evidence:* `threeReadings_minimal_not_minimum` (Book III return, historical tree, `V3Bridge.lean`). *Source:* III-H. *Generality:* instance (three readings on an inherited keyed-observation structure; proved on the historical tree, not on the inquiry and organization library).
- Soundness of an investigation loop is delivered; progress of an observation loop toward a determined answer, and next-supply choice under correlations, are not. The current ranking prioritizes the polar verdict and can miss observations that refine referents. — *Evidence:* Foundation Register v6 §4 SI-7, SI-13, OM.3. *Source:* STAB. *Generality:* reported.
- No Form-native next-observation selection exists. — *Evidence:* Foundation Register v6 §8 OPP-04; unchanged in the inquiry and organization library. *Source:* STAB / A2. *Generality:* reported / read.

**Remaining obligation.** (a) For a finite catalogue, the family of sufficient sets as the transversals of the pairs of live cases with different answers; indispensable observations are those in every minimal sufficient set. State and prove for the sum-over-organizations family. (b) Availability: a class of obtainable observations, and an instance where no member of its closure fills a residual distinction. (c) An objective for 'informative progress' beyond the polar verdict (referent field, organization field), or a partial order of improvements. (d) Acts that remove an observable: when a precedence among observations is forced. (e) An indication on a display is an observation of the display; relating it to an internal coordinate is supply.

**Discriminator.** Three live cases with answers yes, no, yes and two observations: one splits {1},{2,3}, the other {1,2},{3}. Neither alone suffices and both together do; add a third that splits {2},{1,3} and it alone suffices, so neither of the first two is indispensable.

#### PA-D03 · A positive witness, universal coverage, and what the observer could have seen

**Standing:** open · **Depends on:** PA-D01, PA-B05

**Question.** What does an observation establish given where and when the observer was: one positive witness for an existential claim, coverage for a universal claim, or neither; and what does a visibility-limited observation exclude and leave possible?

**Sources.** Gen 9 queue: 12, 24; Child residual: G45

**Evidence and scope.**

- Outside the span a history covers, a universal window reading is vacuously true and an existential one is false; a completeness clause closes a window only over the occurrences it names. — *Evidence:* `throughout_vacuous_off_span` (Book III return, `Records/Constraint.lean`); `sometime_false_off_span` (Book III return, `Records/Constraint.lean`). *Source:* III. *Generality:* scoped (histories of the carrier).
- A declared relation with no fact leaves membership open; a list of known members leaves an unlisted pair open; only a completeness claim closes it, and it can contradict a positive fact. — *Evidence:* `absence_not_negative` (inquiry and organization library, `Cascade/Supply.lean`); `completeness_closes` (inquiry and organization library, `Cascade/Supply.lean`). *Source:* A2. *Generality:* general (for families of relations).
- Existential support needs one portion; universal support needs every named part and the remainder. — *Evidence:* Attachment review §B. *Source:* ATT. *Generality:* reported.

**Remaining obligation.** (a) An observation as a view with a declared field of regard: the set of coordinates, portions and times it could have distinguished. A negative reading excludes only what would have been distinguishable there. (b) The coverage needed to certify a universal claim as a statement about the union of fields of regard against the organization's portions, including the open remainder. (c) Witnessed, excluded and open as three statuses with a bracket between them, ported from an inherited domain-neutral construction. (d) What a projection or record lets one recover (legibility), starting from a case where a whole-level inference needs a warranted fine witness.

**Discriminator.** A negative observation over part of a whole. 'Some part is positive' stays open exactly because of the unobserved part; 'the observed part is negative' is determined. Enlarge the field of regard to the whole and close the remainder: both are determined. A treatment that returns 'no' for the first under the partial observation fails.

#### PA-D04 · Overlapping and partial reports: compatibility semantics

**Standing:** partial · **Depends on:** PA-D01

**Question.** When a source can issue the same report in several situations, different reports in one situation, or no report at all, how does a report constrain the case family under the source's policy, and what extra premises would make report labels a partition?

**Sources.** Whole-condition questions: P3c; Later Book Obligations: OM-01; Formal obligations: OM.1; Foundation Register §4: OM.1; Gen 9 coverage row (repealed): B1-R01; 34-parent reconciliation: E-G3-L, E-G3-fx; Child residual: G3-0121, G3-0227, G3-0463, G3-0584

**Evidence and scope.**

- Recording a report changes a log and never the family; admitting it under a reading restricts; one recorded utterance under two readings gives two families; a disputed pair is harmless recorded and empties the family when both are admitted. — *Evidence:* `record_fam` (inquiry and organization library, `Cascade/Supply.lean`); `admit_field_sub` (inquiry and organization library, `Cascade/Supply.lean`); `same_record_two_readings` (inquiry and organization library, `Cascade/Supply.lean`); `disputed_admitted` (inquiry and organization library, `Cascade/Supply.lean`). *Source:* A2. *Generality:* general (definitions and inclusions); separations for the two-readings and dispute statements.
- A report imposes nothing under a 'record' policy, the claim conditionally on denotation under a conditional policy, and denotation with the claim under a strict policy; two strict conflicting reports forbid co-reference. — *Evidence:* `admissibleA_record_inert` (inquiry and organization library, `Cascade/Reference/Consequences.lean`); `strictA_conflict_forbids_coref` (inquiry and organization library, `Cascade/Reference/Consequences.lean`). *Source:* A2. *Generality:* general (every atom supplier).
- Two clauses about one name share its witness; reports with disjoint names are satisfied separately; duplicate testimony is satisfied by one occurrence unless declared distinct. — *Evidence:* `sameName_forces_common` (Book III return, `Records/Constraint.lean`); `sat_append_of_disjoint` (Book III return, `Records/Constraint.lean`); `duplicate_testimony` (Book III return, `Records/Constraint.lean`); `distinct_needs_two` (Book III return, `Records/Constraint.lean`). *Source:* III. *Generality:* scoped (histories of the carrier).
- Observation outcomes may overlap unless a domain law excludes it; total coverage is a separate claim to prove. — *Evidence:* 01_FORMAL_OBLIGATIONS.md OM.1. *Source:* STAB. *Generality:* read (contract, not a theorem).

**Remaining obligation.** (a) State a report by its compatibility relation with cases; admission restricts to the compatible cases; the answer field is the question's values on the survivors. (b) Prove that report labels partition the family exactly when the relation is functional and total on it, and exhibit the failure of each premise. (c) A record whose address resolves to a set of positions rather than one; records as partial functions with 'undefined' kept apart from 'empty'. (d) A recording-error model (which positions may misreport) with its floor. (e) A function from records to what they establish under which missing evidence is representable. (f) Reports whose interpretation depends on the state of the account when they were made. (g) Derive the pairwise exclusion inference under disjointness alone. Show where shared occurrence names require intersecting constraints on common assignments before projecting to histories (`sat_append_of_disjoint`, `Switch.witness_scope` in the III record modules).

**Discriminator.** A source that issues report r in cases 1 and 2 and report r' in cases 2 and 3. Admitting r leaves {1,2}; the 'class of r' is not a block of a partition, and inferring 'not r' from r' is unsound. Next give r and r′ disjoint nonempty supports and leave a third case uncovered. Exclusion for that pair is sound, while the supports fail to cover the family.

#### PA-D05 · What a record says about time: the clause language beyond the frozen claim

**Standing:** open · **Depends on:** PA-F01, PA-C05

**Question.** Which assertions that field records make about when something happened or held are still outside the clause language, and what does each need?

**Sources.** Book III open mathematics: O9b, O9d, O9g; Book III crosswalk: BANK-0, BANK-1, BANK-2, BANK-3, BANK-4, BANK-5; 34-parent reconciliation: E-G3-fut; Child residual: FUT-42, U-3

**Evidence and scope.**

- Eight clause forms have a semantics on histories with one witness assignment per report; four occurrence-anchored forms were added conservatively **[PUBLICATION OMISSION: protected draw chronology.]**. — *Evidence:* `Sat` (Book III return, `Records/Constraint.lean`); `asat_base_iff` (Book III return, `Records/Anchored.lean`). *Source:* III. *Generality:* scoped (every history of the carrier).
- The claim that the eight forms express what case records say about time failed **[PUBLICATION OMISSION: protected per-draw outcome details.]**; the claim about point stamps, one clock and persistence failed **[PUBLICATION OMISSION: protected per-draw outcome details.]**. — *Evidence:* REG-16; REG-17. *Source:* III. *Generality:* empirical (discovery draws on an archived snapshot; development families).
- The revised claim (eight plus four forms, except real-valued aggregates, episodes and standing) has not been tried on fresh families. — *Evidence:* FRESH_DRAW/DRAW.md §'What the draw changed', item 3. *Source:* III. *Generality:* read (pending test: PA-F01).

**Remaining obligation.** Not part of the frozen claim and therefore open whatever the third draw shows: (a) a clause for a real-valued aggregate over an episode; (b) episodes with extent, reported as one thing; (c) standing beside admission time (observed, reported, established, stipulated, unknown); (d) entry sorts: what occurred, what must hold, what was specified; a specification or requirement entered as an occurrence is misread; state that such entries restrict no history; (e) a general search procedure for the witness assignment with a correctness proof (only a single-onset evaluator exists). The clock-up-to-shift item is PA-C05.

**Discriminator.** A measurement, a requirement and a specification about one quantity with incompatible values. Read as three occurrences they empty the family; read with sorts, the measurement restricts histories and the other two do not, and the disagreement is reported as a defect, not a contradiction.

#### PA-D06 · The times of a record, and locality

**Standing:** partial · **Depends on:** PA-C05

**Question.** Which times does a record carry (when the thing held, when it was observed, when the entry was admitted), and when is what an account asserted about the past independent of how the history continues?

**Sources.** Book III open mathematics: O9c, O9f, O9h; Child residual: G3-0403, G48

**Evidence and scope.**

- What is held grows with admission time and every field shrinks; what is held at a time does not depend on later admissions; a report whose clauses all speak about times strictly before a cut is satisfied by a history up to the cut exactly when it is satisfied by any continuation. — *Evidence:* `heldBy_mono` (Book III return, `Records/Constraint.lean`); `field_heldBy_antitone` (Book III return, `Records/Constraint.lean`); `heldBy_local` (Book III return, `Records/Constraint.lean`); `sat_local` (Book III return, `Records/Constraint.lean`). *Source:* III. *Generality:* scoped (histories of the carrier; reports without revision acts; the time-in-condition clause and the anchored forms are excluded from locality).
- A completeness claim over all time, and an entry admitted before its valid time, are not local. — *Evidence:* REG-09; REG-01. *Source:* III. *Generality:* separation.
- If a function of a time reads it only through comparisons with finitely many breakpoints, it is determined by a finite table of class representatives. — *Evidence:* `eval_at_rep` (Book III return, `Records/Partition.lean`); `finite_table` (Book III return, `Records/Partition.lean`). *Source:* III. *Generality:* general under the comparison premise (discrete time; 22 declarations carried verbatim from an inherited unit).

**Remaining obligation.** (a) A third time beside valid and admission time: the time of observation, with a separation from recording time. (b) Locality for the time-in-condition clause when its window ends at the cut, and for the anchored forms. (c) The inherited partition module and its certificate in a tree where its imports resolve. (d) The exact premise under which a record-time window splits as earlier view followed by window, stated beside the partition results. (e) Records written at attempt time, with question time, attempt cut and valid time kept distinct (two inherited units read only at the head of their accounts).

**Discriminator.** One entry with three different times: it held at t1, was observed at t2, was admitted at t3. Three as-of questions (what was warranted at t2.5 about t1; at t3.5 about t1; at t3.5 about t2) must have three statable answers. A two-time record cannot state the first.

#### PA-D07 · Sufficient records and summaries; growth

**Standing:** partial · **Depends on:** PA-D01, PA-C03

**Question.** What is the coarsest record that answers a stated class of questions (durations of a quantity; joint durations; answers after any finite sequence of changes), and how does what must be kept grow with the number of coordinates and the question?

**Sources.** Book III open mathematics: O6, O7; Gen 9 queue: 37; Gen 9 intake: D; Book III crosswalk: Q37a, Q37b, Q37c, Q37d; 34-parent reconciliation: D22; Child residual: G57, DEF-II.7-II.9-components

**Evidence and scope.**

- For two histories over one span, they spend the same time in every condition on a tracked quantity over every window exactly when the tracked values agree at every interior time that is a stamp of neither. — *Evidence:* `timeIn_iff_of_after_eq` (Book III return, `History/Log.lean`); `after_eq_of_timeIn_iff` (Book III return, `History/Log.lean`). *Source:* III. *Generality:* scoped (one span; the quantity kept on segments with a step law; the converse quantifies over every window).
- A query on k two-valued channels needs a summary of size 2^k with its own step law, whatever the number of channels; per-channel durations do not give the joint duration. — *Evidence:* `toggle_summary` (Book III return, `Procedures/Evaluator.lean`); `marginals_lose_joint` (Book III return, `Procedures/Evaluator.lean`). *Source:* III. *Generality:* general for independent two-valued channels; separation for the joint.
- Separate marginals give the joint exactly when the family is rectangular; exactness for a value alone and for a value with its origin are incomparable. — *Evidence:* `joint_eq_prod_iff` (Book III return, `Ports/PortG20.lean`); `prov_exact_not_whole` (Book III return, `Ports/PortG20.lean`). *Source:* III. *Generality:* general / separation (native port of an inherited unit).

**Remaining obligation.** (a) The statement that the timed value profile off stamps is the coarsest record sufficient for all duration questions about a quantity, in the sense of Book I's agreement classes: expected, not written. (b) Anything beyond independent two-valued channels; a lower bound for deciding the field of an unordered same-instant record. (c) The coarsest record that answers after every finite sequence of changes. (d) The minimal change-point list of a step function as the minimal record of a piecewise-constant reading. (e) A law coupling consecutive times puts every time in one component of the constraint structure: consequence for locality of evaluation. (f) One unexamined claim of the first draft's strength table.

**Discriminator.** Two histories with equal whole-span durations in every condition and different values on a sub-window. A summary that keeps only whole-span totals agrees on them; the sub-window question separates them. The coarsest sufficient record must distinguish them.

#### PA-D08 · Joining histories known in part: keys, hidden witnesses, transport

**Standing:** partial · **Depends on:** PA-C09

**Question.** When only a key of the present at a cut is kept, or only part of a history is exposed, when may a recorded continuation be joined to a reached prefix, and when is a question determined on the exposed part?

**Sources.** Book III open mathematics: O5, O13; 34-parent reconciliation: D06b, D16, G14c, G15b, G15c, G16a, C07, C09, M05, A-time; Child residual: 6.5-reuse, G15b-6 thermal junction, M05-10; Book III research summary: R6

**Evidence and scope.**

- For dynamics whose segments do not move the present and in which a formed present may wait, transport at a key holds exactly when equality of keys is a simulation on formed presents; 'equal keys admit the same logs' is necessary and not sufficient. — *Evidence:* `transportData_iff_keySim` (Book III return, `History/TransportCriterion.lean`); REG-14. *Source:* III. *Generality:* scoped (stated premises); the insufficiency is a separation.
- The two inherited joining criteria are Book I's middle exchange, for two choices of the right relation. — *Evidence:* `mixClosed_iff_middleExchange` (Book III return, `History/Keyed.lean`); `kMixClosed_iff_middleExchange` (Book III return, `History/Keyed.lean`). *Source:* III. *Generality:* general.
- Under segment fitting on the historical interval laws, transport at a key is equivalent to one-operation fitting. — *Evidence:* `transportData_iff_opFit_of_segFit` (Book III return, historical tree, `FitTransport.lean`). *Source:* III-H. *Generality:* scoped (historical interval laws under segment fitting; historical tree, not the inquiry and organization library).
- A recut keeps the visits and step list of a history and changes its piece count; exact decomposition at a time holds exactly at the start or a listed cut. — *Evidence:* `recut_same_visits` (Book III return, historical tree, `HistRecut.lean`); `exact_cut_iff_listed_cut` (Book III return, historical tree, `HistRecut.lean`). *Source:* III-H. *Generality:* scoped (carrier histories only; historical tree).

**Remaining obligation.** (a) Whether transport implies segment fitting (expected false). (b) A local criterion when the key is not kept along segments. (c) A criterion relative to reachable presents that is also necessary. (d) The bridge from the native models to the historical word and history types, so that the field statements are about the source's own histories. (e) A port of the continuation-sufficiency equivalence; the coarsest exact key for a chosen question (an inherited unit read only at the head of its account).

**Discriminator.** Three formed presents A, B, C with A and B sharing a key, and one operation taking A to A, B to C, C to C with C under a different key. Every log from A is a log from B, and the ending keys differ after one step: any criterion that keeps only logs accepts this join and must be rejected.

#### PA-D09 · Loss of warrant over time: staleness and re-observation

**Standing:** open · **Depends on:** PA-C08, PA-D02

**Question.** What can a dated record still settle after intervening opportunities for change that were not observed, and when do the laws and the record together justify observing again?

**Sources.** Gen 9 queue: 25

**Evidence and scope.**

- A staleness check is sound under two premises (closure of the event stream; a monotone record), each shown necessary; a reading is fresh under a bounded drift and the bound is needed. — *Evidence:* `staleCheck_sound` (Book III return, `Ports/Gen2Standing.lean`); `staleCheck_unsound_without_closure` (Book III return, `Ports/Gen2Standing.lean`); `staleCheck_unsound_without_monotone_record` (Book III return, `Ports/Gen2Standing.lean`); `fresh_of_bounded_drift` (Book III return, `Ports/Gen2Standing.lean`). *Source:* III. *Generality:* general under the stated premises (native restatement of an earlier generation's text); separations for the premises.
- A law gives nothing beyond its interval. — *Evidence:* `forecast_free_beyond_domain` (Book III return, `Time/Ladder.lean`). *Source:* III. *Generality:* general.

**Remaining obligation.** (a) The possibilistic half: the field of the present condition given a dated record and a set of lawful unobserved transitions; when it widens, holds or narrows. (b) The proposed entropy measure needs a probability model, whose probabilities require independent supply. (c) Comparison of candidate observations by what they separate among the histories the old record leaves together (this is PA-D02 applied at a later date).

**Discriminator.** A record 'intact at t0' and two unobserved events, each of which may or may not cause an irreversible breach. The field of 'intact now' is {yes, no} after one event and still {yes, no} after two; possibilistically nothing changed, while any probability model says the chance of breach rose. The two descriptions must not be conflated.

### Group E · Revision of inquiry

#### PA-E01 · Acts on an inquiry: their classes, and the sub-language in which a record only narrows

**Standing:** open · **Depends on:** PA-D04

**Question.** Which acts change an inquiry (admitting a report, supplying a meaning, adding a candidate, relaxing a policy, withdrawing, correcting, objecting, changing a law), which of them restrict, preserve or reopen the case family, and for which records is it true that more entries mean fewer cases?

**Sources.** Whole-condition questions: P5d, RX; Book III research summary: DEC, R1, ADV2; Book III open mathematics: O9e; Later Book Obligations: OM-02; Formal obligations: OM.2; Foundation Register §4: OM.2, CP-2, SI-6; Foundation Register §9: CP-2; Gen 9 intake: S; Child residual: FUT-78; Organizational dispositions: A8

**Evidence and scope.**

- Every act with a trace is exactly one of conservative, properly restricting or reopening, characterized by its effect on every old question; classes compose, but a reopening followed by a restriction can be conservative overall. — *Evidence:* `act_trichotomy` (inquiry and organization library, `Cascade/Supply.lean`); `field_trace` (inquiry and organization library, `Cascade/Supply.lean`). *Source:* A2. *Generality:* general.
- Restriction shrinks fields and a determined answer survives it or becomes 'no admissible case'; revision has no monotone contract; introducing a candidate is a union and can reopen a determined answer or recover from an empty family. — *Evidence:* `restrict_field_sub` (inquiry and organization library, `Cascade/Family.lean`); `restrict_determined` (inquiry and organization library, `Cascade/Family.lean`); `revise_not_monotone` (inquiry and organization library, `Cascade/Family.lean`); `introduce_field` (inquiry and organization library, `Cascade/Supply.lean`); `introduce_reopens` (inquiry and organization library, `Cascade/Supply.lean`). *Source:* A2. *Generality:* general; separations for the failures.
- Accepted observations are monotone; adding a candidate referent and retracting a source enlarge the admissible family; revision is not expressible as any conditioning. — *Evidence:* `accept_subset` (inquiry and organization library, `Inquiry/Revision.lean`); `addCandidate_superset` (inquiry and organization library, `Inquiry/Revision.lean`); `retractSource_superset` (inquiry and organization library, `Inquiry/Revision.lean`); `revision_not_conditioning` (inquiry and organization library, `Inquiry/Countermodels.lean`). *Source:* A2. *Generality:* general for the inclusions (reference inputs); separation for the last.
- In the ported standing model the restriction law holds on its stated edge-free fragment. One retraction suffices for an example in which the survivors of a union differ from the intersection. Classify effects on other policies separately. — *Evidence:* `S0_union` (Book III return, `Ports/Gen2Standing.lean`); `S_eq_S0_of_no_edges` (Book III return, `Ports/Gen2Standing.lean`); REG-12. *Source:* III. *Generality:* general (the homomorphism for the standing-free reading and its scope); separation (the failure, on a three-entry model).
- No law-withdrawal operation exists; appending definitional laws is conservative. — *Evidence:* Foundation Register v6 §4 CP-2 and §9. *Source:* STAB. *Generality:* reported.

**Remaining obligation.** Two languages require comparison. (i) records without revision acts, for which every result of the constraint recorder holds as stated; (ii) records with revision acts, for which admitting an entry can enlarge the admitted family. For (ii), define the object a record denotes (a family together with what else?) so that the Book I trichotomy classifies each act. Compare, on the same cases, at least these accounts: source-wide retraction (Book I); withdrawal of an identified premise on a premise record (Book I); the standing law with absorbing retraction and defeasible objection (earlier generation, ported); identity-bound ledgers with named withdrawal and correction (inherited units, read at statement level); 'latest entry wins'. Report where they agree and a case separating each pair. Law change and candidate addition are acts of the same inventory. Investigate which inquiry questions require a standing layer, which remain answerable by constraints alone and when a later entry changes a warranted answer about the same physical history. Report a criterion or counterexample, or specify what remains open.

**Discriminator.** A record whose last entry is a revision act that excludes nothing by its own content. If the admitted family after it is larger than before, the record is not a restriction; the classification must report 'reopening' and name which earlier entry's effect was removed.

#### PA-E02 · Withdrawal

**Standing:** open · **Depends on:** PA-E01, PA-E07

**Question.** When one identified assertion is withdrawn, what exactly is the target (an entry, a source, a premise), which conclusions lose their support, when is the same answer, a reopened field or restored consistency warranted, and what happens to a later inference that cited it?

**Sources.** Whole-condition questions: RW; Foundation Register §4: CP-1; Child residual: G42

**Evidence and scope.**

- No operation on families alone undoes an admission; on a premise record (a base family and the list of admitted premises) withdrawal is well defined, independent of admission order, and can only enlarge fields. — *Evidence:* `no_withdraw_on_families` (inquiry and organization library, `Cascade/Supply.lean`); `famOf_perm` (inquiry and organization library, `Cascade/Supply.lean`); `withdraw_field_sup` (inquiry and organization library, `Cascade/Supply.lean`). *Source:* A2. *Generality:* general (the premise-record statements, any situation type); separation (no undo operation exists, shown on two-valued situations).
- Source retraction is source-granular: it undoes a report acceptance only for a fresh source; per-report retraction is not provided. — *Evidence:* Foundation Register v6 §4 CP-1 (BI-61). *Source:* STAB. *Generality:* reported.
- Withdrawal can reopen a settled query, and preserves it when the withdrawn token is redundant. — *Evidence:* history/collection_v2/gen9/coverage_historical (B1-R03: withdraw_reopens, withdraw_redundant_preserves; repealed row, standing as recorded there). *Source:* G9. *Generality:* historical.
- Under the earlier generation's standing law a retraction is absorbing in record time; two records with the same survivor set can differ after union with a record that retracts an entry of one of them. — *Evidence:* `retract_absorbing` (Book III return, `Ports/Gen2Standing.lean`); REG-12. *Source:* III. *Generality:* general (retraction absorbing, any finite record); separation (non-congruence).
- A named withdrawal needs live occurrence identities bound to their values; survivor sets, completion sets and complete pre-answers do not suffice. — *Evidence:* CROSSWALK/CHILDREN.tsv, A-Gen G36 (read only at the head of its account; statements unread). *Source:* III. *Generality:* read (not examined at statement level).

**Remaining obligation.** (a) Fix the target type: an entry identity, not its content. On Book I's premise record a premise is identified by its content, so withdrawing one of two equal premises leaves the constraint in place; state what distinguishes two entries with equal content (PA-E07). (b) The three outcomes as theorems on the chosen object: same answer when the withdrawn entry was redundant for the question; a reopened field when it was the only separator; restored consistency when it was one side of a conflict. (c) Entry-specific withdrawal compared with Book I's source-wide retraction on one case. (d) The effect on a later inference that cited the withdrawn entry (PA-E07). (e) What was warranted when the entry stood must stay answerable (PA-E08).

**Discriminator.** Three variants of one record supporting an answer: the withdrawn entry is the sole support; there is a second, independent entry for the same occurrence; there is an apparent second entry that is a copy of the first. After withdrawal the field must reopen in the first, stay determined in the second, and in the third depend on whether withdrawing an entry withdraws its copies. An account that cannot tell the second from the third fails.

#### PA-E03 · Correction: what the act changes

**Standing:** open · **Depends on:** PA-E01, PA-E08

**Question.** When an entry is corrected, what did the correction change (the content of the observation, the policy connecting it to cases), and under what conditions does reinterpreting the entry preserve, widen, narrow or replace the previous answer field?

**Sources.** Whole-condition questions: RC; Child residual: G59, G08

**Evidence and scope.**

- Two entries about one valid time with different values leave no admissible case; a 'latest wins' reading depends on append order; the entries do not say which reading is in force. — *Evidence:* `conflicting_entries_empty` (Book III return, `Time/Ladder.lean`); `laterWins_reads_order` (Book III return, `Time/Ladder.lean`). *Source:* III. *Generality:* separation (two-entry model).
- In an inherited identity-bound ledger, the replacement generated by a named correction carries the target's valid time and the correction's record time, and what is live is not monotone in record time although the entry list is. — *Evidence:* CROSSWALK/CHILDREN.tsv, A-Gen G59 (read at statement level; not elaborated; later version not re-reviewed at source). *Source:* III. *Generality:* read.
- Supplying or changing a meaning can move a field outside the old field, so it is not a filter of a fixed family. — *Evidence:* `meaning_change_not_restriction` (inquiry and organization library, `Cascade/Supply.lean`). *Source:* A2. *Generality:* separation.

**Remaining obligation.** (a) A correction as a pair (target entry, replacement content) with an as-of semantics: before the correction the old content constrains; after it the new content constrains the same valid interval. (b) The four outcomes as a classification by the relation between the old and new compatible sets: preserved when equal on the live family; narrowed or widened by inclusion; replaced otherwise; with the Book I act class of each. (c) A correction is not a withdrawal followed by an independent new report: state what is lost if it is modelled that way (the link to the same observation occasion). (d) Order inside one record cut has a consumer in the inherited units; same-cut order is not modelled there. Targets other than content are PA-E04 and PA-E05.

**Discriminator.** An entry asserting a direct reading of condition P during an interval in which a different condition C already has independent support is corrected to 'a reading of an indicator of C'. After the correction no evidence of P may remain from this entry, the support for C is unchanged, and the answer about P as of before the correction stays recoverable.

#### PA-E04 · Correction of subject or of organization

**Standing:** open · **Depends on:** PA-E03, PA-A01, PA-B01

**Question.** What changes when a correction says the entry was about a different subject, or that the subject is organized differently from what the inquiry assumed?

**Sources.** Whole-condition questions: RC-subject; Register supplements: corr-organization

**Evidence and scope.**

- A report follows a description fixed by place and stays with a description anchored to a bearer; re-anchoring keeps exactly the constraints imposed; whether two descriptions denote one bearer is decided by evidence, not by the organization. — *Evidence:* REG-19. *Source:* A2. *Generality:* instance (worked reorganization example).
- A question that does not read the organization keeps its family and answer under every replacement organization. — *Evidence:* `semanticAnswer_withOrg` (inquiry and organization library, `Cascade/Reorganization.lean`). *Source:* A2. *Generality:* general.
- A relabelling, a removal and a switch on one whole are separated by membership and framedness, not by the completion. — *Evidence:* `three_edits` (Book III return, historical tree, `HistPresents.lean`); `side_needed` (Book III return, historical tree, `HistPresents.lean`). *Source:* III-H. *Generality:* scoped (historical tree, on the inherited move structure).

**Remaining obligation.** (a) Correction of subject as a change of the entry's referent: the entry's constraint moves from one candidate's cases to another's; the old subject's field reopens as far as this entry narrowed it. State it on the sum-over-organizations family. (b) Correction of organization as removal of some organization alternatives or replacement of the supplied organization: the whole-level question's meaning may change with it (PA-A02), so the as-of verdicts before and after may be answers to different questions; say which partition each uses (PA-E08). (c) Distinguish correcting the organization (it was always so) from reporting a reorganization (it became so): the second is PA-E09.

**Discriminator.** An entry attributed to candidate X is corrected to candidate Y, where X and Y are differently organized and the whole-level question has different interpretations on them. The field for X must return to what the other entries leave; the field for Y narrows; and the earlier determined answer about X must be recoverable as 'warranted then, on that attribution'.

#### PA-E05 · Correction of channel or of observation time

**Standing:** open · **Depends on:** PA-E03, PA-D06, PA-C05

**Question.** What changes when a correction says the observation was made through a different channel (it read something else than was recorded), or at a different time than was recorded?

**Sources.** Whole-condition questions: RC-channel, RC-time

**Evidence and scope.**

- The same recorded utterance under two readings gives two families. — *Evidence:* `same_record_two_readings` (inquiry and organization library, `Cascade/Supply.lean`). *Source:* A2. *Generality:* separation.
- Valid time lives inside a clause and admission time beside it; a dated clause moved in valid time constrains a different part of the history. — *Evidence:* `heldBy_local` (Book III return, `Records/Constraint.lean`). *Source:* III. *Generality:* scoped (reports without revision acts).
- A reading taken at the time of a report and at the time of evaluation agree without replacement and differ with one. — *Evidence:* REG-07. *Source:* III. *Generality:* instance.

**Remaining obligation.** (a) Correction of channel: the entry's compatibility relation is replaced by that of another view; evidence about the originally named coordinate from this entry vanishes unless a law links the two channels; state the law as supply. (b) Correction of observation time: the constraint moves along the history; anything inferred through a persistence law from the old time must be re-derived; with a third time coordinate (PA-D06) the correction changes observation time and leaves admission time alone. (c) A corrected clock (an offset applied to every entry of one source) as a single act on many entries (PA-C05).

**Discriminator.** A corrected timestamp against a later report that an intervention was performed. The first moves an old constraint and asserts no change in the subject; the second adds an occurrence and leaves old constraints where they were. On a question about the interval between the two times they must give different fields.

#### PA-E06 · Objection

**Standing:** open · **Depends on:** PA-E01, PA-E07

**Question.** What does an objection challenge (an entry's content, its source's reliability, the law linking a reading to a phenomenon, a channel's meaning), who raises it, what force does it have under each admissible policy, and can the inquiry hold an unresolved, an accepted and a defeated challenge as three different states?

**Sources.** Whole-condition questions: RO; 34-parent reconciliation: E-G2-II-b; Child residual: THM-II.1+COR-II.2'+PROP-II.8+PROP-II.9+CONSTR-II.1-4, FUT-66

**Evidence and scope.**

- A standing law in which an entry is superseded when retracted or when objected to by a live entry has exactly one solution on a well-founded objection relation; without well-foundedness it can have two solutions or none. — *Evidence:* `live_unique` (Book III return, `Ports/Gen2Standing.lean`); `live_law` (Book III return, `Ports/Gen2Standing.lean`); `even_cycle_two_solutions` (Book III return, `Ports/Gen2Standing.lean`); `odd_cycle_no_solution` (Book III return, `Ports/Gen2Standing.lean`). *Source:* III. *Generality:* general (any entry type, well-founded objection); separations for cycles.
- Under that law objection is not monotone in record time (an entry can stand, fall and stand again), and an entry that excludes nothing can empty the survivor set by reviving another. — *Evidence:* REG-12. *Source:* III. *Generality:* separation (three- and four-entry models).
- A disputed pair is harmless when only recorded and empties the family when both are admitted. — *Evidence:* `disputed_recorded` (inquiry and organization library, `Cascade/Supply.lean`); `disputed_admitted` (inquiry and organization library, `Cascade/Supply.lean`). *Source:* A2. *Generality:* general (definitional) / separation.

**Remaining obligation.** (a) Type the target of an objection and show that the four targets behave differently: content (a rival report); source reliability (a policy change for that source); a linking law (suspension of an inference, leaving the reading itself standing); a channel's meaning (the entry's compatibility relation becomes unknown). (b) Three policies on one case: record the dispute and change nothing; suspend the inference from the challenged entry; treat the objection as affirmative evidence of the contrary. State the field under each. (c) Reinstatement: an objection to the objector, and on which grounds the original evidence regains force; compare with the standing law's answer. (d) Adjudication of two contradictory retained statements needs an order on statements: a permutation-invariant selection rule either returns the contradiction or excludes a case some retained entry admits (inherited proposition, unported).

**Discriminator.** An inference from an indicator reading to a condition, with independent support for the reading. A second source disputes that the indicator monitors that condition. Under 'record' the field is unchanged; under 'suspend' it reopens while the reading stands; under 'affirmative contrary' it may be determined the other way or emptied. Then a third entry objects to the second source: the three policies must again give three statable fields.

#### PA-E07 · Dependence among entries: corroboration, copies, shared witnesses and downstream conclusions

**Standing:** open · **Depends on:** PA-E01

**Question.** How do the effects of withdrawal, correction and objection depend on whether other entries independently corroborate the target, merely copy it, share its witness, or were inferred from it?

**Sources.** Book III open mathematics: O16; Gen 9 coverage row (repealed): B1-R03; Child residual: N-rest.COV-B1-R03, G17

**Evidence and scope.**

- Two mentions of the same dated entry under two names are satisfied by one occurrence; declared distinct they need two. — *Evidence:* `duplicate_testimony` (Book III return, `Records/Constraint.lean`); `distinct_needs_two` (Book III return, `Records/Constraint.lean`). *Source:* III. *Generality:* scoped (histories of the carrier).
- On Book I's premise record, premises are identified by content: erasing one occurrence of a premise that was admitted twice leaves the family unchanged. — *Evidence:* `withdraw_field_sup` (inquiry and organization library, `Cascade/Supply.lean`) (statement uses list erasure of one occurrence). *Source:* A2. *Generality:* general (observation about the statement; no theorem names the consequence).
- A single-valued interface serves every point evidence of the listed parts exactly when the compatibility is difunctional; otherwise shared witnesses are needed. — *Evidence:* `serves_points_iff_difunctional` (inquiry and organization library, `Cascade/Assembly.lean`). *Source:* A2. *Generality:* general (listed families).
- No statement exists of what a withdrawal does to records that depended on the withdrawn one, in Book III or in the inherited 3.0.0 text. — *Evidence:* CROSSWALK/OPEN_MATHEMATICS.md O16. *Source:* III. *Generality:* read (open item).

**Remaining obligation.** (a) A dependence relation among entries with at least three kinds: same witness (one observation occasion), copy (content derived from another entry), inference (content derived from other entries plus a law). (b) For each revision act and each kind, the rule for what happens to the dependent entry, stated as alternatives where policies differ. (c) The cascade case: withdrawing an entry that others depended on. (d) Independence as a premise that must be supplied: two entries with equal content are independent only if the record says so.

**Discriminator.** Entry b was inferred from entry a and a law; entry c independently observes what b asserts. Withdraw a. An account must say whether b falls (it should, unless it has other support) and that c stands; the field for the question b and c both bear on stays determined because of c. Remove c and repeat: the field reopens.

#### PA-E08 · As-of answers: recoverability, and which partition each verdict uses

**Standing:** open · **Depends on:** PA-E01, PA-D06

**Question.** After a revision act, which answers remain recoverable as of a prior state of the inquiry, and when the question's meaning or the case family has changed, which partition does each as-of verdict refer to?

**Sources.** Whole-condition questions: P5e, R-asof; Child residual: G53, G06, G11, PROP-VII.8

**Evidence and scope.**

- What is held at an admission time does not depend on later admissions, and fields shrink as admission time grows. — *Evidence:* `heldBy_local` (Book III return, `Records/Constraint.lean`); `field_heldBy_antitone` (Book III return, `Records/Constraint.lean`). *Source:* III. *Generality:* scoped (reports without revision acts).
- A latest-only summary does not answer what an earlier record referred to; the dated pair does. — *Evidence:* REG-07. *Source:* III. *Generality:* instance.
- An archived reading resolved under a later law entry may settle differently; version coordinates are kept as a triple. — *Evidence:* `law_entry_resolves_archive` (Book III return, `Ports/Gen2Standing.lean`); `versionTriple_reuse` (Book III return, `Ports/Gen2Standing.lean`). *Source:* III. *Generality:* instance / reuse (native restatement).
- In an inherited unit, a latest-per-key reduction at a later cut followed by a slice differs from the earlier-cut lookup exactly when the key has entries on both sides of the earlier cut. — *Evidence:* CROSSWALK/CHILDREN.tsv, A-Gen G53 (statement level; not elaborated; fixtures changed after review). *Source:* III. *Generality:* read.

**Remaining obligation.** (a) Two as-of questions for one past interval: what was warranted when the entry arrived, and what is warranted now about that interval; both must be answerable from the retained object. (b) With revision acts, 'held as of τ' must be defined on the prefix of the record including its acts; show which summaries lose it (latest-per-key; survivor set only). (c) When the family or the meaning of the question changes between the two inquiry states, each verdict is relative to its own (family, question) pair; a statement of when the earlier verdict transports to the later pair (same question, later family a restriction of the earlier) and when it does not. (d) Which archived conclusions survive an expansion of the language (inherited open item).

**Discriminator.** A verdict determined at inquiry state 1; at state 2 an organization alternative is removed and the whole-level word is reinterpreted. The state-1 verdict must be reported as an answer to the state-1 question on the state-1 family, and must not be compared with the state-2 verdict as if both partitioned one family.

#### PA-E09 · A changed warrant against an actual intervention

**Standing:** open · **Depends on:** PA-E03, PA-C06, PA-A04

**Question.** How does the inquiry distinguish a change in what is warranted about the same physical interval (corrected evidence, a revised interpretation, a changed framing) from new evidence that the subject itself was changed (repair, replacement, reorganization, a change of condition)?

**Sources.** Whole-condition questions: R-warrant; 34-parent reconciliation: D05; N-rest child: FUT-bonsai

**Evidence and scope.**

- The same two claims at one valid time conflict and at two valid times do not. — *Evidence:* `conflicting_entries_empty` (Book III return, `Time/Ladder.lean`); `change_is_not_conflict` (Book III return, `Time/Ladder.lean`). *Source:* III. *Generality:* separation.
- Different changes can yield the same later observation; a replacement at one position is invisible to a description that omits the occupant. — *Evidence:* REG-06. *Source:* III. *Generality:* instance.
- A change of reading with the band held fixed implies a change of state; a change of banding can change the reading with no change of state. — *Evidence:* `state_change_of_reading_change` (Book III return, `Ports/Gen2Standing.lean`); `cover_reading_change_no_state_change` (Book III return, `Ports/Gen2Standing.lean`). *Source:* III. *Generality:* general / separation.
- A change in the subject differs from corrected evidence or a revised interpretation (planning direction, not a result). — *Evidence:* history/collection_v2/gen9/future_planning excerpt. *Source:* G9. *Generality:* read.

**Remaining obligation.** (a) Represent the two as different acts on different objects: a revision act changes the record's standing and leaves the set of histories' meaning alone; an intervention is an occurrence in the history, admitted by a report like any other. (b) A criterion, on the retained object, for when two descriptions of what happened are indistinguishable by every available question (and so the choice between them is supply). (c) Keep four explanations of a changed answer separately available: new evidence about the same interval; a corrected entry; a changed question or framing; an actual change of the subject.

**Discriminator.** Two inquiry states giving different answers to 'does condition P hold'. In one continuation the second state has a corrected valid time; in another it has a report of an intervention between the two times. Asked 'did P hold at the earlier time', the first continuation may change its answer and the second must not.

### Group F · Case testing and execution

#### PA-F01 · The frozen test of the anchored recorder (D3), with D1 and D2 as regressions

**Standing:** pending · **Depends on:** none

**Question.** Do the eight clause forms together with the four occurrence-anchored forms express what a case record says about time, except real-valued aggregates, episodes and standing?

**Sources.** Draw: D1, D2, D3; Book III open mathematics: O9a; Book III research summary: R2; 34-parent reconciliation: BANK-rest

**Evidence and scope.**

- **[PUBLICATION OMISSION: protected draw-outcome and exposure details.]**; the **[PUBLICATION OMISSION: protected exposure count.]** families are regressions. — *Evidence:* REG-16; REG-17. *Source:* III. *Generality:* empirical (development families).
- The eight original and four occurrence-anchored clause forms define the pending D3 candidate. *Source:* Book III, Records/Anchored.lean and discovery record D3. *Standing:* untested on fresh families.

**Remaining obligation.** The adequacy of the twelve clause forms on new case families remains untested. D3 is the pending test of that specific claim.

**Discriminator.** Any in-scope case containing a temporal assertion that none of the twelve forms states and that is not a real-valued aggregate, an episode or a standing: the claim fails and the case becomes a regression.

#### PA-F02 · A claim about organized wholes and its separate family draw

**Standing:** open · **Depends on:** PA-A02, PA-B01, PA-D01, PA-F01

**Question.** Can a whole-level condition in a field record be expressed with the same meaning and warranted answers that a reader obtains from the same evidence?

**Sources.** Whole-condition questions: H; Later Book Obligations: OC-04; Formal obligations: OC.3

**Evidence and scope.**

- The whole-level attribution claim has yet to be tested on new field families. *Source:* whole-condition study, H. *Standing:* open.
- Case-bank validation of Book I was recorded as not yet completed, with the returned cases synthetic. — *Evidence:* 01_FORMAL_OBLIGATIONS.md OC.3. *Source:* STAB. *Generality:* read.

**Remaining obligation.** Empirical adequacy across distinct families remains open. A conclusion conditional on an added premise has a different evidential basis from a conclusion warranted by the original record.

**Discriminator.** An in-scope record for which the format loses a meaningful distinction, cannot express its subject or temporal scope, settles an answer the record leaves open, or requires a substantive assumption to reproduce the reader’s answer. Revision and cross-organization comparison are possible sources of divergence.

#### PA-F03 · Execution, cost and interface obligations triggered by an executable construction

**Standing:** downstream · **Depends on:** none

**Question.** For an executable procedure or a new semantic class, which correctness and cost obligations arise?

**Sources.** Later Book Obligations: OC-01, OC-02, OC-03, RT-1, RT-2, RT-3, RT-4, RT-5, RT-6; Formal obligations: OC.1, OC.2, B3, CONS, S6; Foundation Register §4: CONS; Attachment review: E, Q5

**Evidence and scope.**

- Certified routes answer exactly on their classes and refuse elsewhere; coverage is not tractability. — *Evidence:* NATIVE/BOOK/BookI.md §20 and 'Scope and limits'. *Source:* A2. *Generality:* read.
- An exact executable existential-support procedure exists on a restricted fact language, with a sufficient-view theorem that fails for universal support and under exclusivity laws. — *Evidence:* Attachment review §E. *Source:* ATT. *Generality:* reported.

**Remaining obligation.** Conditional: these apply only to a proposed procedure or extension. Then: an independent denotational meaning and an end-to-end correctness theorem on a stated supported fragment; unsupported, exhausted, no-admissible and underdetermined kept distinguishable; total cost accounted, not only the solver phase; locality claims with a global-consistency guard; conservativity proved, not assumed, for added vocabulary. A reopening of Book I needs an exact failing example, a missing theorem or a proved obstruction.

**Discriminator.** A procedure that returns a definite answer on an input outside its proved fragment, or a local answer when a remote constraint makes the family empty.

#### PA-F04 · Unexamined source ranges that could contradict a claim in this register

**Standing:** open · **Depends on:** none

**Question.** Which parts of the supplied corpus have not been read at the level of their statements, so that a claim in this register cannot yet be said to agree with them?

**Sources.** Book III open mathematics: O12; 34-parent reconciliation: A-Gen, A-dyn, A-V3, N-rest, E-G5-b; Book III research summary: R3, R5, R7; Child residual: G03, G19, G21-WXJoint, G22, G38, M05-03, M05-04, M05-06, M02d-03, M07d-04, DirectionOperations-replay

**Evidence and scope.**

- Of the 34 parent rows, 22 are fully addressed, 12 partly, none untouched; of 822 child entries 550 were read in full, 101 at statement level, 160 skimmed, 11 not opened. — *Evidence:* CROSSWALK/RECONCILIATION_34.md. *Source:* III. *Generality:* read (the return's own count; its reader reports were not re-verified against the sources by the lead or in the source inventory).

**Remaining obligation.** Residual ranges, by parent: the Generalization returns (38 of 59 units at statement level, 9 only at the head of their accounts: 16, 28–33, 35, 36; unit 16's return is absent from the packet); the Dynamics sources (130 of 136 modules skimmed; they build); the 3.0.0 monolith Parts III–VII, XII, XIII; most of the Lean of two earlier-generation mode constructs and all four of their challenge reports; one file that fails to elaborate and is unrepaired; three smaller ports. The unexamined material on record times (28, 35), withdrawal (36) and the coarsest key (32) bears directly on PA-D06, PA-E02 and PA-D08.

**Discriminator.** Any unread unit whose statement, once read, contradicts a 'general' or 'scoped' entry of this register: the entry is downgraded and the row reopened.

### Group G · Downstream: questions that presuppose state and process, and matters outside Book III

#### PA-G01 · Exercised role and response (presuppose state and process)

**Standing:** downstream · **Depends on:** PA-B04, PA-C03

**Question.** What does an arrangement equip a participant to do, what contribution does it actually make under a load, a driving difference or an operating condition, and how does the whole respond to an action?

**Sources.** Gen 9 queue: 21, 6; Gen 9 coverage row (repealed): B2-R17

**Evidence and scope.**

- An equipped relation with a mode projects to the relation in effect, and what is equipped is not recoverable from the relation in effect. — *Evidence:* `route_question_factors` (Book III return, `State/Present.lean`); REG-06. *Source:* III. *Generality:* general (the factoring, any family of such presents); instance (the loss).
- Future response was rejected as the entry point into the candidate layer: it presupposes it. — *Evidence:* queue item 42 (19 November 2026). *Source:* G9. *Generality:* read.

**Remaining obligation.** These questions are asked after the candidate configurations, their admissibility and their histories are supplied on their own terms (PA-B04, PA-C03); a response law may then test an account. Using an exercised role to choose the configuration would be circular.

**Discriminator.** An installed participant that stays in place while its contribution changes: the organization is unchanged and the role question changes its answer; the difference must come from a configuration or history, not from the organization.

#### PA-G02 · Interaction: joint dynamics, balance and passage (Book IV)

**Standing:** downstream · **Depends on:** PA-B03

**Question.** What does Book IV need from Book III, and which items belong to Book IV outright?

**Sources.** Book III crosswalk: G2a; Child residual: C32-compat-sufficiency; N-rest child: B4-01..17

**Evidence and scope.**

- Seventeen needs of a Book IV outline were listed against the first-draft Book III; the outline is an experiment with no Lean built. — *Evidence:* CROSSWALK/CHILDREN.tsv, N-rest.B4-01 … B4-17, F-B4-outline. *Source:* III. *Generality:* read (downstream intent).

**Remaining obligation.** Further questions concern joint admissibility with an interface condition at every instant (PA-B03), a statement of a shared assignment borne by no single member, and a convention for a reconfiguration that takes time (PA-C03). Formation under a non-trivial balance and sufficiency of compatibility equations are Book IV's.

**Discriminator.** —

#### PA-G03 · Location, position and orientation

**Standing:** downstream · **Depends on:** none

**Question.** Where is a bearer in the actual subject, how does position differ from organizational containment, and what would a history have to preserve to warrant an orientation?

**Sources.** Later Book Obligations: OL-01; Formal obligations: OL; Foundation Register §4: QP-11.a, QP-11; Organizational open docket: 15; Organizational dispositions: OM-9; Gen 9 queue: 20, 5; Gen 9 intake: A, B, C; Gen 9 coverage row (repealed): B2-R15

**Evidence and scope.**

- Grouping, incidence, positions, routes and overlapping correspondences each answer part of 'where'; no metric or order structure is supplied. A positional table restricts nothing; positional meaning is supplied. — *Evidence:* DETACHED/OPEN_MATHEMATICS.md item 15; Foundation Register v6 §4 QP-11.a. *Source:* A2 / STAB. *Generality:* read / reported.

**Remaining obligation.** This enters the present account only where an observation's field of regard needs a place (PA-D03). The orientation items are Book II's and were not examined by the Book III return.

**Discriminator.** —

#### PA-G04 · Physical laws, confinement and causal applicability

**Standing:** downstream · **Depends on:** PA-C08

**Question.** Which histories does a physical law allow for a specified participant and quantity, how is a quantity confined in time, space and direction, and when is a cause relevant to a phenomenon?

**Sources.** Gen 9 queue: 23

**Evidence and scope.**

- Laws enter Books I–III as supplied restrictions of a family with the supplier's warrant; no physical law is established. — *Evidence:* NATIVE/BOOK/BookI.md 'Scope and limits'. *Source:* A2. *Generality:* read.

**Remaining obligation.** The historical queue places these issues in Book VI. The present account distinguishes law-based exclusion and evidence-based exclusion separately reported (PA-C08) so that these books can attach.

**Discriminator.** —

#### PA-G05 · Norms, consumers and the series endpoint

**Standing:** downstream · **Depends on:** none

**Question.** What normative significance does a supplied type or criterion carry, what do the consumer applications need to persist, and how is the inherited pinned text finally reconciled?

**Sources.** Gen 9 queue: C4

**Evidence and scope.**

- Nothing.

**Remaining obligation.** A criterion in PA-C02 is a mathematical test; whether meeting it is acceptable is a norm supplied elsewhere.

**Discriminator.** —

---

## Source coverage ledger

The ledger covers 602 source entries. Of these, 419 map to research rows and 183 have a separate destination or reason. IDs are qualified by source because several sources use the same short names. Source coverage describes what was examined. A mathematical standing describes what that evidence establishes.

### 2.1 Foundation Register §8, OPP-01 to OPP-14

*Source-level coverage:* Read in full in the source inventory (register text and JSON). Dispositions are the register's, on the stabilization baseline; each entry also shows what the disposition table of the inquiry and organization library recorded.

| ID | Entry | At source | Destination |
|---|---|---|---|
| OPP-01 | Co-reference and alternative referents inside Form | provided in part by the completion (stabilization); inquiry and organization library: unchanged; no native co-reference construct for presentations | PA-A01 |
| OPP-02 | Gated and correlated assembly | use not provided (stabilization); inquiry and organization library: advanced: correlated assembly through open interfaces | PA-B03 |
| OPP-03 | Form holders as Harel blobs | use not provided (stabilization); inquiry and organization library: unchanged; evidence against identification recorded | PA-B02 |
| OPP-04 | Form-native next-observation planner | use not provided (stabilization); inquiry and organization library: unchanged | PA-D02 |
| OPP-05 | Amortized multi-query reuse | use not provided (stabilization); inquiry and organization library: unchanged | Outside Book III: Book I execution (amortized multi-query reuse). Disposition unchanged. |
| OPP-06 | Self-checking summary horizon | condition of an available use (stabilization); inquiry and organization library: unchanged | Outside Book III: condition of an available Book I use (summary horizon). Disposition unchanged. |
| OPP-07 | Direct-path stages outside model P | condition of an available use (stabilization); inquiry and organization library: unchanged | Outside Book III: Book I cost model. Disposition unchanged. |
| OPP-08 | Count presentation checks and extremal construction in model P | condition of an available use (stabilization); inquiry and organization library: unchanged | Outside Book III: Book I cost model. Disposition unchanged. |
| OPP-09 | Equipment type interpretations and norms | supplied interpretation (condition of use) (stabilization); inquiry and organization library: unchanged | PA-A02 |
| OPP-10 | Forge: reclassification, reorganization, replacement of a bearer | use not provided (stabilization); inquiry and organization library: unchanged | PA-A04 |
| OPP-11 | Gated stand-in execution | use not provided (stabilization); inquiry and organization library: unchanged | PA-B03 |
| OPP-12 | Bounded general-route construction | use not provided (stabilization); inquiry and organization library: unchanged | Outside Book III: Book I execution budget. Disposition unchanged. |
| OPP-13 | Decide joint criteria/requirement questions beyond the extremal completions | provided by the completion (stabilization); inquiry and organization library: unchanged | Satisfied at source: provided by the limited completion (not reopened; no contrary evidence found). |
| OPP-14 | Local check outcomes for whole-answer reuse | use not provided (stabilization); inquiry and organization library: unchanged | Outside Book III: Book I reuse of local check outcomes. Disposition unchanged. |

### 2.2 Foundation Register §4, obligation dispositions (159)

*Source-level coverage:* Read at the level of the register's table and JSON dispositions; the full earlier-version texts were not read. Entries without a row are grouped.

| ID | Entry | Register disposition | Destination |
|---|---|---|---|
| QP-1 | QP-1 — Question representation. | delivered_in_part | PA-A03 |
| QP-3 | QP-3 — Descent from whole-level edges (sharpens O2.3). | not_provided | PA-B05 |
| QP-6 | QP-6 — Harel fidelity of supplied relations (sharpens O2.1). | condition_of_use | PA-B02 |
| QP-7 | QP-7 — Missing domain supply (amends OM.4). | delivered_in_part | PA-A02 |
| QP-8 | QP-8 — Correlated tracks and joint answers. | discharged | PA-B03 |
| QP-10 | QP-10 — State and time (sharpens OS, OT). | superseded | PA-C01 |
| QP-10.a | Present conditions are static condition-dependence, not state change | discharged | PA-C01 |
| QP-10.b | A supplied transition contract replaces "for all transitions" | not_provided | PA-C03 |
| QP-10.c | Future question class, horizon and history; adequacy of present abstractions for change | discarded | PA-C03 |
| QP-11 | QP-11 — Location, role, law. | superseded | PA-G03 |
| QP-11.a | Location: a positional table restricts nothing; positional meaning is supplied | condition_of_use | PA-G03 |
| QP-11.b | Role: participation, non-participation and non-denotation kept distinct | not_provided | PA-B05 |
| QP-11.c | Law: a gate is not a law fragment; laws restrict admissible worlds | condition_of_use | PA-C08 |
| QP-11.d | Interaction of organisation and present state (non-orthogonality) | delivered_in_part | PA-B01 |
| SR-9 | SR-9 — Future questions. | not_provided | PA-C03 |
| OP-8.c | Behavioural quotients preserving future answers | not_provided | PA-C03 |
| B4 | B4—Current representational boundary. | discharged | PA-B01 |
| O2.1 | O2.1—Faithful organizational interpretation. | condition_of_use | PA-B02 |
| O2.2 | O2.2—Candidate participation is qualification-relative, not actual existence. | not_provided | PA-B05 |
| O2.3 | O2.3—Blob edges versus constituent relations. | not_provided | PA-B05 |
| O2.4 | O2.4—Question-relative organizational sufficiency. | delivered_in_part | PA-B06 |
| O2.5 | O2.5—Uncertain organization. | delivered_in_part | PA-B01 |
| OM.1 | OM.1—Meaning of a supplied observation. | condition_of_use | PA-D04 |
| OM.2 | OM.2—Acceptance and revision. | discharged | PA-E01 |
| OM.3 | OM.3—Measurement selection must respect the full inquiry field. | not_provided | PA-D02 |
| OM.4 | OM.4—Finding genuinely missing *domain* supply. | condition_of_use | PA-A02 |
| CONS | CONSERVATIVITY (extensions of the foundation) | condition_of_use | PA-F03 |
| SUM-4 | Gated interiors: joint-world witnesses required (gated_support_not_feasible). | not_provided | PA-B03 |
| SI-5 | Organisation-level supply operation; joint organisation × connection uncertainty demonstra | not_provided | PA-B01 |
| SI-6 | Decisive supplies: directional criterion, nonempty conclusions, supply-vs-revision guard | condition_of_use | PA-E01 |
| SI-7 | Investigation loop: progress, fuel and soundness theorems | delivered_in_part | PA-D02 |
| SI-10 | Correlated structural alternatives: a compact representation beyond enumeration | not_provided | PA-B01 |
| SI-11 | Unknown nesting and membership: a compact representation | not_provided | PA-B01 |
| SI-13 | Relevance and next-supply choice under correlations | not_provided | PA-D02 |
| SI-15 | Gated stand-ins: executable path | not_provided | PA-B03 |
| SI-16 | Gluing stand-ins over shared ports with an independence premise | not_provided | PA-B03 |
| SI-22 | Families of whole inputs: alternatives that change which bearers or existence options exis | not_provided | PA-B01 |
| CP-1 | Per-report retraction | not_provided | PA-E02 |
| CP-2 | Law withdrawal operation | not_provided | PA-E01 |
| XW-2 | Bearer-scoped questions (placeholder description or bearer quantifier) | not_provided | PA-A01 |
| XW-5 | Token qualification and scenario modality: checked contracts for reifications | not_provided | PA-C03 |
| XW-6 | Partition characterisation on infinite admissible subtypes | not_provided | PA-D01 |
| FORM-8 | Co-reference and alternative referents inside one presentation | delivered_in_part | PA-A01 |
| FORM-10 | Gated or correlated pieces in assembly | not_provided | PA-B03 |
| FORM-12 | Existence, count, membership and identity questions in Form | delivered_in_part | PA-A01 |
| FORM-15 | Operations not yet available in Form | delivered_in_part | PA-A01 |
| FORM-16 | Classification layer over partial candidates | discharged | PA-A02 |
| FORM-18 | Forge: classification change vs reorganization vs replacement | not_provided | PA-A04 |

Without a row, grouped by destination and register disposition:

| IDs | Register disposition | Destination or reason |
|---|---|---|
| QP-2, QP-4, SR-2, SR-7, SR-10, OP-8.b, OP-9, B1, B2, R1, R2, R4, R5, R6, R7, R8, R10, R11, INT-1, INT-2, INT-3, INT-4, INT-5, CC-REV-1, CC-REV-2, CC-REV-3, CC-REV-4, CC-REV-5, ADM-1, ADM-2, PUB-8, PUB-9, PUB-3, PUB-5, PUB-10 | discharged | Outside Book III: Book I execution, cost or stewardship. |
| QP-5, SR-5, OP-5, OP-6.b, OP-7, B3, R3, PUB-7, PUB-1, PUB-6, ADM-3 | condition_of_use | Outside Book III: Book I execution, cost or stewardship. |
| QP-9, OP-4 | delivered_in_part | Outside Book III: Book I execution, cost or stewardship. |
| SR-1, SR-3, SR-4, SR-6, SR-8, SR-11, SR-12, OP-1.a, OP-1.b, OP-1.c, OP-1.d, OP-1.e, OP-1.f, OP-2, OP-3, OP-6.a, OP-6.c, OP-8.a, R9, SUM-1, SUM-2, SUM-3, CP-3, CP-5, R9-E, XW-1, XW-3, XW-4, XW-7, PUB-2, PUB-4 | not_provided | Outside Book III: Book I execution, cost or stewardship. |
| OP-1, OP-6, OP-8 | superseded | Outside Book III: Book I execution, cost or stewardship. |
| SI-1, SI-3, SI-12, SI-14, SI-17, SI-18, SI-19, SI-20, SI-21 | discharged | Outside Book III: Book I stand-ins and investigation loop. |
| SI-2, SI-4 | condition_of_use | Outside Book III: Book I stand-ins and investigation loop. |
| SI-8 | discarded | Outside Book III: Book I stand-ins and investigation loop. |
| SI-9 | not_provided | Outside Book III: Book I stand-ins and investigation loop. |
| CP-4 | discarded | Outside Book III: Book I execution, cost or stewardship. |
| FORM-1, FORM-2, FORM-3, FORM-4, FORM-5, FORM-6, FORM-7, FORM-11, FORM-13, FORM-14, FORM-17, FORM-19, FORM-20, FORM-21 | discharged | Outside Book III: Book I presentations. |
| FORM-9 | discarded | Outside Book III: Book I presentations. |

### 2.3 Foundation Register §7, use accounts

*Source-level coverage:* Read in full.

| ID | Entry | At source | Destination |
|---|---|---|---|
| FIT-II-REL | Supplying relation meanings for bounded route questions | use account | PA-B05 |
| FIT-II-HIER | Supplying hierarchy and interface structure | use account | PA-B01 |
| FIT-III-PRESENT | Present-condition dependence | use account | PA-C01 |
| FIT-III-FUTURE | Future behavior over a supplied transition relation | use account | PA-C03 |
| FIT-IV | World-restricting laws, definitional laws and observations | use account | PA-C08 |

### 2.4 Foundation Register §9, dispositions of paper arguments

*Source-level coverage:* Read in full.

| ID | Entry | At source | Destination |
|---|---|---|---|
| QP-10.c | Future question class, horizon and history; adequacy of present abstractions for change | paper disposition | PA-C03 |
| CP-2 | Law withdrawal operation (CV-18 'truncation inverse') | paper disposition | PA-E01 |
| CP-4 | No complete polynomial settlement checker is expected (propositional validity) | paper disposition | Outside Book III: complexity motivation removed at source. |
| CP-5 | Forward counterpart of `reaches` (CV-06) | paper disposition | Outside Book III: forward counterpart of a Book I atom, unbuilt. |
| XW-4 | Input-level bearer renaming theorem | paper disposition | Outside Book III: Book I renaming invariance. |
| FORM-9 | Least-length interface summaries | paper disposition | Outside Book III: Book I summaries. |
| X-3 | Pairwise-exclusion path questions are hard in general | paper disposition | Outside Book III: hardness remark removed at source. |
| X-4 | Least-length summaries make reuse checks complete | paper disposition | Outside Book III: as FORM-9. |
| SI-9/member-cap | Member-count cap threshold for route stand-ins ("known-present hidden members + ℓ − 1"; comment of Shape.Route.witness_small) | paper disposition | Outside Book III: Book I stand-in threshold, not retained. |
| INT-2/DEF-23 | ClassOK ⇒ ClassT | paper disposition | Satisfied at source: formalized in the assembly. |

### 2.5 Later Book Obligations (21 November 2026)

*Source-level coverage:* Read in full. The six reopening triggers are unnumbered in the source; RT-1 to RT-6 number them in source order for this ledger only.

| ID | Entry | Destination |
|---|---|---|
| I-01 | Merge the retained ADD layer into the maintained Book I source | Outside Book III: Book I source stewardship. Historical; inquiry modules are present in the inquiry and organization library (this run did not verify that they are the merge I-01 asked for). |
| I-02 | Keep an honest proof-status and source-status boundary | Outside Book III as a research row: a standing practice. This register applies it (generality and baseline on every 'established' entry). |
| O2-01 | Specify the organizational carrier and its interpretations | PA-B02 |
| O2-02 | Establish qualified organizational participation | PA-B05 |
| O2-03 | Determine the warranted reach of whole-level edges | PA-B05 |
| O2-04 | Develop organizational views sufficient for qualified inquiry | PA-B06 |
| O2-05 | Test uncertain organization itself | PA-B01 |
| OS-01 | Supply state as an independent mathematical subject | PA-B04 |
| OS-02 | Supply temporal and conditional qualification | PA-C04 |
| OL-01 | Supply location and positional relationships | PA-G03 |
| OP-01 | Establish substantive domain laws without hiding physical claims | PA-C08 |
| OP-02 | Establish causal or diagnostic applicability explicitly | PA-B06 |
| OM-01 | Supply an observation catalogue with actual meanings | PA-D04 |
| OM-02 | Prove responsible acceptance and revision policies | PA-E01 |
| OM-03 | Develop question-relative discrimination beyond polar answers | PA-D02 |
| OM-04 | Identify missing domain information when appropriate | PA-A02 |
| OC-01 | Prove sound execution for new semantic classes | PA-F03 |
| OC-02 | Account for total computational cost | PA-F03 |
| OC-03 | Preserve accurate locality and global consistency | PA-F03 |
| OC-04 | Exercise the actual Gen 9 case bank when available | PA-F02 |
| RT-1 | Reopening trigger: a required question not expressible or translatable without loss | PA-F03 |
| RT-2 | Reopening trigger: necessary candidate referents not representable by the closed option table | PA-F03 |
| RT-3 | Reopening trigger: organization must vary and no encoding into the fixed input exists at usable cost | PA-F03 |
| RT-4 | Reopening trigger: a locality method cannot preserve answers under required correlations | PA-F03 |
| RT-5 | Reopening trigger: a new inferential class has no adequate executable algorithm | PA-F03 |
| RT-6 | Reopening trigger: a source-fidelity counterexample on nesting or the orthogonal product | PA-F03 |
| H-II | Section VIII on organization | Historical. The Book II work covers this subject. |

### 2.6 Formal obligations (01_FORMAL_OBLIGATIONS.md)

*Source-level coverage:* Read in full. S0 and S6 name its unnumbered opening and closing sections.

| ID | Entry | Destination |
|---|---|---|
| S0 | Section 0: what the existing machinery means; certainty relative to supplied meaning and evidence | PA-D01 |
| B1 | Single active source and import integrity | Outside Book III: Book I stewardship; discharged at source (register B1). |
| B2 | Definition and axiom transparency | Outside Book III: Book I stewardship; discharged at source (register B2). |
| B3 | Honest computational bound | PA-F03 |
| B4 | Current representational boundary | PA-B01 |
| O2.1 | Faithful organizational interpretation | PA-B02 |
| O2.2 | Candidate participation is qualification-relative, not actual existence | PA-B05 |
| O2.3 | Blob edges versus constituent relations | PA-B05 |
| O2.4 | Question-relative organizational sufficiency | PA-B06 |
| O2.5 | Uncertain organization | PA-B01 |
| OS | State | PA-B04 |
| OT | Time and conditional observation | PA-C03 |
| OL | Location | PA-G03 |
| OP | Law-governed consequences | PA-C08 |
| CONS | Conservativity (all later books) | PA-F03 |
| OM.1 | Meaning of a supplied observation | PA-D04 |
| OM.2 | Acceptance and revision | PA-E01 |
| OM.3 | Measurement selection must respect the full inquiry field | PA-D02 |
| OM.4 | Finding genuinely missing domain supply | PA-A02 |
| OC.1 | End-to-end correctness | PA-F03 |
| OC.2 | Scaling and realistic examples | PA-F03 |
| OC.3 | Case-bank validation | PA-F02 |
| S6 | Section 6: when to reopen Book I | PA-F03 |

### 2.7 Bearer–blob study (25 November 2026)

*Source-level coverage:* Questions read in full. Results of the bearer–blob study have not been independently established here.

| ID | Entry | Destination |
|---|---|---|
| A | Investigation A: bearer–blob ontology and OPP-03 | PA-B02 |
| B | Investigation B: co-reference, identity continuity, OPP-01 and OPP-10 | PA-A04 |
| C | Investigation C: investigation and executability, OPP-04 | PA-D02 |
| D | Investigation D: architectural dependencies, OPP-02 and OPP-11 | PA-B03 |
| E | Investigation E: whole OPP inventory and operation organization | Outside Book III: Book I inventory and naming. The fourteen OPP dispositions are reproduced in §2.1 of this ledger; the bearer–blob study’s results are unverified here. |

### 2.8 Book II attachment investigation (review of 28 November 2026)

*Source-level coverage:* Review read in full. The reviewed return and its Lean are not in the packet.

| ID | Entry | Destination |
|---|---|---|
| A | Finding A: exposure and old-answer preservation | PA-B02 |
| B | Finding B: open support splits, with the unnamed remainder | PA-B05 |
| C | Finding C: an undeclared interior is not an atomic interior | PA-B05 |
| D | Finding D: one run across two regions | PA-B05 |
| E | Finding E: exact executable support procedure | PA-F03 |
| RIVAL | The rival encoding by holder-level remainder attributes | PA-B05 |
| SPLIT | Not yet confronted: refinement of a supporting portion itself | PA-B05 |
| Q1 | Remaining question 1: semantic target of an attachment | PA-A02 |
| Q2 | Remaining question 2: stable support through refinement | PA-B05 |
| Q3 | Remaining question 3: Harel / Book II bridge | PA-B02 |
| Q4 | Remaining question 4: cross-cutting parthood and identified interfaces | PA-B03 |
| Q5 | Remaining question 5: executable richer languages | PA-F03 |
| C-i | Discriminating case (i): the same evidence through several exposures, including splitting of a site | PA-B05 |
| C-ii | Discriminating case (ii): two features said to be at the same unknown site | PA-B05 |
| C-iii | Discriminating case (iii): one participant shared by two described wholes | PA-B03 |
| C-iv | Discriminating case (iv): perspectives with correlated possibilities | PA-B02 |
| C-v | Discriminating case (v): absence of a part versus non-reference to a part | PA-A03 |

### 2.9 Books I–II inquiry and organization library, open docket

*Source-level coverage:* Read in full.

| ID | Entry | Destination |
|---|---|---|
| 1 | Parametric procedures over atom suppliers | Outside Book III: Book I execution (parametric procedures). |
| 2 | Structural relations varying within a family | PA-B01 |
| 3 | Polynomial classes beyond polarity | Outside Book III: Book I decision classes. |
| 3a | Converse preservation theorem for the general language | Outside Book III: Book I language theory. |
| 3b | A common source for the two-search principle and extremal decision | Outside Book III: Book I language theory. |
| 4 | The bottom half of the sandwich as a homomorphism | Outside Book III: Book I presentations. |
| 5 | Joint claims with portion quantifiers | PA-B05 |
| 6 | Executable summaries for open interface holders | PA-B03 |
| 7 | Beyond sealed cuts | PA-B03 |
| 8 | Acyclic join schemes | PA-B03 |
| 9a | A fast exact table-based organization check | Outside Book III: Book I execution cost. |
| 9 | Instrumented costs | Outside Book III: Book I cost instrumentation. |
| 10 | Route agreement versus the two identifications | PA-B02 |
| 11 | A characterization of route-conservative splits | PA-B02 |
| 12 | A general criterion for indispensable perspectives | PA-B06 |
| 13 | One isomorphism for cells over listed bearers | Outside Book III: Book II internal (one isomorphism for cells). |
| 14 | A rival with attribute vocabulary | PA-B02 |
| 15a | Product meaning for every classification with one perspective per bearer | Outside Book III: Book II product meaning. |
| 15b | The difference between listed and general cells, as an equation | Outside Book III: Book II cells. |
| 15 | 'Where' | PA-G03 |
| 16 | State, time and identity over time | PA-A04 |

### 2.10 Books I–II inquiry and organization library, historical dispositions

*Source-level coverage:* Read in full (DISPOSITIONS.md). These are the first draft's registers as disposed by the assembly.

| ID | Entry | Destination |
|---|---|---|
| OM-1 | open-interface gluing | PA-B03 |
| OM-2 | rival translation | PA-B02 |
| OM-3 | one recurring law | No row: satisfied natively in the inquiry and organization library. |
| OM-4 | shared witnesses | PA-B03 |
| OM-5 | acyclic schemes | PA-B03 |
| OM-6 | cell generator | No row: native, sharpened; residue is docket 13 in the inquiry and organization library. |
| OM-7 | laws | PA-C08 |
| OM-8 | joint language | PA-B05 |
| OM-9 | 'where' | PA-G03 |
| OM-10 | costs | No row: native (modelled); residue is docket 9 in the inquiry and organization library. |
| OM-11 | composition of lifts | No row: satisfied natively in the inquiry and organization library. |
| OM-12 | reversal | No row: satisfied natively in the inquiry and organization library. |
| OM-13 | general coarsening | No row: satisfied natively in the inquiry and organization library. |
| OM-14 | completion identity | PA-B02 |
| OM-15 | two perspectives | PA-B06 |
| A1 | zoom converse | No row: native in the inquiry and organization library. |
| A2 | back condition | No row: native in the inquiry and organization library. |
| A3 | region-cover reachability | No row: native in the inquiry and organization library. |
| A4 | interface field locality | No row: native in the inquiry and organization library. |
| A5 | difunctional characterization | No row: native in the inquiry and organization library. |
| A6 | certified interface route | No row: native in the inquiry and organization library. |
| A7 | trace laws | No row: native in the inquiry and organization library. |
| A8 | admission, exposure, shadow, withdrawal | PA-E01 |
| A9 | three sufficiencies | No row: native in the inquiry and organization library. |
| A10 | lifecycle | No row: native in part; lifecycle flag dropped in the inquiry and organization library. |
| A11 | guard reuse | No row: dropped (experimental) in the inquiry and organization library. |
| A12 | small-witness bound | No row: dropped (experimental) in the inquiry and organization library. |
| A13 | symbolic profiles | No row: dropped (experimental) in the inquiry and organization library. |
| A14 | signature sufficiency, compiler, search | No row: dropped; partly superseded by question-relative agreement in the inquiry and organization library. |
| A15 | typed templates | No row: dropped (experimental) in the inquiry and organization library. |
| A16 | region-free counting | No row: superseded in the inquiry and organization library. |
| O2.1 | faithful organizational interpretation | PA-B02 |
| O2.2 | participation is qualification-relative | PA-B05 |
| O2.3 | blob edges vs constituent relations | PA-B05 |
| O2.4 | question-relative sufficiency | PA-B06 |
| O2.5 | uncertain organization | PA-B01 |
| OPP-01 | historical problem register row | PA-A01 |
| OPP-02 | historical problem register row | PA-B03 |
| OPP-03 | historical problem register row | PA-B02 |
| OPP-04 | historical problem register row | No row: unchanged by the assembly; see FR-OPP-04 in the inquiry and organization library. |
| OPP-05 | historical problem register row | No row: unchanged; see FR-OPP-05 in the inquiry and organization library. |
| OPP-06 | historical problem register row | No row: unchanged; see FR-OPP-06 in the inquiry and organization library. |
| OPP-07 | historical problem register row | No row: unchanged; see FR-OPP-07 in the inquiry and organization library. |
| OPP-08 | historical problem register row | No row: unchanged; see FR-OPP-08 in the inquiry and organization library. |
| OPP-09 | historical problem register row | No row: unchanged; see FR-OPP-09 in the inquiry and organization library. |
| OPP-10 | historical problem register row | PA-A04 |
| OPP-11 | historical problem register row | No row: unchanged; see FR-OPP-11 in the inquiry and organization library. |
| OPP-12 | historical problem register row | No row: unchanged; see FR-OPP-12 in the inquiry and organization library. |
| OPP-13 | historical problem register row | No row: unchanged; see FR-OPP-13 in the inquiry and organization library. |
| OPP-14 | historical problem register row | No row: unchanged; see FR-OPP-14 in the inquiry and organization library. |
| N-1 | completion identity not interface-stable | No row: native in the inquiry and organization library. |
| N-2 | executable routes not parametric | No row: narrowed; residue is docket 1 in the inquiry and organization library. |
| N-3 | module splits change elaborated statements | No row: verification lesson in the inquiry and organization library. |
| N-4 | shared witnesses are a property of reuse | No row: native in the inquiry and organization library. |
| N-5 | sections sufficient, not necessary | PA-B02 |
| N-6 | route locality needs outside connectivity | No row: native (theorem) in the inquiry and organization library. |

### 2.11 Book III open mathematics, O1 to O16

*Source-level coverage:* Read in full. O1 and O9 are split into their lettered parts; O9(b) is split in two because its clock item has a different home.

| ID | Entry | Destination |
|---|---|---|
| O1a | What a present is: what its description retains | PA-B04 |
| O1b | What a present is: a state-lifting law for derived states | PA-B04 |
| O1c | What a present is: whether four-value inferences survive the members/entry/order structure | PA-B04 |
| O1d | What a present is: modes with more than two values, or not on a link | PA-C01 |
| O2 | The same bearer, later | PA-A04 |
| O3 | Histories and the assembly's fitting contracts | PA-C08 |
| O4 | Finite threshold menus | PA-C02 |
| O5 | Transport at a key | PA-D08 |
| O6 | Growth | PA-D07 |
| O7 | The coarsest sufficient record for durations | PA-D07 |
| O8 | Occurrences sharing an instant | PA-C03 |
| O9a | Records as constraints: the revised claim on fresh families | PA-F01 |
| O9b | Records as constraints: real-valued aggregate over an episode; episodes with extent; standing | PA-D05 |
| O9b-clock | Records as constraints: a clock known up to a shift | PA-C05 |
| O9c | Records as constraints: locality for the time-in-condition clause and the anchored forms | PA-D06 |
| O9d | Records as constraints: a general search procedure for the witness assignment | PA-D05 |
| O9e | Records as constraints: a recorder with correction and retraction entries | PA-E01 |
| O9f | Records as constraints: a third time, the time of observation | PA-D06 |
| O9g | Records as constraints: entry sorts | PA-D05 |
| O9h | Records as constraints: the inherited partition module and its certificate | PA-D06 |
| O10 | Behaviour indexed by a condition, not by a clock | PA-C04 |
| O11 | Monotonicity between event-triggered samples | PA-C02 |
| O12 | Unexamined ranges | PA-F04 |
| O13 | Hidden witnesses | PA-D08 |
| O14 | A parameter carried between configurations | PA-C04 |
| O15 | Joint dynamics with a connector | PA-B03 |
| O16 | Withdrawal of a record others depend on | PA-E07 |

### 2.12 The 34 parent rows

*Source-level coverage:* Reconciliation read in full. Examination and outcome are the return's; the reader reports behind them were not re-verified by the return's lead or in the source inventory.

| ID | Entry | At source | Destination |
|---|---|---|---|
| D02e | §2.2, §2.5 — remains: nothing | fully; conditional_repair | PA-B03 |
| D03 | §3 A present recorded in part — remains: the thermal item of draft 3.2, read at statement level and not elaborated | partially; conditional_repair | PA-D01 |
| D04 | §4 Passage through one present — remains: nothing | fully; conditional_repair | PA-C03 |
| D05 | §5 Typed edits — remains: draft 5.4 (thermal) and B3_bRun_comp, not elaborated | partially; conditional_repair | PA-E09 |
| D06b | §6.5 and rest of §6 — remains: a native port of contSufficient_iff_anchoredLifting; G56 passive_5_to_3 only located | partially; reuse_by_instantiation | PA-D08 |
| D11f | §11 table rows 4-7 — remains: nothing | fully; faithful_proof | PA-C03 |
| D16 | §16 Schedules, words, realizations — remains: a duration-valued version of the Plan counter-model; the bridge from the native G41 model to the historical word and history types | fully; conditional_repair | PA-D08 |
| D17b | §17.2-17.4, 17.6 — remains: nothing in the locus; G46's adverse point against 17.3(d) is recorded, not resolved | fully; faithful_proof | PA-B03 |
| D22 | §22 Projections, marginals, the same witness — remains: claim C6 (row 2 against row 3 of the strength table; draft 15.4, 17.4) | partially; conditional_repair | PA-D07 |
| G14c | G 14c — remains: the step from an arbitrary event-free Hist to one carrier | fully; conditional_repair | PA-D08 |
| G15b | G 15b — remains: the thermal schedule bridge to Book III Hist; the A2 singleton at the thermal junction | fully; conditional_repair | PA-D08 |
| G15c | G 15c — remains: the bearing model is reduced; no bridge to the source's junction witnesses | fully; faithful_proof | PA-D08 |
| G16a | G 16a — remains: label and side constancy is source-proved and only modelled here | fully; refutation_by_example | PA-D08 |
| C06 | a reading at the shared instant (worked-model case 6) — remains: nothing | fully; faithful_proof | PA-C03 |
| C07 | middles 1,2,3 with keys A,A,B — remains: nothing | fully; faithful_proof | PA-D08 |
| C09 | G41 durations 3/2 and 5/3 — remains: the bridge from the native drive-profile model to the historical types | fully; faithful_proof | PA-D08 |
| C10 | G37 connector off by t(1−t) — remains: nothing | fully; faithful_proof | PA-B03 |
| M02d | MathTest02.lean — remains: the mpmath scripts were not rerun; the positive-duration key and the capped P/Q pair are derived nowhere | partially; source_replayed | PA-C02 |
| M07d | MathTest07.lean, mt07_stack.py, reviews — remains: S1, S2 and S3's continuity table have no Lean; two further scripts hash-matched, not read in full | partially; source_replayed | PA-C03 |
| M05 | mathtest_imports (SecondDraftFull.lean, MathTest05.lean) — remains: nothing in the locus | fully; source_replayed | PA-D08 |
| E-G2-II-b | Gen2 Book II: POST II.3 standing law, THM II.3-II.6, components — remains: II.6 is a rule about the component index and was not turned into a theorem about survivor sets | fully; refutation_by_example | PA-E06 |
| E-G2-VII-e | Gen2 Book VII: DEF VII.1-5, THM VII.2, VII.4, VII.5, VII.5a, COR VII.5b, PROP VII.8, CONSTR VII.1, rung 2b (severity) — remains: "exactly four generators" has no proof and no counterexample | fully; conditional_repair | PA-C04 |
| E-G3-fut | Gen3 futures, agenda, frontier draft (other entries) — remains: 10 open conjectures (FUT-42, 43, 46, 66, 68, 78, 83b, 86, 91, U-3); no Gen2 label was checked against the Elements body | fully; see_children | PA-D05 |
| E-G3-L | Gen3 ledger, 48 entries G3-0115 … G3-0525 — remains: 9 open obligations; six port candidates listed and not ported; the inherited count of 48 stays unexplained | fully; see_children | PA-D04 |
| E-G3-fx | Gen3 fixtures FX16 regime, U9C7 fidelity — remains: nothing | fully; faithful_proof | PA-D04 |
| E-G5-b | candidate/DirectionOperations.lean; terminal and frozen accounts; evidence tarball — remains: the frozen tree is absent from the packet; DirectionOperations.lean fails at 172:2 and is unrepaired | partially; source_replayed | PA-F04 |
| E-G8-b | `portMode`, `flowMode`, jointly admissible presents, the girder reconstruction; C29-C31 return archives — remains: most of the C29 and C30 Lean; all four challenge reports; C32 cannot be elaborated (CascadeC24 is not in the packet) | partially; see_children | PA-B04 |
| E-C3-X | Part X propagation; KeyLevels, ValueInUse, RefusedEvent — remains: Part X lines 40600-42800 and Part XI have no consumer | fully; reuse_by_instantiation | PA-C08 |
| A-time | ASIMath Trace, Realization, FeedbackRun, TimedInput/* — remains: whether TransportData implies SegFit | fully; source_replayed | PA-D08 |
| A-dyn | Dynamics01-11, 15, 18 (other than transitive imports of the replay targets) — remains: 130 of 136 modules skimmed only (they build) | partially; source_replayed | PA-F04 |
| A-Gen | Generalization returns 01-60 other than 47 (incl. G09, G20, G34, G37, G41, G43, G54, G55, G56) — remains: 38 of 59 units read at statement level and 9 at the account head; G03, G06, G08, G11 not replayed; G16 return absent; G17, G19, G22 and others not elaborated | partially; see_children | PA-F04 |
| A-V3 | source/Cascade_V3Migration/Cascade.lean (the v3 monolith) — remains: monolith Parts III-VII, XII, XIII beyond the structural scan | partially; see_children | PA-F04 |
| N-rest | 2March09 evaluations E1/E2; Book IV outline and reuse map; coverage rows; future planning; governing excerpts; lean_book_III_entry/III.lean; asi_inherited sourcebook and coverage disposition; DIRECTORY, MANIFEST — remains: E1 case 1.2 (a parameter carried across test configurations) has no Book III result; coverage triggers B1-R03 and B2-R24; intake entry Q; the ASI sourcebook skimmed | partially; see_children | PA-F04 |
| BANK-rest | **[PUBLICATION OMISSION: protected case-bank inventory and exposure counts.]** — remains: the revised recorder claim is unchallenged | fully; empirical_check | PA-F01 |

### 2.13 All 67 open-obligation child entries

Of these 67, 65 have a parent in the 34-row list. The two others are `Q38/Q38-reading` and `Q40/Q40-reading`. All 67 are included here once.

*Source-level coverage:* Read at the level of each entry's claim and residual in CHILDREN.tsv.

| ID | Entry | At source | Destination |
|---|---|---|---|
| G03 | A-Gen: checked replay in the Generalization19 tree outstanding; no Book III time/history content (domain: encoded organization checker; marginal to §9) | open obligation | PA-F04 |
| G06 | A-Gen: checked replay outstanding; Book III: AD2 is a record-time staleness control for §7.3, no formal link made | open obligation | PA-E08 |
| G08 | A-Gen: checked replay outstanding; no general window partition theorem in source (kernel-checked on two scenarios); stated limits: same-cut order not modelled, notice-wit… | open obligation | PA-E03 |
| G11 | A-Gen: checked replay outstanding; `hL` not discharged for `refL`; discriminator is bookkeeping only (standings agree, `O9A2_standings`); view folds in log order (unsorte… | open obligation | PA-E08 |
| G15b-6 thermal junction | G15b: native port of Dynamics10 schedule bridge and thermal model to Book III `Hist` not done; `A2 = {pC₂ 2}` not proved in G09/G12 (attributed to G15, not examined here)… | open obligation | PA-D08 |
| G17 | A-Gen: Checked replay of G17 not attempted. Domain: encoded incremental checker over an attributed record; bears on Book III only through record identity (duplicate ids) … | open obligation | PA-E07 |
| G19 | A-Gen: Checked replay not attempted. The other ~50 files of the issued tree not opened. reviewed_version/probes not opened. | open obligation | PA-F04 |
| G21-WXJoint | A-Gen: Domain: thermal/dew window verdicts; no time or history content. Within-EXT independence is the source's stipulation. Frozen v1/v2 not opened. | open obligation | PA-F04 |
| G22 | A-Gen: Checked replay not attempted. Control/held statements not read individually. reviewed_version, probes not opened. | open obligation | PA-F04 |
| G38 | A-Gen: Replay in its own tree; relevance to Book III is the recorder only (a claimed record bound to the replay inputs). No time/history content to port. | open obligation | PA-F04 |
| G39 | A-Gen: One-junction result (a present recorded in part); candidate for Book III state chapter: `resid_eq`/`resid_err` as "aggregate minus disclosed others" with the cover… | open obligation | PA-B05 |
| G40 | A-Gen: Port candidate for Book III time/sides: strict-interior reading equals comparison with the PRE-edit side value (`strict_iff_pre_edit`, `side_control`). Input to G4… | open obligation | PA-C03 |
| G42 | A-Gen: Recorder relevance only: a compact record commutes with the source for WITHDRAW on derived-free ledgers; admission and registration stay external inputs. No time/h… | open obligation | PA-E02 |
| G44 | A-Gen: Coarse and fine accounts of a present. Which differences survive a change of description? `LocalLift`/`EndLift` sufficient, not necessary… | open obligation | PA-B02 |
| G45 | A-Gen: Whose occurrence supplies the witness? JointEvidence is domain-neutral (depends only on `classify`, `jointOut`); witnesse… | open obligation | PA-D03 |
| G46 | A-Gen: ADVERSE to first-draft 17.3(d) wording "the idle partner's stutter": at a shared step of the thermal pair the partner is not idle. Open in source: determination th… | open obligation | PA-B03 |
| G48 | A-Gen: Relevant to the recorder's record-time cut (G47): `cutOrd_iff` is the exact premise under which a record-time window splits as earlier-view … | open obligation | PA-D06 |
| G51/consumers | A-Gen: Replay needs ASI_Generalization43 closure. Relevance: Book III §6 (duration does not read the instant; membership does). 9 manifest files absent (review, logs, dif… | open obligation | PA-C03 |
| G53 | A-Gen: For the Book III recorder (§7.3 `knownBy`): state and prove natively 'a latest-per-key summary written at record time r₁ answers the as-of-r₀ question iff no key h… | open obligation | PA-E08 |
| G57 | A-Gen: Port candidate for Book III §4 (cuts of a piecewise-constant reading): 'the minimal ordered change-point list of a step function on ℕ stores exactly the points whe… | open obligation | PA-D07 |
| G58 | A-Gen: Relevance: Book III §6.4 threshold menus and first-draft gap G 21a. Obligation: a Book III statement that separate menu records do not determine a joint menu recor… | open obligation | PA-C02 |
| G59 | A-Gen: For Book III §7.3/§7.5: a recorder with correction entries in which (i) the replacement has (valid time of target, record time of correction) and (ii) what is LIVE… | open obligation | PA-E03 |
| G60 | A-Gen: Relevance: Book III §8 (organization to present; links, routes). Obligation: compare with §8.6/`Splice` results: a summary that keeps the actual endpoints of cross… | open obligation | PA-B02 |
| N-rest.E1-1.2 | N-rest: state and prove a persistence premise for a parameter across configurations (regime index); not attempted | open obligation | PA-C04 |
| N-rest.COV-B1-R03 | N-rest: a withdrawal of a record that other records depend on: no statement in Book III or in the monolith | open obligation | PA-E07 |
| N-rest.COV-B2-R24 | N-rest: which state record separates surviving organizations | open obligation | PA-D02 |
| N-rest.INTAKE-L | N-rest: define the record-distinction incidence and a lifting law; nothing built | open obligation | PA-B04 |
| N-rest.INTAKE-N | N-rest: test the three-part assignment against the four-value inferences | open obligation | PA-B04 |
| 6.5-reuse | D06b: Port needs RunRel, timedBoundary, StepsLiftAtTargets and `stepsLiftAtTargets_lift_cons` restated or added to the current Book II. | open obligation | PA-D08 |
| DEF-II.7-II.9-components | E-G2-II-b: missing: construction of connected components of a hypergraph, the closed-region lemma, monotone merging. Hub remark is material for a time-indexed recorder: a… | open obligation | PA-D07 |
| THM-II.1+COR-II.2'+PROP-II.8+PROP-II.9+CONSTR-II.1-4 | E-G2-II-b: J(M) witness and THM II.1 counterexample are finite and unported | open obligation | PA-E06 |
| PROP-VII.8 | E-G2-VII-e: OPEN VII.2: characterise which archived conclusions survive an expansion (a model of the poorer language may have 0, 1 or many expansions) | open obligation | PA-E08 |
| DirectionOperations-replay | E-G5-b: one repair attempt (`simp only [..., Int.natAbs_neg]`) in a scratch copy failed the same way; not repaired. Not a native port. | open obligation | PA-F04 |
| FUT-42 | E-G3-fut: state and prove on the constraint recorder: a specification entry constrains no history | open obligation | PA-D05 |
| FUT-43 | E-G3-fut: missing: a model of an act removing an observable; statement that the precedence is forced iff some live pair is separated only by it | open obligation | PA-D02 |
| FUT-46 | E-G3-fut: No general statement. Owed: a refinement of windows (or of a clock reading into places); (i) the coarse record is a function of the fine one; (ii) the fine one … | open obligation | PA-C03 |
| FUT-66 | E-G3-fut: General form not stated: a permutation-invariant selection rule on a contradictory record either returns the contradiction or excludes a case that some retained… | open obligation | PA-E06 |
| FUT-68 | E-G3-fut: The criteria are not defined as admission predicates. Owed: persistence of a subject on an interval as a premise, and the statement that under it the reading an… | open obligation | PA-C04 |
| FUT-78 | E-G3-fut: Owed: an agenda (set of open questions) as a function of the record and a route as a sequence of acts; then 'equal final record gives equal agenda' under (i) ac… | open obligation | PA-E01 |
| FUT-83b | E-G3-fut: No entry type says 'no occurrence of o stamped in [t₀, t₁]'. Owed: that entry with its soundness clause; that it restricts the family where omission does not; t… | open obligation | PA-C07 |
| FUT-86 | E-G3-fut: missing: definition of "stabilised" (a regime constant on a window, cf. HoldsOn) and the statement that a point reading inside a transition does not determine t… | open obligation | PA-C04 |
| FUT-91 | E-G3-fut: 'Zero fills' and 'unfillable' need a class of obtainable observations, which current does not model: every function on cases counts as a possible record. Owed: … | open obligation | PA-D02 |
| U-3 | E-G3-fut: Adverse to the scope of Book III §7: a requirement or a specification entered as an Entry would be read as an occurrence. Owed: entry sorts for is, must and spe… | open obligation | PA-D05 |
| G3-0121 | E-G3-L: missing: a record whose address resolves to a SET of slots (an addressing regime) and the dependence of the fibre on that regime; fixture not in packet | open obligation | PA-D04 |
| G3-0227 | E-G3-L: missing: adequacy is antitone in the vocabulary (adequate over a larger `V` implies adequate over a smaller one), from the two premises the entry gives; sweep ove… | open obligation | PA-D04 |
| G3-0291 | E-G3-L: missing: records as partial functions on cases, with 'undefined' kept apart from 'empty'; not temporal | open obligation | PA-A03 |
| G3-0403 | E-G3-L: ADVERSE (coverage): observation time is not represented in Book III's record, and its valid stamps are sound by premise rather than falsifiable content. Missing: … | open obligation | PA-D06 |
| G3-0456 | E-G3-L: ADVERSE notes: Book III §8.7 works on two-element sorts (`Replaced := Bool`, bodies `Fin 2`; compare `HH8`) and uses one body type across cases (the `HH9` default… | open obligation | PA-A04 |
| G3-0463 | E-G3-L: missing: a function from records to what they establish, under which 'missing evidence' is representable (in the residue-only kernel 'all nine absence stories are… | open obligation | PA-D04 |
| G3-0489 | E-G3-L: missing: family formation from a three-valued law (`T_L`, `F_L`, `U_L`) under the two readings `h ∈ T_L` and `h ∉ F_L`, and the separation that under the first an… | open obligation | PA-C08 |
| G3-0532 | E-G3-L: missing: the predicate `answered_by_record := answered ∧ ¬confined(H,q)` (determined on the fibre and not on the family) and the zero-record statement; Book III's… | open obligation | PA-D01 |
| G3-0584 | E-G3-L: missing in the project: a recording-error model `F` (which slots may misreport) with the floor `∅ ∈ F` and the three `DC(F)` consumers; `answered_by_record`; an e… | open obligation | PA-D04 |
| C30-admissibility-vs-step | E-G8-b: finite port: a two-coordinate step (latch, lagged body level) in which the same-instant constraint is not invariant; adverse to fixing the admissible presents ind… | open obligation | PA-B04 |
| C31-dominating-vs-persist | E-G8-b: show `Cascade.State.oneStage_of_persist` is an instance (linear order + persistence ⇒ the latest stage dominates) | open obligation | PA-C03 |
| C31-formation-question | E-G8-b: derive a jointly admissible family from stated physical relationships; C32 gives only a conjunction of equations for one case | open obligation | PA-B03 |
| C32-compat-sufficiency | E-G8-b: sufficiency over an ordered field with distinct sites | open obligation | PA-G02 |
| Q38-reading | Q38: define the incidence and the witness; decide whether the account carries joint possibilities | open obligation | PA-B04 |
| Q40-reading | Q40: state which four-value inferences survive and under which premises; C29/C30 verdict lemmas not elaborated | open obligation | PA-B04 |
| M05-03 | M05: a native port must restate against `Cascade.Answer.Field`/`Cascade.Sufficiency`; 34 monolith declarations are used directly (list in findings/mathtest_build_log.txt … | open obligation | PA-F04 |
| M05-04 | M05: same as M05-03; Mathlib-only declarations of the file: `rtg_mono'`, `Rmax`, `Realizable`, `push_Rmax`, `possible_of_Rmax`, `ForcedWalk`, `forced_of_forcedWalk`, `glu… | open obligation | PA-F04 |
| M05-06 | M05: port needs only the 8 monolith names of M05-05, all with organizational counterparts (`Field.Determined … True/False`, `Field.Underdetermined`, `SuffOn`) | open obligation | PA-F04 |
| M05-10 | M05: state and prove `KeyedMixingClosed key f g ↔ KMixClosed key id id f g` and restate `three_records_of_sequential` on it; no consumer in MathTest02/05/06/07 | open obligation | PA-D08 |
| M02d-03 | M02d: discharged by the native port M02d-06/07 | open obligation | PA-F04 |
| M02d-08 | M02d: (a) theorem: MonoBetween + continuity + a cut value > θ ⇒ positive `Dur` above θ, and a touching example; (b) injectivity of `cutRecord` on piecewise-relaxation lev… | open obligation | PA-C02 |
| M07d-04 | M07d: §§1-2 ported natively (M07d-10); §§3-4 already have native Book III counterparts (crosswalk M07a-c); §5 not ported | open obligation | PA-F04 |
| M07d-15 | M07d: common statement (not built here): a route spliced from links each of which persists to stage s′ is a route at s′ | open obligation | PA-C03 |
| M07d-16 | M07d: state the two premises in §8.7; a subject-valued question with values none/plural; the marking-match rows (mixed / entailed with unique marks / excluded) have no Le… | open obligation | PA-A04 |

### 2.14 Book III crosswalk rows outside the 34 that carry open or queue matter

*Source-level coverage:* Read at the level of the crosswalk row. The other rows of the 149 are results of the return; they are cited from Part 1 where used and are not agenda.

| ID | Entry | Destination |
|---|---|---|
| G21a | which families make a finite menu sufficient (open problem) | PA-C02 |
| G2a | formation under a non-trivial balance (open problem) | PA-G02 |
| Q36 | queue item 36 | PA-B06 |
| Q37a | queue item 37, what grows | PA-D07 |
| Q37b | queue item 37, separating pair | PA-D07 |
| Q37c | queue item 37, measured | PA-D07 |
| Q37d | queue item 37, general (open problem) | PA-D07 |
| Q38 | queue item 38 | PA-B04 |
| Q39 | queue item 39 | PA-C06 |
| Q40 | queue item 40 | PA-B04 |
| Q41 | queue item 41 | PA-C06 |
| Q42 | queue item 42 | PA-B04 |
| E-G3-45 | persistence as a temporally indexed transition relation | PA-A04 |
| E-G3-46 | temporal re-graining (open problem) | PA-C03 |
| E-G3-47 | do not reconstruct a unique past from present state | PA-C06 |
| E-G3-U9C8 | fixture relabelled after the ledger was read | PA-A04 |
| N-F1 | link records from before and after an intervention; links are stage-indexed | PA-C03 |
| N-F2 | presence is time-indexed | PA-C03 |
| N-F3 | a family has no before/after order | PA-C06 |
| B-A16 | the same bearer, later is undefined (open problem) | PA-A04 |
| BANK-0 | the first draw's claim under challenge | PA-D05 |
| BANK-1 | **[PUBLICATION OMISSION: protected draw/selection reference.]** | PA-D05 |
| BANK-2 | **[PUBLICATION OMISSION: protected draw/selection reference.]** | PA-D05 |
| BANK-3 | **[PUBLICATION OMISSION: protected draw/selection reference.]** | PA-D05 |
| BANK-4 | **[PUBLICATION OMISSION: protected draw/selection reference.]** | PA-D05 |
| BANK-5 | **[PUBLICATION OMISSION: protected draw/selection reference.]** | PA-D05 |

### 2.15 Gen 9 common queue, state/time/history excerpt

*Source-level coverage:* Read in full in the source inventory. The Book III return gave rows to items 36–42 only; items 5, 6, 12, 15, 20–25 had no crosswalk row.

| ID | Entry | Destination |
|---|---|---|
| 12 | Record qualifications on compatible accounts | PA-D03 |
| 20 | Orientation relative to the assembly | PA-G03 |
| 5 | Membership and history as evidence of orientation | PA-G03 |
| 21 | Organizational role and exercised role | PA-G01 |
| 15 | Candidate participants with state, history and duration | PA-A04 |
| 6 | Membership + stress → evidence of role | PA-G01 |
| 36 | A whole's additional degree of freedom | PA-B06 |
| 37 | Book III growth and the size of the account | PA-D07 |
| 38 | States from the record–distinction higraph of an account | PA-B04 |
| 39 | State candidacy, time order and recurrence challenge the route analogy | PA-C06 |
| 40 | Members, entry conditions and order for state candidacy | PA-B04 |
| 41 | Ordered observations, redescription and candidate organizational states | PA-C06 |
| 42 | Noncircular starting point for Book III candidate structure | PA-B04 |
| 22 | Laws qualify histories of candidate participation | PA-C08 |
| 23 | Confinement in time, space and direction | PA-G04 |
| 24 | Visibility and legibility; actual location | PA-D03 |
| 25 | Deterioration in knowledge of condition | PA-D09 |
| C4 | Cascade 4.0.0 series endpoint | PA-G05 |

### 2.16 Gen 9 hypothesis intake (revision 16)

*Source-level coverage:* Read in full in the source inventory. The Book III return left entries F–K, R, S unread.

| ID | Entry | Destination |
|---|---|---|
| A | Receipt: orientation relative to the assembly (placed as queue item 20) | PA-G03 |
| B | Receipt: membership and history as evidence of orientation (placed as queue item 5) | PA-G03 |
| C | Receipt: actual location under visibility and legibility (placed in queue item 24) | PA-G03 |
| D | Book III growth and the size of the account (queue item 37) | PA-D07 |
| E | A whole's additional degree of freedom (queue item 36) | PA-B06 |
| F | Two organized wholes and one composite | PA-B03 |
| G | Routes or organized units present in some accounts | PA-B01 |
| H | Adjacency, connection and a converting feature or pattern | Outside Book III: Book II relation and pattern investigation. Its 'ordered switch' reading is the subject of PA-C06 and is not homed here. |
| I | Four account/distinction/route formulations | Outside Book III: Book II account–distinction–route interaction. |
| J | Book II may reopen Book I primitives | Outside Book III: Book I source-and-dependency review triggered by Book II. |
| K | Rival higraphic formulations of record, distinction and account | PA-B04 |
| L | States from the record–distinction higraph of an account (queue item 38) | PA-B04 |
| M | State candidacy, time order and recurrence (queue item 39) | PA-C06 |
| N | Members, entry conditions and order for state candidacy (queue item 40) | PA-B04 |
| O | Ordered observations, redescription and candidate organizational states (queue item 41) | PA-C06 |
| P | Noncircular starting point (queue item 42) | PA-B04 |
| Q | Harel statecharts and state diagrams as Book III prior art | PA-B04 |
| R | Distinctions in joint organization and disclosed participants | Book I structure and interaction, with Book II as a consumer. Room and enclosure cases are development examples. |
| S | Witness scope, records and regularity when distinctions are introduced | PA-E01 |

### 2.17 Gen 9 coverage rows naming Book III (historical, repealed)

*Source-level coverage:* Historical coverage rows, later repealed.

| ID | Entry | Destination |
|---|---|---|
| B1-R01 | Presentation order versus semantic refinement; trigger: record interpretation depending on account state | PA-D04 |
| B1-R03 | Withdrawal; trigger: a record history withdrawing records others depended on | PA-E07 |
| B1-R08 | Admissible evidence: settling and separation; trigger: state-dependent or time-indexed readouts | PA-D01 |
| B2-R15 | Orientation relative to the assembly; membership and history | PA-G03 |
| B2-R17 | Organizational role versus exercised role | PA-G01 |
| B2-R23 | State-dependent organization questions | PA-C04 |
| B2-R24 | Next discriminating observation for open organization | PA-D02 |
| B2-R33 | Order and history evidence in organization | PA-C06 |
| X-08 | State-dependent questions, Book II → Book III | PA-C04 |

### 2.18 Coverage rows named in carry-over text but not supplied

*Source-level coverage:* Known only by citation.

| ID | Entry | Destination |
|---|---|---|
| B1-R33 | Joint link readings (named in the carry-over text; the row itself is not in the packet) | PA-B03 |
| B1-R34 | Generic relation lemmas; statuses ignore any ordering of accounts (row not in the packet) | PA-C06 |
| B2-R40 | Link reading needs a state/opening index (row not in the packet) | PA-C03 |
| B2-R41 | Presence (row not in the packet) | PA-C03 |

### 2.19 Whole-condition questions of 30 November 2026

*Source-level coverage:* Read in full. Item labels are this ledger's.

| ID | Entry | Destination |
|---|---|---|
| OQ | Opening question: what supply lets us state a condition of an organized whole, find the internal distinctions it depends on, and decide what an outside observation warrants | PA-A02 |
| T2a | The two-organization test: one view, two organizations with different whole-level criteria | PA-B01 |
| T2b | The two uncertainties: both answers live, against no defined question yet | PA-A03 |
| F1 | Candidate format, row 1: subject, organization and scope | PA-B01 |
| F2 | Candidate format, row 2: values and admissible assignments | PA-C01 |
| F3 | Candidate format, row 3: whole-level meaning | PA-A02 |
| F4 | Candidate format, row 4: comparison or criterion | PA-C02 |
| F5 | Candidate format, row 5: observation and warrant | PA-D01 |
| F6 | Whether one format supports these cases; no universal whole-state type | PA-C01 |
| P1a | Two descriptions as views of one subject need a stated correspondence | PA-B02 |
| P1b | Two connected systems need a single joint history with compatible interface conditions | PA-B03 |
| P1c | Keep each assignment with the organization that licenses it; absent by design is not present-and-stopped | PA-B01 |
| P2 | Answer classes partition the family once every case has a defined answer; inapplicable against missing interpretation | PA-D01 |
| P3a | Fix when or over what interval the condition is queried, what the observer could distinguish then, and any law linking a reading to another time | PA-C03 |
| P3b | Observation classes; the view settles the question exactly when every observation class lies in one answer class; the single-reading version | PA-D01 |
| P3c | Sources that can issue overlapping reports: policy and compatibility relation; no partition by report label without extra premises | PA-D04 |
| P4 | A three-case observation control | PA-D01 |
| P5a | Recover the existing single-organization result under its original assumptions | PA-C09 |
| P5b | Exhibit a whole-level answer that survives a change of presentation and one that needs an added internal distinction | PA-B02 |
| P5c | Test missing meaning, empty family, determinate field and underdetermined field separately | PA-A03 |
| P5d | For each withdrawal, correction or objection, identify what it changes | PA-E01 |
| P5e | If the question or the family changes, say which partition each as-of verdict uses | PA-E08 |
| S | Table 'Where the question already lives' (pointers to source IDs) | Pointer table: each of its cited IDs is homed under its own source in this ledger. |
| B1 | Existing component-level control in the worked model | PA-C09 |
| B2a | Existing whole/parts result (two-part total) | PA-B05 |
| B2b | Existing result on when a question is determined by an observation view | PA-D01 |
| B2c | Existing treatment of jointly constrained configurations | PA-B04 |
| B2d | Existing result on a report attaching to different bodies before and after replacement | PA-A04 |
| B2e | Existing deterioration control (overlapping earlier and later readings) | PA-C07 |
| B3 | Finite check for 'what must we see?' (20 configurations, 32 subsets, 24 sufficient) | PA-D02 |
| Q1 | Question 1: what is the subject and what would make the whole-level claim true | PA-A02 |
| Q2 | Question 2: what can this observation establish about that claim | PA-D02 |
| Q3 | Question 3: which time-like property does the word express | PA-C07 |
| R-asof | Revision, framing: what was warranted when the entry arrived and what is warranted now about the same past interval | PA-E08 |
| RW | Revision table: withdrawal | PA-E02 |
| RC | Revision table: correction (content, policy) | PA-E03 |
| RC-subject | Revision table: correction of the referent | PA-E04 |
| RC-channel | Revision table: correction of the channel | PA-E05 |
| RC-time | Revision table: correction of the clock; a corrected timestamp | PA-E05 |
| R-warrant | Contrast a corrected timestamp with a later report that a repair was performed | PA-E09 |
| RO | Revision table: objection | PA-E06 |
| RX | Closing paragraph: the competing accounts to test against the cases | PA-E01 |
| H | Empirical adequacy of the anchored recorder and of whole-level attribution are distinct questions | PA-F02 |

### 2.20 Additional register sources

*Source-level coverage:* Read in full.

| ID | Entry | Destination |
|---|---|---|
| scrutiny | Generality of the assumptions in the worked example | PA-C09 |
| corr-organization | Organization as a possible target of correction | PA-E04 |

### 2.21 Book III research summary

*Source-level coverage:* Read in full.

| ID | Entry | Destination |
|---|---|---|
| DEC | When do withdrawal, correction and objection affect standing in an inquiry? | PA-E01 |
| ADV1 | Strongest adverse result: the recorder does not express what case records say about time | PA-C05 |
| ADV2 | Adverse: a standing law breaks the idea that a record only narrows | PA-E01 |
| ADV3 | Adverse: an earlier generation's modes against all four accounts of a present | PA-B04 |
| R1 | Semantics of withdrawal and correction | PA-E01 |
| R2 | Empirical adequacy and integration of occurrence-anchored clauses | PA-F01 |
| R3 | Generalization units read only at the account head | PA-F04 |
| R4 | first-draft joint dynamics in the inquiry and organization library's types | PA-B03 |
| R5 | two earlier-generation mode constructs in full | PA-F04 |
| R6 | the bridge from native models to historical types | PA-D08 |
| R7 | Dynamics modules and monolith parts | PA-F04 |

### 2.22 Draws

*Source-level coverage:* Claim files, rules, exclusions and write-ups read in full. **[PUBLICATION OMISSION: protected case-bank exposure details.]**

| ID | Entry | Destination |
|---|---|---|
| D1 | Discovery draw D1 **[PUBLICATION OMISSION: protected exposure details.]** | PA-F01 |
| D2 | Fresh-family challenge D2 **[PUBLICATION OMISSION: protected exposure details.]** | PA-F01 |
| D3 | D3 **[PUBLICATION OMISSION: protected draw-registration and exposure details.]** | PA-F01 |

### 2.23 Non-open children of the N-rest parent cited by a row

*Source-level coverage:* Read at the level of CHILDREN.tsv.

| ID | Entry | Destination |
|---|---|---|
| FUT-bonsai | Planning excerpt: a change in the subject differs from corrected evidence or a revised interpretation | PA-E09 |
| B4-01..17 | Seventeen needs of the Book IV outline, with the outline and reuse map | PA-G02 |

---

## Limits of the source evidence

Coverage is relative to the inventoried sources. In particular, the historical crosswalk includes 12 partially examined parent rows. Some obligations rest on statements, excerpts or prior readers’ reports. The indicated evidence level belongs to each claim individually. PA-F04 identifies the remaining source ranges.

## Evidence from worked cases

- **REG-01** The single-organization worked model (a heating appliance with a call, a controller phase and a burner)
- **REG-02** Finite check "what must we see?"
- **REG-03** The two-organization test and the three-case control
- **REG-04** The continuing example for the three revision questions
- **REG-05** A total over two parts
- **REG-06** An operable link: equipped and mode; closed, open, absent; four accounts of a present
- **REG-07** Socket and body; a report across a replacement; planks
- **REG-08** Links at stages
- **REG-09** A two-state channel
- **REG-10** A level over a window
- **REG-11** Ordered severity
- **REG-12** Standing-law finite fixtures
- **REG-13** Mode ports (a changeover and a girder)
- **REG-14** The three-present transport counterexample and the keyed case
- **REG-15** Thermal, bearing and connector ports
- **REG-16** D1, the discovery draw **[PUBLICATION OMISSION: protected exposure details.]**
- **REG-17** D2, the fresh-family challenge **[PUBLICATION OMISSION: protected exposure details.]**
- **REG-18** Earlier evaluation cases that fed findings now in Book III
- **REG-19** Worked cases inside Books I and II that use the same device family
