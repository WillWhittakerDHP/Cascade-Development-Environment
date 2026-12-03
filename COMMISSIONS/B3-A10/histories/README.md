# B3-A10 return — histories, records and inquiry through change

**Provisional Phase A research on locked N-r2. Nothing here is adopted.** Commission: [B3-A10](../README.md). Handoff branch `research/b3-a10-histories-revision`, pinned base `a55503a78af2507dab09d974972ab513afb0ce70`. Foundation: N-r2, source commit `1487703e…`, archive `4af9ec4a…`, native manifest `3d348586…` (see [Verification](#verification)).

## The short version

The commission asked how an organized subject can be described through change, how partial histories combine, and how revisable records support temporal claims and answers as of an earlier inquiry. The work produced one connected picture with ten Lean modules (about 3,000 lines, no `sorry`, checked against N-r2):

1. **A history's stages can return without the process recurring, and irreversibility orders only selected quantities.** Return of a present is two occasions, never one; periodicity needs a stationary deterministic law on full presents; a strict potential forbids every return while a selected class (an on/off switch) keeps cycling (`Runs.lean`).
2. **Joint histories are exactly determined by agreement on shared occurrences, in order.** This is the trace theorem of synchronous composition (Hoare's CSP) on N-r2, plus an exact joinability criterion. Endpoint agreement, even agreement of an interface key at every stage, does not supply it, and marginals lose the correlation (`Joint.lean`).
3. **"The same present" is a ladder of consumer-relative equivalences.** Present answers, continuation words, behaviour in contexts and key simulation are different rungs. Each is exactly right for some consumer and wrong for another, so no rung can define "state" for every use. The preparation's transport criterion transfers, in untimed form and with no premises, and becomes N-r2's own middle exchange by direct reuse of `Cascade.Relational.me_of_rightSat` (`Ladder.lean`).
4. **A temporal claim is settled by a record exactly when it is invariant under what the record cannot see.** Clocks known up to translation settle delays but not dates; up to drift, ratios but not delays; up to order, before/after only. Duration records settle exactly the rearrangement-invariant claims (`Clocks.lean`, `Temporal.lean`).
5. **Records constrain histories through shared witnesses, supplied alignments and coverage.** Global identifiers represent exactly the difunctional alignments. An unsupplied alignment is the union of "same" and "different", not a third answer. Silence settles absence exactly on covered regions (`Records.lean`).
6. **What an inquiry must retain depends on its consumers, and Book I already has the main instrument.** For each class of operations there is a coarsest sufficient retained record (Myhill–Nerode). For admissions the formed family suffices; for withdrawals it does not, and neither does the content catalogue: dependence (copy against independent corroboration) must be retained. Withdrawal survival is decided by Book I supports. Objection statuses, correction policies and as-of answers each need their own retained distinctions. Admitting evidence that the subject changed never reopens a question; correction can. "The house changed" and "we were wrong" separate only on a second index (`Revision.lean`).
7. **Two preparation modules transfer byte for byte to N-r2** (`Transfer.lean`, `TransferAccounts.lean`).

A conceptual consequence runs through all of these. The Owner left open whether a meaningful account of state should precede stage theory or be made intelligible by it. The work supports a specific version of the second option. **Given histories and a class of consumers, an observational state is constructed rather than presupposed.** It is the class of pasts that no consumer in the class can tell apart in any future (§6). This is the classical Nerode–Kalman idea that state is "what of the past matters for the future". Its scope is limited. It derives an *observational* state relative to stated consumers, not a physical one. The transferred `Accounts` results show what extra supply would license a physical reading: the record language must separate the worlds of the family.

## How the inquiry was organized

The original stage proposal included returning conditions and irreversible change, two steps and longer processes, missing stages and unknown beginnings. The preparation added clocks, records, continuation, correction, withdrawal, objection and as-of answers. I treated these as one subject with one carrier: **runs of labelled transition systems** for histories, and **families of situations with Book I answer fields** for what records warrant. A history here is deliberately austere. The carrier `X` is whatever the inquiry supplies as a present (a joint configuration, a formed present, a record state), and nothing says that `X` is "the" state of a physical subject. That austerity let the same constructions serve stages, joint histories, transport, clocks and revision, and it made the consumer-relativity of state visible.

Every quantitative or witness-sensitive result is stated as a Book I answer field (`Cascade.Answer.Field`) or sufficiency (`Cascade.Sufficiency.SuffOn`), and uses N-r2's `Support`, `Supply`, `Family` and `Relational` where they already contain the mathematics.

## Bodies of theory, and how they changed the questions

The connections below come from my standing knowledge of these literatures. **I did not re-read the sources during this session**, and I do not claim fidelity beyond the stated mathematical correspondences.

- **Automata theory: Myhill–Nerode and realization.** The Nerode equivalence on words ("no future distinguishes them") is the coarsest right congruence that refines acceptance. Kalman's realization theory says the same thing for input–output systems: state is the information about the past needed to predict the future. This *changed the question* from "what is the smallest summary that survives change?" to "smallest *for which consumers*?". The answer is that every class of operations has its own coarsest congruence, and classes disagree (`Revision.Fut`, `le_fut`, `summary_suffices_iff`, `fut_anti`).
- **Process algebra: CSP traces, CCS bisimulation, testing and failures.** Hoare's traces model makes synchronous composition exact on traces. Milner's `a.(b+c)` / `a.b + a.c` pair shows that traces miss branching. De Nicola–Hennessy testing and the failures model sit between traces and bisimulation. This supplied the *ladder*. Continuation words are right for continuation consumers and compositional (`traceEq_sync`); they are wrong for consumers that ask whether a composite can become blocked (`Branching.trace_eq_not_block_eq`). Key simulation is right for both (`keySim_blockEq`).
- **Lumpability (Kemeny–Snell), observers and A06.** The key system (`quot`) is exact for continuation-and-ending-key consumers exactly under key simulation. This is the relational analogue of strong lumpability, where an aggregated chain is Markov for every start. A06 found observation-conditioned lumpability to be the exact condition for one-step filtering of a retained view. `lift_of_keySim` and `Three.quot_overpromises` are the relational counterparts: without the condition, the summary promises continuations no present has.
- **Synchronizing words (Černý) and state estimation from an unknown start.** Entering a process "in the middle" amounts to taking the post-image of an unknown start set. Deterministic dynamics never increase uncertainty; nondeterministic ones can. The present can be settled while the beginning stays open (`Runs.post_*`, `Merge`, `Fork`).
- **Klein's Erlangen programme, Lamport clocks.** A geometry is the study of invariants of a transformation group. Lamport's logical clocks preserve exactly happened-before order. Together they suggested the *invariance principle* for clocks. A clock known up to a set of re-gradings settles exactly the invariant claims (`Clocks.settled_iff_invariant`). The same idea, with rearrangements of occasions in place of re-gradings, organizes duration records (`Temporal.settled_by_durations_iff`).
- **Temporal databases (bitemporal models).** These separate *valid time* (when it held) from *transaction time* (when the database said so). They gave the second index that the kinds-of-change record found missing. The separation of "changed" from "wrong" (`AsOf.changed_vs_wrong`) is a two-index result: valid time of the question and admission stage of the answer.
- **Truth maintenance (Doyle's JTMS, de Kleer's ATMS), why-provenance and belief-base revision.** A TMS keeps justifications so that retracting a premise retracts what rests on it. The ATMS labels each conclusion by minimal environments of assumptions, and why-provenance gives minimal witness sets. **Book I's supports are minimal environments/witnesses for exclusions**, so withdrawal survival is a support question (`exclusion_survives_iff`). AGM revision operates on deductively closed belief *sets*, which are the analogue of admitted families; it therefore cannot express entry withdrawal. Hansson's belief-*base* revision, which keeps the base, is the right comparison. This confirmed A02's finding and extended it: the base must also keep dependence.
- **Abstract argumentation (Dung).** Its credulous and skeptical acceptance supplied the two objection policies. A different source was needed for the observation that an unresolved objection is a distinct *state*, coinciding in family with a resolved one under each policy: the Nerode view of states again (`Objection.three_states`).

## Results by theme

Hypotheses are part of each claim. "Field" means `Cascade.Answer.Field`.

### Stages, return, irreversibility, missing stages and beginnings — `Runs.lean`

- `run_append_iff`: a run along `u ++ v` is exactly two runs meeting at one present. This is the untimed form of the preparation's 13.4 (`Run.cut`/`Run.seq`), and it needs no `mono` premise. A word has no segment interior in which a cut can fall; that premise belonged to timed segments.
- `periodic_of_return` (stationary deterministic law); `return_without_repetition` (relation); `class_return_without_repetition` (observation class under a deterministic law). **Recurrence is a property of law and carrier together**; ordering occasions does not exclude return.
- `potential_const_on_return`, `no_return_of_strict`, `wear_and_switch`: a strict potential forbids return of the whole present while a selected class returns every second occasion. The Owner's "deterioration" and "on/off" are two coordinates of one history, not two kinds of history.
- `throughout_iff_no_excursion`: a condition observed at both ends of an unobserved stretch holds throughout every lawful filling iff the law admits no excursion out of it and back. `throughout_of_invariant` gives a sufficient law; `invariance_not_necessary` shows invariance is stronger than needed. This generalizes the transferred `constant_by_law_determined` / `unobserved_between_open`. **Silence between observations says nothing; the law decides.**
- `post_append`, `present_field_eq_post`, `beginning_field`, `post_ncard_le`, `Merge.present_settled_beginning_open`, `Fork.post_grows`: what an observed word warrants about the present and about the beginning, as Book I fields.

### Joint histories — `Joint.lean`

- `run_sync_iff` (**trace theorem**): a joint run along `w` is exactly a pair of component runs along the projections of `w`. No endpoint, key or alignment premise appears; the joint word is the shared witness.
- `exists_merge_iff`, `joinable_iff`: separately realized component histories come from one joint history **iff** their shared occurrences agree in order (`proj B u = proj A v`).
- `Swap.endpoints_agree_no_joint`: endpoints agree, and so does the interface key (number of shared occurrences performed) at every stage, but the orders `c,d` and `d,c` admit no joint history. `Swap.marginals_lose_correlation`: the joint field of the pair is strictly inside the product of the component fields (PA-B03).

### What "the same present" means — `Ladder.lean`

- `transport_iff_keySim`: restarting every continuation at a same-key present with the same ending key is equivalent to key simulation. The historical criterion needed constant segments and free waiting; untimed, it needs nothing.
- `rightSat_iff_transport`, `middleExchange_of_keySim`, `join_at_key`: transport *is* N-r2's `Relational.RightSat` for the continuation relation. N-r2's `me_of_rightSat` then gives the middle exchange. This is direct proof-term reuse of Book I, not an analogy.
- `quot`, `run_quot_of_run`, `lift_of_keySim`, `traces_quot`: the key system is an exact summary for continuation-and-ending-key consumers under key simulation. `Three.quot_overpromises` and `Three.not_keySim` re-establish the preparation's `Three` counterexample untimed: the same words, yet the key system over-promises.
- `traceEq_sync` (continuation words are compositional); `Branching.trace_eq_not_block_eq` (same words, different blocking in a context); `keySim_blockEq`; `Branching.no_keySim_identifying`.
- **Formation junction (PA-B04/G01, `CoupledFormation`).** `formed_at_iff`: a formed present exists at an input iff the configuration is admissible and an edge is enabled. `formed_conservative_iff`: reading configuration questions on formed presents is Book I-conservative (`Cascade.Supply.Conservative`) iff no admissible configuration is deadlocked. `deadlock_invisible` and `Toggle.configurations_do_not_determine_enabling` show the loss in both directions. **Admissible configuration, enabled operation and realized transition are three carriers related by projections with stated losses.** The formed-present construction is not circular. It answers enabled-behaviour questions and cannot represent deadlock. Candidate configurations answer configuration questions, including deadlock, and do not determine enabling.

### Clocks and temporal claims — `Clocks.lean`, `Temporal.lean`

- `settled_iff_invariant`: a clock known up to re-gradings `G` (identity in `G`, closed under `g ↦ g'⁻¹ ∘ g`) settles exactly the `G`-invariant claims, as a `SuffOn` statement.

| clock supposition | settled | not settled |
|---|---|---|
| unknown origin (`translations`) | `delay_settled_by_relative_dating` | `date_not_settled_by_relative_dating` |
| unknown origin and rate (`affine`) | `ratio_settled_by_drifting_clock` | `delay_not_affine_invariant` |
| order only (`orderOnly`) | `before_settled_by_order` | `ratio_not_settled_by_order` |

- `cross_clock_before_field`: across two clocks that agree within `ε`, order is settled exactly outside the tolerance band. This is the minimal common-time supply.
- `settled_by_durations_iff`: a claim is a function of the occupation profile iff it is invariant under rearranging the occasions. The proof glues fibre equivalences (`exists_perm_of_profile_eq`). Separations follow: `at_time_not_invariant`, `worsening_not_invariant`, `episodes_not_invariant`, `joint_not_from_marginals`. This turns the preparation's Menus results (durations invariant under translation, reflection and exchange) into an exact characterization for discrete windows.
- `failed_iff_covered`, `open_of_uncovered`: silence warrants "called for and did not respond in time" exactly when coverage reaches the deadline. Otherwise both answers survive, either *pending* (time must pass) or *unobserved* (coverage must grow). PA-C07's "failed response" is a coverage claim about an interval, not an absence of a report.

### Records — `Records.lean`

- `sat_imp_sepSat`, `Twice.shared_name_separates`, `sat_append_of_disjoint`: one assignment must serve every clause that shares a name. Clauses on disjoint names combine by intersection, which is the exact condition for "project, then join" to be safe.
- `globalIds_iff_difunctional`, `satAligned_closed`: an alignment between two sources' names is induced by global identifiers iff it is difunctional. Satisfaction never distinguishes an alignment from the equality it generates. **Global identifiers are one representation, exact for positive identification; distinctness needs its own clause.**
- `unknown_eq_union`, `Corroboration.count_fields`: with a coverage clause, "the reports name one leak" gives one leak, "two different leaks" gives two, and an unsupplied alignment gives both. Corroboration and double-counting are decided by supplied alignment.
- `silence_settles_iff`, `silence_with_misses`: an exact detector's silence settles absence exactly on covered regions. A detector that may miss settles nothing by silence.

### Revision — `Revision.lean`

- **Retention.** `Fut` (future equivalence for a class `Ω` of operations), `le_fut` (coarsest relation refining the answer and preserved by the operations), `summary_suffices_iff`, `fut_anti`.
- **Withdrawal and supports.** `Inquiry` with tokens, contents, a `rests` relation and an active set. `withdraw` removes everything that rests on the withdrawn tokens. `withdraw_withdraw` and `withdraw_comm` show that withdrawals compose by union and commute. `exclusion_survives_iff`: an exclusion survives iff one of its Book I supports avoids everything withdrawn (via `Support.recorded_iff_support`).
- **What must be kept.** `fam_admit`: for independent fresh admissions the family suffices. `Copy.copy_vs_independent`, `Copy.dependence_is_retained`, `Copy.discriminator`: register PA-E02's discriminator, all three variants (sole support reopens, independent corroboration stays, copy reopens). No function of base, contents, active set and family computes withdrawal, which strengthens A02. `fut_withdraw_iff_profile`: for withdrawal consumers the exact retained record is the profile `W ↦ fam (withdraw W)`. `Redundant.profile_forgets_content` shows that this profile can forget differences between contents that the base settles, so keeping every original constraint verbatim is sufficient, not necessary.
- **Objection.** `credulous_sub_skeptical`, `unresolved_coincides`, `Objection.three_states`: under each policy the family with an unresolved objection equals one of the resolved families, yet resolution separates them. Unresolved, upheld and defeated are three states.
- **Correction.** `Correct.correction_not_withdraw_admit`: keeping an inference over a corrected premise empties the family; withdrawing and readmitting leaves the corrected reading. `Correct.reference_vs_snapshot`: whether a copy follows its corrected original is a supplied policy that changes the answer.
- **As-of answers and physical change.** `asOf_prefix` (a log determines every earlier answer); `AsOf.present_forgets_past_answer` (the present state does not); `evidence_never_reopens` (admitting evidence, including evidence of repair, only restricts); `AsOf.correction_reopens`; `AsOf.changed_vs_wrong`.

### Transfers from the preparation — `Transfer.lean`, `TransferAccounts.lean`

The splice, persistence, dated-reference, socket/body, plank (Theseus) and reading-time results of `State/Stages.lean` compile byte for byte against N-r2. So do all of `State/Accounts.lean`: accounts (A), (B), (B⁺), (C) and (D), law against silence, and different changes with one later observation. Only module headers and namespaces were changed. `identity_not_from_position` was not transferred; it needs the historical `CascadePositive` seat fixture.

| preparation result | standing here |
|---|---|
| `Stages`, `Accounts` | **transferred verbatim** (fresh elaboration on N-r2) |
| `TransportCriterion.transportData_iff_keySim` | **re-proved untimed** with no premises (`transport_iff_keySim`); the timed version with `hwait`/`hkseg` remains historical |
| `TransportCriterion.Three` | **re-established untimed** (`Three.quot_overpromises`, `Three.not_keySim`) |
| `Keyed.history_exchange_of_transport` | **replaced by direct N-r2 reuse** (`middleExchange_of_keySim` through `Relational.me_of_rightSat`) |
| `Cuts.run_iff_exists_mid` (13.4) | **re-proved untimed** without `mono` (`run_append_iff`) |
| `Constraint.sameName_forces_common`, `sat_append_of_disjoint` | **re-proved in general form** (`Records`) |
| `Constraint.field_admits_antitone` | the N-r2 statement is `Family.restrict_field_sub` (`evidence_never_reopens`) |
| `Menus` duration invariances | **strengthened to an exact characterization** for discrete windows (`settled_by_durations_iff`); the real-time statements remain historical |
| `Constraint`/`Stamped` locality (`sat_extend`, `sat_restrict`), stamped recorder translation, `Places`, `Joints` | **not transferred**: they live on the historical timed `Hist` |
| Dynamics18 `TimedInput/Joint`, `Feedback`, `CoupledFormation` | **not transferred**; only the formation/enabling junction is abstracted (`Ladder` §Formation) |

## Answers to the connected questions, at their scope

- **State before stages, or stages for state?** Neither comes first absolutely. Return and irreversibility are defined relative to a supplied carrier of presents, and the ladder shows that the right carrier depends on the consumer. Given histories and a consumer class, the retention theorem *constructs* an observational state. Physical readings need separating supply.
- **Two steps against longer processes.** Composition is exact (`run_append_iff`). What is not compositional is *summary*: keys compose only under key simulation (`lift_of_keySim`), and words compose but miss branching (`Branching`).
- **Missing intermediate stages.** These are decided by excursions of the law (`throughout_iff_no_excursion`), not by silence.
- **Unknown beginnings.** The post-image (`post`). The present can be determined while the beginning is open; nondeterminism can increase uncertainty along an observed word.
- **Joint histories.** Exact through shared-occurrence agreement in order; endpoint or key agreement is insufficient (`Joint`).
- **Clocks.** Which claims need which clock is the invariance principle (`Clocks`); durations against arrangement is the same principle for windows (`Temporal`).
- **Records.** Shared witnesses, alignments and coverage are separate supplies (`Records`).
- **Revision.** Retained information is consumer-relative (`Fut`). Book I supports decide withdrawal; dependence, objection status, correction policy and the log are distinct retained items. Evidence never reopens, while correction can. Changed against wrong is a two-index distinction (PA-E01–E09).
- **Formation (PA-B04/G01).** The three carriers and their projections are described above. No vocabulary repair is forced, but "state" should not name any one of them without the consumer.

## Useful failures and limits

- **Untimed throughout.** Real-time joint histories, timed transport with waiting, same-stamp tie order, locality of timely records and rates all remain on the historical basis. Timed words or partial-order (Mazurkiewicz) histories are the natural next carriers.
- **Supply is explicit, not discovered.** Alphabets (shared occurrences), alignments, dependence (`rests`), coverage, objection policies and copy semantics are all supplied. The theorems say what each supply does, not how to obtain it from a field record.
- **Correction is modelled coarsely** in `AsOf` (a `rebase` of the whole body of evidence) and per entry in `Correct`. A theory of reinterpretation, where the content stays and the policy connecting it to cases changes, is not developed.
- **Retention uniqueness is of an equivalence, not a representation.** Each consumer class has a unique coarsest congruence. No smallest *data structure* is claimed, and no growth bounds (PA-D07) are proved.
- **Fresh-token admission** (`fam_admit`) assumes the token is new. Re-admission and admission resting on earlier entries are not analysed.
- **A first draft of `invariance_not_necessary` was wrong.** The chosen law admitted an excursion. The compiled statement caught it, and the example was replaced. *(Critic findings: see [CRITIC.md](CRITIC.md) and the disposition below.)*

## Earlier-book proposals (separate; nothing applied)

1. **Book I: retention as a general instrument.** `Fut`, `le_fut` and `summary_suffices_iff` belong beside `Supply`'s traces and `Sufficiency`. They state what a summary must keep for a class of acts, and they generalize `cache_sound_iff` and `no_withdraw_on_families`.
2. **Book I: entries with identity and dependence.** Book I's premise records identify premises by content, and N-r2's `InputA.constraints` are unsourced (A02). Withdrawal of entries, copies and inferences needs entry tokens with a `rests` relation; `exclusion_survives_iff` shows that supports then decide survival. This is a proposed addition to Book I §9, not a repair of an error.
3. **Book I/II: synchronous composition as a family operation.** `run_sync_iff` and `joinable_iff` are amalgamation results for histories with shared witnesses. They belong near Book II's correspondences and Book I's joint-field results (`pair_field_sub`).

## Connections to parallel work

A07 (variable subjects and identity through change) can use `globalIds_iff_difunctional` for cross-source identification and the transferred Theseus/socket results. A08 (organized conditions, feedback, Harel) meets this work at the formation junction and at synchronous composition. A09 (observability) meets it at the key quotient and lumpability, at `post` for unknown beginnings, and at coverage of silence.

## Verification

Exact foundation: N-r2, source commit `1487703e509dd1acffe533448e7d486028aa15e1`, archive SHA-256 `4af9ec4a88af1b456d7c8780567b2c86bfcac7ac2cdcf71c7f304e43083d5ec4`, native manifest SHA-256 `3d348586edf5eb4eb9b4612e385a5260d4c61c40475501bdc74a31bd137239a8`, build key `0100a243…`, Lean 4.35.0, Mathlib `56a00585…`. From the repository root:

```sh
python3 -I -B scripts/research-lean.py check --base a55503a78af2507dab09d974972ab513afb0ce70 --full
```

*(Result recorded below after the final run.)*
