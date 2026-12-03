# B3-A10 return — histories, records and inquiry through change

**Provisional Phase A research on locked N-r2. Nothing here is adopted.** Commission: [B3-A10](../README.md). Handoff branch `research/b3-a10-histories-revision`, pinned base `a55503a78af2507dab09d974972ab513afb0ce70`; work branch `research/b3-a10-histories-work`. Foundation: N-r2 (identities under [Verification](#verification)). Independent critique: [CRITIC.md](CRITIC.md) with [CriticProbe.lean](CriticProbe.lean); its consequences are folded into this account and listed under [Critique and disposition](#critique-and-disposition).

## The short version

The commission asks how an organized subject can be described through change, how its partial histories combine, and how revisable records support temporal claims and answers as of an earlier inquiry. The work forms one connected picture across eleven Lean modules (about 3,450 lines and 211 theorems, 43 of them transferred verbatim from the preparation; no `sorry`; freshly elaborated against N-r2), plus the critic's probe:

1. **Stages can return without the process recurring, and irreversibility orders only selected quantities.** Return of a present is two occasions; periodicity needs a stationary deterministic law on full presents. A strict potential forbids every return while a selected class, such as an on/off switch, keeps cycling. Unobserved stretches are governed by the law's *excursions*, not by silence. Unknown beginnings are post-images, and unrecorded occurrences can increase uncertainty even under deterministic laws (`Runs.lean`, `Joint.lean`).
2. **Joint histories are determined exactly by agreement on shared occurrences, in order.** This is the trace theorem of synchronous composition (Hoare's CSP) together with an exact joinability criterion. Endpoint agreement does not supply it, and neither does agreement of an interface key at every stage. Marginals lose the correlation (`Joint.lean`). These are verdicts for histories as *words*; with a supplied independence relation, Mazurkiewicz traces would identify some of the separated words.
3. **"The same present" is a lattice of consumer-relative equivalences, not one notion.** Continuation words and blocking-in-context are *incomparable*. Failures lie above both, and key simulation lies above failures. The preparation's transport criterion transfers untimed, and N-r2's own middle exchange then follows by direct reuse of `Cascade.Relational.me_of_rightSat`. A scoped version restores the historical restriction to the subject's reachable presents (`Ladder.lean`).
4. **A temporal claim is settled by a record exactly when it is invariant under what the record cannot see.** A clock known up to translation settles delays and not dates; one known up to drift settles ratios and not delays; one known only up to order settles before/after only. Duration records settle exactly the rearrangement-invariant claims. "Called for and did not respond" is warranted by silence exactly when the watch covered the deadline (`Clocks.lean`, `Temporal.lean`).
5. **Records constrain histories through shared witnesses, supplied alignments and coverage.** Global identifiers represent exactly the difunctional alignments. An unsupplied alignment is the union of "same" and "different", not a third answer. Silence settles absence exactly on covered regions. Corroboration needs three supplies kept apart: occurrence alignment, observation-process provenance and a source reliability policy (`Records.lean`).
6. **What an inquiry must retain depends on its consumers.** For each declared class of operations there is a coarsest sufficient retained equivalence (Myhill–Nerode). It shrinks as the class grows. The formed family suffices for admissions and not for withdrawals, where dependence must also be kept (`Revision.lean`). After the critique, withdrawal is rebuilt on **justification labels** (truth maintenance): alternative support becomes expressible, re-admission restores, objection shares withdrawal's semantics, and survival remains a Book I support question (`Justification.lean`).
7. **"The subject changed" and "we were wrong" are separated by a second index, and "wrong" can be derived.** With bitemporal entries and a recency policy, "we were wrong" is a conflict between entries about one valid time; "it changed" is different values at different valid times. Token-wise correction keeps unrelated settled answers. Admitting evidence about complete histories never reopens a question; correction can (`Bitemporal.lean`, `Revision.lean`).
8. **Two preparation modules transfer byte for byte to N-r2** (`Transfer.lean`, `TransferAccounts.lean`), and several preparation results are re-proved untimed or in general form.

**A conceptual consequence.** The Owner left open whether a meaningful account of state should precede stage theory or be made intelligible by it. This work supports a specific version of the second answer. *Given histories and a declared class of consumers, an observational state is constructed rather than presupposed*: it is the class of pasts that no consumer in the class can tell apart in any future (`Revision.Fut`, `le_fut`). This is the classical Nerode–Kalman idea that state is "what of the past matters for the future". Its scope is limited. It yields an observational state relative to stated consumers, not a physical one. The transferred `Accounts` results show the extra supply a physical reading needs: a record language that separates the worlds of the family. Because the consumer equivalences form a lattice with incomparable members, the word "state" needs its consumer named.

## How the inquiry was organized

The original stage proposal covered returning conditions and irreversible change, two steps and longer processes, missing stages and unknown beginnings. The preparation added clocks, records, continuation, correction, withdrawal, objection and as-of answers. I treated these as one subject with one carrier: **runs of labelled transition systems** for histories, and **families with Book I answer fields** for what records warrant. A history here is deliberately austere. The carrier `X` is whatever the inquiry supplies as a present (a joint configuration, a formed present, a record state), and nothing says that `X` is *the* state of a physical subject. That austerity let one set of constructions serve stages, joint histories, transport, clocks and revision, and it is what made the consumer-relativity of state visible.

Quantitative and witness-sensitive claims are stated as Book I answer fields (`Cascade.Answer.Field`) or sufficiency (`Cascade.Sufficiency.SuffOn`). Where N-r2 already contains the mathematics, the modules use `Support`, `Supply`, `Family` and `Relational` directly.

## Bodies of theory, and how they changed the questions

These connections come from my standing knowledge of the literatures. **I did not re-read the sources during this session**, and I claim no fidelity beyond the stated mathematical correspondences.

- **Automata theory (Myhill–Nerode) and realization (Kalman).** Nerode equivalence is the coarsest right congruence refining acceptance. Realization theory takes state to be the information about the past that the future needs. This changed the question from "what is the smallest summary that survives change?" to "smallest for *which* consumers?" (`Fut`, `le_fut`, `summary_suffices_iff`, `fut_anti`).
- **Process algebra: CSP traces and failures, CCS bisimulation, De Nicola–Hennessy testing.** Traces make synchronous composition exact (`run_sync_iff`, `traceEq_sync`). Milner's `a.(b+c)` / `a.b + a.c` separates traces from branching (`Branching`). The critic's `a.0` / `a.0 + a.b` separates blocking from traces in the other direction (`Deadlock.blockEq_not_traceEq`). Failures sit above both (`failEq_traceEq`, `failEq_blockEq`), and key simulation sits above failures (`keySim_failEq`). The initial "ladder" became a lattice.
- **Lumpability (Kemeny–Snell) and A06.** The key system `quot` is exact for continuation-and-ending-key consumers precisely under key simulation (`lift_of_keySim`, `traces_quot`). This is the relational analogue of strong lumpability, which A06 found, in observation-conditioned form, to be the exact condition for one-step filtering. Without it the summary over-promises (`Three.quot_overpromises`).
- **Synchronizing words (Černý) and estimation from an unknown start.** Entering in the middle is a post-image. Deterministic dynamics never increase uncertainty when everything is recorded (`post_ncard_le`). Nondeterminism (`Fork.post_grows`) and unrecorded occurrences (`Hidden.hidden_steps_grow`) can.
- **Klein's Erlangen programme and Lamport clocks.** A geometry studies the invariants of its transformations, and logical clocks preserve exactly happened-before. Together they gave the invariance principle for clocks (`settled_iff_invariant`) and, with rearrangements in place of re-gradings, for duration records (`settled_by_durations_iff`).
- **Bitemporal databases.** They separate valid time from transaction time, and a correction is a later row about the same valid time. This supplied the second index the kinds-of-change record found missing, and, after the critique, the derivation of "wrong" from conflict (`Bitemporal.lean`).
- **Truth maintenance (Doyle's JTMS, de Kleer's ATMS), why-provenance, belief-base revision, argumentation.** Book I supports are minimal environments for exclusions (`exclusion_survives_iff`, `exclusion_survives_iff_labels`). The critique showed that my first dependence filter could not express alternative justification; the ATMS-style rebuild can (`Justification.lean`). AGM revision acts on closed belief *sets*, the analogue of admitted families, so it cannot express entry withdrawal; Hansson's base revision is the right comparison. Dung's credulous and skeptical acceptance supplied the objection policies.

## Results by theme

Hypotheses are part of each claim.

### Stages, return, irreversibility, missing stages, beginnings — `Runs.lean`

- `run_append_iff`: a run along `u ++ v` is exactly two runs meeting at one present. This is the untimed form of the preparation's 13.4, and it needs no `mono` premise. A word has no segment interior in which a cut could fall.
- `periodic_of_return` (stationary deterministic law), `return_without_repetition` (relation), `class_return_without_repetition` (observation class): **recurrence is a property of the law and the carrier together.**
- `potential_const_on_return`, `no_return_of_strict`, `wear_and_switch`: deterioration and on/off are two coordinates of one history.
- `between_iff` (one observed pair: no present outside `C` reachable from `x` that reaches `z`) and `throughout_iff_no_excursion` (all pairs). `throughout_of_invariant` gives a sufficient law; `invariance_not_necessary` shows it is not necessary. **Silence between observations says nothing; the law decides.** With a known number of elapsed steps, the criterion becomes bounded reachability (not formalized).
- `post_append`, `present_field_eq_post`, `beginning_field`, `post_ncard_le`, `Merge.present_settled_beginning_open`, `Fork.post_grows`.

### Joint histories and unrecorded occurrences — `Joint.lean`

- `run_sync_iff` (**trace theorem**), `exists_merge_iff`, `joinable_iff`: separately realized component histories join iff their shared occurrences agree in order. `joinable_iff` is about words and endpoints; under nondeterminism it does not assert a joint run through the *same intermediate presents* (critique).
- `Swap.endpoints_agree_no_joint`, `Swap.marginals_lose_correlation`. These verdicts are for word histories; with a supplied independence relation, `[c,d]` and `[d,c]` could be one partial-order history.
- `postObs`, `postObs_all`, `Hidden.hidden_steps_grow`: a deterministic toggle entered from a *known* beginning, with nothing recorded, leaves both presents open.

### What "the same present" means — `Ladder.lean`

- `transport_iff_keySim`, `rightSat_iff_transport`, `middleExchange_of_keySim`, `join_at_key`: untimed transport is key simulation, and it is N-r2's right saturation, so N-r2's middle exchange follows by direct proof-term reuse. The historical criterion was scoped to *formed* and optionally reachable presents, so the global `KeySim` can be refuted by unreachable junk. `KeySimOn` and `transportOn_of_keySimOn` restore that scope (critique).
- `quot`, `run_quot_of_run`, `lift_of_keySim`, `traces_quot`, `Three.quot_overpromises`, `Three.not_keySim`.
- **The lattice:** `traceEq_sync`; `Branching.trace_eq_not_block_eq`; critic's `Deadlock.blockEq_not_traceEq`; `failEq_traceEq`; `failEq_blockEq`; `keySim_blockEq`; `keySim_failEq`; `Branching.no_keySim_identifying`.
- **Formation junction: an interface, not a transfer.** `formed_at_iff` holds by definition; the critique is right that the replay's `CoupledFormation` derived formation from member laws at a shared assignment. `formedAt_conservative_iff` restores the replay's per-input form, with an admissible successor: reading configuration questions on the presents formed at input `i` is Book I-conservative exactly when no admissible configuration is deadlocked at `i`. The global `formed_conservative_iff` misses per-input deadlock (critic's `FormationProbe.per_input_deadlock`). `deadlock_invisible` and `Toggle.configurations_do_not_determine_enabling` show the loss in each direction. The conceptual statement stands as an interface: admissible configuration, enabled operation and realized transition are three carriers related by projections with stated losses. The member-law derivation remains to be transferred.

### Clocks and temporal claims — `Clocks.lean`, `Temporal.lean`

- `settled_iff_invariant`: a clock known up to re-gradings `G` settles exactly the `G`-invariant claims. **Only `id ∈ G` is needed**, and only for settled ⇒ invariant (corrected after the critique; closure was never used). Without the identity the converse fails: a clock known to run exactly one unit ahead settles dates (`ClockProbe.date_settled_ahead`). "Settled" here means settled by every possible reading. A particular reading can settle a non-invariant claim when its orbit field is a singleton; that per-record version is open.

| clock supposition | settled | not settled |
|---|---|---|
| unknown origin (`translations`) | `delay_settled_by_relative_dating` | `date_not_settled_by_relative_dating` |
| unknown origin and rate (`affine`) | `ratio_settled_by_drifting_clock` | `delay_not_affine_invariant` |
| order only (`orderOnly`) | `before_settled_by_order` | `ratio_not_settled_by_order` |

- `cross_clock_before_field`: with two clocks that agree within `ε`, order is settled exactly outside the band. One re-grading applies to all occurrences, and true times are unconstrained. Two drifting clocks, or a law on the occurrences, would change the settled class.
- `settled_by_durations_iff` (via `exists_perm_of_profile_eq`, gluing fibre equivalences): a claim is a function of the occupation profile iff it is invariant under rearrangements. Separations: `at_time_not_invariant`, `worsening_not_invariant`, `episodes_not_invariant`, `joint_not_from_marginals`.
- `failed_iff_covered`, `open_of_uncovered`. "Pending" and "unobserved" are named in prose only; the module has no `now`. Detection inside coverage is assumed perfect.

### Records — `Records.lean`

- `sat_imp_sepSat`, `Twice.shared_name_separates`, `sat_append_of_disjoint`: clauses on disjoint names combine by intersection, which is the exact condition for "project, then join" to be safe.
- `globalIds_iff_difunctional`, `satAligned_closed`: alignments induced by global identifiers are exactly the difunctional ones. Satisfaction constrains assignments only through an equality relation, which is always difunctional. Distinctness needs its own clause.
- `unknown_eq_union`, `Corroboration.count_fields`. **Qualification:** the coverage clause there is phrased in both sources' names, so coverage attribution is itself supply. If coverage is attributed to one source in its own names, the content forces the alignment (`RecordsProbe.own_coverage_forces_alignment`). Coreference of occurrences is not corroboration of evidence. Under a fault policy, a copy and an independent report give different *present* answers before any withdrawal (`RecordsProbe.corroboration_changes_present_answer`).
- `silence_settles_iff`, and `silence_with_misses`, which holds by construction. Bounded-miss or probabilistic detection is the informative rival.

### Revision — `Revision.lean`, `Justification.lean`, `Bitemporal.lean`

- **Retention.** `Fut`, `le_fut`, `summary_suffices_iff`, `fut_anti`, `fut_withdraw_iff_profile`. For each declared class there is a unique coarsest equivalence, and it is antitone in the class. The *incomparability* of consumer equivalences is shown in the lattice of `Ladder.lean`; within `Revision` only nesting is shown. `Redundant.profile_forgets_content` shows that keeping constraints verbatim is unnecessary *for withdrawal consumers*, and a law revision separates the same pair (`RevisionProbe.law_revision_separates`).
- **Dependence filter (first construction, kept as a special case).** `Inquiry.withdraw`, `withdraw_comm`, `exclusion_survives_iff`, `fam_admit`, `Copy.discriminator` (PA-E02's three variants), `Copy.dependence_is_retained`. The critique proved its limits: it is union-distributive, so no dependence relation expresses alternative support (`RevisionProbe.no_rests_for_alternative_support`). Re-admission does not restore, admission and withdrawal need not commute when a token is reused, and §4's objections ignored dependence.
- **Justification labels (repair).** `JInquiry`, `In`, `in_mono`, `withdraw_union`, `readmit_restores`, `admit_withdraw_comm`, `in_diff_iff` (survival ⇔ some environment avoiding the withdrawal derives the node), `exclusion_survives_iff_labels` (survival of an exclusion is a Book I support question), `objection_is_withdrawal`, `Alt.alternative_support`, `Copy.copy_vs_independent`, `Copy.upheld_objection_removes_copy`, `Copy.readmit_restores_copy`.
- **Objection.** `credulous_sub_skeptical`, `unresolved_coincides`, `Objection.three_states`: under each policy the unresolved family coincides with one of the resolved ones, and resolution separates them. Unresolved, upheld and defeated are three states.
- **Correction, re-scoped.** `Correct.correction_not_withdraw_admit` reflects one undisclosed policy: dependents are neither re-derived nor withdrawn. With re-derivation, correction coincides with withdraw-then-admit on the same example (`RevisionProbe.rederive_eq_withdraw_admit`), which is AGM's Levi identity. **The genuine difference is that dependents keep their identity and follow a declared policy**: `Correct.reference_vs_snapshot` shows that the choice between reference and snapshot copies changes the answer.
- **As-of and physical change.** `asOf_prefix`, `AsOf.present_forgets_past_answer`, `AsOf.correction_reopens`, `evidence_never_reopens`. That last result holds *on carriers of complete histories*; on a carrier of presents, evidence of repair must replace the present family. `AsOf.changed_vs_wrong` writes the separation into the correcting evidence and reopens unrelated answers by `rebase` (`RevisionProbe.rebase_forgets_unrelated`). It is superseded by `Bitemporal.changed_vs_wrong`, `conflict_only_in_wrong`, `change_recorded` and `correction_keeps_unrelated`, which derive "wrong" from a conflict about one valid time under a recency policy and keep the time-1 answer settled through the correction.

### Transfers from the preparation — `Transfer.lean`, `TransferAccounts.lean`

The splice, persistence, dated-reference, socket/body, plank (Theseus) and reading-time results of `State/Stages.lean` elaborate byte for byte against N-r2, as does all of `State/Accounts.lean`. Only module headers and namespaces were changed. `identity_not_from_position` was not transferred; it needs the historical `CascadePositive` seat fixture.

| preparation result | standing here |
|---|---|
| `Stages`, `Accounts` | **transferred verbatim** |
| `TransportCriterion.transportData_iff_keySim` | **re-proved untimed** (`transport_iff_keySim`); its scope to formed/reachable presents is restored by `KeySimOn`; the timed version remains historical |
| `TransportCriterion.Three` | **re-established untimed** (`Three.*`) |
| `Keyed.history_exchange_of_transport` | **replaced by direct N-r2 reuse** (`middleExchange_of_keySim`) |
| `Cuts.run_iff_exists_mid` | **re-proved untimed** without `mono` (`run_append_iff`) |
| `Constraint.sameName_forces_common`, `sat_append_of_disjoint` | **re-proved in general form** (`Records`) |
| `Constraint.field_admits_antitone` | N-r2's `Family.restrict_field_sub` (`evidence_never_reopens`) |
| `Menus` duration invariances | **strengthened** to an exact characterization for discrete windows; the real-time statements remain historical |
| `Constraint`/`Stamped` locality, stamped recorder, `Places`, `Joints` | **not transferred** (historical timed `Hist`) |
| Dynamics18 `TimedInput/Joint`, `Feedback`, `CoupledFormation` | **not transferred**; formation appears only as an interface |

## Answers to the connected questions, at their scope

- **State before stages, or stages for state?** Neither comes first absolutely. Return and irreversibility are relative to a supplied carrier, and the right carrier is consumer-relative. Histories together with a consumer class construct an observational state; a physical reading needs separating supply.
- **Two steps against longer processes.** Composition is exact; *summaries* are what fail to compose. Keys compose only under key simulation, and words compose but miss branching and refusals.
- **Missing intermediate stages.** These are decided by excursions of the law (`between_iff`).
- **Unknown beginnings.** The post-image determines them. The present can be settled while the beginning stays open, and unrecorded occurrences can keep the present open even from a known beginning.
- **Joint histories.** Exact through shared-occurrence agreement for word histories; endpoint or key agreement is insufficient.
- **Clocks.** The invariance principle (identity only); duration records follow the same principle for windows.
- **Records.** Shared witnesses, alignment, coverage attribution and reliability are separate supplies.
- **Revision.** Retention is consumer-relative. Justification labels give one coherent semantics for withdrawal, re-admission and objection, with survival decided by Book I supports. Correction differs from withdraw-then-admit through the identity of dependents under a declared policy. "Wrong" is a conflict about one valid time, while "changed" is a difference across valid times.
- **Formation (PA-B04/G01).** There are three carriers. Their per-input interface is proved; the replay's member-law derivation is not transferred. "State" should not name any one of them without the consumer.

## Useful failures and limits

- **Withdrawal as a dependence filter** was the first construction. The critic proved it cannot express alternative support and that it conflicts with objection semantics. It is retained as a special case (single conjunctive justification with full propagation), and the label model replaces it.
- **Correction against withdraw-then-admit** was first reported as a finding; it was the effect of a policy that keeps stale inferences. The re-derivation policy collapses the difference.
- **`rebase`** reopened unrelated answers. The bitemporal entries replace it.
- **"Ladder"** was wrong as an order claim. The consumer equivalences form a lattice with incomparable members.
- **The formation equivalence** holds by definition. It is now presented as an interface with a per-input form.
- **A first `invariance_not_necessary`** used a law with an excursion; compilation caught it.
- **Untimed throughout.** Real-time joint histories, timed transport, same-stamp order, timely-record locality and rates remain on the historical basis. Timed words and partial-order histories are the natural next carriers.
- **Supply is explicit, not discovered.** Alphabets, independence, alignments, justifications, coverage attribution, reliability, objection and copy policies, and recency are all supplied.
- **Retention uniqueness is of an equivalence, not of a representation.** No growth bounds (PA-D07) are proved. A Myhill–Nerode statement for the combined class (admission, re-admission, correction with dependents, resolution) is open.

## Critique and disposition

The critic worked from a fresh context, read the sources, built [CriticProbe.lean](CriticProbe.lean) (28 theorems, compiled against the modules) and wrote [CRITIC.md](CRITIC.md). Each objection changed the account:

| objection | disposition |
|---|---|
| 1. Dependence-filter withdrawal cannot express alternative support; destructive; objection ignores dependence | **Accepted; rebuilt** in `Justification.lean` (labels, environment edits, `exclusion_survives_iff_labels`, `objection_is_withdrawal`). The filter is kept as a special case. |
| 2. Correction and as-of results come from stale inference and `rebase` | **Accepted.** The correction claim is re-scoped (Levi identity under re-derivation; the real difference is dependents' identity and policy), and `Bitemporal.lean` derives "wrong" from conflict with token-wise correction. `evidence_never_reopens` is scoped to history carriers. |
| 3. Corroboration modelled as coreference; coverage presupposes alignment | **Accepted.** Coverage attribution and reliability are named as supplies (`Records.lean` docstrings, PA-E07 record). A Lean fault-policy model is left to the critic's probe; a support-theoretic reliability account is open. |
| 4. Not a ladder; `KeySim` lost its scope; joinability is about words | **Accepted.** Lattice with a failures rung (`failEq_*`, `keySim_failEq`); `KeySimOn` with `transportOn_of_keySimOn`; carrier qualification stated. |
| 5. Formation junction true by definition | **Accepted.** Presented as an interface; `formedAt_conservative_iff` adds the per-input, admissible-successor form. |
| Smaller: clock hypotheses, local excursion criterion, pending/unobserved, alignment wording, "no universal record" | Clock theorem now assumes only `id ∈ G`; `between_iff` added; the remaining points are re-worded above. |

Disagreement left open: the critic suggests making corroboration a theorem about fault policies. I agree it is necessary for PA-E07. I have not yet decided whether reliability belongs in Book I supply (as a premise on report tokens) or in Book III record semantics. That placement is open.

## Earlier-book proposals (separate; nothing applied)

1. **Book I: retention as a general instrument.** `Fut`, `le_fut` and `summary_suffices_iff` belong beside `Supply`'s traces and `Sufficiency`, where they generalize `cache_sound_iff` and `no_withdraw_on_families` ([record](../../../RESEARCH/records/R-20261202-a10-consumer-relative-retention.md)).
2. **Book I: entries with identity and justifications.** Book I's premise records identify premises by content, and N-r2's `InputA.constraints` are unsourced (A02). The justification-label model (`exclusion_survives_iff_labels`) is the proposed extension of Book I §9 ([record](../../../RESEARCH/records/R-20261202-a10-entry-dependence-book-i.md)).
3. **Book I/II: synchronous composition as a family operation.** `run_sync_iff` and `joinable_iff` are amalgamation results for histories with shared witnesses, related to Book II's correspondences and Book I's `pair_field_sub`.

## Connections to parallel work

- **A07** (variable subjects, identity through change) can use `globalIds_iff_difunctional` and the transferred Theseus and socket results.
- **A08** (organized conditions, feedback, Harel) meets this work at the formation interface and at synchronous composition.
- **A09** (observability) meets it at the key quotient and lumpability, at `post`/`postObs` for unknown beginnings and unrecorded events, and at coverage of silence.

## Verification

Exact foundation: N-r2. Source commit `1487703e509dd1acffe533448e7d486028aa15e1`, archive SHA-256 `4af9ec4a88af1b456d7c8780567b2c86bfcac7ac2cdcf71c7f304e43083d5ec4`, native manifest SHA-256 `3d348586edf5eb4eb9b4612e385a5260d4c61c40475501bdc74a31bd137239a8` (372 files), build key `0100a243e0214a15e1591280e1b01fbb808584aa33212ffb53b0edb3c2629dea`, Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root:

```sh
python3 -I -B scripts/research-lean.py check --base a55503a78af2507dab09d974972ab513afb0ce70 --full
```

**Result, at commit `a944d83e1869bf868aad2aa9fcba7f211e4fb4a0`:** `ok: true`. All 13 selected modules (the eleven listed above, `CriticProbe.lean` and, as local dependencies, each import) were freshly elaborated with no errors and no `sorry`. The admission audit reports only `propext`, `Classical.choice` and `Quot.sound`. Foundation: the N-r2 manifest was checked (372 files, pins equal to the lock); N's oleans were restored from the verified build and accepted by Lake's trace check, **not re-checked by the kernel in this run**. The historical preparation projects were not rebuilt. The two transfer modules are fresh elaborations of copied preparation text against N-r2, which is the transfer evidence.

During development each module was also compiled directly against the same N-r2 project (`lean -o` with the project's `LEAN_PATH`); that is not separate evidence.
