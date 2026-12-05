# Gen 9 coverage follow-up — what was read, what it changed

Commission: `COMMISSIONS/GEN9-COVERAGE/COMMISSION.md` @ `e72530306d90`. Investigator: Claude, 2026-12-02, with four readers.
Branch `research/gen9-coverage`, from the open reconciliation branch (`8f8009e05fd2`, PR #5). Foundation: locked
Books I–II Version N, archive SHA-256 `023f045e45a3603fd3925efcbc02cd70dac1260d7e9bbb3f71edf159da025e91` (verified;
`cascadelab verify-n`: 374 files, none bad). Nothing here is adopted. Case material, case identifiers, case-module names,
draws and private exchanges are kept out of this file; exact locators are in the private return to the Owner.

## 1. What the sources add or change

**Will's own thinking about the later books.**

1. *His ranking, and what he ranked.* The long passage of the pre-Gen 9 planning discussion that the first recovery only
   sampled is material Will brought in from earlier exchanges — assistant-written, chosen by him. It is the fullest
   statement of a typed-element and claims language for houses. He then placed it second: the scientific accounts
   (driving differences and resistance; transfer, storage and balance; material behavior and transitions) are "the most
   important next candidates", typed elements to develop alongside. The first recovery had the ranking without the thing
   ranked. → `R-20261202-pre-title-scheme-jobs-and-capabilities`.
2. *An organizing scheme older than the six titles*: nine jobs of the language, eight reusable capabilities beneath product
   names, and forms of participation (equipment, bodies, layers, joints, passages, boundaries, spaces). Two of them have
   no book in the later table: geometry and surroundings, and access for observation. → same record.
3. *The sixth book's subject, stated early*: claims about a house carry a source and a force (requirement,
   recommendation, explanation, limit, procedure); compliance, performance and confidence are separate questions;
   permission, existence, necessity and guaranteed performance are four strengths. → `R-20261202-claims-with-force-and-source`.
4. *Rejected criteria for state.* Before Gen 9, by the Governor's record, Will had rejected coordinate independence,
   derivability and predictive usefulness as tests of whether something is a state of a thing. His Gen 9 Book III
   formulations are attempts after those failures. → `R-20261201-n-obl-state`.
5. *Requirements that are his and were under-recovered* (consumer baseline; the first recovery used 4 of about 60 handoff
   items and credited the wrong author): when a ground fails its closed rivals reopen; an inquiry may end resolved, handed
   on or honestly bounded, and stopping is none of these; recognition before diagnosis; maintenance "need not begin with a
   diagnosed failure"; "Cascade has no nodes". → `R-20261202-reach-of-invalidation`, `R-20261202-status-of-a-line-of-inquiry`,
   `R-20261201-modular-interventions`.
6. *A caution he raised about his own sources*: the Bonsai, Uncle and Forge pictures may rest on documents he does not
   stand behind. Every later-book idea drawn from them is conditional. → `R-20261202-consumer-source-standing`.
7. *What stayed the same.* None of the ten archives holds a statement by Will about the content or order of Books III–VI.
   His Book III sequence of 2026-11-19 and his placement of "presence" stand as the first recovery reported them.

**Corrections to the first recovery.**

- The book architecture: titles were provisional in an accepted working design; "adopted by Will" first appears on
  2026-11-17; no Owner wording for any title; "strictly forward" overstates the adopted text (forward by default, back on a
  reached obstruction); several launch positions were dropped by rewording, none by refutation. → `R-20261201-historical-book-architecture`.
- The metric-observation question was deferred for sequencing, not declined, and had no register record. → `R-20261202-metric-observations-and-adequacy`.
- The adequacy criterion for Book II is an advisor discussion adopted by Will's direction and worded by the Governor, not his wording. → `R-20261201-interface-adequacy`.
- The constructed-participant *hypothesis* is Will's; the cycle-sum proposition credited to him is the Steward's. → `R-20261201-potential-differences`.
- The change-descent theorem was re-reviewed (the return holding the review was inside an unopened archive), and its
  inhabitedness hypothesis is unnecessary. → `R-20261201-descent-of-change`.
- The readout question was the one named scientific lead at launch, in Governor text, with a method and four admissible outcomes. → `R-20261201-readout-coupling`.
- A return the first recovery listed as missing (the Book I candidate r6 return, with both review stages) is inside one of the archives.

## 2. Lean (research modules outside the canonical source)

`RESEARCH/gen9-coverage/lean/Gen9Coverage/` — nine modules importing N; N is not written.

    . scripts/env.sh && scripts/provision-session.sh --full
    RESEARCH/gen9-coverage/lean/build.sh --axioms

Result (`LEAN_BUILD_AND_AUDIT.log`): 9/9 modules compile; 115 constants, 72 theorems; axioms `propext`, `Classical.choice`,
`Quot.sound` only; the audit fails on `sorryAx`. Not checked: N's own proofs (restored from the verified runtime cache);
any correspondence between these statements and the inherited ASI Lean, which was not available.

| module | recovers | established | relation to N |
|---|---|---|---|
| `ObservationCoverage` | negative observation with coverage and detection limit (planning discussion; consumer baseline) | `absent_underdetermined`, `uncovered_underdetermined`, `below_limit_determined`, `everywhere_zero_determined_iff` | over `Cascade.Answer.Field`; quantities are outside N |
| `TestContract` | a prescribed test as a contract; conflict, not culprit (planning discussion) | `all_hold_determined_false`, `single_underdetermined`, `conflict_minimal_iff`, `culprit_of_others_established`, `result_does_not_prove_prerequisites` | over N's field; companion to `Cascade.Support` |
| `KindsOfChange` | physical against guidance change; the readiness test | `physical_fields_iff`, `rectangle_silent`, `Correlated.guidance_act_changes_physics`, `Compliance.silent_and_conclusion_changes` | N's conservativity (`Field.comp`, `Field.eq_iff_forall`) on two coordinates |
| `Withdrawal` | outcomes of a failed ground (consumer baseline D3–D5) | `no_reversal_of_withdraw`, `stands_or_reopens`, `reopened_iff_essential`, `reopened_set_iff`, `SameFamily.withdrawal_differs` | uses `Cascade.Support.fam`, `Excludes`, `Essential`, `field_anti`; premises as in N; "reverse" shown unreachable by withdrawal alone |
| `JointBearing` | reviewer's boundary fact and transfer remarks (Book I r6 review) | `member_law_worldfree`, `member_transfer_of_subset`, `collective_transfer_of_eq`, `collective_law_iff_conclusion`, `Dependent.alternatives_mixed`, `Collective.inclusion_fails` | bare account families; N has no set-valued reference |
| `RegisterExpansion` | the missing link between register growth and Book II verdicts | `no_successor_iff`, `field_eq`, `closed_necessary`, `Control.reopens` | restates Gen 9 `Extends` (relation part) on sets; uses `Field.congr` |
| `Quantities` | thresholds; aggregate against per-source readings; reference-freedom; readout loading | `value_of_chain₂`, `band_independent_spurious`, `profile_separates`, `aggregate_not_sufficient`, `sign_fourth_factors`, `value_fourth_not_factor`, `readout_exact_iff`, `recorded_instance` | outside N (ordered field); field used for the status statements |
| `ChangeDescent` | instance-free change descent (Book I r6 review) | `resolves_iff_factor_self`, `change_descends_iff`, `descended_unique_on_image`, `no_conflating_pair_iff` | sharpens the use of `Cascade.Observation.resolves_iff_factor`, whose `[Nonempty A]` is needed in general and not when answers are record values |
| `Concerns` | function against bearer continuity (Gen 8 docket) | `carried_determined_of_preserved`, `Radiator.function_carried`, `Radiator.bearer_inapplicable`, `Merge.two_answers`, `carried_comp` | over N's field with `Option` for "no answer"; N's own inapplicable answer not used |

Changed in translation: the Gen 9 statements used four statuses on predicates `F : σ → Prop`; here they are stated on N's
answer field (`Determined … True/False`, `Underdetermined`), by the dictionary proved in the first recovery
(`Gen9Recovery.Statuses`). `readout_exact_iff` needs fewer hypotheses than the paper derivation (no sign conditions on three
conductances). `change_descends_iff` drops a hypothesis.

## 3. New mathematics still open

| question | established | first unresolved step | record |
|---|---|---|---|
| Does a ratio of two readings force a quantity into the account? | thresholds and bands on one quantity do not (chain law) | a precise class of ratio queries; the general k-threshold and interval-supply statements are unproved here | `R-20261202-metric-observations-and-adequacy` |
| Reach of an invalidation beyond premises | outcomes at premise grain; no reversal by withdrawal | an object for a past communication, so that dependence on a ground is membership in its supports | `R-20261202-reach-of-invalidation` |
| House change against correction | kind is not a function of the family change (argued); guidance acts on two coordinates (Lean) | two time indices; N has neither | `R-20261202-kinds-of-change` |
| Does elapsed time reopen an inquiry? | an inherited witness on each side | the choice of coverage reading; needs Book III time | `R-20261202-status-of-a-line-of-inquiry` |
| What must a retained key keep? | inherited four-level hierarchy (not re-checked) | the three-question example over N with pairwise distinct coarsest keys | `R-20261202-consumer-relative-keys` |
| Summaries sufficient for revision | smallest counterexample (Lean) | a withdrawal square for a summary keeping support multiplicity | `R-20261202-summaries-under-revision` |
| Is the hold set a sufficient summary of a member? | inherited adverse result (not re-checked) | two relations with equal hold sets and different parallel zero-flow sets under one source | `R-20261201-port-hold-slip` |
| Which operating states suffice for an organizational question? | per-source profile separates two organizations; aggregate does not (Lean) | a resolving-set notion for states | `R-20261202-per-state-readings` |
| Split and expiry of a concern | function/bearer discriminator; merge gives two answers (Lean) | which after-bearer inherits a bearer concern is a choice; expiry needs time | `R-20261202-concern-transport` |
| Detection limits and duration | point-wise coverage theorems (Lean) | an observation interval with response delay; where the limit lives | `R-20261202-observation-coverage-and-detection` |

## 4. Account of the sources

**Planning passages.**

| source | read | result |
|---|---|---|
| Pre-Gen 9 plan, the passage sampled before (the material Will brought in, through his stated priority) | in full, by the lead | three new records, six amendments, three Lean modules; attribution of the passage clarified |
| Consumer-capability baseline (Module VI) | in full | under-recovered and misattributed before; five new records, eight amendments |
| Book IV source-and-reuse map, long table rows | in full | qualifications lost to truncation restored in five Book IV records |
| Shared generalization findings | in full | two new records; five amendments; inherited Lean it cites was not available |
| Gen 8 governance docket | in full | contains mathematics after all: concern transport, intervention forms |
| ASI sourcebook and migration entry | result-bearing sections in full; migration mechanics skimmed | Owner corrections on state; unconsulted inherited modules named |

**The ten archives.** Every member was hashed against the folder; a member counted as a duplicate only when byte-identical to a folder file already covered.

| archive (sha256, first 16) | members | byte-identical to covered folder files | disposition |
|---|---|---|---|
| Book I return of 2026-11-18 (`39e4f08a22f97e8f`) | 39 | 32 | 7 unique are earlier versions of governing and current-state files; no mathematics beyond the folder |
| Governance correction return (`cc453748c19a3cd5`) | 20 | 2 | governance only (one line each in the private return) |
| Governance restoration return (`015e4b540d672f19`) | 8 | 0 | governance; source of the restored seven-term interaction clause |
| Status archive of 2026-11-15 (`3d2c2e172ffd0a26`) | 156 | 130 | early versions; confirms the launch state |
| Case-population finalization return (`2c0362f6ba72e17b`) | 37 | 1 | case-bank material: accounted for by category, not read; its account and checkpoint hold no mathematics or later-book statement |
| Launch package (`6e7ccbab6662cd56`) | 108 | 96 | holds the launch strategy (internal version 5), not otherwise in the folder: source of the architecture corrections |
| Setup return (`b3ca8add9d70f10a`) | 144 | 128 | as the launch package; confirms the Book I Lean entry was a stub |
| Governor assessment archive for the Book I populated-higraph return (`d0e0204f41ebbe4b`) | 688 | 518 | 170 unique members are 64 distinct contents; holds a Book I return the first recovery listed as missing, with both review stages; machine dumps and logs noted, not read; one draw-rule file not opened (protected) |
| Governor assessment of the first Book II return (`ea565670c531a9a4`) | 2 | 0 | both members identical to members of the previous archive |
| Governor assessment archive for the second Book II return (`9202deac1f38fdf0`) | 917 | 721 | 196 unique: Governor assessment, crosswalk, an unissued closeout commission, reviewer probes and pre-repair Lean; four machine dumps noted, not read |

Unread or unavailable: machine dumps and build logs inside the archives (noted only); case texts and keys (protected);
the inherited ASI Lean modules that the generalization record and sourcebook cite; the texts of the first three strategy
versions; the third "intervention form", which every source leaves unnamed.

## 5. Findings and their outcomes

65 findings from the four readers (Z1, Z2: assessment archives; Z3: launch, setup and governance archives; P: planning
sources), plus the lead's reading of the planning passage (outcomes in §1). Type: NEW, or CORRECTS / QUALIFIES / CONFIRMS
an item of the first recovery.

| id | finding | type | origin | imp. | outcome |
|---|---|---|---|---|---|
| Z1-01 | The change-descent equivalence was independently re-derived and reviewed; its `Nonempty` hypothesis is unnecessary | CORRECTS | reviewer | low | amended `R-20261201-descent-of-change`; Lean `ChangeDescent` |
| Z1-02 | A member law whose attribute does not vary with the account cannot tell joint bearing from alternatives | NEW | reviewer | medium | amended `R-20261201-joint-bearing`; Lean `JointBearing.member_law_worldfree`, `Dependent.*` |
| Z1-03 | Member transfer needs only that every account includes `T`; collective transfer needs the exact set | NEW | reviewer | medium | amended `R-20261201-joint-bearing`, `R-20261201-aggregate-transport`; Lean `JointBearing` |
| Z1-04 | A member law can rule out a several-bearer account; the first positive control was not what its prose said | QUALIFIES | reviewer finding L-M2 with c | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z1-05 | Candidate-set agreement: sharper classes, one unstated negative, one replaced statement | QUALIFIES | reviewer scratch | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z1-06 | Standing of r6 at return: what was and was not independently reviewed or exercised | QUALIFIES | Steward account and reviewer | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z1-07 | Book II boundary: who originated the adequacy criterion, and the exact held questions | QUALIFIES | Advisor discussion with Will | low | amended `R-20261201-interface-adequacy` (origin corrected) |
| Z1-08 | Crosswalk Book I (1March06) × Book II (2March01): no rebase, with five consumption rules | CONFIRMS | Governor | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z1-09 | 1March07 commission text: release-evaluation design and declared exclusions | CONFIRMS | Governor | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z1-10 | Intake A, B, C: placement record confirms standing and what Will left open | CONFIRMS | Will | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z2-01 | The "2March02 Closeout 01" commission exists only in this archive; it was never fielded | QUALIFIES | Governor | low | noted in `R-20261201-exhaustiveness-scope` and `R-20261202-metric-observations-and-adequacy` (closeout never issued) |
| Z2-02 | Bearer-register expansion was never connected to account-family expansion | QUALIFIES | Governor | medium | amended `R-20261201-exhaustiveness-scope`; Lean `RegisterExpansion` |
| Z2-03 | The Governor did not decline the metric question on its merits; it deferred it for sequencing | CORRECTS | Governor | medium | new `R-20261202-metric-observations-and-adequacy` (disposition corrected: deferred, not declined) |
| Z2-04 | The metric-observation question has no Research Register record; the archive supplies the discriminator the recovery said "nobody has checked" | NEW | reviewer C | high | new `R-20261202-metric-observations-and-adequacy`; Lean `Quantities` (thresholds); ratio shape open |
| Z2-05 | Aggregate reading versus one-source-at-a-time readings: a pooled summary across operating states | NEW | evidence-first reader | medium | new `R-20261202-per-state-readings`; Lean `Quantities.profile_separates`, `aggregate_not_sufficient` |
| Z2-06 | A reinterpretation to the trivial reading is a withdrawal; the first populated reinterpretation failed for that reason | QUALIFIES | reviewer C | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z2-07 | The adequacy sentinel failed three times in three different ways before its accepted form | QUALIFIES | reviewer A | medium | amended `R-20261201-interface-adequacy` |
| Z2-08 | Reviewer A's nine probes of the first law layer: all absorbed; the failed controls | CONFIRMS | reviewer A | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z2-09 | Case-model encoding hazards found by reviewer C's probes, and a verdict that flipped with the breadth of a law | QUALIFIES | reviewer C | medium | amended `R-20261201-conclusion-in-premise` |
| Z2-10 | The Governor's five reopening conditions for the 2March02 findings | NEW | Governor | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z2-11 | Later-book placements stated in the applications document | CONFIRMS | Steward | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z3-01 | The launch strategy is v5 = v4 plus three administrative insertions; the six titles and §7 are byte-identical to v4 | CONFIRMS | Governor | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z3-02 | Launch statements that v8 dropped or reworded, beyond the one sentence the first recovery reports | QUALIFIES | Governor draft accepted at l | medium | amended `R-20261201-historical-book-architecture`, `R-20261201-running-correspondence` |
| Z3-03 | The readout-versus-conserving-junction investigation was the one named scientific lead at launch, in Governor text | QUALIFIES | finding — Steward | medium | amended `R-20261201-readout-coupling`; Lean `Quantities.readout_exact_iff` |
| Z3-04 | "Strictly forward" overstates v8; and Note E was not left unchanged | CORRECTS | recovery wording | medium | amended `R-20261201-historical-book-architecture` |
| Z3-05 | Standing of the launch strategy: an accepted working design; "adopted by Will" first appears at v8 | QUALIFIES | Governor | medium | amended `R-20261201-historical-book-architecture` |
| Z3-06 | Version chronology: v6 was never placed; v5 bytes were replaced directly by v7 | CONFIRMS | Steward | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z3-07 | The maintained Lean tree at the end of Gen 9 is the launch tree: Book I is also a stub | QUALIFIES | Governor | low | amended `R-20261201-historical-book-architecture` |
| Z3-08 | Launch FUTURE_PLANNING and launch queue: nothing lost; the 4.0.0 endpoint postdates launch | CONFIRMS | Governor | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| Z3-09 | Two readiness statements: one exists only in the launch rules; one inherited clause was cut at launch and restored the same day | NEW | Governor preparation text | low | amended `R-20261201-interaction-from-organization` |
| Z3-10 | Smaller discrepancies in the first recovery's chronology | CORRECTS | recovery wording | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-01 | The consumer handoff was used at 4 items of about 60, with the wrong origin and no firmness tags | CORRECTS | Steward | high | new `R-20261202-consumer-source-standing` (attribution and tags corrected) |
| P-02 | Withdrawing a ground: three outcomes per conclusion, rivals reopen, and reach across emissions | NEW | Will | high | new `R-20261202-reach-of-invalidation`; Lean `Withdrawal` |
| P-03 | Eight kinds of change; N's act trichotomy is too coarse to carry them | NEW | Steward | high | new `R-20261202-kinds-of-change`; Lean `KindsOfChange` |
| P-04 | Results of looking: seven non-ordinary results, four readings of "expected, not found", detectability | NEW | Steward | medium | new `R-20261202-observation-coverage-and-detection`; Lean `ObservationCoverage` |
| P-05 | Closure is plural; stopping is not closing; does elapsed time reopen? | NEW | Will | medium | new `R-20261202-status-of-a-line-of-inquiry`; amended `R-20261201-knowledge-deterioration` |
| P-06 | Collapse of kind: three distinct inferences, and why the weaker claim must be kept | NEW | Will | medium | amended `R-20261201-n-obl-time` |
| P-07 | Identity and relation as withdrawable, attributed premises | NEW | Steward | medium | amended `R-20261201-provenance-and-defeasibility`, `R-20261201-merge-bearer-tokens` |
| P-08 | What an emission may assert: exact, not merely sound; qualifiers travel; the floor is undecided | NEW | Steward | medium | folded into `R-20261202-claims-with-force-and-source` (source cited); exactness of an emission not separately recorded |
| P-09 | Reusable approved content applies by presupposition; a library must be keyed by fields, not answers | NEW | Will for the idea | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-10 | "Told" is five facts; an emission is bound to the account state it was made from | NEW | Will | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-11 | Forge: verification against a requirement, the perishable interval, cross-grain interleavings | NEW | CCR Steward for the behaviou | medium | amended `R-20261201-visibility-legibility`, `R-20261201-performance-norms`; interleavings not recorded (conditional on source standing) |
| P-12 | Concerns under change: response identity, consequence transport, split/merge/expiry — and the radiator discriminator | NEW | Governor | high | new `R-20261202-concern-transport`; Lean `Concerns` |
| P-13 | Maintenance as an intervention with no diagnosed failure; three intervention forms, the third unrecovered | NEW | Will | medium | amended `R-20261201-modular-interventions` |
| P-14 | Other docket items with mathematical content (compact) | NEW | Governor | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-15 | Answers CCR says are needed before dependent reliance (§12), as premises on any consumer-derived record | NEW | Steward | medium | new `R-20261202-consumer-source-standing` |
| P-16 | Hold sets: the series half and the letter Z are inherited; equal hold sets do not determine joint rest | QUALIFIES | Steward | high | amended `R-20261201-port-hold-slip` (precise target left open) |
| P-17 | The junction/port "bridge" was proposed without reading the companion's own `Operating.Bridge` or the feedback solver | QUALIFIES | Steward | high | amended `R-20261201-readout-coupling`, `R-20261201-port-relation-generality` |
| P-18 | Constructed participants: attribution, and a second failure of the reference-free premise | CORRECTS | Will for the constructed-par | medium | amended `R-20261201-potential-differences` (attribution corrected); Lean `Quantities.sign_fourth_factors` etc. |
| P-19 | Leads and "does not supply" notes in B4M §1 rows that no first-recovery record carries | NEW | Steward | medium | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-20 | The storage bracket law has an inherited Lean precedent the outline did not open | QUALIFIES | Governor | high | amended `R-20261201-storage-bridge` |
| P-21 | Three retained worked comparisons: separate window summaries lose overlap | NEW | Governor-maintained shared r | medium | amended `R-20261201-history-summary-cost` |
| P-22 | What a key at a cut must retain depends on the consumer: a checked hierarchy | NEW | Steward results | high | new `R-20261202-consumer-relative-keys` |
| P-23 | Revision of a summary: answers are not enough, and the commuting squares that are proved | NEW | Steward results | high | new `R-20261202-summaries-under-revision` |
| P-24 | Pooling, marginals and slices: confirmations with one sharper statement | CONFIRMS | Steward results | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-25 | Time and events: endpoints do not fix durations; an event instant has two sides; a shared edit must propagate | NEW | Steward results | medium | amended `R-20261201-n-obl-time` |
| P-26 | Recovering an edited member from an aggregate; the dead zone | NEW | Steward results | medium | amended `R-20261201-port-hold-slip`, `R-20261201-balance-closure` |
| P-27 | The inherited inquiry planner is a test tool only | NEW | Will | low | amended `R-20261201-minimal-resolving-observations` |
| P-28 | Will's corrections on what counts as intrinsic state | NEW | Will | high | amended `R-20261201-n-obl-state` |
| P-29 | Order is not time; resets; elapsed duration is not supplied by discrete steps | CONFIRMS | Governor | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-30 | Inherited coupling and formation results the first recovery did not carry | NEW | Governor | medium | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-31 | A discrete flag not determined by the continuous solution | NEW | Governor | medium | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-32 | Unconsulted external mathematics with a stated job | NEW | Governor | medium | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-33 | Nested grains as an ultrametric; other preservation modules with later-book shape | NEW | Governor | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
| P-34 | Standing notes that affect how any inherited ASI result may be cited | CONFIRMS | Governor | low | no register change: confirms the existing account or a low-importance qualification (detail in the private return) |
