# State, time and history · Theorems and proof commentary

The general statements and worked cases below give hypotheses, Lean names, proof ideas and instances that show why the hypotheses matter. The library entry is `../lean/BookIII.lean`. The six historical consumer modules live in `../replay/Dynamics18/bookiii_hist/`. [The abstract account](BOOK_III.md) develops questions about organized wholes independently of the worked models.

**Reading the result blocks.** *Claim* is the statement in plain words. *Premises* lists what is assumed. *Lean* is the declaration. *Idea* is the proof in a sentence. *Why the premise matters* is an example in which dropping it makes the claim false. Short names are relative to the namespace named at the head of each chapter.

**What "determined" and "open" mean.** Throughout, a *family* Γ is a set of admissible cases, a *question* q is a function on cases, and the *answer field* is the set of answers q takes on Γ (Book I: `Cascade.Answer.Field`). For a deterministic record, fixing its value restricts the family to a *fibre*. Sections 7A and 12 also treat records as constraints on histories. The answer is *determined* on a fibre when the field there is one value, *underdetermined* when two realized cases answer differently. A record *suffices* for q on Γ when q is a function of the record there (`Cascade.Sufficiency.SuffOn`). Book III changes none of this. It takes the cases to be histories.

---

## The house example

One furnace, observed over the clock interval [0, 15].

A **present** of the furnace has a thermostat call (on or off), a controller phase (idle, trial, run, lockout) and a burner (on or off), with two further fields not used here. A present is *formed* when the burner is on exactly in phase run and the controller is out of idle only under a call. **Operations** have guards and effects: *callOff* needs the call on and sets call off, phase idle, burner off; *callOn* needs the call off; *attempt* needs call on and phase idle and moves to trial; *ignite* needs trial and moves to run with the burner on. Between operations a formed present persists unchanged over any interval. These are the historical definitions (`Pres`, `Formed`, `Pre`, `post`, `Ev`, `fur`), carried verbatim.

The furnace starts at s₀ = (call on, idle, burner off) and holds it on [0, 4]. **At clock reading 4 four operations are recorded: callOff, callOn, attempt, ignite.** The last present is then held to 15. The question is the total firing time over [0, 15].

That is the whole example. It is used in every chapter: for what a record leaves open (§2), for when an unordered record is enough (§3), for places at one clock reading (§1), for cuts and joints (§4), for keys (§5), for recorders (§7), for order without time (§8), and for the evaluator (§9). A second example, a basin whose level moves between 6 and 10 over [0, 4], carries the chapter on time (§6).

---

## 1. Histories, logs and places

*Namespace `Cascade.History`. Modules `BookIII/History/Log.lean`, `Places.lean`. Order-only: time is any linear order.*

A **history** over [a, c] from x to y is the historical inductive datum `Hist`: a finite sequence of *segments* (a profile on an interval, admissible for the interval law) and *occurrences* (a typed step at one instant), ending at y. Its **log** `ops` is the list of (stamp, operation) of its occurrences in order. It **visits** a present v at time t when some piece has v at t.

**1.1 The log is a lawful chain.**
*Claim.* The operations of a history's log, in order, form a chain of typed steps from its start to its stop; the stamps are nondecreasing and lie in the span.
*Premises.* For the chain: segments do not move the present (`SegmentsConstant`), as in the furnace.
*Lean.* `stepChain_ops`, `ops_sorted`, `ops_bounds`.
*Idea.* Induction on the history; a segment contributes nothing to the log and, when constant, nothing to the chain.
*Why the premise matters.* If a segment may move the present, the present before an occurrence need not be the one after the previous occurrence, and the log alone is not a chain. The basin is such a dynamics.

**1.2 Places at one clock reading** (first draft 9.5).
*Claim.* The presents a history visits at a clock reading t are exactly the entries of its *column* at t: the present before the first occurrence stamped t, then the present after each. With m ≥ 1 occurrences stamped t there are m + 1 places. With none, exactly one present is visited.
*Premises.* t lies in the span.
*Lean.* `visits_iff_mem_column`, `column_length`, `occsAt_linked`, `visits_unique_of_no_occurrence`.
*Idea.* The occurrences stamped t are consecutive and linked (each starts where the previous ended); the source's `visits_iff_side` identifies the visited presents with their sides.
*Why the premise matters.* Outside the span nothing is visited (`no_visit_outside_span`), so "exactly one present" is false there.

**In the house.** At clock 4 the fire-then-release history stands at s₀, then trial, then run, then (call off, idle), then s₀ again: **five places, four presents** (`Furnace.column_fireThenRel`, `Furnace.repeated_present_two_places`). So a place is a position (t, j), not a present, and a count of the presents seen at t undercounts the places. The two histories of the house have the same presents at clock 4 up to order and different *last* places (`Furnace.last_places_differ`); the continuation after clock 4 starts from the last place. This is used three times below.

---

## 2. The furnace at clock 4 as an answer field

*Namespace `Cascade.History.Furnace`. Modules `BookIII/Furnace/Orders.lean`, `Field.lean`.*

**2.1 Exactly two of the 24 orders are lawful** (first draft 11.1).
*Claim.* Of the 24 orderings of {callOff, callOn, attempt, ignite} from s₀, exactly two are chains of typed steps: *callOff, callOn, attempt, ignite* (release, then fire) and *attempt, ignite, callOff, callOn* (fire, then release). Any history from s₀ whose log is those four entries at one stamp, in some order, has one of these two ordered logs.
*Premises.* None beyond the model.
*Lean.* `exactly_two_of_24`, `lawful_orders`, `ops_of_bucket`.
*Idea.* An executable `run` is proved equal to chains of the source's `Ev` (`run_eq_some_iff`); the 24 cases are then evaluated by the kernel. The enumeration uses no axiom at all.
*Note.* The first draft checked this with a Python transcription of the guards. The check is now of the Lean model itself, and it is exhaustive.

**2.2 The answer field.**
- **Family.** `family`: the histories of the furnace over [0, 15] that start at s₀.
- **Observation.** `unorderedLog`: the multiset of timed entries. Its value here is `recordAtFour`, the four entries at stamp 4. The fibre is `atFour`.
- **Question.** `firingTime`: the total time the burner is on over [0, 15].
- **Provenance.** A recorder that stamps entries and does not keep the order of entries sharing a stamp.

*Claim.* On that fibre the answer field of the firing time is **{11, 0}**: both values are realized, and no other. The firing time is a function of no reading of the unordered record.
*Lean.* `field_at_four`, `underdetermined_at_four`, `not_factors_through_unorderedLog`.
*Idea.* By 2.1 a member of the fibre has one of two ordered logs; the source's log scan evaluates each.

**2.3 What further information suffices.**
*Claim.* Each of the following determines the firing time:
1. the ordered log, on the whole family (`suffOn_orderedLog`);
2. the order of the burner-relevant entries only, here whether *callOff* came before *ignite*, on the whole family (`suffOn_monitor`, `monitor_field_at_four`);
3. on this fibre only, the burner at the stop time: on means 11, off means 0 (`suffOn_stopBurner_at_four`).

The third is the cheapest and the least general: it is one bit read at 15, and it is sufficient because of 2.1, not in general.

**2.4 The same record, another question.**
*Claim.* On the same fibre the total time under thermostat demand is determined: **{15}**.
*Lean.* `demand_field_at_four`.
*Why it is here.* The same four unordered entries leave one question open and settle another. Which is which is the subject of §3.

---

## 3. When an unordered same-clock record suffices

*Namespace `Cascade.History`. Module `BookIII/History/Log.lean`; furnace instances in `BookIII/Furnace/Bucket.lean`.*

Let q be a quantity on presents that is kept on segments and has a **step law**: its value after an occurrence of operation o is g_o of its value before. Write `after g β l t` for β pushed through the entries of the log l stamped at or before t. Away from stamps, the tracked value of a history at t is `after` of its log (`value_of_visit`).

**3.1 The first draft's Proposition 11.2 is false as written.**
The draft stated: *if two histories have the same start value, the same stamps, the same multiset of operations at each stamp, and at each stamp the composites of the step maps agree at the value reached, then they spend the same time in every condition on q.*
*Counterexample.* Two histories that hold "burner on" with no occurrence, one over [0, 1] and one over [0, 2]. Same start value, no stamps, empty multisets, nothing to compose. They fire for 1 and for 2.
*Lean.* `Furnace.window_premise_needed`, `Furnace.no_bucket_criterion_across_spans`.
*Missing premise.* One common span. The draft's proof compares scans "from the start value" and never says to where.

**3.2 The repaired criterion, and it is exact.**
*Claim.* For two histories over **one** span [a, c]: they spend the same time in every condition on q over every window **if and only if** at every interior time that is a stamp of neither, the tracked values agree.
*Premises.* q kept on segments of both; a step law for q; one span.
*Lean.* `timeIn_iff_of_after_eq` (if), `after_eq_of_timeIn_iff` (only if).
*Idea.* (If) the two time sets differ only on the finitely many stamps. (Only if) around a stamp-free time there is a gap free of stamps on which each tracked value is constant (`value_in_gap`); ask how long the first history's value is held on that gap.
*What dropped out.* The draft's premises "same stamps" and "same multiset at each stamp" are not needed. Only the value reached matters.
*What must not be dropped, restated in the second pass.* The converse quantifies over EVERY observation window. Equal durations over the whole span alone lose timing: a channel on during the first half of the span and another on during the second half spend the same whole-span time in every condition, and a first-half window separates them. The quantity must be kept on segments and obey the step law.

**3.3 Commutation is sufficient and is not the criterion.**
*Claim.* If the two logs are permutations of each other and the step maps of the logged operations commute, 3.2 applies (`timeIn_iff_of_perm_commute`). The converse fails: two step maps can fail to commute and still agree at the value reached (`after_eq_without_commuting`).
*In the house.* The call's step maps do **not** commute (`Furnace.call_maps_do_not_commute`): callOff then callOn leaves the call on, callOn then callOff leaves it off. Yet both lawful orders at clock 4 leave the call on (`Furnace.demand_after_agrees`), so the demand time is determined (2.4, and `Furnace.demand_timeIn_iff` for every condition and window). For the burner the two composites differ at the value reached, on after one order and off after the other (`Furnace.firing_after_differs`), and that, not non-commutation, is why the bucket leaves the firing time open.

The draft's sentence "the non-commuting pairs are exactly … that is the precise reason this bucket is not enough" should be withdrawn. Non-commutation is where one looks; disagreement at the reached value is the reason.

---

## 4. Cutting and joining

*Namespace `Cascade.History`. Modules `BookIII/History/Cuts.lean`, `Joints.lean`.*

**4.1 A run over [a, c] is two runs meeting at one present** (first draft 13.4).
*Claim.* For a ≤ b ≤ c, x runs to y over [a, c] iff there is a present w with x running to w over [a, b] and w to y over [b, c].
*Premises.* The interval law restricts to subintervals (`mono`), for the forward direction.
*Lean.* `run_iff_exists_mid` (forward is the source's `Run.cut`).
*Why the premise matters.* `no_cut_without_mono`: a law that depends only on the interval and glues at shared endpoints, without `mono`, has a run over [0, 2] and no pair of runs over [0, 1] and [1, 2] at all.

**4.2 Where a cut must split a segment.**
*Claim.* A history decomposes *exactly* at t, into two histories whose concatenation is that history as data, iff t is in the span and not strictly inside one of its segments. Inside a segment every cut refines the segment.
*Lean.* `exact_cut_iff`, `no_exact_cut_inside_segment`.

**4.3 The middle of a cut** (first draft sketches S1, S2).
*Claim (S1).* If no occurrence is stamped t, any two cuts at t that visit what the history visits have the same middle present.
*Claim (S2).* At every time of the span there is a cut whose first part carries no occurrence stamped t; and any two such cuts have the same middle, namely the first place of the column at t.
*Premises.* S2: the present before a typed step is formed.
*Lean.* `S1_cut_middle_unique` (the draft's statement verbatim), `exists_cut_earliest`, `earliest_middle_unique`, `earliest_middle_eq`.
*Why the premise of S1 matters.* At a stamp the middle is not unique: the release-then-fire history cuts at clock 4 through s₀ and through the present after the release (`Furnace.cut_middle_not_unique_at_stamp`).

**4.4 What names a joint.**
The first draft conjectured (its gap 14d) that a decomposition "at the same joint" is unique, with no further premise.
*Refuted when the joint is named by time and present.* The fire-then-release history is at s₀ twice at clock 4 (§1). It decomposes at (4, s₀) with a first part carrying no occurrence and also with a first part carrying all four (`Furnace.joint_by_present_not_unique`). The number of occurrences in the first part does not name the joint either (`Furnace.occurrence_count_not_enough`).
*Repair.* A joint named by its **position**, the number of pieces before it, names one decomposition (`append_cancel_of_pieces`).

So "rejoin, then cut" is the identity only for joints carried as positions. A time, a present, or both, are not enough when a present recurs at one clock reading.

*Two different uniqueness statements; scope restated in the second pass.* 4.3 says an earliest-side cut exists and that its MIDDLE PRESENT is forced, under the stated premises. It does not say the two parts are unique. Uniqueness of a full exact decomposition is 4.4: the joint is fixed, and the two decompositions have the same number of prefix PIECES, segments counted as well as occurrences. Any summary that says "the cut is unique" has dropped one of these.

---

## 5. Joining through a key

*Namespace `Cascade.History`. Modules `BookIII/History/Keyed.lean`, `Transport.lean`; the first draft's `BookIII/Draft/Span.lean` unchanged.*

A prefix reaches a present; a continuation was recorded from a present. If only a **key** of the middle present is kept, when may the two be joined?

**5.1 The draft's two criteria are Book I's middle exchange.**
*Claim.* The draft's unkeyed criterion `MixClosed` is `Cascade.Relational.MiddleExchange` for the two legs. The keyed criterion `KMixClosed` is the *same* middle exchange, for the right relation that also reports the key.
*Lean.* `mixClosed_iff_middleExchange`, `kMixClosed_iff_middleExchange`; `joint_iff_comp`, `rejoin_iff_viaValue` identify the draft's `Joint` and `Rejoin` with Book I's composite through witnesses and through values.
*Consequence.* The draft's §15 needs no vocabulary of its own. "Keyed" is a choice of right relation, not a second criterion.

**5.2 A third sufficient condition for Book I §6.**
Book I gives two local conditions for middle exchange, right saturation (`RightSat`) and left saturation. The draft's right transport is neither.
*Claim.* `RightSatOn R h S`, right saturation required only at middles the left relation actually reaches, implies middle exchange and keeps the actual left witness. It is implied by `RightSat` and strictly weaker.
*Lean.* `me_of_rightSatOn`, `rightSatOn_of_rightSat`, `rightSatOn_strictly_weaker`.
*Standing.* A proposal for Book I §6, stated on Book I's own definitions. It is not in the assembly.

**5.3 Transport as history data** (first draft sketch S3).
*Claim.* Under data-level transport at a key k, a reached prefix and a continuation from a present with the same key join into one history: the actual prefix, then a continuation with the same log and the same final key.
*Premises.* `TransportData D Ev k`: for any two presents with one key, the second formed, every history from the first has a counterpart from the second with the same log and final key.
*Lean.* `S3_transport_data` (the draft's statement verbatim), `transport_data`, `history_exchange_of_transport`.
*What the proof shows.* The hypothesis already contains the conclusion; S3 is one application of it followed by concatenation. The mathematical content is therefore in *when the hypothesis holds*:

- **For the furnace it holds exactly for keys that are injective on formed presents** (`Furnace.transportData_fur_iff`). Distinct formed presents are told apart by an operation enabled at exactly one of them (`Furnace.exists_distinguishing_op`), so a key that merges two of them merges presents with different futures. In particular it fails at the burner key (`Furnace.not_transportData_burner`), and the middle exchange fails there with an explicit log that no history has (`Furnace.furnace_exchange_fails`).
- **It can hold non-trivially.** Remove the blower operations; then the blower is inert, the key that forgets it is not injective, and transport holds (`Furnace.transportData_noBlower`, `Furnace.noBlowerKey_not_injOn`).
- **Sufficient:** a symmetry of the dynamics relating any two formed presents with one key and fixing the key (`transportData_of_symmetry`). **Necessary:** presents with one key admit the same logs over every span (`transportData_necessary`). *Second pass:* the necessary condition is not sufficient, and the exact condition is found; see 5.4.

**5.4 The exact criterion for transport (open problem O5, settled).**
*Module `BookIII/History/TransportCriterion.lean`.*

`TransportData` asks for the same timed operations AND the same ending key. The necessary condition of 5.3 keeps only the first.

*The counterexample, in the real history type.* Three formed presents A, B, C; segments constant, of any length; one operation, always enabled: A to A, B to C, C to C. Keys: A and B report 0, C reports 1.
- Every history from any present is matched log for log by a history from any other (`Three.logs_transport`, `Three.same_logs`).
- From A and from B, which share key 0, EVERY history over [0, 0] whose log is the one operation ends at key 0, respectively key 1 (`Three.one_step_end_keys`).
- So transport fails at this key (`Three.not_transportData`), and "equal keys admit the same logs" does not imply transport, even for one total deterministic operation with constant segments (`Three.necessary_not_sufficient`).
- The pair (one-operation log, ending key 0) is attainable from A and not from B, although the log alone is attainable from both (`Three.joint_differs_marginals_agree`).

*The criterion.* `KeySim D Ev k`: whenever w and w′ are formed with one key and an operation takes w to y, the same operation takes w′ to some y′ with the key of y. Equality of keys is a simulation.
*Claim.* For dynamics whose segments do not move the present and in which a formed present may wait over any span, transport at k holds if and only if `KeySim` holds.
*Premises.* Events relate formed presents. Sufficiency needs only that the KEY is kept along segments and that the restart present may wait wherever the original waited (`transportData_of_keySim`). Necessity needs segments that do not move the present and one time at which to run a single operation (`keySim_of_transportData`).
*Lean.* `transportData_iff_keySim`.
*Idea.* (If) copy the history piece by piece: wait where it waited, and at each operation use the simulation to step to a present with the matching key. (Only if) restart the one-operation continuation.
*Why it is informative.* It is a test on one operation and one pair of presents. The unfolding "presents with one key have the same joint set of attainable (log, ending key) pairs" (`transportData_iff_contRel_sub`) is true for every dynamics and tests nothing; it is what remains when segments move the present.

*Deterministic updates.* If an operation is enabled at a formed x exactly when a guard holds and then takes x to step(x): the criterion is that on each formed key class the enabled operations agree, and each enabled operation takes equal keys to equal keys (`keySim_iff_guard_and_key`). With no guards it is the second half alone (`keySim_iff_key_total`).
*The induced update on keys.* A key-preserving step is one that descends to a function on key values (`keyCongr_iff_descends`); read on the formed presents with the key as the one observation, this is Book I's `Cascade.Agreement.respects_iff_descends` (`keyCongr_iff_respects`). No premise is needed for keys no formed present has. There the induced update is simply not determined by the step (`Three.descended_update_not_unique`).

*Scope.*
- **Reachability.** `TransportData` and `KeySim` quantify over all formed presents with one key, reached or not. The version relative to any set of presents closed under the operations and segments is `transportDataOn_of_keySimOn` (sufficiency only).
- **Formation.** The restart present must be formed. The original start is formed because it starts a history.
- **Span.** The restart must be allowed to wait. Without `hwait` there is nothing to copy the segments with.
- **Segments that move the present.** Not covered by the local test. Thermal histories are of this kind.

*Regressions.* For the furnace the criterion is exact (`Furnace.keySim_iff_transport`); it fails at the burner key (`Furnace.not_keySim_burner`) and holds for the inert blower (`Furnace.keySim_noBlower`). Both results of 5.3 are instances.

*No amendment to Book I is proposed.* The consumer exists (`keyCongr_iff_respects`) and uses `respects_iff_descends` as it stands.

**5.5 The three-middle case** (first draft §15.2, finite check J). Middles 1, 2, 3 with keys A, A, B; left occurrences at 1 and 3, right occurrences at 2 and 3. The unkeyed criterion holds, through middle 3. The keyed criterion fails: the occurrences at 1 and 2 share key A and no middle with key A carries both. *Lean.* `KeyedCase.unkeyed_holds`, `keyed_fails`, `exchange_unkeyed_not_keyed`, `witnesses` (module `BookIII/History/KeyedCase.lean`).

---

## 6. Time

*Namespaces `Cascade.Time`, `Cascade.Time.Basin`. Modules `BookIII/Time/Threshold.lean`, `Rate.lean`, `Menus.lean`, `CutBridge.lean`, `Ladder.lean`.*

**The basin.** A level over the window [0, 4]. Three histories: `steadyOpen` holds 10 throughout; `dip` falls from 10 to 6 by time 2 and returns to 10; `peak` rises from 6 to 10 by time 2 and returns to 6. None has an occurrence.

**6.1 A threshold on a monotone piece** (first draft 19.1).
*Claim.* If the level is non-decreasing on [a, b], the status of "level ≥ θ at t" over the instants of the piece is read from the two endpoint levels: determined true iff θ ≤ level at a; determined false iff level at b < θ; underdetermined otherwise. The instants at which it holds are closed upwards: **the answer switches once**.
*Lean.* `threshold_determined_true_iff`, `threshold_determined_false_iff`, `threshold_underdetermined_iff`, `threshold_switches_once`.

**6.2 "Crosses once" is three different statements.**
The inherited phrase suggests one instant at which the level equals the threshold. Monotonicity gives neither existence nor uniqueness of such an instant.
- A **jump** crosses with no instant of equality (`jump_no_equality`).
- A **plateau** crosses with many (`plateau_many_equalities`).
- Strictly increasing gives at most one (`at_most_one_equality`); continuous with bracketing endpoints gives at least one (`exists_equality_of_continuous`); **both** give exactly one (`existsUnique_equality`).

Say "the answer switches once" for monotone pieces. Say "crosses at one instant" only with continuity and strictness as stated premises.

**6.3 Endpoints do not give durations; a rate law that is attained does.**
*Claim.* Over the non-increasing profiles on [0, 2] from 10 to 6, the time at level ≥ 8 takes **every** value in [0, 2] (`timeAbove_field_antitone`). Under the rate bound 2 it is exactly 1 (`timeAbove_field_rate`).
*Idea of the second.* A fall by exactly ρ·(b − a) under the bound ρ is a straight line (`eq_of_attained_fall`).
*For basin histories.* Three samples, at 0, 2 and 4, fix the level at every instant of an event-free basin history, so the time at level ≥ 8 is determined as 2 (`Basin.basin_levels_of_samples`, `Basin.field_above_of_samples`). Endpoints and the empty log leave it open: 4 for `steadyOpen`, 2 for `dip` (`Basin.endsAndLog_underdetermined`).
*Why the premise matters.* "Attained" is the premise. With slack in the rate bound the samples bracket the profile and do not fix it.

**6.4 Threshold menus** (first draft 21.2).
A *menu* is a set of thresholds; its record is, for each θ in it, the time at level ≥ θ.
*Claim (a).* A menu's record tells `steadyOpen` from `dip` iff the menu meets (6, 10] (`Basin.menu_separates_iff`). A sampled menu can miss it: the thresholds 4, 5, 6, 10.5, 11 give the two the same record (`Basin.sampled_menu_blind`).
*Claim (b).* `dip` and `peak` spend the same time in **every** condition on the present over [0, 4], hence agree on every menu (`Basin.dip_peak_same_time`, `Basin.menu_dip_eq_peak`). They are separated by an at-time question (the start level: field {10, 6} on the fibre of the full menu, `Basin.startLevel_field_on_menu`), by a joint question on one clock (`Basin.joint_separates`), and by the same threshold on a sub-window (`Basin.subwindow_separates`).
*Idea of (b).* `peak` is `dip` with its two halves exchanged, and exchanging two pieces of a window preserves the total time of any set (`Dur.exchange`; also `Dur.translate`, `Dur.reflect`).
*Reading.* A duration record over a window is invariant under rearrangement inside the window. It cannot answer when, in what order, or together with what.

**6.5 From cut readings to "reached θ"** (MathTest 01/02).
*Claim.* For a level monotone between consecutive cuts, "the level reached θ at some time of the span" holds iff it holds at a cut; so on such families the question factors through the cut record (`reach_iff_cut`, `suffOn_cuts`).
*Why the premise matters.* The tent obeys a rate bound, reads 0 at both cuts, and reaches 1 between them (`tent_control`). MathTest02 assumed the factorization; here it is derived from the monotone-segment premise, and the control shows a rate bound alone does not give it.
*A second sufficient premise.* A rate bound **with a margin** decides "not reached" from the cut readings (`no_reach_of_margin`).

**6.6 What order gives, what an interval gives, what a law gives.**
The earlier generations' "change ladder", as checked separations:
- *Order gives no magnitude.* The same operations in the same order, with stamps forgotten, are compatible with every firing time from 0 to 15 (`Cascade.Record.Furnace.untimed_log_field`).
- *Two readings and an interval give a finite difference and nothing between.* The difference is a function of the two endpoint readings (`finite_difference_suffOn`) and asserts strictly less than they do (`finite_difference_weaker`); the interior stays open (6.3).
- *A law gives the interior where it is attained* (6.3), *and nothing beyond its interval*: any admissible behaviour on [a, b] can be continued to any present at a later time (`forecast_free_beyond_domain`).

---

## 7. Records

*Namespace `Cascade.Record`. Modules `BookIII/Records/Statuses.lean`, `Forgetting.lean`, `Recorder.lean`, `OrderRecord.lean`; revision in `BookIII/Time/Ladder.lean`.*

**7.1 The historical findings are answer-field statuses.**
The Dynamics sources classify a finding on a record as Impossible, DeterminedTrue, DeterminedFalse or Mixed. These are, in order: the fibre is empty; the field is {true}; the field is {false}; underdetermined (`impossible_iff_empty`, `determinedTrue_iff_determined`, `determinedFalse_iff_determined`, `mixed_iff_underdetermined`, `findings_trichotomy`). Nothing about histories was used: Book I's statuses apply to any carrier. This module builds unchanged on the Phase L baseline.

**7.2 Forgetting a history down to its endpoints.**
*Claim.* If every typed step is an event of the old account and every event has a label, the endpoint pairs of histories are exactly the old completions, and reading an endpoint question on (endpoint, history) pairs changes no answer field (`endpoints_image`, `endpoint_question_field`, `expand_endpoints_field`).
*Why the premise matters.* Without label coverage a possibility disappears with no evidence against it: an old completion with no history, and a field that shrinks from {false, true} to {false} (`Unlabelled.coverage_fails`).
*Reading.* Moving from "pairs of presents" to "histories" is conservative only under a coverage premise. This is the contract under which Book III's carrier may replace an earlier one.

**7.3 Three orders.**
In the sources the log is the history's own list, so three orders cannot come apart. Here a **record** is separate data: entries in the order written, each with a valid time, an operation and a record time. Giving every entry a point valid time is a special case, and field records usually report less; §7.4 treats those.
- **Valid time**: when the occurrence is said to have happened.
- **Record-entry order** and record time: when the entry was admitted.
- **Order at one clock**: the order of occurrences sharing a stamp. A record carries it only if the recorder is *exact*.

*Claim (delay).* One record that is sound, complete with multiplicity, timely, and written in increasing record time is a record of **both** histories of the house. On it the firing time is 11 or 0 (`delayed_record_two_histories`, `delayed_record_field`). Record-entry order is not order at a clock.
*Claim (omission).* A sound record that omits entries is compatible with firing 0 and with firing 11 (`omission_leaves_open`). Silence is not evidence.
*Claim (record time).* What a record shows as of record time τ grows with τ (`knownBy_grows`). As of record time 6 the firing time is open; as of 8, if the record is exact, it is 0. Both statements are about valid time 4 (`known_at_six_open`, `known_at_eight_exact`).
*Claim (exact).* An exact record determines the firing time (`exact_record_suffices`). The recorder hypothesis that the sources left implicit is now a premise.

Ties in valid time are the bucket of §2. Ties in record time are permitted by the definition of a timely record and have no separate theorem here. *Second pass:* the earlier corpus does have a consumer for order inside one record cut (Generalizations 08 and 11, read at statement level), so this is a gap of the book and not a fact about records.

**7.4 Records without stamps.**
*Namespace `Cascade.Record`. Module `BookIII/Records/OrderRecord.lean`. [Protected case-bank assessment provenance omitted.]*

§7.3 gives each entry a point valid time. The source assessment challenged that assumption: a report gives a precedence, a bound, a reading at an instant, a statement about a window, or an average. [Protected case-bank identities and count omitted.] Each such record is a restriction of a family, and the same vocabulary applies. The family is the set of datings, onsets or readings the record admits.

- **Precedence only.** *Claim.* If a set of reported precedences is satisfiable and puts a before b, the elapsed time from a to b takes every positive value over the admissible datings. *Lean.* `elapsed_field_of_precedence`. *Idea.* Rescale the clock. *Case.* [Protected case narrative omitted.] In the neutral four-event example, the report says that `markA` precedes `markD`. Of the 24 orders of the four events the report leaves 12 (`FourEvents.twelve_of_24`); whether `markD` precedes `markB` is open (`FourEvents.fourth_before_second_open`); the one reported precedence is determined (`FourEvents.first_before_fourth_determined`) and its length is not (`FourEvents.first_to_fourth_elapsed`). The furnace's guards left 2 of 24. A law and a report restrict orders in the same way.
- **A bounded onset.** *Claim.* With "not yet at t₀, already at t₁", whether the condition was present at s is determined false up to t₀, determined true from t₁, and open strictly between. *Lean.* `onset_determined_false_iff`, `onset_determined_true_iff`, `onset_underdetermined`. [Protected case illustrations omitted.]
- **At an instant against within a window.** *Claim.* "Off at 2 minutes" does not determine "on at some time within 2 minutes", nor the reverse. *Lean.* `within_not_from_at`, `at_not_from_within`. [Protected case illustration omitted.]
- **A numbering is not an order.** *Claim.* With a hidden state that the tests themselves change, four reported readings fit two laws; the laws differ on a consequential question; knowing which test ran first settles it. *Lean.* `SequentialTest.compatible_cases`, `SequentialTest.initialResponse_open`, `SequentialTest.initialResponse_settled_by_order`. *Standing.* A stipulated model with two laws written for the purpose. It shows that the readings do not exclude an order effect. [The two finite examples in this section use the neutral names already present in the public Lean copy.]
- **Averages.** *Claim.* The averages of two logged channels do not determine the average of their product. *Lean.* `means_do_not_give_mean_of_product`. [Protected case illustration omitted.] A calendar shift is harmless for every duration question, by `Cascade.Time.Dur.translate`.

*Scope of the bounded onset, corrected in the second pass.* The three onset statements are about a family in which the condition, once present, is never lost. That is a law of the model. The record does not say it. Without it the second look settles nothing later (7A.6).

*What this section did not do.* The recorder type of §7.3 carries point stamps. The record type whose entries are constraints, with the stamped entry as a special case, is chapter 7A.

**7.5 Revision needs a standing law.**
Two entries about one valid time with different values leave no admissible case (`Cascade.Time.conflicting_entries_empty`); the same two claims at different valid times are jointly admissible (`Cascade.Time.change_is_not_conflict`). A "latest entry wins" reading gives opposite answers for the two append orders of the same two entries (`Cascade.Time.laterWins_reads_order`). The entries do not say which reading is in force.

---

## 7A. The recorder rebuilt: a record as constraints on histories

*Namespace `Cascade.Record`. Modules `BookIII/Records/Constraint.lean`, `Stamped.lean`, `Regressions.lean`, `Aggregate.lean`, `Partition.lean`; `BookIII/Furnace/AtFour.lean`. Added in the second pass. §7.3 and §7.4 stand as proved; this chapter is the type they asked for.*

**7A.1 What an entry asserts.**
A record is a list of **clauses**. A clause is read on a history together with an assignment w of the record's own names for occurrences to positions of that history's timed log (`Clause.Holds`). There are eight forms.

| Clause | It asserts | Typical entry |
|---|---|---|
| `occ n E` | the occurrence named n is in the log, and its (valid time, operation) is in E | an exact dated entry (E one pair); an onset bound (E a kind and a half-open interval); an undated mention (E a kind) |
| `precedes n m` | n comes before m in the history's own order | the reported precedence of two named occurrences; the order of two entries with one stamp |
| `distinct n m` | n and m are different occurrences | "it tripped twice" |
| `covers S L` | every occurrence with valid time in S is one of those named in L | "nothing else happened that afternoon" |
| `reading P t` | a present satisfying P is visited at t | a reading at an instant |
| `sometime P S` | such a present is visited at some time of S | a condition held within the specified window |
| `throughout P S` | every present visited at a time of S satisfies P | "ran continuously from 1410 to 1530" |
| `timeIn P s e d` | the time spent in P over [s, e] is d | a duty cycle; a time average of an on/off condition |

[Protected case-bank illustrations in the clause table omitted; abstract readings retained.]

A history **satisfies** a report when ONE assignment makes every clause hold (`Sat`). The histories a lawful family Γ admits under a report R are `Admits Γ R`, a restriction of Γ in Book I's sense. The law is Γ. The evidence is R. The question is any function on histories and belongs to neither.

*Claim (monotone).* More clauses admit fewer histories and give a smaller answer field, for every question. *Lean.* `sat_mono`, `admits_antitone`, `field_admits_antitone`; the empty report admits all of Γ (`admits_nil`).
*Claim (conflict).* "P throughout S" with "not P at t", t in S, admits no history, and then every answer field is empty. *Lean.* `conflict_empties`, `field_of_conflict`. An empty field is the report "these entries cannot all be true of one lawful history". It is not an answer.
*Claim (coverage).* On a window that misses the span of the history, a universal reading is vacuously true and an existential one is false. *Lean.* `throughout_vacuous_off_span`, `sometime_false_off_span`. A window reading says something only on the part of its window the history covers.

**7A.2 Whose occurrence supplies the witness.**
*Claim.* Two clauses about one name are about one occurrence, which must satisfy both (`sameName_forces_common`). Two reports with no name in common are satisfied together exactly when each is satisfied (`sat_append_of_disjoint`).
*The finite case.* On a two-state channel over [0, 6]: "an onset in [0, 3]" and "an onset in [3, 6]". Said of one occurrence, the history with onsets at 1 and 5 fails and the history with one onset at 3 passes. Said as two mentions, both pass. *Lean.* `Switch.witness_scope`.
*Multiplicity against duplicate testimony.* Two mentions of the same dated entry under two names are satisfied by one occurrence (`duplicate_testimony`). Declared `distinct`, they need two positions of the log (`distinct_needs_two`).
*At one time.* "Firing at 4" and "no call at 4", as two readings, are satisfied by both furnace histories, each reading by a different place at clock 4. As one reading of one present, "firing with no call at 4" is satisfied by no furnace history. *Lean.* `Furnace.two_readings_sat`, `Furnace.joint_reading_unsat`; the four truth conditions of "the burner was on at 4" (some side, every side, one present, overlap) are `Furnace.on_some_side`, `on_every_side_false`, `no_firing_without_call`, `overlap_at_four`. Two contrary readings at one time are jointly satisfiable exactly at a stamp (`Switch.both_sides_at_stamp`, `no_both_sides_off_stamp`).

**7A.3 When the account knew it.**
A dated clause is a clause with an **admission time** beside it (`Dated`). Valid time lives inside the clause, tie order in `precedes`, admission time beside the clause. They are three coordinates.
*Claim.* What is held grows with admission time, so the admitted family and every answer field shrink (`heldBy_mono`, `field_heldBy_antitone`); what is held at τ does not depend on what is admitted later (`heldBy_local`).
*Claim (locality).* If every clause of a report speaks about times strictly before τ, a history over [a, τ] satisfies it exactly when any continuation of that history does. *Lean.* `sat_extend`, `sat_restrict`, `sat_local`. *Premise.* `Clause.Before`: windows closed before τ, and each precedence anchored by a dated clause for its later occurrence.
*Why the premise matters.* "Nothing occurred, ever" is satisfied by a history up to 2 and not by a continuation with an onset at 3 (`Switch.covers_not_local`). And an account that admits, at time 1, an entry about valid time 4 constrains how the history continues after 2 (`Furnace.untimely_not_local`). Timeliness is what rules that out: a stamped account in which no entry is admitted before its valid time, held at τ, speaks only about the history before any later time (`timely_stamps_before`, `Furnace.delayed_held_local`).
*Limit.* The `timeIn` clause is excluded from the locality theorem. Its window may end at the cut, and the boundary case was not proved.

**7A.4 The old stamped recorder is a special case.**
For a list of claims (valid time, operation), with the names 0, 1, 2, … standing for the entries in written order:

| Old reading (§7.3) | Report | Clauses added to the stamps |
|---|---|---|
| `Sound`: each claim is a member of the log | `soundReport` | none |
| `CompleteWithMultiplicity`: a permutation of the log | `completeReport` | all entries pairwise `distinct`; `covers` everything |
| `Exact`: ordered equality | `exactReport` | each entry `precedes` the next; `covers` everything |

*Claim.* Each translation is exact, for every history of every model over real time. *Lean.* `sat_soundReport_iff`, `sat_completeReport_iff`, `sat_exactReport_iff`.
*Consequence.* For every lawful family and every question, the answer field under the old reading equals the answer field under the translated report. *Lean.* `field_sound_eq`, `field_complete_eq`, `field_exact_eq`.
*Idea.* A permutation of a list is a bijection of positions (`perm_iff_bij`); ordered equality is an order-preserving surjection of positions (`eq_iff_chain`).
*Agreed class.* All histories `HistCase D Ev a c` over real time, any dynamics. Nothing about the furnace is used.

*A conjecture with its own name.* "Every repeated sound claim needs its own occurrence" is `distinctReport`: the stamps, pairwise distinct, with no completeness. It sits strictly between: complete gives it, it gives sound (`sat_distinctReport_of_complete`, `sat_soundReport_of_distinct`). The old `Sound` does not make it. *Failing control.* A record that reports one attempt twice is `Sound` for the history with one attempt and unsatisfiable under the distinct-witness reading (`Furnace.sound_not_distinct`).

**7A.5 The house, replayed through the new recorder.**

| Report on the four entries at clock 4 | Firing time field | Lean |
|---|---|---|
| complete with multiplicity | {11, 0} | `Furnace.delayed_complete_field` |
| exact | {0} | `Furnace.delayed_exact_field` |
| complete, plus "ignite before callOff" | {0} | `Furnace.one_precedence_settles_zero` |
| complete, plus "callOn before attempt" | {11} | `Furnace.one_precedence_settles_eleven` |
| complete, plus "time firing over [0, 15] is 11" | final present determined | `Furnace.aggregate_settles` |
| sound, two of the four entries | open: 0 and 11 | `Furnace.omitted_field_open` |
| held at admission time 6 | open | `Furnace.held_at_six_open` |
| held at admission time 8, read as sound | still open | `Furnace.held_at_eight_sound_open` |

All four stamps are 4. One clause about the ORDER of two occurrences settles what four valid times cannot, and no admission time supplies it. This is the worked comparison: the same records, the same two lawful histories, and the field that each reading of the record leaves.

**7A.6 Laws against evidence: mathematical regressions.**
The source assessment led to regressions in the real history type. [Protected draw identities and count omitted.]

- *Two looks.* "Off at 1 on every side; on at 4." Under the law "one onset, never lost", the report admits exactly the onsets in (1, 4], and "on at s" is determined true exactly from 4, determined false exactly up to 1, open between (`Switch.sat_twoLooks_onAt_iff`, `looks_single_true_iff`, `looks_single_false_iff`, `looks_single_open`). That is §7.4's bounded onset, recovered. **Without that law the second look settles nothing later:** over all histories of the channel "on at 5" is open, because the condition may have been lost at 4.5 (`Switch.looks_lawless_open_after`). The persistence that made the old statement true belonged to the model and not to the record.
- *At against within.* Over the histories admitted by "off at 2", "on at some time of [0, 2]" is open; over those admitted by "on at some time of [0, 2]", "on at 2" is open; a reading inside a window does entail the window reading (`Switch.within_not_from_at`, `at_not_from_within`, `reading_imp_sometime`).
- *Order without duration.* "An onset, then a loss" admits a history for every elapsed time in [0, 6] (`Switch.precedence_fixes_no_duration`, `elapsed_field_of_order`).
- *Averages.* "The average was μ" is a constraint only once its reading is fixed. Time-weighted and per-sample means agree for equal durations and separate otherwise; a run average is not a window average; over logs with time-weighted mean 3 the per-sample mean is open (`Aggregate.means_agree_of_equal_durations`, `means_separate`, `run_mean_separates`, `sample_mean_open_given_time_mean`).
- *A numbering is not an order.* Unchanged from §7.4; in the real type it is 7A.5's ordered case.

**7A.7 A bounded evaluation, and what carries from Generalization 47.**
*Concrete data.* Dated looks at one condition in discrete time, read under the single-onset law. `status L s` answers "present at s?" with yes, no or no answer.
*Claim.* It is correct and complete: a definite answer holds for every compatible onset, and no answer means both occur whenever the looks are consistent. *Lean.* `Bounded.status_true_sound`, `status_false_sound`, `status_none_open`.
*Claim (G47's partition, with its premise).* If a function of a time reads it only through comparisons with finitely many breakpoints B, its value at any time is its value at that time's class representative, one of at most 2|B| + 1. *Lean.* `Bounded.eval_at_rep`, `finite_table`, using G47's `rep`, `reps`, `rep_sameSide` verbatim (`BookIII/Source/G47Partition.lean`, 22 declarations byte-identical). The evaluator satisfies the premise (`status_comparesOnly`, `status_at_rep`); a function that does not is `not_comparesOnly_parity`.
*Record time and valid time.* What is answered as of admission time τ about valid time s reads τ through the admission times and s through the valid times, separately (`statusHeld_comparesOnly_admission`, `statusHeld_comparesOnly_valid`; a worked table is `frost_table`). G47's diagonal, where a record time is also a valid-time breakpoint, has no counterpart here because no clause refers to its own admission time.
*Not carried.* G47's menu certificate and partition record concern the earlier attributed-record evaluator. `Partition.lean` itself was not rebuilt: it imports a tree of 30 modules outside what could be elaborated here. The representatives are those of discrete time; for real valid times the classes are the same and no representative is chosen.

*What this chapter does not do.* There is no recurrence, no clock known only up to a shift, and no general search procedure for the assignment w. The historical assessment summarized in §12 tests what the forms cover. [Protected assessment details omitted.] A clause has one sort: it says what occurred or held. An entry that says what must hold, or what was specified, would be misread as an occurrence. A clause has two times, valid and admission; the historical source commentary names a third, the time of observation, and it is missing here. [Protected ledger provenance omitted.] And a report only narrows: an entry that withdraws or objects to another is outside this chapter (11.1).

---

## 8. From an organization to a present

*Namespace `Cascade.State`. Modules `BookIII/State/Present.lean`, `Stages.lean`. The results characterize the distinctions visible under several candidate descriptions of a present.*

**8.1 A degree of freedom beyond the organization.**
*Definition.* `FreeBeyond Γ org q`: two admissible presents with the same organization answer q differently.
*Claim.* This is exactly "q does not factor through the organization on Γ", and exactly "q is underdetermined on some organizational fibre" (`freeBeyond_iff_not_suffOn`, `freeBeyond_iff_fibre`). It is a property of the family and the question: where the organization separates the admissible presents, no question has such a freedom (`not_freeBeyond_of_injOn`). The weakest variable that, added to the organization, answers q is q's own value on each fibre (`pair_suff_self`, `refines_of_pair_suff`).
*In a house.* A closed and an open valve have the same equipped links and different effective connection (`same_org_different_route`, `valve_freeBeyond`).
*Reading.* The static contrast is already expressible in Books I–II. It does not by itself call for a new primitive, and it does not single out one state variable: the freedom is relative to a question.

**8.2 Two constructions of a present.**
(A) A present is an organization at a stage: the relation in effect. (B) A present is a fixed organization with a mode on its links.
*Claim.* They agree on every question about what is connected now (`route_question_factors`). They differ on what the arrangement equips: a closed valve and no link at all have the same effective relation (`equipped_not_recoverable`).
*Reading.* (A) forgets what could be operated. (B) keeps it and adds a family beside the bearers. *Description.* The effective relation is a projection of the equipped organization. Section 8.8 compares four accounts. The two labels A and B are reversed there.

**8.3 Candidate bearers and candidate states are jointly restricted.** A family can support both bearers and both states and neither crossed pairing (`bearer_state_not_product`). The candidate layer is a relation, not a product of two candidate sets.

**8.4 Recurrence.** A return A → B → A is two occurrences (`return_is_two_occurrences`). It forces repetition only under a stationary deterministic law on **full** presents (`periodic_of_return`): not under a mere step relation (`return_without_repetition`), and not for a return of an observation class (`class_return_without_repetition`: a counter read modulo 2).

**8.5 Order is an added datum.** Ordering two records does not establish a change: "adjacent, then connected" is compatible with connected all along, unless the first record excludes connection (`ordered_records_do_not_give_change`, `change_of_exclusion`). And Book II's occurrence structure over endpoints does not carry order: in the house, two lawful sequences have isomorphic occurrence structures and a different first step (`Furnace.same_occurrences_different_order`).

**8.6 Links at stages.**
*Claim.* Links true at their own stages can compose, with the stage forgotten, into a route that exists at no stage (`Splice.spliced_route`, `Splice.no_stage_has_route`).
*Repair.* Over linearly ordered stages, if every link persists to later stages, every spliced route is a route at one stage (`oneStage_of_persist`), and a route at a stage holds at every later stage (`reach_persists`).
*Limit of the repair.* Persistence of links does not preserve a "sole receiver" claim (`Splice.exclusive_not_persistent`). A negative claim needs persistence of absences.
*Which stage, added in the second pass.* The stage that `oneStage_of_persist` yields is the latest stage used. It can differ from the stage asked about, and read at an earlier stage the conclusion is false (`Cascade.Port.E1E2.no_backward_transfer`; protected assessment identity omitted).

**8.7 Socket and body; identity through replacement.**
- Two records registered to one socket concern the same socket. They concern the same body iff the occupant was not replaced between; without dated evidence that is open, {true, false} (`same_socket_always`, `same_body_iff_no_replacement`, `body_field_open`, `body_field_dated`).
- A latest-only summary does not answer what an earlier record referred to; the dated pair does (`latestOnly_not_sufficient`, `dated_sufficient`).
- "The valve leaks", read at the time of the report or at the time of evaluation, agree without replacement and differ with one (`readings_agree_of_no_replacement`, `readings_differ_under_replacement`).
- Replacing one plank at a time, each consecutive pair of stages shares a plank in place and the first and last share none (`Planks.stepwise_not_overlap`). The hull rebuilt from the discarded planks continues the original by material and not by maintenance; the maintained hull the reverse (`Planks.two_claimants`).
- Identity over time is not a function of position and description (`identity_not_from_position`; protected fixture identity omitted).

*Reading.* "The same bearer, later" is a claim relative to a stated continuity criterion. Nothing here chooses one.

---

**8.8 Four accounts of a present, read on the same questions.**
*Namespace `Cascade.State.Accounts`. Module `BookIII/State/Accounts.lean`. This replaces the two-way comparison of 8.2 with a four-way one. No account is selected.*

One socket between two endpoints, three stages. At a stage the socket is absent, or holds one of two bodies, closed or open. A **world** is a stage-indexed assignment. Each account is a description of a world. The questions: is a link installed at s; does it connect the endpoints at s; do the observations at s and s′ concern the same installed body; can different changes give the same later observation.

| Account | Starts with | Derives | Installed? | Connects now? | Same body? |
|---|---|---|---|---|---|
| (A) equipped and mode | a fixed equipped relation and a mode on it | present connectivity (a projection) | yes | yes | no |
| (B) stage-indexed effective organization | the relation in effect at each stage | nothing further | no | yes | no |
| (B⁺) stage-indexed with installation | per stage, the occupant if any and its mode | (A) and (B), as projections | yes | yes | yes |
| (C) item 38: records and distinctions | records, and which are distinguished | candidate states as maximal coherent record sets | only what the records say | only what the records say | only if a record names the body |
| (D) item 40: members, entry, order | coordinates with values, an admission condition, the stage order | configurations, occurrences, histories | by level (below) | by level | needs histories |

*Equivalences, each under a named condition.*
- (B) is a projection of (A) (`B_of_A`). Closed and absent collapse under (B) (`closed_absent_collapse_B`). On worlds with no installed-and-closed stage, (B) determines (A) (`B_determines_A_of_noClosed`).
- A replacement at the same socket is invisible to (A): the kept world and the replaced world have one (A)-description at every stage and answer "same body" differently (`replacement_invisible_to_A`). When only one body exists, (A) determines (B⁺) (`A_determines_rich_of_oneBody`). (B⁺) forgets nothing (`rich_injective`).
So a stage-indexed account CAN represent installation, replacement and mode. Whether it does is a choice of what the description retains, and "equipped and mode" is the same choice with the body left out.

*Law against silence.* "Open at stage 0 and at stage 2" determines "open at stage 1" on the family whose law keeps the socket unchanged between inspections, and leaves it open on the family without that law (`constant_by_law_determined`, `unobserved_between_open`). A mode constant across a segment by law and a mode merely unobserved between inspections are different families under the same record.

*Different changes, the same later observation.* Closing and reopening, against doing nothing: different worlds under (A) and (B), the same reading at the last stage. Replacing the body, against doing nothing: the same world under (A) and (B), different under (B⁺) (`different_changes_same_later`).

**Item 38, on its own terms.** Start with records and a notion of coherence. Derive candidate states as maximal coherent sets of records.
- What a world yields is its record profile, and two worlds have one profile exactly when no record tells them apart (`profile_coherent`, `profile_eq_iff_agree`). **The derived states are observational classes.**
- If the account keeps JOINT coherence and every record has a contrary, the maximal coherent sets are exactly the realized profiles (`profile_maximal_of_negations`, `maximal_is_profile`). Candidate states arise from the incidence of records, when the incidence retained is joint.
- If only PAIRWISE distinctions are kept, two accounts with the same records and the same pairwise incidences can differ in joint coherence, and the construction derives a candidate that no world realizes (`Triangle.pairwise_same_joint_differs`, `Triangle.unrealized_candidate`). This is the test the queue asked for: the same separate incidences, different joint compatibility.
- A question that no record separates is free beyond the derived state. With body-blind records the kept and the replaced world have one profile and differ on "same body" (`sameBody_free_beyond_profile`).
- **What would license reading a profile as a physical state:** that the records separate the worlds of the family (`profile_injective_iff_separates`). That is a completeness property of the record language relative to the family. The construction does not supply it, and a future response could test it once a law is given.

**Item 40, on its own terms.** Read as: coordinates with values (members), an admission condition on joint assignments (entry), the stage order on occurrences (order). The following results give the scope of each part of that description.
- *Entry couples the members.* Each coordinate value occurs in an admitted configuration, and "no occupant, open" is not admitted: the admitted configurations are not a product (`admitted_not_product`, `descRich_admitted`). The same shape from the sources: a whole of a star exists iff one centre suits all members (`BookIII.State.star_whole_iff`), and the Gen 8 ports and flows (`BookIII/Ports/Gen8Modes.lean`).
- *Occurrences are not histories.* Two families of worlds have the same field of configurations at every stage; "same body at stages 0 and 2" is determined true on one and false on the other (`occurrences_do_not_give_sameBody`). The four-valued reading survives at each level for the questions of that level: per-stage questions at the level of occurrences, cross-stage questions only at the level of histories.
- *The order is on occurrences.* A world that leaves a configuration and returns to it is monotone for no order on configurations (`no_order_on_states`, `cycled_returns`). "One-dimensional and one-way" is true of stages and false of states.
So the part that is wrong, on this evidence, is reading the ordering structure as an order on the members. The members and the entry condition behave as proposed.

---

## 9. From the correct answer to a procedure

*Namespace `Cascade.Procedure`. Module `BookIII/Procedures/Evaluator.lean`.*

**9.1 An evaluator that agrees with the semantics.**
*Claim.* For every history of the furnace family whose ordered log is a given rational log, the firing time is what the executable scan returns (`evalFiring_agrees`, via `scanQ_cast`).
*Claim.* For every list of operations and every rational stamp in [0, 15], the answer field of the unordered same-clock record is exactly the list the bucket evaluator returns (`field_of_bucket`). At clock 4 it returns [11, 0] (`bucketAnswers_at_four`), and Book I's listed evaluator reports the verdict underdetermined (`listed_verdict_at_four`).
*Idea.* Every lawful order at a stamp is the log of a history of the family (`exists_hist_of_lawful`), and every member of the fibre has a lawful order as its log.

**9.2 Size.**
Parameters: n two-valued channels, k of them queried, ℓ log entries, b entries sharing a stamp.

| | Statement | Standing |
|---|---|---|
| configurations | 2ⁿ (`card_configs`) | proved |
| summary for a k-channel query | the restriction to those k channels, with its own step law: 2ᵏ, whatever n is (`toggle_summary`, `scanState_summary`) | proved |
| scan | exactly one state update per log entry (`scanCount_steps`) | proved |
| scan, wall time | doubles with ℓ: about 3 ms at 1 000 entries, about 85 ms at 32 000, interpreted | measured (`checks/Bench.lean`) |
| bucket evaluator | examines b! orders; about 130 ms at b = 8, interpreted | measured |
| bucket evaluator in general | b! is the method, not a lower bound for the problem | untested expectation: a search over reachable presents would be bounded by the number of presents × 2ᵇ |

**9.3 What a summary must keep.** Per-channel durations can agree while the joint duration differs; the pair summary answers the joint query (`marginals_lose_joint`, `pair_summary`). Possibility counts grow exponentially; the summary needed for a query grows with the query.

---

## 10. What each record preserves and loses

| Record | Determines | Leaves open | Result |
|---|---|---|---|
| ordered timed log | every duration of a tracked quantity | — | `Cascade.History.Furnace.suffOn_orderedLog` |
| timed log, ties unordered | durations of quantities whose composites agree at the value reached | the rest: firing {11, 0} | §3.2, `Cascade.History.Furnace.field_at_four` |
| ordered log without stamps | which operations, in which order | every duration: firing [0, 15] | `Cascade.Record.Furnace.untimed_log_field` |
| endpoints of a monotone piece | status of a threshold at each instant | time above the threshold: [0, 2] | §6.1, §6.3 |
| endpoints and a rate law, attained | the whole profile | — | §6.3 |
| full threshold menu over a window | time in every level condition | when, in what order, jointly with what | §6.4 |
| readings at cuts | "reached θ", given monotone segments | the same, given only a rate bound | §6.5 |
| endpoints of a history | every endpoint question, given label coverage | the route | §7.2 |
| delayed or incomplete record | what it soundly reports | order at a clock; what it omits | §7.3 |
| reported precedences, no stamps | the reported order | every duration; every unreported order | §7.4 |
| "already present" at a first look | presence from then on | the onset, between the last absence and the look | §7.4 |
| a reading at an instant | that instant | whether it was otherwise at some time of the window | §7.4 |
| latest-only summary | the present reading | what an earlier record referred to | §8.7 |
| organization | questions factoring through it | questions with a freedom beyond it | §8.1 |
| links with stages forgotten | nothing about routes | whether a route existed at any stage | §8.6 |

---

## 11. What the outstanding sources added

*Results marked (H) in this chapter belong to the historical Lean project in `../replay/Dynamics18/`. The other theorem references belong to the main Book III library.*

**11.1 Inherited statements that were false or misfiled.**

- **First draft 2.2** (compatible families are global assignments) is false when a centre is read by no member, and holds when every component has a member. Assembly factors by component exactly when the shared condition is a product, and a shared condition that couples two junctions gives components that each complete with no joint present. (H) `Cascade.Port.Presents.restr_not_injective`, `restr_bijective`, `coupled_factors_of_product`, `twoJunctions_failed_joint`.
- **First draft 3.1.** The historical "fixed by a description" holds vacuously on a description nothing realizes; Book I's `Field.Determined` does not. The bridge needs realizability. *Lean.* `Cascade.Port.PresentsBridge.determined_iff_realizable_detOn`.
- **First draft 4.** The historical draft cites `RoutesLift` and `StepsLift`. The source theorem is replayed and ported. The reachability statement of §8.6 is strictly weaker than "one present for the whole route" (`Cascade.Port.PresentsBridge.reach_exact_not_route_exact`, `stageReach_of_commonWitness`).
- **First draft 22** files Generalization 20's theorem under "marginals against the joint". It compares the value alone with the value together with its origin. The two exactness criteria are incomparable, and separate marginals give the joint exactly when the family is rectangular. *Lean.* `Cascade.Port.G20.mergeExact_prov_iff`, `prov_exact_not_whole`, `joint_eq_prod_iff`, `same_marginals_different_joint`.
- **First draft gap 15b.** `TermWitness` is the UNKEYED criterion of §5.1, with the junction presents as middle and the key as the exchange map. It is not the keyed one; the keyed version is strictly stronger and is separated on Generalization 9's own example. *Lean.* `Cascade.Port.G09.termWitness_iff_middleExchange`, `kTermWitness_iff_kMixClosed`, `Example.termWitness_not_keyed`.
- **Gen 2 Book II, THM II.3.** With survivors taken over live entries only, and one retraction, S(R ∪ T) = S(R) ∩ S(T) fails. The standing law itself is total and unique, and II.4, II.4a and II.5 hold. A record with standing acts is therefore not a constraint recorder in the sense of §7A; the two agree only when no entry retracts or objects. *Lean.* `Cascade.Port.Gen2.S_union_fails`, `live_unique`, `factorization`, `objection_not_monotone`, `third_channel`.
- **Gen 2 Book VII, COR VII.5b** fails under retraction; the true part is monotonicity of the rung. Comparability of readings is relative to the version of the law. The staleness check is sound under two premises, each shown necessary. *Lean.* `Cascade.Port.Gen2.retraction_raises_rung`, `rung_mono`, `comparable_relative_to_banding`, `staleCheck_sound`.
- **This book, first return.** The crosswalk called MathTest07's `route_of_persist` the one-link case of `oneStage_of_persist`. That was wrong and is corrected. And §8.6's repair gives a route at the LATEST stage used: read at an earlier stage it is false (`Cascade.Port.E1E2.fire_route_at_one_stage`, `no_backward_transfer`; protected assessment details omitted).

**11.2 Hidden witnesses and exposed data** (first draft §16, gap 16a, cases 9 and 10).

*Claim.* A readout is determined on exposed data if and only if it is constant across the hidden witnesses over each exposed value. *Lean.* `Cascade.Port.G54G55.determinedOnExposed_iff_constOver`.
- *Thermal join.* Same prefix, labels, clock readings and end; the time in the condition is 3/2 on one hidden suffix and 5/3 on another. In the native model every lawful suffix gives between 1 and 7/4, and "at least τ" is constant across them exactly for τ ≤ 1 or τ > 7/4. One further exposed number settles the duration: the instant the hot reference reaches 31/2. *Lean.* `Cascade.Port.G41.duration_underdetermined`, `field_eq`, `determined_by_crossing`; `Cascade.Port.G54G55.G54.jointDur_underdetermined`, `G54.atLeast_constOver_iff`.
- *Bearing.* The reading at 3/2 is not constant (7/8 against 1). The verdict and the first guard are, relative to a correct disclosure (`G55.reading_underdetermined`, `G55.verdict_determined`, `G55.wrong_disclosure`).
- *Connector.* Two profiles agree at both endpoints and fail the joint law at every interior instant, off by exactly t(1 − t). They are one joint segment exactly when the passive present is the completion at every instant of the closed interval; finitely many checked instants do not suffice. *Lean.* `Cascade.Port.G37.endpoint_agreement_not_joint_realizability`, `joint_iff_forced`, `interval_datum_needed`.
- *Schedules.* Keys, span and exposed profile factor through word and schedule. The end present does not. (H) `Cascade.Port.PlanFactor.key_ends_factor`, `end_present_does_not_factor`.

**11.3 Transport when segments move the present.** §5.4's local test needs segments that do not move the present. For the historical interval laws: under segment fitting, transport at a key is equivalent to one-operation fitting, and the Dynamics01 thermal pair satisfies it at a key that is not injective. (H) `Cascade.Port.FitTransport.transportData_iff_opFit_of_segFit`, `thermal_transportData`, `thermal_key_not_injective`. Whether transport implies segment fitting is undecided. For the bearing join, the key that keeps the hidden stiffness sum transports and the pooled-reaction key does not: `Cascade.Port.G34.transport_kFine`, `not_transport_kEnc`, `same_key_different_continuations`.

**11.4 Recutting** (gap 14c). A recut keeps the visits and the step list of a history and changes its piece count. A carrier history decomposes exactly at t if and only if t is its start or a listed cut. So the older recut equivalence is an equivalence of presentations and not an equality of history data. (H) `Cascade.Port.Recut.recut_same_visits`, `exact_cut_iff_listed_cut`, `recut_equivalent_not_exact`. Proved for carrier histories only.

**11.5 Typed edits and admission of change** (first draft §5, §6). On one whole, a relabelling, a removal and a switch are separated by membership and framedness and not by the completion. (H) `Cascade.Port.Presents.three_edits`, `side_needed`. Anchored lifting keeps the end key and the keys at cuts; transport also keeps the timed log; transport gives lifting and not conversely (`Cascade.Port.PresentsBridge.contSufficient_of_transportData`, `fork_contSufficient`, `fork_not_transportData`).

**11.6 Gen 8 modes: adverse to §8.** `portMode` and `flowMode` are defined only in construct 30. Against the accounts of §8.8: a two-valued mode per link loses `portMode`; `flowMode` is not a mode on a link; one diverter constrains two gates jointly, so the admitted configurations are 6 of 18 and not a product; and "closed is the same as absent" holds only for a deleted link, because the absent series element of construct 29 has the law of a fully open valve. *Lean (a finite transcription written for this book, not the Gen 8 source).* `Cascade.Port.Gen8.Changeover.adm_count`, `separately_not_jointly`, `adm_not_box`, `Girder.girder_from_bearers`. Construct 31 and part of construct 30 elaborate unchanged; construct 32 cannot, for want of a module that is not in the packet.

**11.7 Cascade 3.0.0.** Part IX concerns one change map with no index. Part X concerns step-indexed runs and schedules. Neither has ordered or metric time. Under a tracked contract the field of the record after a step is contained in the image of the field before, with equality when every case has a successor, and the premise is needed. *Lean.* `Cascade.Port.Fitting.future_record_field_eq`, `nonempty_premise_needed`. Caution for §10: "the next field is the image of the present field" is strictly weaker than tracking ((H) `Cascade.Port.V3.quad_fields_coincide_without_tracking`).

**11.8 Historical review qualifications.**
The reviewed source material was not formalized in this pass.

[Protected ledger details, fixture identifiers, register counts and inventory discrepancies omitted. The mathematical qualifications recorded in the source are retained below.]

- The source's retained claim is that strictness at evaluation time leaves the predication UNDEFINED under replacement, with an additional profile surviving. `readings_differ_under_replacement` is two-valued: true, and narrower than the retained claim. The source-era crosswalk corrected an earlier characterization of the evidence. [Protected fixture-review details omitted.]
- §8.7's "same body iff not replaced between" is stated on two-element sorts; using one body type across cases, and total laws and contents, are real choices. The book takes them without declaring them.
- The source register contains both decided and open temporal conjectures. An entry for non-occurrence in a window is what `noneOfKind` of §12 supplies. [Protected register inventory omitted.]

**11.9 What built, unchanged.** All 15 Dynamics targets and all 13 timed-input modules; MathTest02, 05, 06 and 07 and `SecondDraftFull` against the pinned monolith (the first clean build of MathTest02, which assumes every factorization it uses; the native port derives two of them: `Cascade.MathTests.w3_coarser_fails_derived`, `x1_tagged_suff`); Generalization 01, 02, 04, 05, 07, 09, 10, 12, 13, 15, 18, 20, 37, 46 and 56, and with their own closures staged 27, 34, 41, 49, 50, 54 and 55. What did not: Generalization 23 as returned (a repaired leaf does); Gen 5's `DirectionOperations.lean`; Generalization 47's `Partition.lean`; Gen 8 construct 32. Twelve of the 59 Generalization units were read in full, 38 at the level of statements, and 9 (16, 28–33, 35, 36) only at the head of their accounts.

---

## 12. The recorder's coverage: historical assessment

[Protected case-bank selection, draw procedure and assessment identities omitted.]

**The claim.** Every assertion a case record makes about when something happened or held can be written in the eight clause forms of §7A.1, over one real clock, without the encoder supplying a fact the record does not state.

**It failed in every assessed case.** Each record contains an assertion none of the eight forms states. [Protected case count and narratives omitted.]

| Abstract form of the reported assertion | Eight forms |
|---|---|
| a duration between two occurrences, neither dated | no |
| a reading attached to an occurrence, not to a clock | no |
| nothing else between two named occurrences | no |
| no occurrence of a kind in a window | no |
| a clock with no origin | no |
| a real aggregate over an episode | no |
| standing: observed, reported, established, stipulated, unknown | no |
| a count of episodes | yes |
| precedence; an existential observation; silence; a list with no order | yes |

The eight forms take clock times. Field records date things relative to other occurrences. That is the finding. [Protected assessment narrative omitted.]

**What was added afterwards** (`BookIII/Records/Anchored.lean`, namespace `Cascade.Record.Anchored`). Four further forms: `gap`, `stateAfter`, `onlyBetween`, `noneOfKind`.
*Claim (conservative).* A report of the eight forms is satisfied in the extended sense exactly when it was satisfied before (`asat_base_iff`).
*Claim (a duration without a date).* "A loss δ after an onset" admits the pulse starting at every time; any encoding by two exact stamps admits one of them and excludes the rest (`Switch.gap_admits_every_date`, `Switch.dated_encoding_excludes_shift`). §7.4 established that an order fixes no duration. This is its mirror: a duration fixes no date.
*Also.* `Switch.only_between_separates`, `Switch.state_after_onset`, `Switch.none_of_kind_separates`. The last states "never lost" as evidence, where §7A.6 had it as a law.

**Standing of the revised claim.** It has not been tried on fresh families. The assessed cases shaped it and are now regressions. [Protected identities and count omitted.] Not added: real-valued aggregates, episodes with extent, a clock known up to a shift, and standing.
