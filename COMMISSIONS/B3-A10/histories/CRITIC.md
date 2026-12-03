# B3-A10 — independent mathematical critique

**Critic, fresh context, 2026-12-02.** I read the commission, the B3-REOPENED orientation and findings, `GUIDANCE/PHASE_A.md`, the PA-C/D/E questions, the preparation's `TransportCriterion`, `Keyed`, `Constraint`, `Accounts`/`Stages` and the replay's `CoupledFormation` docstring and declarations. I also read every lead module at branch head `590f0fd`: `Runs`, `Joint`, `Ladder`, `Clocks`, `Temporal`, `Records`, `Revision`, `Transfer`, `TransferAccounts` and the draft `README.md`. I printed and read the actual definitions, not the summaries.

Evidence is in `CriticProbe.lean`, in this directory. It imports the lead's modules unchanged and compiles against the verified N-r2 build with no errors and no `sorry`, using `/tmp/a10/lc.sh CriticProbe`. I recompiled `Runs`, `Joint`, `Ladder`, `Clocks`, `Records`, `Revision` and `Temporal` first, because `Joint.lean` had changed after its cached olean. `#print axioms` on the probe's main theorems shows only `propext`, `Quot.sound` and `Classical.choice`. All declarations cited below live under `CascadeResearch.Critic`.

## Reasons for confidence

Several core results are correct and general, and their hypotheses do not already contain their conclusions:

- `run_sync_iff` and `joinable_iff` give an exact CSP trace theorem and an exact joinability criterion. `exists_merge_iff` has a real interleaving proof by well-founded recursion. This is genuine amalgamation mathematics.
- `transport_iff_keySim`, `rightSat_iff_transport` and `middleExchange_of_keySim` really reuse N-r2's `me_of_rightSat` by proof term. `lift_of_keySim`/`traces_quot` with `Three.quot_overpromises` re-establish the preparation's counterexample cleanly.
- `Fut`, `le_fut` and `summary_suffices_iff` form a correct Myhill–Nerode/Kalman construction. Its honest reading is "the coarsest congruence for a declared class of operations and a declared answer".
- `settled_by_durations_iff` is a real characterization. It glues fibre equivalences, and it is a genuine strengthening of `Time/Menus`.
- `exclusion_survives_iff` connects withdrawal to Book I supports through `recorded_iff_support` with no hidden premise beyond a finite catalogue.
- `globalIds_iff_difunctional` is correct and useful for A07.
- The transfers are honest byte-for-byte elaborations, and they are reported as transfers, not new results.

The lead's prose is generally careful about supply ("Supply is explicit, not discovered"). The objections below concern places where a **modelling choice decides the verdict** while the prose reads it as a finding about inquiry.

## Objection 1 — `Inquiry.withdraw` is the wrong withdrawal for PA-E02/E07. It cannot express alternative support, it is destructive, and objection ignores it

`withdraw I W` filters `active` to tokens with no `ReflTransGen rests` chain to `W`. Four consequences:

1. **It is union-distributive** (`RevisionProbe.withdraw_union_active`). The active set after withdrawing `W ∪ W'` is the intersection of the two separate results. So **no `rests` relation can represent a conclusion supported by `0` *or* by `1`** (`RevisionProbe.no_rests_for_alternative_support`): such a conclusion must survive withdrawing either alone and fall when both go. Every inference has exactly one environment, its dependency set. This is an ATMS whose labels are restricted to a single environment. A real JTMS/ATMS node with alternative justifications behaves differently (`RevisionProbe.jtms_alternative_support`). The README cites de Kleer and says Book I supports are "minimal environments". That holds for *exclusions computed from contents*. It does not hold for the `rests` relation, which is where corroboration by inference lives. As it stands, two independent sources that each justify one inferred entry over-withdraw it.
2. **It is destructive, so withdrawal followed by re-admission does not reinstate dependents** (`RevisionProbe.readmit_does_not_restore_copy`). After withdrawing the original and re-admitting it with the same content, its copy stays out forever. The state no longer records *why* the copy is inactive.
3. **Admission and withdrawal do not commute, even when the admitted token is not withdrawn** (`RevisionProbe.admit_withdraw_not_commute`). `admit` clears the outgoing `rests` of a reused token. Admitting `1` and then withdrawing `{0}` keeps `2`; withdrawing `{0}` and then admitting `1` loses `2`. The README lists "re-admission ... not analysed". This shows that the gap changes verdicts, and that `withdraw_comm` is the only order law available.
4. **Objection does not use dependence** (`RevisionProbe.upheld_objection_spares_copy`). `famObj` removes only the target token. Upholding an objection against the original leaves its copy fully in force and the answer determined, while `withdraw {0}` reopens it. §2 and §4 therefore disagree about what "the original is out" means, and PA-E06/E07 ("effects of objection depend on whether others copy the target") are answered differently by the two halves of the module.

**Repair.** Separate a *persistent justification structure* from an *environment*:

- Each token carries a list of justifications, each a finite set of antecedents (TMS), or equivalently a why-provenance polynomial in `PosBool[X]` (Green–Karvounarakis–Tannen).
- Withdrawal, objection under a policy, and re-admission all edit only the environment (the asserted or unchallenged assumptions).
- Status is computed: a token is in when some justification has all its antecedents in.

Then withdrawal is environment subtraction. It commutes with admission of a different token, re-admission reinstates, objection and withdrawal share one dependence semantics, and alternative support is expressible. `exclusion_survives_iff` should survive this repair with labels in place of `Depends`, and proving that is the natural next theorem. `fut_withdraw_iff_profile` survives unchanged, because it is generic in the act.

## Objection 2 — the correction and as-of results are produced by two coarse encodings, stale inference and `rebase`

- `Correct.correction_not_withdraw_admit` shows correction ≠ withdraw-then-admit **because the corrected inquiry keeps the inference "reading > 5" verbatim after its premise became "reading = 3"**, which empties the family. If the inference is *re-derived* from its premise's current content by its rule, correction coincides with withdraw-then-admit on exactly this example: `RevisionProbe.rederive_eq_withdraw_admit` (both give `{3}`), with `rederived_original` as the sanity check. This matches AGM's Levi identity (revision = contraction then expansion). The genuine difference between correction and withdraw-then-admit is that **dependents keep their identity and follow the corrected content** (the lead's `reference_vs_snapshot` is the real result here). The empty family reflects one undisclosed policy: dependents are neither re-derived nor withdrawn.
- `AsOf.rebase` replaces *the whole body of evidence*. `RevisionProbe.rebase_forgets_unrelated` shows a correction about valid time 0 reopening the settled time-1 answer. Token-wise correction, the bitemporal practice of closing one row's transaction interval and inserting its successor, keeps it (`RevisionProbe.tokenwise_correction_keeps`).
- `AsOf.changed_vs_wrong` separates "changed" from "wrong" only because the two logs **assert different things about valid time 0**: the `wrong` log's rebase contains `h.1 = false`. The theorem is correct but does not show *how a record warrants* "we were wrong". With plain admission only, the `wrong` log is inconsistent (empty family). The discriminating fact is therefore **conflict with prior admitted evidence, resolved by a recency policy**, and that should be the stated content of PA-E09. "Second index" is accurate. The separation itself, however, is put into the second log's evidence rather than derived.
- `evidence_never_reopens` holds because the carrier is complete valid-time histories (`H = Bool × Bool`). On a carrier of *presents*, which the commission also asks about ("state"), evidence of repair must replace the present-state family and does reopen it. The claim should be scoped to history carriers.

**Repair.** Model correction as an act on one token whose dependents follow a declared policy (re-derive, keep as reference, keep as snapshot, or withdraw), and state the PA-E03 preserve/widen/narrow/replace classification per policy. Replace `rebase` with token-wise correction, and derive "wrong" from conflict detection.

## Objection 3 — corroboration is modelled as coreference, and the coverage clause presupposes the alignment it is supposed to test

- In `Corroboration.cases` the coverage clause "`∀ t ∈ h, t ≤ 3 → t = a ∨ t = b`" is phrased in **both sources' names**. Source 2 is said to know "any leak source 1 names", so the alignment is already inside source 2's content. If coverage is attributed to source 2 in its own names, the alignment is **forced by content**: unsupplied alignment gives exactly one leak, and "different occurrences" is inconsistent (`RecordsProbe.own_coverage_forces_alignment`). The README's sentence "Corroboration and double-counting are decided by supplied alignment" therefore depends on how coverage is attributed. That is another supply, and it should be named.
- The definition `src1` is unused.
- More basically, coreference of *occurrences* is not corroboration of *evidence*. In the `Inquiry` model contents are hard constraints, so a second agreeing independent report is evidentially idle until something is withdrawn (`indep.fam = copied.fam`). Once sources are fallible under a stated fault policy, copy and independent report differ **in the present answer, before any withdrawal** (`RecordsProbe.corroboration_changes_present_answer`): under "at most one process faulty", two independent reports settle "it leaks" and a report plus its copy does not.
- PA-E07 needs this second dimension (provenance of report tokens, i.e. a shared observation process), separately from occurrence alignment.

**Repair.** Keep three supplies separate: occurrence alignment (`SatAligned`), observation-process provenance (shared fault variables, the same polynomial variable in the provenance semiring), and the source's fault or reliability policy. Corroboration is then a theorem about the last two.

## Objection 4 — the "ladder" is not a ladder, and `KeySim` drops the scope that made the historical criterion meaningful

- `Ladder.lean` says the notions "form a ladder whose rungs differ". KeySim ⇒ BlockEq and KeySim ⇒ TraceEq hold, and TraceEq ⇏ BlockEq (`Branching`). But **BlockEq ⇏ TraceEq**: `a.0` and `a.0 + a.b` can become blocked in exactly the same environments, over every `Y : Type` and `E`, yet have different words (`Deadlock.blockEq_not_traceEq`, with the full quantified proof `Deadlock.blockEq01`). Rungs 2 and 3 are **incomparable**. "Can become blocked" is a may-deadlock test that ignores which words lead to the block. The rung that sits above both is CSP *failures* (traces with refusals) or De Nicola–Hennessy must-testing. That rung should be added, or "ladder" renamed to "lattice of consumer equivalences". The consumer-relativity conclusion is untouched, and slightly strengthened.
- `KeySim` here quantifies over **all** presents. The historical `KeySim` was on *formed* presents (`D.Φ`), with a `KeySimOn R` version for a closed set such as the reachable presents. The untimed `transport_iff_keySim` is right as stated. However, "the timed premises were about segments, not keys" omits that the formation predicate and the reachability scope were also dropped. An unreachable junk present sharing a key now refutes key simulation, although no history can tell. `KeySimOn reach` and its transport theorem are the version that answers "does the key suffice *for this subject's histories*".
- `Joint`: histories there are *words with endpoints*. `joinable_iff` asserts the existence of a joint run with the same endpoints and projected words, not one projecting to the given component *runs* (intermediate presents). Under nondeterminism these are different claims. Under a partial-order (Mazurkiewicz) reading, where `c` and `d` act on independent parts, `Swap`'s `[c,d]` and `[d,c]` are **one** history, so `endpoints_agree_no_joint` is a verdict about the chosen carrier (words). The independence relation is another supply.

## Objection 5 — the `Formation` abstraction makes the `CoupledFormation` junction true by definition and loses its content

- `formed F := {e | e.1 ∈ F.adm ∧ F.edge …}`, so `formed_at_iff` is `simp [formed]`. In the replay, formation was defined by the member laws at a shared assignment plus balance, and `valid_iff`/`formed_iff_hasSucc` were theorems that also required the **successor to be admissible**. Here an edge into an inadmissible configuration counts as formed (`FormationProbe.formed_into_inadmissible`).
- `Deadlocked` quantifies over *all* inputs, while the replay's formation and deadlock are *per input*. `formed_conservative_iff` therefore misses per-input deadlock: reading on all formed presents is conservative, and reading on those at one input loses the only configuration (`FormationProbe.per_input_deadlock`).
- The prose "admissible configuration, enabled operation and realized transition are three carriers related by projections with stated losses" is a fair conceptual statement. The Lean supports it only at the level of the definitions. The PA-B04/G01 claim should be marked as an *interface*, with the real junction (shared assignment, response admissibility, input-indexed deadlock) left to an actual transfer or re-proof of `CoupledFormation`.

## Smaller points

- **Clock principle hypotheses.** "Invariant ⇒ settled" needs **neither** the identity nor closure (`ClockProbe.invariant_imp_settled`). "Settled ⇒ invariant" needs the identity, and closure is never used. Without the identity the converse fails: a clock known to run exactly one unit ahead settles dates that are not invariant under its re-grading (`ClockProbe.date_settled_ahead`, `date_not_invariant_ahead`). The exact statement is "settled iff invariant under `{g'⁻¹ ∘ g}`". "Settled" is also global (a function of every reading). A specific reading can settle a non-invariant claim locally (its orbit field is a singleton). PA-C05 asks about records in hand, so the per-record orbit-field version deserves stating.
- **One clock, unconstrained times.** `cases G` applies one re-grading to all occurrences, and true times are unconstrained. Two drifting clocks, or a law on the occurrences, change the settled class. `cross_clock_before_field` covers only a bounded offset.
- `throughout_iff_no_excursion` is a *global* statement over all pairs of `C`-presents. For one observed pair, the criterion is local: no `y ∉ C` with `Reach x y ∧ Reach y z`. With a known number of elapsed steps it is bounded reachability. The prose describes the local case.
- `Temporal.failed_iff_covered`: "pending" and "unobserved" are not separated formally, since there is no `now`. Detection inside coverage is assumed perfect.
- `Records.satAligned_closed` proves that the equality on assignments is difunctional. The README's stronger "satisfaction never distinguishes an alignment from the equality it generates" (`SatAligned ρ ↔ SatAligned (closure ρ)`) is true but not stated.
- `silence_with_misses` holds by construction (`r = ∅` is always available). Bounded-miss or probabilistic detection is the informative rival.
- **"No universal smallest record."** `fut_anti` shows nesting, and `RevisionProbe.law_revision_separates` shows that the `Redundant` pair is withdrawal-equivalent but separated by a law revision. So "keeping constraints verbatim is not necessary" holds *for withdrawal consumers only*. For any declared union of classes there *is* a smallest congruence. The accurate claim is that the coarsest record is class-relative and antitone in the class. "Classes disagree" has so far been shown only in the nested sense, not as incomparability.

## Neglected rivals worth real mathematical work

1. **ATMS labels / provenance semirings** for `Inquiry`. These repair Objection 1 and unify supports, copies (shared variables) and counting (`ℕ[X]`). The test is whether `exclusion_survives_iff` lifts.
2. **Failures/testing semantics** as the missing rung (Objection 4), with a compositionality theorem in the style of `traceEq_sync`.
3. **Bitemporal token-wise correction** in place of `rebase`, with the as-of theorem stated over transaction-time intervals.
4. **Partial-order histories** with a supplied independence relation, to test which `Joint` verdicts are artifacts of words.
5. **Timed words.** The whole account is untimed, which the lead acknowledges. Joinability with clocks (the replay's `TimedInput/Joint`) is where "endpoints agree but no joint history" becomes physically interesting.

## Broader questions left open

- What does an inquiry state *retain* when acts include re-admission, correction with dependents and objection resolution together? Is there a Myhill–Nerode statement for the combined class, and is the withdrawal profile still exact there?
- Can "we were wrong" be *derived* from records (conflict plus a resolution policy) rather than written into the correcting evidence?
- Can a source's reliability policy be stated in Book I's supply vocabulary, so that corroboration becomes a support theorem?
- Is the right state notion for consumers that compose *and* ask about blocking the failures equivalence, and is it the Nerode congruence of some natural act class?

## Disposition requested

I suggest the lead do the following, in order of consequence:

- Rebuild `Inquiry` with justification labels (Objection 1).
- Re-scope the correction and as-of claims, and replace `rebase` (Objection 2).
- Name coverage attribution and source reliability as supplies in PA-E07 (Objection 3).
- Replace "ladder" with the incomparability result and a failures rung, and restore `KeySimOn` scope (Objection 4).
- Mark the formation junction as an interface (Objection 5).

None of this disturbs the strong core: synchronous composition, transport/middle exchange, consumer-relative retention, the duration characterization and support-based survival.
