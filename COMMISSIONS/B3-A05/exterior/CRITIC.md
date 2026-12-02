# B3-A05 independent critique: exterior evidence, the drain assembly

Fresh-context critique of `Drain.lean` and `check.py` against the brief and the proposal. I re-read the native declarations used (`PreSurgery`, `Amalg`, `field_of_amalg`, `fieldEq_iff_amalg`, `NonDifunctional.K`, `Abstraction.nonidentifiable`, `Field`, `Field.Determined`, `Field.Underdetermined`, `restrict`) at `/tmp/r2/NATIVE/LEAN/Cascade/`. `Drain.lean` compiles and `check.py` passes. My probes are in `CriticProbe.lean`, which copies the needed definitions verbatim into namespace `B3A05.Critic` and compiles with no `sorry`. It also `#print`s `isolates` and `Amalg` and `#check`s `field_of_amalg`. Each Lean statement I tested says what its docstring says, with the exceptions in findings 1 and 3. The problems are about interpretation: what the hypotheses and the chosen supply actually carry.

**1. The "scoped obstruction" is an artifact of the inside/outside split, and the bridge holds on the whole family under a natural alternative split.** *Consequential.*

Challenged claim: `no_single_valued_interface` together with its docstring, "on the whole family … no single-valued interface of any type amalgamates: the charge law relates the exterior act to the hidden context outside the fixture interface". The return's narrative then needs the tested/untested subfamily split to apply `field_of_amalg`.

The theorem is correct as stated. However, its hypotheses `hins : S.ins = Prod.fst` and `hout : S.out = Prod.snd` fix the split, and that split puts the inspector's test act on the exterior side. The smoke is introduced on the sewer side. The inspector's act is just as naturally a known condition of the hidden side. `Field`'s native `i : X → Prop` evidence exists for exactly such known inside conditions.

`splitT` takes `ins m = (m.1, m.2.test)`, `out m = m.2.odor`, with the fixture value as the interface. Under it, `amalg_whole_family` proves `Amalg (splitT org)` on **all** of `Γ org` for every organization. `whole_family_field` is then `field_of_amalg` on the whole family, with "tested" as inside evidence and the odor reading as outside evidence. `tested_quiet_via_interface` recovers the decisive verdict from the right-hand side alone.

So the charge law does not obstruct an interface route. It obstructs one only when it straddles the chosen cut. This is exactly the `NonDifunctional.K` situation that `charge_law_is_K` identifies, and that pattern always depends on which coordinates sit on which side. `interface_route_overshoots` is likewise a statement about that split, not about the question.

Repair:
- State the obstruction as split-relative: "with the act read on the exterior side".
- Report `amalg_whole_family` as the positive bridge.
- Optionally present the tested/untested subfamilies as the special case of fixing `i` on the alternative split.

What survives is useful and worth keeping. Whether an interface route exists depends on where the act is placed, and failure of amalgamation under one split does not make the question unanswerable.

**2. Under the supplied laws, the tested readout restates the target.** *Consequential for the "readout has its own interpretation" requirement; partly mitigated.*

Challenged claim: that odor "is not the target".

Odor does have an independent meaning: a room-side perception on this occasion. The untested family also shows that it is not the target there (`quiet_reading_open`). On tested occasions, however, `tested_odor_is_not_isolates` proves that `odor = !isolates orgOut` for every admitted case. The decisive "aligned test + no odor settles the whole" is therefore a consequence of two supplied laws, exact detection and the charge law. Together they make the readout a renaming of the negated whole condition on that subfamily. It is not something the inquiry discovers.

I checked how much work exact detection does. Under sound-but-incomplete detection, `incomplete_detection` (my `ΓW`) gives the following:
- tested no-odor leaves the whole open;
- tested odor still settles non-isolation.

The investigator has since added the same probe independently (`limit_negative_open_positive_settled`, §3b of the working-tree `Drain.lean`). My probe confirms it.

Repair: present `test_quiet_settles` as "settled under exact detection and successful charge". Lead with the asymmetry (a positive reading settles failure; a negative reading needs a detectability premise), since that is the result that does not merely restate the target. Note also that the charge law "test → charged" excludes a failed test, such as smoke that does not reach the stack. That is an exclusion of a fault, and it is supplied, not evidenced. Retained faults are part faults only; procedure and instrument faults are excluded by supply (see 6).

**3. With the supplied organizations, `isolates` *is* a conjunction of part predicates; the all-parts rule fails only because a non-participant is included.** *Consequential for the whole criterion.*

Challenged claim: the module docstring says that `isolates` "is not a conjunction of similarly named part predicates (`all_closed_rule_fails`)".

Both organizations use only singleton routes. Two theorems follow:
- `isolates_orgOut_conj`: `isolates orgOut = (trap does not pass) && (plug does not pass)`.
- `isolates_orgIn_eq_allClosed`: `isolates orgIn = allClosed` exactly, so the all-parts rule *holds* for `orgIn` (`all_closed_rule_holds_orgIn`).

`all_closed_rule_fails` therefore shows only that the vent takes part in no `orgOut` route. The route-as-series machinery (`r.any`) never does work, because no route has two parts. The organization varies only which parts are conjoined.

A genuinely non-conjunctive whole condition needs a route with more than one part. `orgSeries := [[trap, cleanout]]` gives `isolates_series`: isolation iff (trap sealed or plug seated). `series_not_conjunction` proves that no conjunction of separately stated predicates on depth, plug, vent and context equals it.

`organization_decides` remains a good example, but of a different point. The vent's *acceptability* criterion (clear) is the opposite of its contribution to isolation in `orgIn`, so local acceptability and the whole criterion come apart. That is about the tolerance criterion, not about non-conjunctive composition.

Repair: either add a series or redundant route so that the whole criterion is not a renamed conjunction, or withdraw the "not a conjunction" claim and say that the whole criterion is "a conjunction over the parts that the organization makes participants".

**4. "Whole settled, parts open" is weaker than stated: every participating part's closure is settled.** *Qualification, consequential for the chosen discriminator.*

In `orgOut`, tested no-odor settles the trap seal (`test_quiet_settles`) and also the plug (`orgOut_participants_settled`). What stays open (`test_quiet_parts_open`) is limited to two things:
- the vent, which participates in no route;
- the trap's grade above the sealing threshold (depth 1 versus ≥2). This relies on the supplied law that any water seals, `passes trap ↔ depth = 0`.

These are a non-participant and a sub-threshold quantity. The brief's discriminator, "a settled whole answer with unsettled part values", is met literally, but not in the strong sense that a part relevant to the whole remains undecided.

The series organization gives the strong version. `series_whole_settled_participant_open` shows that tested no-odor determines isolation while the trap's seal and the plug's mode are both underdetermined. That is redundancy, which is exactly where a whole condition groups several interior configurations.

The "tolerance open" result is still genuine and worth keeping: settling the fact does not settle conformance to a criterion. It depends on the supplied law that depth 1 seals. If a smoke test's pressure could break a shallow seal, that law would change.

**5. The misaligned model makes alignment a premise only trivially.** *Qualification.*

Challenged claim: §3, that "occasion alignment is a premise".

In `ΓMis`, the charged-sewer coordinate of the other occasion is read by nothing else, so the charge law constrains an idle variable. `misaligned_is_untested` proves that the hidden assignments admitted with record (tested, no odor) in `ΓMis` are exactly those admitted with (untested, no odor) in `Γ`. "Misaligned" is therefore "the charge law deleted". The theorem is true, but it shows only that dropping a law yields less.

The model also supplies the alignment that matters most for a passive condition: a single `Inside` for the parts across both occasions, i.e. persistence. `later_seal_open` (family `ΓB`) has test and reading aligned on occasion a, with the question about the trap at a later occasion b, where depth may only fall (evaporation, supplied). In this family the seal at b is open despite the aligned test.

Repair: present alignment as two premises:
- the context of the evidence aligned with the reading (the current model);
- the occasion of the evidence aligned with the occasion of the question, which depends on a persistence law for the retained condition.

For a retained condition like a trap seal, the second premise is the more consequential one.

**6. Fault retention is genuine for parts, but supply excludes other faults.** *Qualification.*

`every_inside_admitted` and `faults_admitted` hold, and the tolerance is never imposed on admission. Faults of the test procedure are excluded by the charge law (finding 2). Observation faults are excluded by exact detection (finding 2). Faults of the static passage laws (siphonage, pressure) are excluded, and the docstring discloses this.

Repair: one sentence listing which classes of fault are retained and which are excluded by supply.

**7. Smaller points.** *Minor.*

- The test is used only to fix the sewer context. An unforced observation of the sewer state ("a gauge reads charged") would give identical fields. The model does not separate intervention from observation, and the return should not claim that it does.
- `trap_not_identified` is a direct and correct instance of `nonidentifiable`. It adds nothing beyond `quiet_reading_open`.
- `check.py` shares the encoding of the laws with `Drain.lean`, so it cannot detect a mis-encoded law (as PHASE_A notes). Its item 7 checks the general obstruction only on specific witnesses; the Lean proof covers it in general.
- I found no hidden nonemptiness or consistency assumption:
  - `Field.Determined` carries its own witnesses.
  - `PreSurgery.compat` is proved from `lawful`.
  - `Amalg` on `Γ0`/`Γ1` is proved, not assumed.

**Bounded reasons for confidence.**

- Every `Field` verdict in `Drain.lean` is kernel-checked by finite `decide` over the 32 × 4 situations. Each docstring matches its statement, with the scope corrections in findings 1 and 3.
- The bridges `untested_field` and `tested_field` are genuine applications of `field_of_amalg`, with amalgamation proved for the concrete subfamilies.
- The point that failure of amalgamation does not make a question unanswerable is correct. Finding 1 strengthens it: the question is answerable through an interface route as well, once the split changes.
- The interpretation (passive seal, standing isolation as a condition about what would happen, a tolerance kept separate from admission) is coherent and fits the proposal.

The decisive inferences rest on three supplied laws:
- exact detection;
- successful charge;
- part persistence across occasions.

They also rest on singleton-route organizations. The return should foreground all four.
