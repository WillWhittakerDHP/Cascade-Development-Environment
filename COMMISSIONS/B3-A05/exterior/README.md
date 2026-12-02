# Exterior evidence about a hidden seal and an assembly's isolation

**Phase A return for [B3-A05](../README.md), on locked [N-r2](../../B3-A01/FOUNDATION_LOCK.md), from the `research/b3-a05-state-interfaces` handoff at `c614d4d`.** Research base `cdd8fee`. Nothing here is adopted; Books I–II are unchanged. An [independent critique](CRITIC.md) and its disposition are at the end.

| File | Contents |
|---|---|
| [`Redundant.lean`](Redundant.lean) | **the revised model**: trap and check valve in series, a non-partwise whole condition, the inquiry comparison, the detection asymmetry, the bridge on the whole family and its split-relative obstruction, a later-occasion question |
| [`Drain.lean`](Drain.lean) | the first construction, preserved with the critic's corrections marked in its docstrings |
| [`CriticProbe.lean`](CriticProbe.lean) | the critic's own constructions |
| [`check.py`](check.py) | finite enumeration from the local meanings, organization and laws, independent of Lean and the Lab |

## What was found

**Short answer.** An exterior reading warrants exactly what the supplied laws let pass through the boundary between the room and the hidden side. In this model, that is whether gas reached the fixture on this occasion. A *hidden* condition is settled only where the admitted family leaves no alternative explanation for that reading. The *whole* condition can be settled while its participating parts stay open. That happens when the whole's criterion groups several interior configurations. It needs three supplied premises: the occasion's context fixed by a test, exact detection, and alignment of the evidence's occasion with the question's occasion. Each premise is exhibited as necessary by a variant in which it fails. The established Cascade machinery carries the inference. `Assembly.field_of_amalg` computes every hidden field on the whole family from the fixture value. Whether amalgamation holds depends on which side the test act is placed. Its failure under one placement does not make the question unanswerable.

### The model and what is supplied

The organized whole is a fixture drain assembly separating a room from a sewer side. It was chosen because its central condition is **passive**: a water seal or a closed valve matters without switching or activity.

- **Parts, differently typed, each with an independent local meaning** (`Redundant.lean`):
  - the **trap**, whose retained condition is a quantity: water depth `Fin 4` in supplied units;
  - a **backwater check valve**, a directional passage member with modes `closes` / `stuck`;
  - a **cleanout plug**, `seated` / `loose`;
  - a **vent**, `clear` / `blocked`.
- **Context, not a part.** Whether the sewer side carries gas on this occasion.
- **Supplied static passage laws** for the sewer-to-room direction:
  - a trap passes gas iff it holds no water;
  - a stuck valve, a loose plug and a clear vent pass gas.

  Siphonage, pressure transients and evaporation *during* the observation are outside the model.
- **Supplied organization**, Book II's route reading, enumerated rather than derived. The trap and valve are in series on the fixture route, and the cleanout is a parallel route. The vent terminates outdoors (`orgOut`) or, as a comparison, indoors (`orgIn`).
- **The whole condition** `isolates`: every route to the room holds a member that does not pass gas. It concerns what would happen if gas were present. Under `orgOut` it equals *(trap sealed ∨ valve closes) ∧ plug seated* (`isolates_orgOut_eq`). No conjunction of separately chosen part predicates expresses it (`isolates_not_partwise`).
- **The exterior readout** `odor`: the inspector perceives sewer gas or test smoke at the fixture during this observation. Its meaning concerns the room side on one occasion, not the assembly. **The act** `test`: the inspector charges the sewer side with smoke on this occasion.
- **Admission.** Every combination of part values and context is admitted with some record (`every_inside_admitted`), faults included. Two laws constrain the family:
  - *reading*: odor iff gas reaches the fixture, i.e. the sewer is charged and the assembly does not isolate;
  - *charge*: a test on this occasion charges the sewer on this occasion.
- **The criterion**, kept separate from admission and never imposed on it. A supplied tolerance: trap depth at least 2, valve closes, plug seated, vent clear.

**Three distinctions kept apart.**

- The **condition**: the assembly isolates. It is a fact of the situation.
- Its **criterion**: every room route is interrupted, or for a part, the tolerance.
- **Our knowledge** of it: the field of the question over the family that the record admits.

### The decisive comparison

The comparison takes one hidden question (*does the trap retain a seal?*) and one whole question (*does the assembly isolate the room?*) and asks what each exterior record settles. All verdicts are `Field.Determined` / `Field.Underdetermined` over the admitted family, checked by finite `decide`.

| Record | Whole: isolates | Hidden: trap sealed | Other parts |
|---|---|---|---|
| untested, no odor | **open** | **open** | — (`untested_quiet_open`, `seal_not_identified` via `Abstraction.nonidentifiable`) |
| tested, no odor | **settled: yes** | **open** | valve open; *seal ∨ valve closes* settled; plug settled; trap tolerance open (`tested_quiet`) |
| tested, no odor, valve seen `stuck` | yes | **settled: yes** | (`valve_observation_resolves`; seeing it `closes` leaves the seal open) |
| tested, odor | **settled: no** | open | valve and plug open (`tested_odor`) |

**Identical readings with different hidden answers.** Without a test, "no odor" is compatible with a dry trap, because the sewer may simply carry no gas. So no function of the exterior record computes the seal. This applies N-r2's `nonidentifiable` directly.

**A settled whole with unsettled participants.** With a test, "no odor" settles isolation. Yet both members of the series route remain open: it may be a sealed trap or a closing valve, and only their disjunction is settled. This is the case Will anticipated, where a whole criterion groups several interior configurations. The open part values are a state of inquiry, not a further physical mode.

**An additional observation resolves the hidden question; the whole needed none.** Seeing that the valve is stuck settles that the trap is sealed. Seeing that it closes does not.

**Settling the fact does not settle conformance.** A tested "no odor" leaves the trap's tolerance open: a depth of 1 seals but is out of tolerance. That fault possibility is retained because the tolerance is not part of admission.

### The supplied premises are doing work, and each can be shown to

1. **Detection.** Weaken the reading law to soundness: odor implies gas, but gas may go unnoticed. Then a tested *no odor* no longer settles isolation, while a tested *odor* still settles its failure (`limit_asymmetry`). **A positive manifestation needs only soundness. A negative reading needs a detectability premise.** Under exact detection and a successful charge, the tested reading *is* the negated whole condition on tested occasions. The settlement in the table is the content of those two laws, not something the inquiry discovers beyond them (critic finding 2). The asymmetry is the result that does not restate the target.
2. **Context of the reading.** Without the charge law, which here means without a test, the whole is open. The test fixes the sewer context of the occasion read. The model does not separate an intervention from an observation of the same context: a gauge reading "charged" would give the same fields.
3. **Occasion of the question.** Persistence matters for a retained condition. Suppose the question concerns a later occasion, and the trap may lose up to one unit in between while gaining none (a supplied loss law). Then the aligned test settles isolation now but not later. Observing the trap within tolerance now *does* settle it later (`later_needs_tolerance`). Under that loss law, **the tolerance acquires a consequence, and the settled present whole does not carry it.**

### All-parts rules and organization

- *"Isolates iff every part is closed"* fails on a participating part: a dry trap behind a closing valve isolates (`all_closed_rule_fails`). The direction from all parts closed to isolation does hold.
- *"Every part acceptable ⇒ the whole isolates"* holds for the outdoor vent and fails when the vent terminates indoors (`organization_decides`). A clear vent is the vent's acceptable mode, yet it opens a route to the room. A locally faulty assembly, with a dry trap and a closing valve, can isolate.

The whole condition is a function of the part values **and** the organization. The part names do not determine it.

### What was reused, and the bridge

- **`Assembly.field_of_amalg`** (with `PreSurgery` and `Amalg`). Inside: the parts, the context and the test act. Outside: the odor record. Interface: the fixture value. Under this split, amalgamation is *proved* for the whole family and every organization (`amalg_actInside`). `whole_family_field` then gives every hidden field under "tested" (inside evidence) and an odor record (outside evidence) as the union over the fixture values the record permits. The reading carries exactly the fixture value; the test works by changing which hidden cases are admitted, not by adding interface information.
- **Split-relative obstruction.** Suppose instead the test act is placed on the exterior side, with the parts on the inside and the full record on the outside. Then *no* single-valued interface of any type amalgamates (`no_single_valued_interface_actOutside`). Across that cut, the charge law is N-r2's own `NonDifunctional.K` (`charge_law_is_K`), so `NonDifunctional.not_eqRep` applies. The question is still answered, by the field itself and by the other split. This confirms the brief's caution: failure of amalgamation does not establish unanswerability.
- **`Abstraction.nonidentifiable`** gives the untested ambiguity. `Field`, `restrict`, `Field.Determined` and `Field.Underdetermined` carry every verdict.

**Supplied, not inherited:**
- local passage meanings;
- the route enumeration (Book II's route reading as a list; deriving routes from an organization was not attempted);
- the reading, charge and loss laws;
- the tolerance;
- persistence of the valve and plug.

No new primitive was needed for this experiment. That is not a claim for every exterior inference.

### Scope and what remains open

- **Model scope.** One small finite model with static laws. The sewer-to-room direction only; the valve's directional behaviour is used only in that direction. No feedback, dynamics or stability.
- **Fault classes.**
  - Retained: every part fault and combination.
  - Excluded by supply, and named: a failed test charge, a missed odor (weakened in item 1), dynamic seal loss during the test, and unmodelled change between occasions (modelled in item 3 for the trap only).
- **No general theorem** that a whole criterion with redundant routes is always settled with open participants. The example exhibits it; the general condition is a fibre condition of the whole question over the record. A natural home would be Book II's route summaries composed with Book I's sufficiency.
- **No whole-level irreducibility or reduction verdict** follows. Here the whole condition is computed from part values and the organization.

**Next question.** When can a route summary of an organization (Book II) be composed with the observation laws to give the whole condition's field directly, without enumerating hidden configurations? Where does correlated supply such as the charge law, or a shared context, break that composition? This connects `R-20261201-correlated-route-summaries` with the present bridge.

## Disposition of the critique

The [critique](CRITIC.md) was run in a fresh context against the first construction (`Drain.lean` at commit `8556110`, plus its §3b). Its probes are in [`CriticProbe.lean`](CriticProbe.lean). It found every Lean statement correct and every docstring accurate apart from two scope errors. It identified three consequential interpretive problems. Each changed the return:

1. **The obstruction depended on the split.** The critic placed the test act inside and proved amalgamation on the whole family. *Accepted.* The bridge is now reported on the whole family (`Redundant.amalg_actInside`, `whole_family_field`), and the obstruction is stated as split-relative. `Drain.lean`'s docstring is corrected.
2. **On tested occasions the reading restates the target under exact detection and a successful charge.** *Accepted.* The investigator had already added the detection-limit variant independently (`Drain.limit_negative_open_positive_settled`); the critic's `incomplete_detection` confirms it. The return now leads with the asymmetry and names the charge law's exclusion of a failed test.
3. **With one-part routes, `isolates` was a conjunction over participants**, and the "not a conjunction" claim was wrong. *Accepted.* The model was **replaced**: the check valve in series with the trap makes the whole non-partwise (`isolates_not_partwise`). The critic's `orgSeries` probe exhibited the same mechanism.

Two qualifications were also adopted:

- **"Whole settled, parts open" reached only a non-participant and a sub-threshold grade.** In the revised model, both series participants stay open (`tested_quiet`). The critic's `series_whole_settled_participant_open` showed the same.
- **The misaligned model only deleted the charge law** (`misaligned_is_untested`). It is replaced by the later-occasion question (`later_needs_tolerance`), developed from the critic's `later_seal_open`, which now also gives the tolerance a consequence.

The fault-class sentence (finding 6) and the intervention/observation remark (finding 7) are in the text above. `Drain.lean` is preserved as the useful failure; its corrections are marked.

## Verification

From the repository root:

```sh
python3 -I -B scripts/research-lean.py check --base cdd8feedc98d55d19aca43a5e00d18849afc6432
python3 -I -B COMMISSIONS/B3-A05/exterior/check.py
```

The research check freshly elaborated `Drain.lean`, `Redundant.lean` and `CriticProbe.lean` against N-r2 (build key `0100a243…9dea`). Each module's axioms are only `propext`, `Classical.choice` and `Quot.sound`, and the runner's adverse compiler controls behaved as expected. `check.py` enumerates the model from the local meanings, organization and laws without Lean or the Lab. It shares the encoding of the laws with the Lean, so it cannot detect a mis-encoded law. Two adverse controls make it fail: dropping the loss law, and letting a depth-1 trap pass gas.
