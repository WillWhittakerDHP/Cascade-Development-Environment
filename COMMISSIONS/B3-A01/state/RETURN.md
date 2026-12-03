# B3-A01 · First state return: when do the available observations distinguish two proposed states?

This return is for mathematical review with the Owner. It is Phase A work on the locked **N-r2**: archive `4af9ec4a…5ec4`,
manifest `3d348586…39a8`, build key `0100a243…9dea`. The reused r2 build was verified as `R2_SETUP.md` prescribes; see
[`logs/R2_BUILD_CHECK.txt`](logs/R2_BUILD_CHECK.txt). All results are downstream proofs in
[`StateObservation.lean`](StateObservation.lean). They are provisional and nothing here is adopted. Phase B is not
entered.

## The comparison

**Bearer, observation and question.** The state carrier is `Γ' ⊆ M × S`:
- `M` is the Books I–II situation an organization supplies for the bearer: its constituents, attributes and routes. Call
  this the *declared cut*.
- `S` is a proposed state coordinate.
- `Γ'` is its admissible family. Formally it is an N expansion (`Cascade.Family.expand`) restricted by any coupling laws.

An available observation is a channel `f : M → O`. The question asks whether `f` distinguishes proposed states `s₁` and
`s₂`, in two senses:
- worst case: no reading is compatible with both, so their supports are disjoint (opening §4.3);
- per reading: a given reading `y` warrants a state.

**Two serious accounts.**
- **Readout (supervenience).** A state is a function of the situation. This is the opening's §2.1 reading "off the
  organization's coordinates" and the record-profile account (`preparation/Accounts.lean` (C)).
- **Expansion (an added degree of freedom).** The Owner's hypothesis is that state is "a new variable fact, which is not
  dependent on anything in book one or book two" (G9R-D-07 N, P; G9R-D-08). I use the recovery author's rendering of it
  as an N expansion; the Owner's own formulation is kept distinct. "Not dependent" has two readings, kept apart below.

## What was found

1. **On one admissible family, the account does not change what an available channel distinguishes**
   (`expansion_is_readout`). This holds by definition: every expansion is a readout of the expanded description. So the
   accounts cannot part on any observational question about a fixed family. They part only on *which description counts
   as the bearer's Books I–II situation*: does the state supervene on the declared cut?
2. **Supervenience is pairwise distinguishability under complete observation of the cut**
   (`resolves_iff_complete_distinguishes`). This is N's `Resolves`, unfolded. A supervening family is the graph of a
   readout (`graph_of_resolves`).
3. **What an available channel can establish.** A channel of the cut resolves the state on the whole family exactly when
   two things hold (`resolves_of_channel`, `resolves_channel_iff`):
   - the state supervenes on the cut;
   - the channel resolves that readout.

   Without supervenience, a single reading may still warrant the state; inside the thermostat's band none does. To
   resolve the state across the family, something more must be supplied:
   - a channel beyond the cut;
   - a history with a transition law;
   - a coupling law.
4. **The two readings of "not dependent" have different consequences.**
   - Independence (`Rect`) makes every inhabited state compatible with every admitted situation
     (`rect_every_situation_every_state`). With two inhabited states, no reading of the cut excludes either. Under this
     reading the Owner's state would be unobservable by construction, which cannot be what is meant.
   - Non-supervenience is weaker: some readings warrant the state and others confound it. This is the plausible reading
     of G9R-D-08's "not a function of the attribute values of its constituents".
5. **Non-circularity.** "The premise alone leaves the question open" does not certify that a premise doesn't already
   state the condition. A law built from the conclusion passes that test and, with the confounding reading, decides it
   (`gerrymander`, `gerrymander_decides_of_two`). A stronger criterion works: the premise does not read the state
   coordinate, i.e. it factors through the cut. Such a premise cannot split a situation that admits two states
   (`stateBlind_cannot_decide`). This criterion is relative to the declared cut.
6. **Witness: one bearer at two grains.** A thermostat with a dead band.
   - **Sensor as the cut.** The added state layer is conservative (`conservative`, via N's `expand_conservative_iff`), so
     every old answer is preserved. The state is coupled to the reading (`not_rect`) but does not supervene on it
     (`present_not_resolves`). A reading below the band warrants "on" (`low_warrants_on`). Inside the band the state is
     underdetermined (`mid_underdetermined`), and no sensor-blind premise decides it (`sensorBlind_never_decides_mid`).
   - **Relay contact counted as an attribute of a constituent.** The state is a readout (`relay_grain_resolves`).
   - **Both grains.** The sensor channel distinguishes the same states at both grains, by definition
     (`sensor_channel_same_at_both_grains`). For this bearer, which account holds is a choice of organization, not an
     observational fact.
7. **Witness over time, with an unknown beginning.** Over three stages the beginning is free (`beginning_independent`).
   - The sensor record determines the stage-2 state exactly when it touches an edge of the band (`determined_iff_edged`).
   - On an all-band record, the state at every stage equals the beginning (`allMid_is_beginning`).
   - Any premise that settles it separates the two beginnings (`decider_reads_beginning`). That means it reads the
     heater's state before the record, which the sensor never observes.

## What the strongest rival accounts for, and what decides

The expansion account captures something the present-grain readout cannot: memory. The thermostat inside its band is in
one of two states, and its present situation, observed completely, does not fix which. That is a real, physically
ordinary phenomenon, not an artifact of notation.

What it does not establish is that the extra freedom belongs to the *whole* rather than to an unobserved part. At the
relay grain the same freedom is an attribute of a constituent, and the available channel cannot tell the difference
(finding 1).

**The deciding condition is supervenience relative to the declared organization.** The deciding supply is one of:
- **a channel beyond the cut**, which observes the relay or the heater;
- **a history with an edge reading and the transition law**;
- **the state at some occasion**, i.e. the beginning.

The third reads the state coordinate. It is legitimate evidence if it is an observation, but it is not a premise
independent of the condition.

## Independent challenge

A fresh critic (a separate agent with only the file, the sources and the claims) attacked revision 1. Its probe is
[`critic/CriticProbe.lean`](critic/CriticProbe.lean) (elaborates). Revision 1 is kept at
[`critic/StateObservation_revision1.lean`](critic/StateObservation_revision1.lean).

**Strongest objection (rated fatal to revision 1's central inference).** Every expansion is already a readout of the
expanded situation. Revision 1's "parting" of the accounts on the thermostat therefore came from *where the situation was
cut*: the relay had been left out of the organization. Revision 1 had presented the parting as a property of the bearer.

**Repairs:**
- the central claim is restated as grain-relativity (findings 1 and 6);
- the bridge theorem `accounts_agree_iff_resolves` was demoted, as a renamed field law, to
  `resolves_iff_complete_distinguishes` and `graph_of_resolves`;
- per-channel results now lead;
- the two readings of "not dependent" are separated;
- the openness test was replaced by state-blindness;
- `gerrymander`'s conclusion was corrected to "excludes `s₂`", and it decides only in the two-state case;
- a misread history theorem was replaced by the critic's `decider_reads_beginning`, generalized to every all-band record;
- the redundant `law_must_couple` and the trivial `history_resolves` were dropped.

**Recheck after repair.** The same critic reviewed revision 2 and found nothing fatal. It asked for three narrowings,
all applied:
- finding 3: "on the whole family";
- finding 4: "when at least two states are inhabited";
- finding 6: "for this bearer", with the Owner's sharpened hypothesis named as untested.

Revision 2 was re-elaborated after these edits ([`logs/SUMMARY.txt`](logs/SUMMARY.txt)):
- `StateObservation.lean`: exit 0, no errors, no `sorry`; axioms only `propext`, `Classical.choice`, `Quot.sound`;
- `StateObservation_INVERTED.lean`, which inverts one executable guard: fails with exactly one error, at that guard;
- the critic's probe still elaborates.

## Not performed, and limits

- **Original-record comparison.** No claim here is about what original records warrant, so no inquiry claim was frozen
  and no protected case family was opened. The D3 reservation is untouched. Results are carried forward as proofs.
- **Instruments not used.** No executable route (`Cascade.askIn`), no Lab `relational`/`history` instruments, and no
  Harel fragment were used. Every result is a direct proof, so there is no route reply to distinguish from a predicted
  answer.
- **Scope of the witnesses.** The witnesses are small finite families. The general results (findings 1–5) hold for
  arbitrary `M` and `S`.
- **The prepared `Accounts.lean`** was read, not imported; it builds on the historical assembly. Overlapping statements,
  such as `profile_injective_iff_separates`, were re-proved here only through N-r2's own `Resolves`, `Rect`, `expand` and
  `Field`.

## Next question

**Is there a whole-level condition that is not a function of constituent attributes under *any* admissible organization
of the bearer, and what would decide that?** This is G9R-D-08's sharpened hypothesis.

Finding 1 shows that no observation of a fixed family can decide it. The decision must come from questions about
organization itself, for example:
- Replacement: does the condition survive replacing the constituent that would carry it at a finer grain? This is
  PERSIST.
- Joint fixing: is the condition fixed only jointly, as the Gen 9 junction potential was proposed to be?

Answering it would say when "the same thing changes condition" is a change of the whole rather than of a part.

Finding 7 also bears on the stage questions registered separately (PR #11):
- *unknown beginning versus the middle*: an unknown beginning leaves memory states undecidable exactly on records that
  never reach an edge;
- *cyclic versus acyclic*: band-edge resets act like erasure.

## Register entries updated

The record of each is appended, provisional, with evidence pointers:
- `R-20261201-n-obl-state`: the contrast with organization is relative to a declared organization for the bearer
  examined, and the any-organization version is open.
- `R-20261202-b3-pa-a02-whole-level-meaning-makes`: the readout versus separately supplied whole coordinate pair agrees
  exactly under supervenience; the dead band is a grain-relative witness.
- `R-20261202-b3-pa-d01-answer-partition-observation-partition` (d): settlement under a state-dependent law, and the
  history criterion.
