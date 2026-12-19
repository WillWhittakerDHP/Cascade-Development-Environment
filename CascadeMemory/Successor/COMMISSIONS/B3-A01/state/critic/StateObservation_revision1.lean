/-
B3-A01 · When do the available observations distinguish two proposed states of one organized bearer?

Downstream research on the locked N-r2 (archive 4af9ec4a…5ec4, manifest 3d348586…39a8, build key 0100a243…9dea).
Not native.  Elaborate with `lake env lean <absolute path>` in the verified r2 project.

Two accounts of a proposed state, given the same bearer, the same observation and the same question:

* **Readout (supervenience).**  A state is a value `σ m` of a readout of the Books I–II situation `m` of the bearer
  (prepared opening §2.1, "read off" coordinates; the record-profile account of `preparation/Accounts.lean` (C) is a
  readout by the record language).
* **Expansion (an added degree of freedom).**  A state is a new coordinate adjoined to each situation, "a new variable
  fact, which is not dependent on anything in book one or book two" (Owner, G9R-D-07 N, P; G9R-D-08): the family is a
  set `Γ' ⊆ M × S`, `Cascade.Family.expand Γ I` with any supplied coupling laws.

The question is the same for both: given an observation `f` of the Books I–II situation, are two proposed states
`s₁`, `s₂` *distinguished*, i.e. is no reading compatible with both?

Results.
* `distinguishes_iff_no_confounder`: distinguished exactly when no confounding pair exists.
* `rect_not_distinguishes`: if the state is independent of the situation (`Cascade.Assembly.Rect`), no observation of
  the situation distinguishes two inhabited states — not even complete observation.  Only a law coupling the state to
  the situation, or a channel reading the state, can.
* `readout_complete`: under the readout account, complete observation distinguishes every two distinct states.
* `accounts_agree_iff_resolves` (the bridge): the two accounts give the same verdict for every observation and every
  pair of states exactly when complete observation of the situation resolves the state on the family
  (`Cascade.Observation.Resolves Γ' Prod.fst Prod.snd`), i.e. when the state supervenes on the situation over the
  admissible family.  `graph_of_resolves` constructs the readout; `resolves_old_iff` says which partial observations
  then suffice.
* `gerrymander`: whenever a reading confounds the two states, some law that leaves the question open on its own decides
  it jointly with that reading.  "Leaves the question open by itself" is therefore no test of non-circularity: the
  independence of a deciding premise has to be supplied with its definition.
* `Hysteresis`: a thermostat with a dead band.  The present reading resolves the state outside the band and not inside
  it: no present readout represents the bearer (the accounts part), and the parting is decided by history.
* `History`: the same bearer over three stages with an unknown beginning.  The stage-2 state is determined by the
  temperature record exactly when some reading lies outside the band; on an all-band record it is the unknown
  beginning, and any premise deciding it decides the state at every stage.

This file holds what revision 1 stated and revision 2 (`state/StateObservation.lean`, imported here) does not carry:
`law_must_couple`, `readout_complete`, `resolves_graph`, the bridge `accounts_agree_iff_resolves` with its thermostat
instance `Hysteresis.no_present_readout`, and for the history `allMid_decider_fixes_every_stage`,
`record_not_resolves`, `history_resolves`.  Everything else of revision 1 is revision 2's declaration of the same
statement (there `resolves_channel_iff`, `resolves_of_channel`, `Hysteresis.sensor_not_distinguishes`,
`History.beginning_independent` name what the summary above calls `resolves_old_iff`, `resolves_of_old`,
`on_off_not_distinguished`, `beginning_free`; `gerrymander` is stated there with the sharper conclusion `p.2 ≠ s₂`).
-/
import COMMISSIONS.«B3-A01».state.StateObservation

set_option autoImplicit false

namespace BookIII.Research.StateObservation

open Cascade Cascade.Answer Cascade.Family Cascade.Observation

variable {M S O : Type}

/-! ## Where the accounts part -/

/-- **Supply that keeps the state independent never helps.**  Restricting the family by any law under which the state
stays independent of the situation leaves two inhabited states indistinguishable by every observation of the
situation. -/
theorem law_must_couple {Γ' : Set (M × S)} (L : M × S → Prop) (hR : Assembly.Rect (restrict Γ' L)) {s₁ s₂ : S}
    (h₁ : ∃ p ∈ restrict Γ' L, p.2 = s₁) (h₂ : ∃ p ∈ restrict Γ' L, p.2 = s₂) (f : M → O) :
    ¬ Distinguishes (restrict Γ' L) f s₁ s₂ :=
  rect_not_distinguishes hR h₁ h₂ f

/-- **Under the readout account, complete observation distinguishes every two distinct states.**  Any failure to
distinguish is a failure of the observation policy, never of the bearer. -/
theorem readout_complete (Γ : Set M) (σ : M → S) {s₁ s₂ : S} (h : s₁ ≠ s₂) : DistinguishesR Γ σ id s₁ s₂ := by
  intro m _ m' _ h₁ h₂ he
  exact h (h₁ ▸ h₂ ▸ congrArg σ he)

/-! ## When they agree: the bridge -/

/-- Complete observation of a readout's graph resolves the state. -/
theorem resolves_graph (Γ : Set M) (σ : M → S) : Resolves (graph Γ σ) Prod.fst Prod.snd := by
  rintro ⟨m, t⟩ ⟨_, ht⟩ ⟨m', t'⟩ ⟨_, ht'⟩ (he : m = m')
  simp only at ht ht' ⊢
  rw [ht, ht', he]

/-- **The bridge.**  The expansion account agrees with some readout on every observation and every pair of proposed
states exactly when complete observation of the situation resolves the state on the admissible family. -/
theorem accounts_agree_iff_resolves [Nonempty S] (Γ' : Set (M × S)) :
    (∃ σ : M → S, ∀ (f : M → M) (s₁ s₂ : S),
        Distinguishes Γ' f s₁ s₂ ↔ DistinguishesR (Prod.fst '' Γ') σ f s₁ s₂) ↔
      Resolves Γ' Prod.fst Prod.snd := by
  constructor
  · rintro ⟨σ, hσ⟩ ⟨m, t⟩ hp ⟨m', t'⟩ hp' (he : m = m')
    subst he
    by_contra hne
    have hR := readout_complete (Prod.fst '' Γ') σ hne
    have hE := (hσ id t t').2 hR
    exact hE (m, t) hp (m, t') hp' rfl rfl rfl
  · intro h
    obtain ⟨σ, hσ⟩ := graph_of_resolves h
    refine ⟨σ, fun f s₁ s₂ => ?_⟩
    conv_lhs => rw [hσ]
    exact distinguishes_graph

/-! ## Witness: a thermostat with a dead band -/

namespace Hysteresis

open Temp Heat

/-- **So no readout of the present reading represents the thermostat**: the accounts part here. -/
theorem no_present_readout : ¬ ∃ σ : Temp → Heat, ∀ (f : Temp → Temp) (s₁ s₂ : Heat),
    Distinguishes Γ' f s₁ s₂ ↔ DistinguishesR (Prod.fst '' Γ') σ f s₁ s₂ :=
  fun h => present_not_resolves ((accounts_agree_iff_resolves Γ').1 h)

end Hysteresis

/-! ## The same bearer over three stages, with an unknown beginning -/

namespace History

open Hysteresis Temp Heat

instance (t : Fin 3 → Temp) : Decidable (Edged t) := by unfold Edged; infer_instance

/-- **On an all-band record, any premise that decides the stage-2 state decides the state at every stage**:
`stateAt t h i = stateAt t h' i` for all `i` follows from agreement at stage 2.  So no premise decides it without
fixing the heater's state at some occasion — the beginning included. -/
theorem allMid_decider_fixes_every_stage (t : Fin 3 → Temp) (hE : ¬ Edged t) (h h' : Heat)
    (h2 : stateAt t h 2 = stateAt t h' 2) (i : Fin 3) : stateAt t h i = stateAt t h' i := by
  rw [allMid_is_beginning t h i hE, allMid_is_beginning t h' i hE]
  rwa [allMid_is_beginning t h 2 hE, allMid_is_beginning t h' 2 hE] at h2

/-- **The record does not resolve the stage-2 state on the family** (the all-band record confounds) … -/
theorem record_not_resolves : ¬ Resolves ΓH Prod.fst (fun c => stateAt c.1 c.2 2) := by
  intro h
  exact absurd (h ((fun _ => mid), on) trivial ((fun _ => mid), off) trivial rfl) (by decide)

/-- … **and a known beginning makes the state supervene on the history**: given the record and the beginning, the
state is a readout, so the two accounts agree at the history grain. -/
theorem history_resolves : Resolves ΓH id (fun c => stateAt c.1 c.2 2) :=
  fun c _ c' _ h => by rw [show c = c' from h]

end History

end BookIII.Research.StateObservation

#print axioms BookIII.Research.StateObservation.accounts_agree_iff_resolves
#print axioms BookIII.Research.StateObservation.History.allMid_decider_fixes_every_stage
