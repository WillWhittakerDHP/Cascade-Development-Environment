import CascadeMemory.State.Observation.Distinguishability

/-!
# When the two accounts of a state agree

A state of a bearer in a situation `m : M` is given either as a *readout* `σ m`, or as a new coordinate adjoined to the
situation, with admissible family `Γ' ⊆ M × S`.  An observation `f` *distinguishes* two states when no reading of `f` is
compatible with both.

* `readout_complete`: under a readout, complete observation distinguishes every two distinct states.
* `accounts_agree_iff_resolves`: for nonempty `S`, some readout gives the same verdict as the family for every
  observation `M → M` and every pair of states iff complete observation of the situation resolves the state on the
  family.
* `Hysteresis.no_present_readout`: no readout of its present reading represents the thermostat with a dead band.
* `History`: over three stages with an unknown beginning the temperature record does not resolve the stage-2 state
  (`record_not_resolves`).  On an all-band record, two beginnings with the same stage-2 state have the same state at
  every stage (`allMid_decider_fixes_every_stage`).
-/

set_option autoImplicit false

namespace Cascade.State.Observation

open Cascade Cascade.Answer Cascade.Family Cascade.Observation

variable {M S O : Type}

/-! ## Complete observation under a readout -/

theorem readout_complete (Γ : Set M) (σ : M → S) {s₁ s₂ : S} (h : s₁ ≠ s₂) : DistinguishesR Γ σ id s₁ s₂ := by
  intro m _ m' _ h₁ h₂ he
  exact h (h₁ ▸ h₂ ▸ congrArg σ he)

/-! ## Agreement of the two accounts -/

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

/-! ## A thermostat with a dead band -/

namespace Hysteresis

open Temp Heat

theorem no_present_readout : ¬ ∃ σ : Temp → Heat, ∀ (f : Temp → Temp) (s₁ s₂ : Heat),
    Distinguishes Γ' f s₁ s₂ ↔ DistinguishesR (Prod.fst '' Γ') σ f s₁ s₂ :=
  fun h => present_not_resolves ((accounts_agree_iff_resolves Γ').1 h)

end Hysteresis

/-! ## The thermostat over three stages, with an unknown beginning -/

namespace History

open Hysteresis Temp Heat

instance (t : Fin 3 → Temp) : Decidable (Edged t) := by unfold Edged; infer_instance

theorem allMid_decider_fixes_every_stage (t : Fin 3 → Temp) (hE : ¬ Edged t) (h h' : Heat)
    (h2 : stateAt t h 2 = stateAt t h' 2) (i : Fin 3) : stateAt t h i = stateAt t h' i := by
  rw [allMid_is_beginning t h i hE, allMid_is_beginning t h' i hE]
  rwa [allMid_is_beginning t h 2 hE, allMid_is_beginning t h' 2 hE] at h2

theorem record_not_resolves : ¬ Resolves ΓH Prod.fst (fun c => stateAt c.1 c.2 2) := by
  intro h
  exact absurd (h ((fun _ => Temp.mid), Heat.on) trivial ((fun _ => Temp.mid), Heat.off) trivial rfl) (by decide)

end History

end Cascade.State.Observation

#print axioms Cascade.State.Observation.accounts_agree_iff_resolves
#print axioms Cascade.State.Observation.History.allMid_decider_fixes_every_stage
