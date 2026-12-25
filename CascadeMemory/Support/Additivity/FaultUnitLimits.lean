import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# Limits of the fault-unit model

1. The fault bound is global over the unit type: given that a unit with no present ground is faulty, a conclusion can be
   established that the present grounds alone do not establish (`absent_unit_fault_rescues`).
2. Faulty in `Admitted` means unconstrained, not wrong.  If the present grounds of a faulty unit are false, establishing
   that a unit is faulty can establish strictly more than withdrawing its grounds and spending one unit of the bound
   (`liar_reading_differs`).
-/

namespace Cascade.Support.Additivity.FaultUnitLimits

open Finset Additivity

theorem absent_unit_fault_rescues :
    ¬ Established cc id Cc 1 {1} ∧ Established cc id Cc 1 {1} (fun _ F => 0 ∈ F) := by
  refine ⟨copies_withdraw_reopens, ?_⟩
  rw [establishedGiven_succ_iff, established_iff_survives]
  intro F hF
  rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF), cc_entails_iff]
  decide

/-- The liar reading of "given `v` faulty", as a condition on a state: `v` is faulty and its present grounds are
false. -/
def Liar {G M U : Type*} (c : G → Set M) (u : G → U) (v : U) (T : Finset G) (m : M)
    (F : Finset U) : Prop :=
  v ∈ F ∧ ∀ g ∈ T, u g = v → m ∉ c g

/-- One report "true" from unit `()`, conclusion "false". -/
def cl (_ : Unit) : Set Bool := {true}
def Cl : Set Bool := {false}

theorem liar_reading_differs :
    Established cl id Cl 1 {()} (Liar cl id () {()}) ∧
      ¬ Established cl id Cl 0 (({()} : Finset Unit).filter (fun g => id g ≠ ())) ∧
      ¬ Established cl id Cl 1 {()} (fun _ F => () ∈ F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m F ⟨_, hl⟩ _
    have := hl () (mem_singleton_self _) rfl
    cases m <;> simp_all [cl, Cl]
  · intro h
    have := h true ∅ trivial ⟨by simp, fun g hg _ => by simp at hg⟩
    simp [Cl] at this
  · intro h
    have := h true {()} (mem_singleton_self _)
      ⟨by simp, fun g _ _ => by simp [cl]⟩
    simp [Cl] at this

end Cascade.Support.Additivity.FaultUnitLimits
