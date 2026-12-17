import Research.B046.Additivity

/-!
# Scope probes for the fault-unit model of `CascadeResearch.Additivity` (B046, critic-1)

1. The fault bound is global over the unit type: learning that a unit with no present
   ground is faulty spends the bound and can establish a conclusion the present grounds
   did not establish.
2. "Faulty" in `Admitted` means *unconstrained* (Byzantine), not *wrong*. Under a liar
   reading (a faulty unit's present grounds are false), establishing a unit faulty is not
   "withdraw its grounds and spend one unit": it can establish strictly more.
-/

namespace CascadeResearch.Additivity.FaultUnitScope

open Finset CascadeResearch.Additivity

/-- (1) Copies with distinct producers, bound 1, only ground `1` present: not established;
but given that unit `0` (whose ground is absent) is faulty, established. -/
theorem absent_unit_fault_rescues :
    ¬ Established cc id Cc 1 {1} ∧ EstablishedGiven cc id Cc 0 1 {1} := by
  refine ⟨copies_withdraw_reopens, ?_⟩
  rw [establishedGiven_succ_iff, established_iff_survives]
  intro F hF
  rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hF), cc_entails_iff]
  decide

/-- Liar reading of "given `v` faulty": the present grounds of `v` are false. -/
def EstablishedGivenLiar {G M U : Type*} [DecidableEq U] (c : G → Set M) (u : G → U)
    (C : Set M) (v : U) (k : ℕ) (T : Finset G) : Prop :=
  ∀ m F, v ∈ F → Admitted c u k T m F → (∀ g ∈ T, u g = v → m ∉ c g) → m ∈ C

/-- One report "true" from unit `()`, conclusion "false". -/
def cl (_ : Unit) : Set Bool := {true}
def Cl : Set Bool := {false}

/-- (2) Under the liar reading, knowing the unit faulty establishes "false"; withdrawing its
ground and spending the bound (the content of `establishedGiven_succ_iff`) does not. -/
theorem liar_reading_differs :
    EstablishedGivenLiar cl id Cl () 1 {()} ∧
      ¬ Established cl id Cl 0 (({()} : Finset Unit).filter (fun g => id g ≠ ())) ∧
      ¬ EstablishedGiven cl id Cl () 1 {()} := by
  refine ⟨?_, ?_, ?_⟩
  · intro m F _ _ hl
    have := hl () (mem_singleton_self _) rfl
    cases m <;> simp_all [cl, Cl]
  · intro h
    have := h true ∅ ⟨by simp, fun g hg _ => by simp at hg⟩
    simp [Cl] at this
  · intro h
    have := h true {()} (mem_singleton_self _)
      ⟨by simp, fun g _ _ => by simp [cl]⟩
    simp [Cl] at this

end CascadeResearch.Additivity.FaultUnitScope
