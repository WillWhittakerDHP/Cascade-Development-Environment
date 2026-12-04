import Organization.Rival
import Mathlib.Data.Fintype.Card

namespace SecondAssemblyRecovery

/-- Each present premise contributes a set of target switches. The translation unions
    these contributions and the target requests every switch. -/
def ExactSwitches (n m : Nat) (contributes : Fin n → Fin m → Prop) : Prop :=
  ∀ T : Set (Fin n), (∀ j, ∃ i ∈ T, contributes i j) ↔ T = Set.univ

theorem switch_lower_bound {n m : Nat} {contributes : Fin n → Fin m → Prop}
    (h : ExactSwitches n m contributes) : n ≤ m := by
  classical
  have full := (h Set.univ).2 rfl
  have exclusive (a : Fin n) : ∃ j, contributes a j ∧ ∀ b, contributes b j → b = a := by
    let T : Set (Fin n) := {b | b ≠ a}
    have missing : ¬ ∀ j, ∃ i ∈ T, contributes i j := by
      intro hall
      have hT := (h T).1 hall
      have ha : a ∈ T := hT.symm ▸ Set.mem_univ a
      exact ha rfl
    push Not at missing
    obtain ⟨j, hj⟩ := missing
    obtain ⟨b, _, hb⟩ := full j
    have uniq (i : Fin n) (hi : contributes i j) : i = a := by
      by_contra hne
      exact hj i hne hi
    exact ⟨j, uniq b hb ▸ hb, uniq⟩
  choose col hit only using exclusive
  have inj : Function.Injective col := by
    intro a b e
    exact only b a (e ▸ hit a)
  simpa using Fintype.card_le_of_injective col inj

theorem switch_bound_attained (n : Nat) : ExactSwitches n n (· = ·) := by
  intro T
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro i
    obtain ⟨j, hj, rfl⟩ := h i
    exact hj
  · rintro rfl i
    exact ⟨i, Set.mem_univ _, rfl⟩

/-- The size obstruction in the four-premise, two-exclusion rival. -/
theorem no_four_to_two : ¬ ∃ f, ExactSwitches 4 2 f := by
  rintro ⟨f, h⟩
  have := switch_lower_bound h
  omega

end SecondAssemblyRecovery
