import Cascade.Language.Horn

/-!
# Implications as rules with one premise

The closure of a relation under implications, and the family they define, are those of the corresponding rules with one
premise (`closure_eq`, `family_eq`).

`Rule.polInf_mem` assumes every symbol of every rule positive along `pol` (`Rule.Positive`); `Implication.polInf_mem`
assumes only that no implication leads from `pol = false` to `pol = true` (`Implication.Upward (!pol)`).  On one-premise
rules the first implies the second (`upward_of_positive`) and not conversely: with every symbol negative, any nonempty
set of implications satisfies the second and not the first (`positive_fails_upward_holds`).
-/

set_option autoImplicit false

namespace Cascade.Language.Implication.RuleEmbedding
open Cascade.Language

variable {σ : Signature} {E : Type}

/-- The rule with the premise and the conclusion of the implication. -/
def toRule (i : Implication σ E) : Rule σ E := ⟨[i.prem], i.concl⟩

theorem closed_iff (K : Set (Implication σ E)) (X : σ.rel → List E → Prop) :
    Implication.Closed K X ↔ Rule.Closed (toRule '' K) X := by
  constructor
  · rintro h _ ⟨i, hi, rfl⟩ hp
    exact h i hi (hp i.prem (by simp [toRule]))
  · intro h i hi hp
    exact h (toRule i) ⟨i, hi, rfl⟩ (by intro p hpm; simp [toRule] at hpm; subst hpm; exact hp)

theorem closure_eq (K : Set (Implication σ E)) (lo : σ.rel → List E → Prop) :
    Implication.closure K lo = Rule.closure (toRule '' K) lo := by
  funext r es
  simp only [Implication.closure, Rule.closure, closed_iff]

theorem family_eq (base : Interp σ E) (lo up : σ.rel → List E → Prop) (K : Set (Implication σ E)) :
    Implication.family base lo up K = Rule.family base lo up (toRule '' K) := by
  ext J
  simp only [Implication.family, Rule.family, Set.mem_setOf_eq, closed_iff]

theorem upward_of_positive {pol : σ.rel → Bool} {K : Set (Implication σ E)}
    (h : Rule.Positive pol (toRule '' K)) : Implication.Upward (fun r => !pol r) K := by
  intro i hi hp
  have := (h (toRule i) ⟨i, hi, rfl⟩).2 i.prem (by simp [toRule])
  simp [this] at hp

theorem positive_fails_upward_holds {K : Set (Implication σ E)} (hK : K.Nonempty) :
    Implication.Upward (fun r => !(fun _ : σ.rel => false) r) K ∧
      ¬ Rule.Positive (fun _ : σ.rel => false) (toRule '' K) := by
  obtain ⟨i, hi⟩ := hK
  exact ⟨fun _ _ _ => rfl, fun h => by simpa using (h (toRule i) ⟨i, hi, rfl⟩).1⟩

end Cascade.Language.Implication.RuleEmbedding
