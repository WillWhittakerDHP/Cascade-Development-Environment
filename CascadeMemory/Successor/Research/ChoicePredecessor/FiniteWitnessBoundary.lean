import Research.ChoicePredecessor.FiniteWitness

/-!
# Boundary of the finite-witness limit theorem (B040, critic-1)

* `V_eq_L_iff`: for any choice system, `V = L ↔ L ⊆ P L` (the exact, system-level condition).
* `ExampleCountable.V_eq_L` / `fw_not_necessary`: FW fails at every point of `L` and still `V = L`;
  so FW on `L` is sufficient, not necessary, for `V = L`.
* `ExampleUncountable`: on *every* uncountable state type, a choice system whose `P` commutes with
  all ℕ-indexed intersections but where FW fails everywhere (generalizes `ExampleCountable` from ℝ).
-/

set_option autoImplicit false

namespace B040.ChoicePredecessor

section
variable {S C : Type} (M : ChoiceSys S C)

theorem V_eq_L_iff : V M = L M ↔ L M ⊆ P M (L M) := by
  constructor
  · intro h s hs
    rw [← h] at hs ⊢
    exact (P M).map_gfp.ge hs
  · intro h
    exact (V_sub_L M).antisymm ((P M).le_gfp h)

/-- FW at an admitted state depends only on the predecessor `P`, not on the encoding by choices. -/
theorem fw_congr_P {C' : Type} (M' : ChoiceSys S C') (hP : ∀ D, P M D = P M' D) {s : S}
    (hs : s ∈ M.adm) (hs' : s ∈ M'.adm) : FW M s ↔ FW M' s := by
  rw [fw_iff_codirected M hs, fw_iff_codirected M' hs']
  simp only [hP]

end

namespace ExampleCountable

theorem V_eq_univ : V M = Set.univ :=
  Set.eq_univ_of_univ_subset ((P M).le_gfp fun s _ => (mem_P_iff _ s).2 (by simp))

theorem V_eq_L : V M = L M :=
  (V_sub_L M).antisymm (by rw [V_eq_univ]; exact Set.subset_univ _)

/-- FW at every point of `L` is not necessary for `V = L`. -/
theorem fw_not_necessary : V M = L M ∧ ∀ s ∈ L M, ¬ FW M s :=
  ⟨V_eq_L, fun s _ => not_fw s⟩

end ExampleCountable

namespace ExampleUncountable

variable (S : Type)

def M : ChoiceSys S (Set S) where
  adm := Set.univ
  en _ A := A.Countable
  resp _ A := Aᶜ

theorem defeats_iff (U : Set S) (s : S) : Defeats (M S) U s ↔ ¬ U.Countable := by
  constructor
  · intro h hU
    obtain ⟨t, ht, htU⟩ := h U hU
    exact ht htU
  · intro h A hA
    by_contra hne
    apply h
    refine hA.mono fun t htU => ?_
    by_contra htA
    exact hne ⟨t, htA, htU⟩

theorem mem_P_iff (D : Set S) (s : S) : s ∈ P (M S) D ↔ Dᶜ.Countable := by
  rw [mem_P_iff_not_defeats (M S) (Set.mem_univ s), defeats_iff, not_not]

theorem not_fw (hS : ¬ (Set.univ : Set S).Countable) (s : S) : ¬ FW (M S) s := by
  intro h
  obtain ⟨F, -, hF⟩ := h Set.univ ((defeats_iff S _ s).2 hS)
  exact (defeats_iff S _ s).1 hF F.countable_toSet

theorem mem_P_iInter (s : S) (D : ℕ → Set S) (h : ∀ n, s ∈ P (M S) (D n)) :
    s ∈ P (M S) (⋂ n, D n) := by
  simp only [mem_P_iff] at h ⊢
  rw [Set.compl_iInter]
  exact Set.countable_iUnion h

end ExampleUncountable

end B040.ChoicePredecessor
