import CascadeMemory.ChoiceSystem.Predecessor.FiniteWitness

/-!
# Limits of the finite-witness theorem

* `V_eq_L_iff`: for any choice system, `V = L ↔ L ⊆ P L`.
* `fw_congr_P`: `FW` at an admitted state depends only on the predecessor `P`, not on the encoding by choices.
* `Examples.Uncountable`: on every uncountable state type, a choice system whose `P` commutes with all
  ℕ-indexed intersections, antitone or not, although `FW` fails at every state.  So
  co-continuity along ℕ-chains does not give `FW` there, and `P` does not commute with all codirected
  intersections (`not_codirected`).  Moreover `V = L` (`fw_not_necessary`): `FW` on `L` is sufficient for
  `V = L`, not necessary.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Predecessor

section
variable {S C : Type} (M : ChoiceSys S C)

theorem V_eq_L_iff : V M = L M ↔ L M ⊆ P M (L M) := by
  constructor
  · intro h s hs
    rw [← h] at hs ⊢
    exact (P M).map_gfp.ge hs
  · intro h
    exact (V_sub_L M).antisymm ((P M).le_gfp h)

theorem fw_congr_P {C' : Type} (M' : ChoiceSys S C') (hP : ∀ D, P M D = P M' D) {s : S}
    (hs : s ∈ M.adm) (hs' : s ∈ M'.adm) : FW M s ↔ FW M' s := by
  rw [fw_iff_codirected M hs, fw_iff_codirected M' hs']
  simp only [hP]

end

namespace Examples.Uncountable

variable (S : Type)

/-- All states are admitted; a choice is a countable set `A`, with response set `Aᶜ`. -/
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

theorem not_codirected (hS : ¬ (Set.univ : Set S).Countable) (s : S) :
    ¬ ∀ 𝒟 : Set (Set S), 𝒟.Nonempty → DirectedOn (· ⊇ ·) 𝒟 →
      (s ∈ P (M S) (⋂₀ 𝒟) ↔ ∀ D ∈ 𝒟, s ∈ P (M S) D) :=
  fun h => not_fw S hS s ((fw_iff_codirected (M S) (Set.mem_univ s)).2 h)

theorem V_eq_univ : V (M S) = Set.univ :=
  Set.eq_univ_of_univ_subset ((P (M S)).le_gfp fun s _ => (mem_P_iff S _ s).2 (by simp))

theorem fw_not_necessary (hS : ¬ (Set.univ : Set S).Countable) :
    V (M S) = L (M S) ∧ ∀ s ∈ L (M S), ¬ FW (M S) s :=
  ⟨(V_sub_L (M S)).antisymm (by rw [V_eq_univ]; exact Set.subset_univ _), fun s _ => not_fw S hS s⟩

end Examples.Uncountable

end Cascade.ChoiceSystem.Predecessor
