import CascadeMemory.Withdrawal.Records.Grounds

/-!
# Corrections of a named ground, and updates of the minimal grounds

* The answers after one correction of a named ground do not determine the grounds: `[∅, ∅, ∅]` and
  `[∅, ∅, {0}]` differ, and agree on every withdrawal set before and after any single correction, whatever the index
  and the replacement (`single_correction_indistinguishable`).
* The minimal grounds can be updated from themselves alone: withdrawing a source filters them (`minimals_withdraw`);
  admitting a ground changes nothing if it contains a ground already there (`minimals_insert_dominated`), and
  otherwise removes its supersets and inserts it (`minimals_insert_undominated`).
-/

namespace Cascade.Withdrawal.CorrectionReadiness

open Finset Grounds

def L1 : List (Finset (Fin 3)) := [∅, ∅, ∅]
def L2 : List (Finset (Fin 3)) := [∅, ∅, {0}]

lemma survivesL_of_empty_mem {d : ℕ} (l : List (Finset (Fin d))) (h : ∅ ∈ l) (S : Finset (Fin d)) :
    survivesL l S :=
  ⟨∅, List.mem_toFinset.2 h, disjoint_empty_left S⟩

lemma empty_mem_L1_set (i : ℕ) (B : Finset (Fin 3)) : ∅ ∈ L1.set i B := by
  rcases i with _ | _ | i
  · simp [L1]
  · simp [L1]
  · simp [L1, List.set]

lemma empty_mem_L2_set (i : ℕ) (B : Finset (Fin 3)) : ∅ ∈ L2.set i B := by
  rcases i with _ | _ | i
  · simp [L2]
  · simp [L2]
  · simp [L2, List.set]

theorem L1_ne_L2 : L1 ≠ L2 := by decide

theorem single_correction_indistinguishable (i : ℕ) (B S : Finset (Fin 3)) :
    (survivesL (L1.set i B) S ↔ survivesL (L2.set i B) S) ∧ (survivesL L1 S ↔ survivesL L2 S) :=
  ⟨⟨fun _ => survivesL_of_empty_mem _ (empty_mem_L2_set i B) S,
    fun _ => survivesL_of_empty_mem _ (empty_mem_L1_set i B) S⟩,
   ⟨fun _ => survivesL_of_empty_mem _ (by simp [L2]) S,
    fun _ => survivesL_of_empty_mem _ (by simp [L1]) S⟩⟩

variable {d : ℕ}

theorem minimals_withdraw (G : Finset (Finset (Fin d))) (j : Fin d) :
    minimals (G.filter (fun A => j ∉ A)) = (minimals G).filter (fun A => j ∉ A) := by
  ext A
  simp only [minimals, mem_filter]
  constructor
  · rintro ⟨⟨hA, hj⟩, hmin⟩
    exact ⟨⟨hA, fun B hB hBA => hmin B ⟨hB, fun hjB => hj (hBA hjB)⟩ hBA⟩, hj⟩
  · rintro ⟨⟨hA, hmin⟩, hj⟩
    exact ⟨⟨hA, hj⟩, fun B hB hBA => hmin B hB.1 hBA⟩

theorem minimals_insert_dominated (G : Finset (Finset (Fin d))) {A B : Finset (Fin d)}
    (hB : B ∈ G) (hBA : B ⊆ A) : minimals (insert A G) = minimals G := by
  ext C
  simp only [minimals, mem_filter, mem_insert]
  constructor
  · rintro ⟨hC, hmin⟩
    have hCG : C ∈ G := by
      rcases hC with rfl | hC
      · have := hmin B (Or.inr hB) hBA; subst this; exact hB
      · exact hC
    exact ⟨hCG, fun D hD hDC => hmin D (Or.inr hD) hDC⟩
  · rintro ⟨hC, hmin⟩
    refine ⟨Or.inr hC, fun D hD hDC => ?_⟩
    rcases hD with rfl | hD
    · have hBC : B = C := hmin B hB (hBA.trans hDC)
      subst hBC
      exact Subset.antisymm hDC hBA
    · exact hmin D hD hDC

theorem minimals_insert_undominated (G : Finset (Finset (Fin d))) {A : Finset (Fin d)}
    (hA : ∀ B ∈ G, ¬ B ⊆ A) :
    minimals (insert A G) = insert A ((minimals G).filter (fun C => ¬ A ⊆ C)) := by
  ext C
  simp only [minimals, mem_filter, mem_insert]
  constructor
  · rintro ⟨hC, hmin⟩
    rcases hC with rfl | hC
    · exact Or.inl rfl
    · by_cases hCA : C = A
      · exact Or.inl hCA
      · refine Or.inr ⟨⟨hC, fun D hD hDC => hmin D (Or.inr hD) hDC⟩, fun hAC => ?_⟩
        exact hCA (hmin A (Or.inl rfl) hAC).symm
  · rintro (rfl | ⟨⟨hC, hmin⟩, hAC⟩)
    · refine ⟨Or.inl rfl, fun D hD hDC => ?_⟩
      rcases hD with rfl | hD
      · rfl
      · exact absurd hDC (hA D hD)
    · refine ⟨Or.inr hC, fun D hD hDC => ?_⟩
      rcases hD with rfl | hD
      · exact absurd hDC hAC
      · exact hmin D hD hDC

end Cascade.Withdrawal.CorrectionReadiness
