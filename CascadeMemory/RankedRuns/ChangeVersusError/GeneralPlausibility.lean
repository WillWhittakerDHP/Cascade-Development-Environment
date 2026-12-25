import CascadeMemory.RankedRuns.ChangeVersusError.Basic

/-!
# Change against error under other plausibilities over runs

A plausibility, in the sense of Friedman and Halpern, is given to sets of runs. For finitely many runs and totally
ordered plausibilities, if a union is as plausible as the more plausible of its parts, as for a ranking or a possibility
measure, one nonempty set is more plausible than another iff one of its runs is more plausible than every run of the
other (`plausibility_lt_iff`). For a probability this fails (`shut_mostProbable_iff`, `open_moreProbable_iff`).

For any implausibility of single runs with well-ordered values and any set of runs, such as those that make every report
true, some least implausible run is in the set iff the set is nonempty and each run outside it is at least as
implausible as some run in it (`exists_least_mem_iff`). Whether some least implausible run makes every report true
depends on how the prices are combined: the sum and the greatest of the same prices can give opposite answers
(`greatest_price_ne_sum`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

theorem plausibility_lt_iff {E L : Type*} [Finite E] [LinearOrder L] {Pl : Set E → L}
    (hPl : ∀ A B, Pl (A ∪ B) = max (Pl A) (Pl B)) {A B : Set E} (hA : A.Nonempty) (hB : B.Nonempty) :
    Pl B < Pl A ↔ ∃ a ∈ A, ∀ b ∈ B, Pl {b} < Pl {a} := by
  have le {S : Set E} {x : E} (hx : x ∈ S) : Pl {x} ≤ Pl S := by
    rw [← Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.2 hx), hPl]; exact le_max_left _ _
  have att {S : Set E} (hS : S.Nonempty) : ∃ x ∈ S, Pl S = Pl {x} := by
    induction S, S.toFinite using Set.Finite.induction_on with
    | empty => exact absurd hS Set.not_nonempty_empty
    | @insert a S _ _ ih =>
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact ⟨a, by simp, by simp⟩
      obtain ⟨x, hx, e⟩ := ih hS
      rw [Set.insert_eq, hPl, e]
      rcases max_choice (Pl {a}) (Pl {x}) with h | h
      exacts [⟨a, .inl rfl, h⟩, ⟨x, .inr hx, h⟩]
  obtain ⟨a, ha, ea⟩ := att hA
  obtain ⟨b, hb, eb⟩ := att hB
  exact ⟨fun h => ⟨a, ha, fun x hx => ((le hx).trans_lt h).trans_eq ea⟩,
    fun ⟨x, hx, H⟩ => (eb.trans_lt (H b hb)).trans_le (le hx)⟩

theorem plausibility_infinite_not_by_runs : ∃ Pl : Set ℕ → Prop, (∀ A B, Pl (A ∪ B) = max (Pl A) (Pl B)) ∧
    Pl {0} < Pl Set.univ ∧ ¬ ∃ a ∈ Set.univ, ∀ b ∈ ({0} : Set ℕ), Pl {b} < Pl {a} :=
  ⟨Set.Infinite, fun _ _ => propext Set.infinite_union, by simp [lt_iff_le_not_ge, Set.infinite_univ], by simp⟩

theorem plausibility_partial_not_by_runs : ∃ Pl : Set Bool → Set Bool, (∀ A B, Pl (A ∪ B) = Pl A ⊔ Pl B) ∧
    Pl {false} < Pl Set.univ ∧ ¬ ∃ a ∈ Set.univ, ∀ b ∈ ({false} : Set Bool), Pl {b} < Pl {a} := by
  refine ⟨id, fun _ _ => rfl, (Set.ssubset_univ_iff).2 fun h => ?_, fun ⟨a, _, h⟩ => ?_⟩
  · simpa using h.symm.subset (Set.mem_univ true)
  · have := h false rfl
    obtain rfl : false = a := this.subset rfl
    exact lt_irrefl _ this

theorem exists_least_mem_iff {E L : Type*} [LinearOrder L] [WellFoundedLT L] (κ : E → L) (D : Set E) :
    (∃ x ∈ D, ∀ y, κ x ≤ κ y) ↔ D.Nonempty ∧ ∀ y ∉ D, ∃ x ∈ D, κ x ≤ κ y := by
  refine ⟨fun ⟨x, hx, H⟩ => ⟨⟨x, hx⟩, fun y _ => ⟨x, hx, H y⟩⟩, fun ⟨hne, H⟩ => ?_⟩
  obtain ⟨x, hx, hm⟩ := (InvImage.wf κ wellFounded_lt).has_min D hne
  refine ⟨x, hx, fun y => ?_⟩
  by_cases hy : y ∈ D
  · exact not_lt.1 (hm y hy)
  · obtain ⟨z, hz, h⟩ := H y hy
    exact (not_lt.1 (hm z hz)).trans h

theorem greatest_price_ne_sum :
    let c : Law (Fin 3) 2 := fun _ a b => if a = b then 0 else if (b : ℕ) = a + 1 then 2 else ⊤
    let r : Bool → Report (Fin 3) 2 := fun b => if b then ⟨2, {2}, 3⟩ else ⟨0, {0}, 3⟩
    (∀ h ∈ best c r, violated r h ≠ ∅) ∧
      {h | ∀ h', (Finset.univ.sup fun i => c i (h i.castSucc) (h i.succ)) ⊔ (Finset.univ.sup fun j => pen (r j) h) ≤
        (Finset.univ.sup fun i => c i (h' i.castSucc) (h' i.succ)) ⊔ Finset.univ.sup fun j => pen (r j) h'} =
        {![0, 1, 2]} := by
  intro c r
  constructor
  · simp only [ne_eq, violated_eq_empty_iff, best, rank, stepCost, pen, c, r, Fintype.sum_bool, Fin.sum_univ_two,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.forall_bool, if_true, Bool.false_eq_true, if_false]
    decide
  · ext h
    have e (h : Run (Fin 3) 2) : (Finset.univ.sup fun j => pen (r j) h) =
        (if h 2 = 2 then 0 else 3) ⊔ if h 0 = 0 then 0 else 3 := by
      simp [pen, r]
    simp only [e, c, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert h; decide

end Cascade.RankedRuns
