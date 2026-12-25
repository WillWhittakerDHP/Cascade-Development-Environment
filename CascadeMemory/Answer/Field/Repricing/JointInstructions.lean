import CascadeMemory.Answer.Field.Repricing.Overwrites

/-!
# Instructions that write several reports together

Each instruction writes a whole block of reports, by prices each report is allowed to take.  The blocks may overlap.
Two price lists show the same field after every sequence of instructions exactly when their fields agree now and after
every single writing, by allowed prices, of a union of finitely many blocks (`joint_seq_iff`).  With finitely
many reports, and all blocks and prices allowed, the condition is that the prices of each report are interchangeable
(`seq_iff`).  With one report to a
block and price 0 alone, the condition is agreement of the fields as functions of the withdrawn sets that contain what
is already withdrawn (`withdrawals_iff`).  With finitely many reports and explanations this function takes finitely many
values, whatever the prices (`finite_withdrawal_records`).  `pullBack` carries the comparison of costs back through a
revision (`K_pullBack`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Repricing.Overwrites
open Finset Function

variable {ι E α : Type*} [DecidableEq ι]

theorem joint_seq_iff (P : Repricing.Field ι E α) (B : Set (Finset ι)) (V : ι → Set ℕ∞) (w w' : ι → ℕ∞) :
    (∀ l : List (Finset ι × (ι → ℕ∞)), (∀ s ∈ l, s.1 ∈ B ∧ ∀ i, s.2 i ∈ V i) → P.F (run l w) = P.F (run l w')) ↔
      P.F w = P.F w' ∧ ∀ C : Finset (Finset ι), ↑C ⊆ B → ∀ v, (∀ i, v i ∈ V i) →
        P.F ((C.sup id).piecewise v w) = P.F ((C.sup id).piecewise v w') := by
  constructor
  · intro h
    refine ⟨h [] (by simp), fun C hC v hv => ?_⟩
    have (js : List (Finset ι)) (u : ι → ℕ∞) :
        run (js.map (·, v)) u = (js.toFinset.sup id).piecewise v u := by
      induction js generalizing u with
      | nil => funext j; simp [run, Finset.piecewise]
      | cons S js ih =>
        rw [List.map_cons, run, ih, overwrite_overwrite, piecewise_same, List.toFinset_cons, Finset.sup_insert]
        rfl
    have := this C.toList
    rw [Finset.toList_toFinset] at this
    rw [← this, ← this]
    exact h _ fun s hs => by
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hs
      exact ⟨hC (Finset.mem_toList.1 hS), hv⟩
  · rintro ⟨h0, h⟩ l hl
    have : l = [] ∨ ∃ C : Finset (Finset ι), ↑C ⊆ B ∧ ∃ v, (∀ i, v i ∈ V i) ∧
        ∀ u, run l u = (C.sup id).piecewise v u := by
      clear h h0
      induction l with
      | nil => exact .inl rfl
      | cons s l ih =>
        obtain ⟨hs, hl⟩ := List.forall_mem_cons.1 hl
        right
        rcases ih hl with rfl | ⟨C, hC, v, hv, hr⟩
        · exact ⟨{s.1}, by simpa using hs.1, s.2, hs.2, fun u => by rw [Finset.sup_singleton]; rfl⟩
        · refine ⟨insert s.1 C, by simpa [Set.insert_subset_iff] using ⟨hs.1, hC⟩, (C.sup id).piecewise v s.2,
            fun i => ?_, fun u => by rw [run, hr, overwrite_overwrite, Finset.sup_insert]; rfl⟩
          unfold Finset.piecewise; split
          exacts [hv i, hs.2 i]
    rcases this with rfl | ⟨C, hC, v, hv, hr⟩
    exacts [h0, by rw [hr, hr]; exact h C hC v hv]

theorem seq_iff [Fintype ι] (P : Repricing.Field ι E α) (w w' : ι → ℕ∞) :
    (∀ l : List (Finset ι × (ι → ℕ∞)), P.F (run l w) = P.F (run l w')) ↔ ∀ i, P.Equiv i (w i) (w' i) := by
  rw [← P.overwrite_all_iff]
  have h := joint_seq_iff P Set.univ (fun _ => Set.univ) w w'
  simp only [Set.mem_univ, implies_true, and_true, true_implies, Set.subset_univ] at h
  rw [h]
  exact ⟨fun ⟨_, h⟩ S v => by have := h {S} v; rwa [Finset.sup_singleton] at this,
    fun h => ⟨by simpa using h ∅ w, fun _ v => h _ v⟩⟩

theorem withdraw_update (T : Finset ι) (j : ι) (w : ι → ℕ∞) :
    T.piecewise (0 : ι → ℕ∞) (update w j 0) = (insert j T).piecewise (0 : ι → ℕ∞) w := by
  funext i; by_cases hi : i = j <;> simp [Finset.piecewise, hi]

theorem withdrawals_iff (P : Repricing.Field ι E α) (Z : Finset ι) (w w' : ι → ℕ∞) :
    (∀ l : List ι, P.F (l.foldl (fun u j => update u j 0) (Z.piecewise 0 w)) =
        P.F (l.foldl (fun u j => update u j 0) (Z.piecewise 0 w'))) ↔
      ∀ T, Z ⊆ T → P.F (T.piecewise 0 w) = P.F (T.piecewise 0 w') := by
  have key (l : List ι) (Z : Finset ι) (u : ι → ℕ∞) :
      l.foldl (fun u j => update u j 0) (Z.piecewise 0 u) = (Z ∪ l.toFinset).piecewise (0 : ι → ℕ∞) u := by
    induction l generalizing Z with
    | nil => rw [List.toFinset_nil, union_empty]; rfl
    | cons j l ih =>
      have : update (Z.piecewise (0 : ι → ℕ∞) u) j 0 = (insert j Z).piecewise (0 : ι → ℕ∞) u := by
        funext i; by_cases hi : i = j <;> simp [Finset.piecewise, hi]
      rw [List.foldl_cons, this, ih, List.toFinset_cons, insert_union, union_insert]
  simp only [key]
  exact ⟨fun h T hT => by
    have := h T.toList; rwa [Finset.toList_toFinset, union_eq_right.2 hT] at this, fun h l => h _ subset_union_left⟩

theorem finite_withdrawal_records [Finite ι] [Finite E] (P : Repricing.Field ι E α) :
    (Set.range fun (w : ι → ℕ∞) (T : Finset ι) => P.F (T.piecewise 0 w)).Finite :=
  (Set.Finite.pi' fun _ : Finset ι => (Set.finite_range P.q).finite_subsets).subset <| by
    rintro _ ⟨w, rfl⟩ T x ⟨e, -, he⟩
    exact ⟨e, he⟩

/-- The field after the reports in `S` are written by the prices of `v`, as an account of the prices before: the new
prices join the fixed costs, and the written reports are no longer charged. -/
def pullBack (P : Repricing.Field ι E α) (S : Finset ι) (v : ι → ℕ∞) : Repricing.Field ι E α :=
  ⟨fun e => P.c e + ∑ i ∈ P.D e ∩ S, v i, fun e => P.D e \ S, P.q⟩

theorem K_pullBack (P : Repricing.Field ι E α) (S : Finset ι) (v w : ι → ℕ∞) :
    (pullBack P S v).K w = P.K (S.piecewise v w) := by
  funext e
  simp only [Field.K, pullBack, add_assoc]
  rw [← Finset.sum_inter_add_sum_sdiff (P.D e) S]
  congr 2 <;> refine Finset.sum_congr rfl fun i hi => ?_ <;> simp_all [Finset.piecewise]

end Cascade.Answer.Field.Repricing.Overwrites
