import CascadeMemory.Inquiry.DisturbingTests.DecisionCounts

/-!
# Fixed lists settle what strategies can do, taken list by list

Two instruments with the same tests may read differently. If each fixed list of tests tells the same states apart on
both, every strategy for the first has one for the second that tells the same states apart (`exists_tree_run_eq_iff`),
so the same questions can be settled adaptively. The same family of partitions, realised by different lists, is not
enough (`Modes.same_partition_family`, `Modes.inst1_adaptive`, `Modes.inst2_not_adaptive`). There the lists whose
partitions differ are exactly those that begin by reading the mode and contain an assay (`Modes.same_partition_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model

variable {X E Y Y' : Type}

theorem exists_tree_run_eq_iff (M : Model X E Y) (M' : Model X E Y')
    (h : ∀ w x x', M.run (preset w) x = M.run (preset w) x' ↔ M'.run (preset w) x = M'.run (preset w) x')
    (t : Tree E Y) : ∃ t' : Tree E Y', ∀ x x', M.run t x = M.run t x' ↔ M'.run t' x = M'.run t' x' := by
  classical
  -- after `w`, among the states of one cell `C` of its partition
  suffices ∀ (w : List E) (C : Set X), (∀ x ∈ C, ∀ x' ∈ C, M.run (preset w) x = M.run (preset w) x') →
      ∃ t', ∀ x ∈ C, ∀ x' ∈ C, M.run t (M.final w x) = M.run t (M.final w x') ↔
        M'.run t' (M'.final w x) = M'.run t' (M'.final w x') by
    obtain ⟨t', ht'⟩ := this [] Set.univ fun _ _ _ _ => rfl
    exact ⟨t', fun x x' => ht' x trivial x' trivial⟩
  induction t with
  | done => exact fun _ _ _ => ⟨.done (), fun _ _ _ _ => iff_of_true rfl rfl⟩
  | ask e k ih =>
    intro w C hC
    have hr : ∀ x ∈ C, ∀ x' ∈ C, M.read e (M.final w x) = M.read e (M.final w x') ↔
        M'.read e (M'.final w x) = M'.read e (M'.final w x') := fun x hx x' hx' => by
      have := h (w ++ [e]) x x'
      rw [run_preset_append, run_preset_append, run_preset_append, run_preset_append, hC x hx x' hx',
        (h w x x').1 (hC x hx x' hx')] at this
      simpa [run, preset] using this
    have hk (y' : Y') : ∃ t', ∀ x ∈ C, ∀ x' ∈ C, M'.read e (M'.final w x) = y' → M'.read e (M'.final w x') = y' →
        (M.run (k (M.read e (M.final w x))) (M.effect e (M.final w x)) =
            M.run (k (M.read e (M.final w x))) (M.effect e (M.final w x')) ↔
          M'.run t' (M'.effect e (M'.final w x)) = M'.run t' (M'.effect e (M'.final w x'))) := by
      by_cases hy : ∃ z ∈ C, M'.read e (M'.final w z) = y'
      · obtain ⟨z, hz, rfl⟩ := hy
        obtain ⟨t', ht'⟩ := ih (M.read e (M.final w z)) (w ++ [e])
          {x ∈ C | M'.read e (M'.final w x) = M'.read e (M'.final w z)} fun x hx x' hx' => by
            rw [run_preset_append, run_preset_append, hC x hx.1 x' hx'.1]
            simp [run, preset, (hr x hx.1 x' hx'.1).2 (hx.2.trans hx'.2.symm)]
        refine ⟨t', fun x hx x' hx' hxz hxz' => ?_⟩
        rw [(hr x hx z hz).2 hxz]
        simpa only [final_append, final_cons, final_nil] using ht' x ⟨hx, hxz⟩ x' ⟨hx', hxz'⟩
      · exact ⟨.done (), fun x hx _ _ hxy => (hy ⟨x, hx, hxy⟩).elim⟩
    choose k' hk' using hk
    refine ⟨.ask e k', fun x hx x' hx' => ?_⟩
    simp only [run, List.cons.injEq, ← hr x hx x' hx']
    refine and_congr_right fun hxx => ?_
    have hxx' := (hr x hx x' hx').1 hxx
    rw [← hxx, ← hxx']
    exact hk' _ x hx x' hx' rfl hxx'.symm

end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Modes

theorem same_partition_iff (w : List (Test 3)) :
    (∀ x x', (inst 3 false).run (preset w) x = (inst 3 false).run (preset w) x' ↔
      (inst 3 true).run (preset w) x = (inst 3 true).run (preset w) x') ↔
      ¬ (w.head? = some .M ∧ ∃ j, .T j ∈ w) := by
  have hv : (∀ x x', (inst 3 false).run (preset w) x = (inst 3 false).run (preset w) x' ↔
      (inst 3 true).run (preset w) x = (inst 3 true).run (preset w) x') ↔ viewd false w = viewd true w := by
    simp only [kernel_iff, ← Bool.eq_iff_iff]
    refine ⟨fun h => by_contra fun hne => ?_, fun h _ _ => by rw [h]⟩
    obtain ⟨x, x', hx⟩ := views_distinct _ _ hne
    exact hx (h x x')
  have h₁ (w : List (Test 3)) : (viewd false w).1 = (viewd true w).1 := by
    induction w with
    | nil => rfl
    | cons e w ih => cases e <;> simp [viewd, stepd, ih]
  have h₂ (w : List (Test 3)) : (viewd false w).2 = none ↔ ¬ ∃ j, .T j ∈ w := by
    induction w with
    | nil => simp [viewd]
    | cons e w ih => cases e <;> simp_all [viewd, stepd]
  rw [hv]
  cases w with
  | nil => simp [viewd]
  | cons e w => cases e <;> simp [viewd, stepd, h₁, h₂]

end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Modes
