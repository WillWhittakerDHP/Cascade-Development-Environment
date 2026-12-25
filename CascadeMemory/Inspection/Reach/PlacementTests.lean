import CascadeMemory.Inspection.Reach.Basic
import CascadeMemory.Choice.Transversal.Basic

/-!
# Uncertain placement as tests on pairs of a pattern and a placement

The examination slots are tests on (pattern, placement) pairs, the placement unobserved: slot `i` reads whether the
position it falls on under the placement is affected.  The record's possible placements are the live pairs, so a shared
and a separate mark are two live families with the same tests.  All-clear readings exclude `Q` exactly when their joint
cell holds no `Q`-pattern (`excluded_iff_clear_cell`).  This concerns the clear cell alone, while sufficiency of the
tests asks every cell to resolve: on the floor with a shared mark the clear cell resolves whether some four consecutive
joists are affected, and the tests are not sufficient for it (`clear_cell_resolves_not_sufficient`).
-/

set_option autoImplicit false

namespace Cascade.Inspection.Reach

open Choice.Transversal _root_.Inquiry.Resolution

/-- The reading of slot `i`, which falls on position `e m i` under placement `m`. -/
def slotReading {α ι M : Type} (e : M → ι → α) (i : ι) (s : Set α × M) : Prop := e s.2 i ∈ s.1

theorem excluded_iff_clear_cell {α ι M : Type} (e : M → ι → α) (N : Set M) (Adm : Set (Set α)) (Q : Set α → Prop)
    {s₀ : Set α × M} (h₀ : ∀ i, ¬ slotReading e i s₀) :
    Excluded ((fun m => Set.range (e m)) '' N) Adm Q ↔
      ∀ s ∈ jointCell (slotReading e) Set.univ (Adm ×ˢ N) s₀, ¬ Q s.1 := by
  have cell (s : Set α × M) : (∀ i ∈ Set.univ, slotReading e i s = slotReading e i s₀) ↔
      Disjoint s.1 (Set.range (e s.2)) := by
    simp only [Set.mem_univ, true_imp_iff, fun i => eq_false (h₀ i), Set.disjoint_right, Set.forall_mem_range,
      eq_iff_iff, iff_false]
    rfl
  constructor
  · rintro h s ⟨⟨hP, hN⟩, hs⟩
    exact h s.1 ⟨hP, _, ⟨s.2, hN, rfl⟩, (cell s).1 hs⟩
  · rintro h P ⟨hP, _, ⟨m, hm, rfl⟩, hd⟩
    exact h (P, m) ⟨⟨hP, hm⟩, (cell (P, m)).2 hd⟩

/-- The joist that each of the six examinations falls on, given the mark used by each pass. -/
def floorSlot (m : Mark × Mark) : Bool × Fin 3 → ℕ
  | (false, k) => (match m.1 with | .A => 3 | .B => 4) + 8 * k
  | (true, k) => (match m.2 with | .A => 7 | .B => 8) + 8 * k

theorem range_floorSlot (m : Mark × Mark) : Set.range (floorSlot m) = F m.1 ∪ G m.2 := by
  ext x
  rcases m with ⟨_ | _, _ | _⟩ <;>
    simp [floorSlot, F, G, Fin.exists_fin_succ, eq_comm] <;> tauto

theorem floor_live_families :
    (fun m => Set.range (floorSlot m)) '' Set.diagonal Mark = sharedL F G ∧
      (fun m => Set.range (floorSlot m)) '' Set.univ = sepL F G := by
  simp only [range_floorSlot, Set.image_univ]
  refine ⟨Set.ext fun S => ?_, rfl⟩
  simp [sharedL]

theorem clear_cell_resolves_not_sufficient :
    jointCell (slotReading floorSlot) Set.univ (floorPatterns ×ˢ Set.diagonal Mark) (∅, .A, .A) ∈
        polar {s | Q4 s.1} ∧
      ¬ Sufficient (polar {s | Q4 s.1}) (slotReading floorSlot) Set.univ (floorPatterns ×ˢ Set.diagonal Mark) := by
  constructor
  · refine .inr ((excluded_iff_clear_cell floorSlot _ floorPatterns Q4 (s₀ := (∅, .A, .A))
      fun _ => Set.notMem_empty _).1 ?_)
    rw [floor_live_families.1]
    exact shared_excludes_Q4
  · intro h
    obtain ⟨hr, hn, hr', hn', hq, hnq⟩ := positives_do_not_settle
    have read (P : Set ℕ) (hP : P ∩ (F .A ∪ G .A) = F .A ∪ G .A) (i) : slotReading floorSlot i (P, .A, .A) :=
      Set.inter_eq_right.1 hP (range_floorSlot (.A, .A) ▸ ⟨i, rfl⟩)
    have mem := fun P hP hR => (⟨⟨hP, rfl⟩, fun i _ => propext ⟨fun _ => read _ hn' i, fun _ => read P hR i⟩⟩ :
      (P, Mark.A, Mark.A) ∈ jointCell (slotReading floorSlot) Set.univ (floorPatterns ×ˢ Set.diagonal Mark)
        ((SAf : Set ℕ), .A, .A))
    rcases h _ (mem _ hn hn').1 with h | h
    · exact hnq (h (mem _ hn hn'))
    · exact h (mem _ hr hr') hq

end Cascade.Inspection.Reach
