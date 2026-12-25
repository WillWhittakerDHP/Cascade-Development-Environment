import CascadeMemory.Observation.ReadingVerdicts.Settlement
import CascadeMemory.Organization.Guarantees.Diagnosis

/-!
# Inconsistent readings, guards and enclosures

1. The gapped exponential family has readings that no condition produces (`gap_inconsistent_at`), so not every reading
   is settled with a nonempty set of values (`gap_not_strictly_resolved`).
2. For `0 < |w₁ - w₂| ≤ 2ε` the diagonal reading accepts `x ≤ min w₁ w₂ + ε` and the guard of the averaging recovery
   fails (`diag_genuine_accept`).  Beyond `2ε` no value is compatible (`Coverage.diag_inconsistent_iff`).
3. The closed-interval enclosure `encl` of a bounded set of reals contains its closure (`closure_subset_encl`).
4. The product of the marginals keeps both verdicts of `C` on every nonempty set iff `C` depends on at most one
   coordinate (`box_both_iff`).
-/

namespace Cascade.Observation.ReadingVerdicts.Enclosures

open Set ReadingVerdicts

/-! ## 1. The gapped exp family has inconsistent readings -/

theorem exp_inconsistent {w : ℝ} (hw : w ≤ -1/2) : compat univ PExp w = ∅ := by
  ext x
  simp only [mem_compat, mem_univ, true_and, PExp, mem_empty_iff_false, iff_false, abs_le, not_and,
    not_le]
  intro h
  have := Real.exp_pos x
  linarith

theorem gap_inconsistent_at : compat Γgap PExp (-1) = ∅ := by
  rw [compat_eq_inter, exp_inconsistent (by norm_num), inter_empty]

theorem gap_not_strictly_resolved :
    ¬ ∀ w, (values Γgap PExp id w).Nonempty ∧ SettledAt Γgap PExp id (Iic 0) w := by
  intro h
  obtain ⟨_, ⟨x, hx, _⟩⟩ := (h (-1)).1
  rw [gap_inconsistent_at] at hx
  exact hx

/-! ## 2. The diagonal guard -/

theorem diag_genuine_accept (w : ℝ × ℝ) (ε : ℝ) (hw : w.1 ≠ w.2) (hc : |w.1 - w.2| ≤ 2 * ε) :
    IsAccept (values univ (fun x w => ‖Odiag x - w‖ ≤ ε) id w) (Iic (min w.1 w.2 + ε)) ∧
      ¬ (Ravg w + 1 * ε ≤ min w.1 w.2 + ε) := by
  obtain ⟨h1, h2⟩ := guard_conservative_diag w hw ε
  refine ⟨⟨⟨min w.1 w.2 + ε, ?_⟩, h1⟩, h2⟩
  rw [values_diag]
  refine ⟨?_, le_rfl⟩
  have := abs_le.1 hc
  rcases le_total w.1 w.2 with h | h
  · rw [max_eq_right h, min_eq_left h]; linarith
  · rw [max_eq_left h, min_eq_right h]; linarith

/-! ## 3. Closed-interval enclosure on ℝ -/

/-- Closed-interval enclosure of a bounded set. -/
noncomputable def encl (S : Set ℝ) : Set ℝ := Icc (sInf S) (sSup S)

theorem closure_subset_encl {S : Set ℝ} (hS : Bornology.IsBounded S) : closure S ⊆ encl S :=
  closure_minimal (fun _ hs => ⟨csInf_le hS.bddBelow hs, le_csSup hS.bddAbove hs⟩) isClosed_Icc

/-! ## 4. Product-of-marginals (box) enclosure -/

theorem swap_of_box {α β : Type*} {D : Set (α × β)}
    (h : ∀ S : Set (α × β), S.Nonempty → S ⊆ D → Agreement.Rejoining.MarginalHull.hull S ⊆ D)
    {a a' : α} {b b' : β} (h1 : (a, b) ∈ D) (h2 : (a', b') ∈ D) : (a, b') ∈ D := by
  apply h {(a, b), (a', b')} (insert_nonempty _ _)
  · intro p hp
    rcases hp with rfl | hp
    · exact h1
    · rw [mem_singleton_iff] at hp; rw [hp]; exact h2
  · exact ⟨⟨(a, b), Or.inl rfl, rfl⟩, ⟨(a', b'), Or.inr rfl, rfl⟩⟩

theorem box_both_iff {α β : Type*} {C : Set (α × β)} :
    (∀ S : Set (α × β), S.Nonempty → (S ⊆ C → Agreement.Rejoining.MarginalHull.hull S ⊆ C) ∧
        (S ⊆ Cᶜ → Agreement.Rejoining.MarginalHull.hull S ⊆ Cᶜ)) ↔
      (∀ a b b', (a, b) ∈ C ↔ (a, b') ∈ C) ∨ (∀ a a' b, (a, b) ∈ C ↔ (a', b) ∈ C) := by
  constructor
  · intro h
    have hC := fun a a' b b' => @swap_of_box α β C (fun S hS => (h S hS).1) a a' b b'
    have hD := fun a a' b b' => @swap_of_box α β Cᶜ (fun S hS => (h S hS).2) a a' b b'
    by_contra hc
    simp only [not_or, not_forall] at hc
    obtain ⟨⟨a, b, b', hab⟩, ⟨a1, a2, b2, hab2⟩⟩ := hc
    -- from (a,b) and (a,b') of opposite answers and (a1,b2), (a2,b2) of opposite answers
    rcases Classical.em ((a, b) ∈ C) with hb | hb <;>
    rcases Classical.em ((a1, b2) ∈ C) with hb2 | hb2
    · have hb' : (a, b') ∉ C := fun h' => hab ⟨fun _ => h', fun _ => hb⟩
      have ha2 : (a2, b2) ∉ C := fun h' => hab2 ⟨fun _ => h', fun _ => hb2⟩
      exact hD a a2 b' b2 hb' ha2 (hC a a1 b b2 hb hb2)
    · have ha2 : (a2, b2) ∈ C := by
        by_contra h'; exact hab2 ⟨fun h'' => absurd h'' hb2, fun h'' => absurd h'' h'⟩
      have hb' : (a, b') ∉ C := fun h' => hab ⟨fun _ => h', fun _ => hb⟩
      exact hD a a1 b' b2 hb' hb2 (hC a a2 b b2 hb ha2)
    · have hb' : (a, b') ∈ C := by
        by_contra h'; exact hab ⟨fun h'' => absurd h'' hb, fun h'' => absurd h'' h'⟩
      have ha2 : (a2, b2) ∉ C := fun h' => hab2 ⟨fun _ => h', fun _ => hb2⟩
      exact hD a a2 b b2 hb ha2 (hC a a1 b' b2 hb' hb2)
    · have hb' : (a, b') ∈ C := by
        by_contra h'; exact hab ⟨fun h'' => absurd h'' hb, fun h'' => absurd h'' h'⟩
      have ha2 : (a2, b2) ∈ C := by
        by_contra h'; exact hab2 ⟨fun h'' => absurd h'' hb2, fun h'' => absurd h'' h'⟩
      exact hD a a1 b b2 hb hb2 (hC a a2 b' b2 hb' ha2)
  · rintro (h | h) S _
    · refine ⟨fun hSC p hp => ?_, fun hSC p hp => ?_⟩
      · obtain ⟨⟨q, hq, hq1⟩, _⟩ := hp
        have := (h q.1 q.2 p.2).1 (by simpa using hSC hq)
        rw [hq1] at this; simpa using this
      · obtain ⟨⟨q, hq, hq1⟩, _⟩ := hp
        intro hp'
        have := (h q.1 p.2 q.2).1 (by rw [hq1]; simpa using hp')
        exact hSC hq (by simpa using this)
    · refine ⟨fun hSC p hp => ?_, fun hSC p hp => ?_⟩
      · obtain ⟨_, ⟨q, hq, hq2⟩⟩ := hp
        have := (h q.1 p.1 q.2).1 (by simpa using hSC hq)
        rw [hq2] at this; simpa using this
      · obtain ⟨_, ⟨q, hq, hq2⟩⟩ := hp
        intro hp'
        have := (h p.1 q.1 q.2).1 (by rw [hq2]; simpa using hp')
        exact hSC hq (by simpa using this)

end Cascade.Observation.ReadingVerdicts.Enclosures
