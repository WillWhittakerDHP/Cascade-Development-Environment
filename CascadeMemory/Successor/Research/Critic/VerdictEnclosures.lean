import Research.B038.ReadingVerdicts

/-!
# Critic checks on B038.ReadingVerdicts (B038, critic-1)

Nothing here is adopted.
1. The corollaries match the experimental originals (statements restated with `Type`).
2. Vacuity of `SettledAt`: an uninformative-by-silence relation settles every criterion.
3. The gapped exp family has inconsistent readings, so "settled = nonempty + one-sided"
   (mvre8y6z's Setting) would make it unresolved.
4. `guard_conservative_diag` certifies vacuously when the reading is inconsistent.
5. Closed-interval enclosure on ℝ (bounded sets) keeps both verdicts only for ∅ and univ.
6. Product-of-marginals enclosure keeps both verdicts iff C depends on one coordinate.
-/

namespace Critic.VerdictEnclosures

open Set B038.ReadingVerdicts

/-! ## 1. Corollaries against the originals' statements (universe-0 types as in B3A09) -/

section Orig
variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

example {O : V →ₗ[ℝ] W} {f : V →ₗ[ℝ] ℝ} {R : W →ₗ[ℝ] ℝ} (hR : R.comp O = f)
    {κ : ℝ} (hκ : ∀ z, ‖R z‖ ≤ κ * ‖z‖) (hκ0 : 0 ≤ κ) {w : W} {ε c : ℝ}
    (hmargin : R w + κ * ε ≤ c) {x : V} (hx : ‖O x - w‖ ≤ ε) : f x ≤ c :=
  B038.ReadingVerdicts.guarded_decision hR hκ hκ0 hmargin hx

example {O : V →ₗ[ℝ] W} {F : V →ₗ[ℝ] Z} {κ : ℝ}
    (hκ : ∀ x, ‖F x‖ ≤ κ * ‖O x‖) (hκ0 : 0 ≤ κ) {w : W} {ε : ℝ} {x x' : V}
    (hx : ‖O x - w‖ ≤ ε) (hx' : ‖O x' - w‖ ≤ ε) : ‖F x - F x'‖ ≤ 2 * κ * ε :=
  B038.ReadingVerdicts.target_error_bound hκ hκ0 hx hx'
end Orig

example : Cascade.Observation.Resolves Set.univ (fun x : ℝ => x ^ 2)
    (fun x => decide (x ^ 2 ≤ 1)) :=
  B038.ReadingVerdicts.tolerance_resolved

/-! ## 2. Settled-by-silence -/

/-- A relation that admits no reading at all settles every criterion at every reading. -/
theorem silent_settles_everything {X W V : Type*} (Γ : Set X) (f : X → V) (C : Set V) :
    ∀ w : W, SettledAt Γ (fun _ _ => False) f C w := by
  intro w; left; rintro _ ⟨x, ⟨_, h⟩, rfl⟩; exact h.elim

/-! ## 3. The gapped exp family has inconsistent readings -/

theorem exp_inconsistent {w : ℝ} (hw : w ≤ -1/2) : compat univ PExp w = ∅ := by
  ext x
  simp only [mem_compat, mem_univ, true_and, PExp, mem_empty_iff_false, iff_false, abs_le, not_and,
    not_le]
  intro h
  have := Real.exp_pos x
  linarith

theorem gap_inconsistent_at : compat Γgap PExp (-1) = ∅ := by
  rw [compat_eq_inter, exp_inconsistent (by norm_num), inter_empty]

/-- Under "settled := nonempty and one-sided", the gapped family is NOT resolved at every
reading. -/
theorem gap_not_strictly_resolved :
    ¬ ∀ w, (values Γgap PExp id w).Nonempty ∧ SettledAt Γgap PExp id (Iic 0) w := by
  intro h
  obtain ⟨_, ⟨x, hx, _⟩⟩ := (h (-1)).1
  rw [gap_inconsistent_at] at hx
  exact hx

/-! ## 4. The diagonal guard example is vacuous when the readings are more than 2ε apart -/

theorem diag_inconsistent : values univ (fun x w => ‖Odiag x - w‖ ≤ 1) id ((0 : ℝ), (10 : ℝ)) = ∅ := by
  rw [values_diag]; ext x; simp only [mem_Icc, mem_empty_iff_false, iff_false, not_and, not_le]
  intro h; norm_num at h ⊢; linarith

/-- The strict-conservativeness witness is a genuine acceptance exactly when the reading is
consistent: for `0 < |w₁ - w₂| ≤ 2ε` the direct test accepts (nonempty) and the guard fails. -/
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

/-! ## 5. Closed-interval enclosure on ℝ -/

/-- Closed-interval enclosure of a bounded set. -/
noncomputable def encl (S : Set ℝ) : Set ℝ := Icc (sInf S) (sSup S)

theorem closure_subset_encl {S : Set ℝ} (hS : Bornology.IsBounded S) : closure S ⊆ encl S :=
  closure_minimal (fun _ hs => ⟨csInf_le hS.bddBelow hs, le_csSup hS.bddAbove hs⟩) isClosed_Icc

/-- If the enclosure of every bounded nonempty subset of `D` stays in `D`, `D` is closed. -/
theorem isClosed_of_encl {D : Set ℝ}
    (h : ∀ S : Set ℝ, S.Nonempty → Bornology.IsBounded S → S ⊆ D → encl S ⊆ D) : IsClosed D := by
  refine closure_subset_iff_isClosed.1 fun p hp => ?_
  have hb : Bornology.IsBounded (Metric.ball p 1 ∩ D) := Metric.isBounded_ball.subset inter_subset_left
  have hp' : p ∈ closure (Metric.ball p 1 ∩ D) :=
    Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, hp⟩
  have hne : (Metric.ball p 1 ∩ D).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    rw [hc, closure_empty] at hp'
    exact hp'
  exact h _ hne hb inter_subset_right (closure_subset_encl hb hp')

/-- **Closed-interval enclosure keeps both verdicts (on bounded nonempty sets) only for ∅ and ℝ.** -/
theorem encl_both_iff {C : Set ℝ} :
    (∀ S : Set ℝ, S.Nonempty → Bornology.IsBounded S →
        (S ⊆ C → encl S ⊆ C) ∧ (S ⊆ Cᶜ → encl S ⊆ Cᶜ)) ↔ C = ∅ ∨ C = univ := by
  constructor
  · intro h
    have h1 := isClosed_of_encl fun S hS hb => (h S hS hb).1
    have h2 := isClosed_of_encl fun S hS hb => (h S hS hb).2
    exact isClopen_iff.1 ⟨h1, isClosed_compl_iff.1 h2⟩
  · rintro (rfl | rfl) S hS _
    · exact ⟨fun h => absurd (h hS.some_mem) (Set.notMem_empty _), fun _ => by simp⟩
    · exact ⟨fun _ => subset_univ _, fun h => absurd (h hS.some_mem) (by simp)⟩

/-! ## 6. Product-of-marginals (box) enclosure -/

/-- The box of a set of pairs. -/
def box {α β : Type*} (S : Set (α × β)) : Set (α × β) := (Prod.fst '' S) ×ˢ (Prod.snd '' S)

theorem subset_box {α β : Type*} (S : Set (α × β)) : S ⊆ box S :=
  fun p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩

/-- A set closed under the box of pairs is closed under swapping coordinates. -/
theorem swap_of_box {α β : Type*} {D : Set (α × β)}
    (h : ∀ S : Set (α × β), S.Nonempty → S ⊆ D → box S ⊆ D) {a a' : α} {b b' : β}
    (h1 : (a, b) ∈ D) (h2 : (a', b') ∈ D) : (a, b') ∈ D := by
  apply h {(a, b), (a', b')} (insert_nonempty _ _)
  · intro p hp
    rcases hp with rfl | hp
    · exact h1
    · rw [mem_singleton_iff] at hp; rw [hp]; exact h2
  · exact ⟨⟨(a, b), Or.inl rfl, rfl⟩, ⟨(a', b'), Or.inr rfl, rfl⟩⟩

/-- **The box keeps both verdicts of every nonempty set iff `C` depends on one coordinate.** -/
theorem box_both_iff {α β : Type*} {C : Set (α × β)} :
    (∀ S : Set (α × β), S.Nonempty → (S ⊆ C → box S ⊆ C) ∧ (S ⊆ Cᶜ → box S ⊆ Cᶜ)) ↔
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

end Critic.VerdictEnclosures
