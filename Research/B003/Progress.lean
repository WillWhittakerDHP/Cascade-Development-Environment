import Research.B003.Refinement

/-!
# B003 follow-up — positive-region progress, field progress, pair progress; closure obstruction

Research Lean (not adopted), commission B003, participant formalizer-1.
-/

namespace B003.Refinement

open Cascade.Observation Cascade.Family

section ProgressGeneral

variable {M B C A : Type}

/-- Restricting never enlarges a field. -/
theorem field_restrict_subset (S : Set M) (e : M → Prop) (q : M → A) :
    Cascade.Answer.Field (restrict S e) q ⊆ Cascade.Answer.Field S q := by
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- **Positive-region progress ⇒ field progress.** If the parent `s`-cell has a field with at least
two answers, any nonempty sub-block with a subsingleton field has a strictly smaller field. -/
theorem positive_progress_field_progress {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}
    (b : B) (c : C)
    (hparent : ¬ (Cascade.Answer.Field (restrict Γ fun m => s m = b) q).Subsingleton)
    (_hne : (restrict (restrict Γ fun m => s m = b) fun m => o m = c).Nonempty)
    (hsub : (Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q).Subsingleton) :
    Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q ⊂
      Cascade.Answer.Field (restrict Γ fun m => s m = b) q := by
  refine (field_restrict_subset _ _ q).ssubset_of_ne fun h => hparent ?_
  rw [← h]
  exact hsub

/-- **At completion the three notions coincide.** `(s, o)` resolves `q` iff every confused pair is
separated iff every sub-block `{s = b} ∩ {o = c}` has a subsingleton field. -/
theorem completion_three_coincide {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    (Resolves Γ (fun m => (s m, o m)) q ↔ ∀ x y, Confused Γ s q x y → o x ≠ o y) ∧
    (Resolves Γ (fun m => (s m, o m)) q ↔ ∀ b c,
      (Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q).Subsingleton) := by
  refine ⟨resolves_pair_iff, ?_⟩
  constructor
  · rintro h b c _ ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, rfl⟩ _ ⟨y, ⟨⟨hy, hys⟩, hyo⟩, rfl⟩
    exact h x hx y hy (show (s x, o x) = (s y, o y) by rw [hxs, hys, hxo, hyo])
  · intro h x hx y hy he
    have hs : s y = s x := (congrArg Prod.fst he).symm
    have ho : o y = o x := (congrArg Prod.snd he).symm
    exact h (s x) (o x) ⟨x, ⟨⟨hx, rfl⟩, rfl⟩, rfl⟩ ⟨y, ⟨⟨hy, hs⟩, ho⟩, rfl⟩

/-- Completion implies both other notions (the direction asked for). -/
theorem completion_implies {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}
    (h : Resolves Γ (fun m => (s m, o m)) q) :
    (∀ x y, Confused Γ s q x y → o x ≠ o y) ∧
    ∀ b c, (Cascade.Answer.Field (restrict (restrict Γ fun m => s m = b) fun m => o m = c) q).Subsingleton :=
  ⟨completion_three_coincide.1.1 h, completion_three_coincide.2.1 h⟩

end ProgressGeneral

/-! ### The converse fails: one cell of four points with answers 0,1,2,3, split {0,1} | {2,3}. -/

namespace FourAnswers

def s : Fin 4 → Unit := fun _ => ()
def q : Fin 4 → Fin 4 := id
def o : Fin 4 → Bool := fun m => decide (2 ≤ m.val)

theorem mem_sub (c : Bool) (a : Fin 4) :
    a ∈ Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = ()) fun m => o m = c) q ↔
      o a = c := by
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    exact hx
  · intro h
    exact ⟨a, ⟨⟨trivial, rfl⟩, h⟩, rfl⟩

theorem parent_univ :
    Cascade.Answer.Field (restrict Set.univ fun m => s m = ()) q = Set.univ :=
  Set.eq_univ_of_forall fun a => ⟨a, ⟨trivial, rfl⟩, rfl⟩

/-- Every sub-block's field shrinks strictly, yet no sub-block's field is a subsingleton. -/
theorem converse_fails :
    (∀ c : Bool,
      Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = ()) fun m => o m = c) q ⊂
        Cascade.Answer.Field (restrict Set.univ fun m => s m = ()) q) ∧
    (∀ (b : Unit) (c : Bool),
      ¬ (Cascade.Answer.Field (restrict (restrict Set.univ fun m => s m = b) fun m => o m = c) q).Subsingleton) := by
  refine ⟨fun c => ?_, fun b c h => ?_⟩
  · refine (field_restrict_subset _ _ q).ssubset_of_ne fun he => ?_
    rw [parent_univ, Set.eq_univ_iff_forall] at he
    cases c
    · have := (mem_sub false 3).1 (he 3)
      exact absurd this (by decide)
    · have := (mem_sub true 0).1 (he 0)
      exact absurd this (by decide)
  · cases b
    cases c
    · have := h ((mem_sub false 0).2 rfl) ((mem_sub false 1).2 rfl)
      exact absurd this (by decide)
    · have := h ((mem_sub true 2).2 rfl) ((mem_sub true 3).2 rfl)
      exact absurd this (by decide)

end FourAnswers

/-! ## Closure obstruction in the moisture model -/

namespace Differential

/-- Every value of `(s, o)` taken on `Γindep` is taken on `Γshared`. -/
theorem values_indep_in_shared :
    ∀ p ∈ Γindep, ∃ p' ∈ Γshared, (s p', o p') = (s p, o p) := by
  rintro ⟨b₁, b₂, m⟩ -
  refine ⟨(b₁, b₁, b₂ + m - b₁), rfl, ?_⟩
  simp only [s, o, Prod.mk.injEq, and_true]
  ring

/-- The two families have the same `(s, o)`-image. -/
theorem image_eq :
    (fun p => (s p, o p)) '' Γshared = (fun p => (s p, o p)) '' Γindep := by
  apply Set.Subset.antisymm
  · exact Set.image_mono (Set.subset_univ _)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨p', hp', he⟩ := values_indep_in_shared p hp
    exact ⟨p', hp', he⟩

/-- **Closure obstruction.** Any test that is a preimage of a set `U` of `(s, o)`-outcomes and meets
`Γindep` also meets `Γshared`: no test built from `(s, o)` alone separates the families. -/
theorem test_meets_shared (U : Set (ℤ × ℤ))
    (h : ((fun p => (s p, o p)) ⁻¹' U ∩ Γindep).Nonempty) :
    ((fun p => (s p, o p)) ⁻¹' U ∩ Γshared).Nonempty := by
  obtain ⟨p, hpU, hp⟩ := h
  obtain ⟨p', hp', he⟩ := values_indep_in_shared p hp
  refine ⟨p', ?_, hp'⟩
  change (s p', o p') ∈ U
  rw [he]
  exact hpU

end Differential

end B003.Refinement
