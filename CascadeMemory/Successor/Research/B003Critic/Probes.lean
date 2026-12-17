import Cascade.Observation
import Cascade.Answer.Field
import Cascade.Family
import Mathlib.Tactic

/-!
# B003 critic-1 probes on "Consequential refinement relative to available distinctions"

Definitions `Confused`, `Determines`, `MinDet`, `Flip`, `GraftClosed` are verbatim copies of
`B003.Refinement.Confused` and `B1B90.Relevance.*` (workspace b003-refinement), restated here
because that branch is not fetchable from a fresh workspace.
-/

namespace B003Critic

open Cascade.Observation Cascade.Family Classical

section General
variable {M B C A : Type}

def Confused (Γ : Set M) (s : M → B) (q : M → A) (x y : M) : Prop :=
  x ∈ Γ ∧ y ∈ Γ ∧ s x = s y ∧ q x ≠ q y

/-! ## C1: "contributes at all" = separates a residual pair = needed alongside some o'. -/

theorem contributes_iff_needed_somewhere {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} :
    (∃ x y, Confused Γ s q x y ∧ o x ≠ o y) ↔
      ∃ o' : M → Option A, Resolves Γ (fun m => (s m, o m, o' m)) q ∧
        ¬ Resolves Γ (fun m => (s m, o' m)) q := by
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hs, hq⟩, ho⟩
    refine ⟨fun m => if m = x ∨ m = y then none else some (q m), ?_, ?_⟩
    · intro m hm m' hm' he
      simp only [Prod.mk.injEq] at he
      obtain ⟨hs', ho', hr⟩ := he
      by_cases h1 : m = x ∨ m = y
      · by_cases h2 : m' = x ∨ m' = y
        · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · rfl
          · exact absurd ho' ho
          · exact absurd ho'.symm ho
          · rfl
        · simp [h1, h2] at hr
      · by_cases h2 : m' = x ∨ m' = y
        · simp [h1, h2] at hr
        · simpa [h1, h2] using hr
    · intro h
      exact hq (h x hx y hy (by simp [hs]))
  · rintro ⟨o', h1, h2⟩
    simp only [Resolves, not_forall] at h2
    obtain ⟨x, hx, y, hy, he, hq⟩ := h2
    simp only [Prod.mk.injEq] at he
    refine ⟨x, y, ⟨hx, hy, he.1, hq⟩, fun ho => hq (h1 x hx y hy ?_)⟩
    simp [he.1, ho, he.2]

/-- Contribution in the C1 sense can only be lost under restriction, never gained. -/
theorem contributes_of_restrict {Γ Γ' : Set M} (h : Γ' ⊆ Γ) {s : M → B} {o : M → C} {q : M → A}
    (hc : ∃ x y, Confused Γ' s q x y ∧ o x ≠ o y) : ∃ x y, Confused Γ s q x y ∧ o x ≠ o y := by
  obtain ⟨x, y, ⟨hx, hy, hs, hq⟩, ho⟩ := hc
  exact ⟨x, y, ⟨h hx, h hy, hs, hq⟩, ho⟩

/-- C5: bearing (o alone resolves q) is sufficient for completion. -/
theorem bearing_completes {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}
    (h : Resolves Γ o q) : Resolves Γ (fun m => (s m, o m)) q :=
  fun x hx y hy he => h x hx y hy (congrArg Prod.snd he)

/-! ## C4: grades of progress. -/

abbrev Blk (Γ : Set M) (s : M → B) (o : M → C) (b : B) (c : C) : Set M :=
  restrict (restrict Γ fun m => s m = b) fun m => o m = c

abbrev Cell (Γ : Set M) (s : M → B) (b : B) : Set M := restrict Γ fun m => s m = b

/-- G1 as worded: some (s,o)-block reaches a single answer. -/
def G1 (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) : Prop :=
  ∃ b c, (Cascade.Answer.Field (Blk Γ s o b c) q).Nonempty ∧
    (Cascade.Answer.Field (Blk Γ s o b c) q).Subsingleton

/-- G1' : a block of a still-undetermined cell reaches a single answer. -/
def G1' (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) : Prop :=
  ∃ b c, (Cascade.Answer.Field (Blk Γ s o b c) q).Nonempty ∧
    (Cascade.Answer.Field (Blk Γ s o b c) q).Subsingleton ∧
    ¬ (Cascade.Answer.Field (Cell Γ s b) q).Subsingleton

/-- G2 with the nonemptiness the Lean uses. -/
def G2 (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) : Prop :=
  ∃ b c, (Cascade.Answer.Field (Blk Γ s o b c) q).Nonempty ∧
    Cascade.Answer.Field (Blk Γ s o b c) q ⊂ Cascade.Answer.Field (Cell Γ s b) q

/-- G2 as worded in prose (no nonemptiness). -/
def G2bare (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) : Prop :=
  ∃ b c, Cascade.Answer.Field (Blk Γ s o b c) q ⊂ Cascade.Answer.Field (Cell Γ s b) q

def G3 (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) : Prop :=
  ∃ x y, Confused Γ s q x y ∧ o x ≠ o y

theorem blk_field_sub (Γ : Set M) (s : M → B) (o : M → C) (q : M → A) (b : B) (c : C) :
    Cascade.Answer.Field (Blk Γ s o b c) q ⊆ Cascade.Answer.Field (Cell Γ s b) q := by
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩
  exact ⟨x, hx, rfl⟩

theorem g1'_g2 {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} (h : G1' Γ s o q) :
    G2 Γ s o q := by
  obtain ⟨b, c, hne, hsub, hnot⟩ := h
  refine ⟨b, c, hne, (blk_field_sub Γ s o q b c).ssubset_of_ne fun he => hnot (he ▸ hsub)⟩

theorem g2_g3 {Γ : Set M} {s : M → B} {o : M → C} {q : M → A} (h : G2 Γ s o q) :
    G3 Γ s o q := by
  obtain ⟨b, c, hne, hlt⟩ := h
  obtain ⟨_, ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, rfl⟩⟩ := hne
  obtain ⟨a, ⟨y, ⟨hy, hys⟩, rfl⟩, hya⟩ := Set.exists_of_ssubset hlt
  have hyo : o y ≠ c := fun h => hya ⟨y, ⟨⟨hy, hys⟩, h⟩, rfl⟩
  refine ⟨x, y, ⟨hx, hy, hxs.trans hys.symm, fun h => hya ?_⟩, fun h => hyo (h ▸ hxo)⟩
  exact ⟨x, ⟨⟨hx, hxs⟩, hxo⟩, h⟩

/-- At completion (s fails, (s,o) resolves) all three grades hold. -/
theorem completion_all {Γ : Set M} {s : M → B} {o : M → C} {q : M → A}
    (hs : ¬ Resolves Γ s q) (hc : Resolves Γ (fun m => (s m, o m)) q) :
    G1' Γ s o q ∧ G2 Γ s o q ∧ G3 Γ s o q := by
  simp only [Resolves, not_forall] at hs
  obtain ⟨x, hx, y, hy, hsxy, hq⟩ := hs
  have h1 : G1' Γ s o q := by
    refine ⟨s x, o x, ⟨q x, x, ⟨⟨hx, rfl⟩, rfl⟩, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨m, ⟨⟨hm, hms⟩, hmo⟩, rfl⟩ _ ⟨m', ⟨⟨hm', hms'⟩, hmo'⟩, rfl⟩
      exact hc m hm m' hm' (Prod.ext (hms.trans hms'.symm) (hmo.trans hmo'.symm))
    · intro hsub
      exact hq (hsub ⟨x, ⟨hx, rfl⟩, rfl⟩ ⟨y, ⟨hy, hsxy.symm⟩, rfl⟩)
  exact ⟨h1, g1'_g2 h1, g2_g3 (g1'_g2 h1)⟩

end General

/-! ### G1 (as worded) does not imply G2: s already resolves q. -/
namespace G1Witness
def s : Bool → Bool := id
def q : Bool → Bool := id
def o : Bool → Unit := fun _ => ()

theorem g1 : G1 Set.univ s o q := by
  refine ⟨false, (), ⟨false, false, ⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨m, ⟨⟨-, hm⟩, -⟩, rfl⟩ _ ⟨m', ⟨⟨-, hm'⟩, -⟩, rfl⟩
  simp only [s, q, id] at hm hm' ⊢
  rw [hm, hm']

theorem not_g3 : ¬ G3 Set.univ s o q := by
  rintro ⟨x, y, ⟨-, -, hs, hq⟩, -⟩
  exact hq hs

theorem not_g2 : ¬ G2 Set.univ s o q := fun h => not_g3 (g2_g3 h)
end G1Witness

/-! ### G2 as worded (no nonemptiness) does not imply G3: constant o, empty sub-outcome. -/
namespace G2BareWitness
def s : Bool → Unit := fun _ => ()
def q : Bool → Bool := id
def o : Bool → Bool := fun _ => true

theorem g2bare : G2bare Set.univ s o q := by
  refine ⟨(), false, ?_⟩
  have he : Cascade.Answer.Field (Blk Set.univ s o () false) q = ∅ := by
    ext a; simp [Cascade.Answer.Field, Blk, restrict, o]
  rw [he]
  exact Set.empty_ssubset.2 ⟨false, false, ⟨trivial, rfl⟩, rfl⟩

theorem not_g3 : ¬ G3 Set.univ s o q := by
  rintro ⟨x, y, -, ho⟩
  exact ho rfl
end G2BareWitness

/-! ### G2 does not imply G1 (even G1 as worded). -/
namespace G2Witness
def s : Fin 4 → Unit := fun _ => ()
def q : Fin 4 → Fin 3 := ![0, 1, 1, 2]
def o : Fin 4 → Bool := ![false, false, true, true]

theorem g2 : G2 Set.univ s o q := by
  refine ⟨(), false, ⟨0, 0, ⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  refine (blk_field_sub _ _ _ _ _ _).ssubset_of_ne fun he => ?_
  have h2 : (2 : Fin 3) ∈ Cascade.Answer.Field (Cell Set.univ s ()) q :=
    ⟨3, ⟨trivial, rfl⟩, rfl⟩
  rw [← he] at h2
  obtain ⟨m, ⟨⟨-, -⟩, hmo⟩, hmq⟩ := h2
  revert hmo hmq; revert m; decide

theorem not_g1 : ¬ G1 Set.univ s o q := by
  rintro ⟨b, c, -, hsub⟩
  cases c
  · have := hsub ⟨0, ⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩ ⟨1, ⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩
    exact absurd this (by decide)
  · have := hsub ⟨2, ⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩ ⟨3, ⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩
    exact absurd this (by decide)
end G2Witness

/-! ### C2: a coarsest completing o whose joint kernel is strictly finer than ker (s,q). -/
namespace FinerJoint
def s : Fin 5 → Bool := ![false, false, false, true, true]
def q : Fin 5 → Bool := ![false, false, true, false, true]
def o : Fin 5 → Fin 3 := ![0, 1, 2, 0, 1]

theorem completes : Resolves Set.univ (fun m => (s m, o m)) q := by
  intro x _ y _ h
  revert h; revert x y; decide

/-- Every strict coarsening of `o` (merging two of its classes; `o` is onto `Fin 3`, so every
coarsening is `g ∘ o`) fails to complete. -/
theorem coarsest {C : Type} (g : Fin 3 → C) (i j : Fin 3) (hij : i ≠ j) (hg : g i = g j) :
    ¬ Resolves Set.univ (fun m => (s m, g (o m))) q := by
  intro h
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact absurd (h 3 trivial 4 trivial (Prod.ext rfl hg)) (by decide)
  · exact absurd (h 0 trivial 2 trivial (Prod.ext rfl hg)) (by decide)
  · exact absurd (h 4 trivial 3 trivial (Prod.ext rfl hg)) (by decide)
  · exact hij rfl
  · exact absurd (h 1 trivial 2 trivial (Prod.ext rfl hg)) (by decide)
  · exact absurd (h 2 trivial 0 trivial (Prod.ext rfl hg)) (by decide)
  · exact absurd (h 2 trivial 1 trivial (Prod.ext rfl hg)) (by decide)
  · exact hij rfl

/-- ... yet `ker (s, o)` is strictly finer than `ker (s, q)`: points 0 and 1. -/
theorem strictly_finer : (s 0, o 0) ≠ (s 1, o 1) ∧ (s 0, q 0) = (s 1, q 1) := by decide
end FinerJoint

/-! ## C6: graft-closed families without a finite determining set. -/
section Graft
variable {ι β γ : Type}

def Determines (D : Set (ι → β)) (f : (ι → β) → γ) (J : Set ι) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, (∀ i ∈ J, x i = y i) → f x = f y
def MinDet (D : Set (ι → β)) (f : (ι → β) → γ) (S : Set ι) : Prop :=
  Determines D f S ∧ ∀ T, T ⊂ S → ¬ Determines D f T
def Flip (D : Set (ι → β)) (f : (ι → β) → γ) (i : ι) : Prop :=
  ∃ x ∈ D, ∃ y ∈ D, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y
def GraftClosed [DecidableEq ι] (D : Set (ι → β)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i, Function.update x i (y i) ∈ D

/-- On a graft-closed family, EVERY minimal determining set is the flip set (no finiteness). -/
theorem graft_minDet_eq_flip [DecidableEq ι] {D : Set (ι → β)} {f : (ι → β) → γ}
    (hD : GraftClosed D) {S : Set ι} (hS : MinDet D f S) : S = {i | Flip D f i} := by
  apply Set.Subset.antisymm
  · intro i hi
    have hnd := hS.2 _ (Set.sdiff_singleton_ssubset.2 hi)
    simp only [Determines, not_forall] at hnd
    obtain ⟨x, hx, y, hy, hag, hne⟩ := hnd
    refine ⟨x, hx, Function.update x i (y i), hD x hx y hy i, fun j hj => by simp [hj], ?_⟩
    have e : f (Function.update x i (y i)) = f y := hS.1 _ (hD x hx y hy i) y hy fun j hj => by
      by_cases hji : j = i
      · subst hji; simp
      · simp only [Function.update_of_ne hji]; exact hag j ⟨hj, hji⟩
    rw [e]; exact hne
  · intro i hi
    by_contra hn
    obtain ⟨x, hx, y, hy, hag, hne⟩ := hi
    exact hne (hS.1 x hx y hy fun j hj => hag j fun e => hn (e ▸ hj))

/-- "Eventually false" on `ℕ → Bool`: graft-closed (full product), no flip coordinate, and no
minimal determining set at all. -/
def evZero (x : ℕ → Bool) : Prop := ∃ N, ∀ n ≥ N, x n = false

theorem evZero_no_flip (i : ℕ) : ¬ Flip Set.univ evZero i := by
  rintro ⟨x, -, y, -, hag, hne⟩
  apply hne
  apply propext
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨max N (i + 1), fun n hn => ?_⟩
    rw [← hag n (by omega)]; exact hN n (by omega)
  · rintro ⟨N, hN⟩
    refine ⟨max N (i + 1), fun n hn => ?_⟩
    rw [hag n (by omega)]; exact hN n (by omega)

theorem evZero_no_minDet : (∀ x ∈ (Set.univ : Set (ℕ → Bool)), ∀ y ∈ (Set.univ : Set (ℕ → Bool)),
      ∀ i, Function.update x i (y i) ∈ (Set.univ : Set (ℕ → Bool))) ∧
    Determines (Set.univ : Set (ℕ → Bool)) evZero Set.univ ∧
    {i | Flip Set.univ evZero i} = ∅ ∧
    ¬ ∃ S, MinDet (Set.univ : Set (ℕ → Bool)) evZero S := by
  have hflip : {i | Flip Set.univ evZero i} = ∅ :=
    Set.eq_empty_of_forall_notMem fun i hi => evZero_no_flip i hi
  refine ⟨fun _ _ _ _ _ => trivial, fun x _ y _ h => by rw [show x = y from funext fun i => h i trivial],
    hflip, ?_⟩
  rintro ⟨S, hS⟩
  have hS' := graft_minDet_eq_flip (fun _ _ _ _ _ => trivial) hS
  rw [hflip] at hS'
  subst hS'
  have := hS.1 (fun _ => false) trivial (fun _ => true) trivial (fun _ h => absurd h (Set.notMem_empty _))
  have h1 : evZero (fun _ => false) := ⟨0, fun _ _ => rfl⟩
  rw [this] at h1
  obtain ⟨N, hN⟩ := h1
  exact Bool.noConfusion (hN N le_rfl)

end Graft

end B003Critic
