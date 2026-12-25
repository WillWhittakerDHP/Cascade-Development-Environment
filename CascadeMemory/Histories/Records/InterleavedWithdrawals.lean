import CascadeMemory.FutureTests.Calculus.Basic
import Mathlib.Data.Finset.SymmDiff

/-!
# Withdrawal among steps and grounds about the current state

A word mixes steps, given as relations of states, with grounds about the state current when they are admitted.  Each
admission carries a name, and withdrawing the name reruns the word from the base without it.  The current family after a
word and its answers are those of `FutureTests.Calculus.run`, for steps that need not be functions and grounds that need
not commute with them.

Two pairs of a base and a word give the same answers after every continuation by steps, admissions and withdrawals
exactly when, whatever names are withdrawn, the families then current pass the same tests pulled back along the words of
steps and admissions (`sameAnswers_iff`).  Equivalently (`sameAnswers_iff_inert`) this holds once the admissions named
in only one of the words are withdrawn, and each of those is inert: whatever else is withdrawn, withdrawing it too
changes no such test.
-/

set_option autoImplicit false

namespace Cascade.Histories.Records.InterleavedWithdrawals

open FutureTests.Calculus
open scoped Classical

variable {ι L X Y : Type*}

/-- A step, or the admission under a name of a ground about the current state. -/
abbrev Letter (ι L X : Type*) := L ⊕ ι × Set X

/-- An admission keeps the states at which its ground holds. -/
def act (R : L → X → X → Prop) : Letter ι L X → X → X → Prop
  | .inl l => R l
  | .inr p => fun x y => x = y ∧ x ∈ p.2

/-- The word without the admissions named in `W`. -/
noncomputable def without (W : Finset ι) (w : List (Letter ι L X)) : List (Letter ι L X) :=
  w.filter fun e => ∀ p, e = .inr p → p.1 ∉ W

/-- Continue a word by a letter, or withdraw a name. -/
noncomputable def edit (w : List (Letter ι L X)) : Letter ι L X ⊕ ι → List (Letter ι L X)
  | .inl e => w ++ [e]
  | .inr i => without {i} w

/-- The names of the admissions in a word. -/
noncomputable def names (w : List (Letter ι L X)) : Finset ι := (w.filterMap Sum.getRight?).toFinset.image Prod.fst

/-- Equal readings after every continuation by letters in `Λ` and withdrawals. -/
def SameAnswers (R : L → X → X → Prop) (v : X → Y) (Λ : Set (Letter ι L X)) (H : Set X) (w : List (Letter ι L X))
    (H' : Set X) (w' : List (Letter ι L X)) : Prop :=
  ∀ c : List (Letter ι L X ⊕ ι), (∀ e, .inl e ∈ c → e ∈ Λ) →
    v '' run (act R) H (c.foldl edit w) = v '' run (act R) H' (c.foldl edit w')

/-- Equal results of the readings' tests pulled back along the words of letters in `Λ`. -/
def SameTests (R : L → X → X → Prop) (v : X → Y) (Λ : Set (Letter ι L X)) (K K' : Set X) : Prop :=
  Same (Tests (act R) (Set.range fun y => v ⁻¹' {y}) {u | ∀ e ∈ u, e ∈ Λ}) K K'

variable {R : L → X → X → Prop} {v : X → Y} {Λ : Set (Letter ι L X)} {H H' : Set X} {w w' : List (Letter ι L X)}

theorem without_without (W W' : Finset ι) (w : List (Letter ι L X)) :
    without W (without W' w) = without (W ∪ W') w := by
  simp only [without, List.filter_filter]
  refine List.filter_congr fun e _ => ?_
  simp only [← Bool.decide_and, decide_eq_decide, Finset.mem_union, not_or]
  exact ⟨fun h p e => ⟨h.1 p e, h.2 p e⟩, fun h => ⟨fun p e => (h p e).1, fun p e => (h p e).2⟩⟩

theorem without_insert {i : ι} (hi : i ∉ names w) (W : Finset ι) : without (insert i W) w = without W w := by
  refine List.filter_congr fun e he => ?_
  simp only [decide_eq_decide, Finset.mem_insert, not_or]
  refine forall₂_congr fun p hp => and_iff_right ?_
  rintro rfl
  exact hi (Finset.mem_image.2 ⟨p, List.mem_toFinset.2 (List.mem_filterMap.2 ⟨e, he, by simp [hp]⟩), rfl⟩)

theorem foldl_edit (c : List (Letter ι L X ⊕ ι)) :
    ∃ W u, (∀ e ∈ u, .inl e ∈ c) ∧ ∀ w : List (Letter ι L X), c.foldl edit w = without W w ++ u := by
  induction c using List.reverseRecOn with
  | nil => exact ⟨∅, [], by simp, fun w => by simp [without]⟩
  | append_singleton c a ih =>
    obtain ⟨W, u, hu, h⟩ := ih
    cases a with
    | inl e =>
      refine ⟨W, u ++ [e], fun e' he => ?_, fun w => by simp [h, edit]⟩
      rcases List.mem_append.1 he with he | he
      · exact List.mem_append_left _ (hu e' he)
      · simp_all
    | inr i =>
      refine ⟨{i} ∪ W, without {i} u, fun e he => List.mem_append_left _ (hu e (List.mem_filter.1 he).1), fun w => ?_⟩
      rw [List.foldl_append, h, ← without_without]
      exact List.filter_append ..

theorem foldl_withdraw (l : List ι) (w : List (Letter ι L X)) :
    (l.map Sum.inr).foldl edit w = without l.toFinset w := by
  induction l using List.reverseRecOn with
  | nil => simp [without]
  | append_singleton l i ih =>
    rw [List.map_append, List.foldl_append, ih]
    exact (without_without _ _ _).trans (by congr 1; ext; simp)

theorem foldl_append (u w : List (Letter ι L X)) : (u.map Sum.inl).foldl edit w = w ++ u := by
  induction u generalizing w with
  | nil => simp
  | cons e u ih => simp [edit, ih]

theorem sameTests_iff {K K' : Set X} :
    SameTests R v Λ K K' ↔ ∀ u, (∀ e ∈ u, e ∈ Λ) → v '' run (act R) K u = v '' run (act R) K' u := by
  rw [SameTests, same_tests]
  simp only [Same, Set.forall_mem_range, Set.ext_iff]
  rfl

theorem sameAnswers_iff :
    SameAnswers R v Λ H w H' w' ↔
      ∀ W, SameTests R v Λ (run (act R) H (without W w)) (run (act R) H' (without W w')) := by
  simp only [sameTests_iff, ← run_append]
  constructor
  · intro h W u hu
    have := h (W.toList.map .inr ++ u.map .inl) fun e he => hu e (by simpa using he)
    simpa only [List.foldl_append, foldl_withdraw, foldl_append, Finset.toList_toFinset] using this
  · intro h c hc
    obtain ⟨W, u, hu, e⟩ := foldl_edit c
    rw [e, e]
    exact h W u fun e he => hc e (hu e he)

theorem sameAnswers_iff_inert :
    SameAnswers R v Λ H w H' w' ↔
      (∀ W, symmDiff (names w) (names w') ⊆ W →
        SameTests R v Λ (run (act R) H (without W w)) (run (act R) H' (without W w'))) ∧
      (∀ i ∈ names w \ names w', ∀ W,
        SameTests R v Λ (run (act R) H (without W w)) (run (act R) H (without (insert i W) w))) ∧
      ∀ i ∈ names w' \ names w, ∀ W,
        SameTests R v Λ (run (act R) H' (without W w')) (run (act R) H' (without (insert i W) w')) := by
  rw [sameAnswers_iff]
  simp only [Finset.mem_sdiff]
  constructor
  · refine fun h => ⟨fun W _ => h W, fun i hi W => ?_, fun i hi W => ?_⟩
    · have := h (insert i W)
      rw [without_insert hi.2] at this
      exact fun T hT => (h W T hT).trans (this T hT).symm
    · have := h (insert i W)
      rw [without_insert hi.2] at this
      exact fun T hT => (h W T hT).symm.trans (this T hT)
  · rintro ⟨h, h₁, h₂⟩ W
    have key {H : Set X} {w w' : List (Letter ι L X)} (h : ∀ i, i ∈ names w ∧ i ∉ names w' → ∀ W,
        SameTests R v Λ (run (act R) H (without W w)) (run (act R) H (without (insert i W) w)))
        (D : Finset ι) (hD : ∀ i ∈ D, i ∉ names w ∨ i ∉ names w') :
        SameTests R v Λ (run (act R) H (without W w)) (run (act R) H (without (D ∪ W) w)) := by
      induction D using Finset.induction_on with
      | empty => rw [Finset.empty_union]; exact fun _ _ => Iff.rfl
      | insert i D _ ih =>
        have ih := ih fun j hj => hD j (Finset.mem_insert_of_mem hj)
        rw [Finset.insert_union]
        by_cases hi : i ∈ names w
        · exact fun T hT => (ih T hT).trans
            (h i ⟨hi, (hD i (Finset.mem_insert_self i D)).resolve_left (not_not_intro hi)⟩ _ T hT)
        · rwa [without_insert hi]
    have hD : ∀ i ∈ symmDiff (names w) (names w'), i ∉ names w ∨ i ∉ names w' := fun i hi => by
      rw [Finset.mem_symmDiff] at hi; tauto
    exact fun T hT => ((key h₁ _ hD T hT).trans (h _ Finset.subset_union_left T hT)).trans
      (key h₂ _ (fun i hi => (hD i hi).symm) T hT).symm

end Cascade.Histories.Records.InterleavedWithdrawals
