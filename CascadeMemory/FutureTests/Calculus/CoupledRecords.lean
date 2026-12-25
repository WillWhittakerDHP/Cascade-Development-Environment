import CascadeMemory.FutureTests.Calculus.Interface

/-!
# Records of two parts that read each other

Each letter acts on both parts, and the act on one part may read the other through its interface map.  Pulled back along
a word, a rectangle is the union, over the ways of annotating the word with the values read, of the rectangles that the
parts pull back separately; each part acts under the values it is said to read and checks the values the other is said
to read from it (`pull_coupled`).  With `same_tests` this gives the exact future record of rectangle answers from data
of the parts.  A letter of one part that only reads the other (`ILift`) is the case in which the act on the other part
is equality.

The record on the grid of an interface determines the future record (`future_iface`), but the converse fails: the grid
also tests what a part would do at interface values that never occur (`grid_not_determined`), and it tests which
interface value occurs even when no letter reads it (`unread_fibre_not_determined`).  That the two parts of some
member are equal is never decided by separate reports on the parts once there are two values
(`diagonal_not_covered`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

theorem pull_coupled {X₁ X₂ O I J : Type*} (ι : X₁ → J) (κ : X₂ → I) (R₁ : O → I → X₁ → X₁ → Prop)
    (R₂ : O → J → X₂ → X₂ → Prop) (A : Set X₁) (B : Set X₂) (w : List O) :
    pull (fun o (p q : X₁ × X₂) => R₁ o (κ p.2) p.1 q.1 ∧ R₂ o (ι p.1) p.2 q.2) (A ×ˢ B) w =
      ⋃ u ∈ {u : List (O × I × J) | u.map Prod.fst = w},
        pull (fun l a a' => ι a = l.2.2 ∧ R₁ l.1 l.2.1 a a') A u ×ˢ
          pull (fun l b b' => κ b = l.2.1 ∧ R₂ l.1 l.2.2 b b') B u := by
  induction w with
  | nil => simp [pull]
  | cons o w ih =>
    ext ⟨a, b⟩
    simp only [pull, ih, pre, Set.mem_iUnion, Set.mem_ofPred_eq, List.map_eq_cons_iff, Set.mem_prod, exists_prop]
    constructor
    · rintro ⟨⟨a', b'⟩, ⟨u, hu, ha, hb⟩, h₁, h₂⟩
      exact ⟨(o, κ b, ι a) :: u, ⟨_, u, rfl, rfl, hu⟩, ⟨a', ha, rfl, h₁⟩, b', hb, rfl, h₂⟩
    · rintro ⟨_, ⟨⟨o, i, j⟩, u, rfl, rfl, hu⟩, ⟨a', ha, rfl, h₁⟩, b', hb, rfl, h₂⟩
      exact ⟨(a', b'), ⟨u, hu, ha, hb⟩, h₁, h₂⟩

/- The one letter keeps part 1 at the value read, and at the other value, which never occurs, would keep only `true`. -/
theorem grid_not_determined :
    let ι : Unit → Bool := fun _ => false
    let R₁ : Unit → Bool → Bool → Bool → Prop := fun _ i a a' => a' = a ∧ (i = true → a = true)
    let R₂ : Empty → Unit → Unit → Prop := fun _ _ _ => False
    ∃ D E : Set (Bool × Unit),
      (∀ w, Same (Rect {Set.univ} {Set.univ}) (run (ILift ι R₁ R₂) D w) (run (ILift ι R₁ R₂) E w)) ∧
        ¬ Same (Rect (P₁ R₁ {Set.univ}) (P₂ ι R₂ {Set.univ})) D E := by
  intro ι R₁ R₂
  have hrun (D : Set (Bool × Unit)) (w : List (Unit ⊕ Empty)) : run (ILift ι R₁ R₂) D w = D := by
    induction w with
    | nil => rfl
    | cons o w ih =>
      have : post (ILift ι R₁ R₂) o D = D := by
        rcases o with o | o
        · ext ⟨a, b⟩
          exact ⟨fun ⟨_, hp, h, h'⟩ => by obtain ⟨rfl, -⟩ := h; exact hp, fun hp => ⟨_, hp, ⟨rfl, nofun⟩, rfl⟩⟩
        · exact o.elim
      rw [run, this, ih]
  refine ⟨{(true, ())}, {(false, ())}, fun w => ?_, fun h => ?_⟩
  · rw [hrun, hrun]
    rintro _ ⟨_, rfl, _, rfl, rfl⟩
    simp [Hit]
  · have := h _ ⟨_, ReadClosure.step () true (.base rfl), _, PreInterClosure.base (.inl rfl), rfl⟩
    simp [Hit, pre, R₁] at this

/- Both interface values occur, and the one letter does the same at each. -/
theorem unread_fibre_not_determined :
    let R₁ : Unit → Bool → Unit → Unit → Prop := fun _ _ a a' => a' = a
    let R₂ : Empty → Bool → Bool → Prop := fun _ _ _ => False
    ∃ D E : Set (Unit × Bool),
      (∀ w, Same (Rect {Set.univ} {Set.univ}) (run (ILift id R₁ R₂) D w) (run (ILift id R₁ R₂) E w)) ∧
        ¬ Same (Rect (P₁ R₁ {Set.univ}) (P₂ id R₂ {Set.univ})) D E := by
  intro R₁ R₂
  have hrun (D : Set (Unit × Bool)) (w : List (Unit ⊕ Empty)) : run (ILift id R₁ R₂) D w = D := by
    induction w with
    | nil => rfl
    | cons o w ih =>
      have : post (ILift id R₁ R₂) o D = D := by
        rcases o with o | o
        · ext ⟨a, b⟩
          exact ⟨fun ⟨_, hp, _, h⟩ => by obtain rfl := h; exact hp, fun hp => ⟨_, hp, rfl, rfl⟩⟩
        · exact o.elim
      rw [run, this, ih]
  refine ⟨{((), false)}, {((), true)}, fun w => ?_, fun h => ?_⟩
  · rw [hrun, hrun]
    rintro _ ⟨_, rfl, _, rfl, rfl⟩
    simp [Hit]
  · have := h _ ⟨_, ReadClosure.base rfl, _, PreInterClosure.base (.inr ⟨false, rfl⟩), rfl⟩
    simp [Hit] at this

theorem diagonal_not_covered {X : Type*} [Nontrivial X] (S₁ S₂ : Set (Set X)) :
    ¬ Covered (Cyl S₁ S₂) (Set.diagonal X) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  intro h
  obtain ⟨_, ⟨A, -, rfl⟩ | ⟨B, -, rfl⟩, hx, hs⟩ := h (x, x) rfl
  · exact hxy (hs (show (x, y) ∈ _ from ⟨hx.1, trivial⟩))
  · exact hxy (hs (show (y, x) ∈ _ from ⟨trivial, hx.2⟩)).symm

end Cascade.FutureTests.Calculus
