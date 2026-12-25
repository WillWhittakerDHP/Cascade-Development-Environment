import CascadeMemory.Excursion.Hiding.Passage

/-!
# Parts that a traversal changes

A part with internal conditions `S` is a weighted relation on `V × S`: a passage may depend on the condition and
change it.  Several parts that share conditions are one part, with all their conditions in `S`.  The surroundings leave
the condition as it is, and one traveller moves at a time.  A route may use the part any number of times, and which
routes exist from a given condition depends on the part only through the sequences of port traversals it can perform
from that condition (`route_iff_performs`).  The single traversals it can perform are not enough
(`Once.single_not_enough`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.ChangingParts

open Cascade.Excursion Passage

variable {V S : Type}

/-- The passages of the surroundings, which leave the part's condition as it is. -/
def still (C : WRel V) : WRel (V × S) := fun j u v => C j u.1 v.1 ∧ u.2 = v.2

/-- The part can make these traversals (entry, weight, exit) one after another, starting in condition `s`; between
them its condition does not change. -/
def Performs (T : WRel (V × S)) : List (V × ℕ × V) → S → Prop
  | [], _ => True
  | (x, j, y) :: l, s => ∃ t, T j (x, s) (y, t) ∧ Performs T l t

/-- A route of the given weight through `C` that makes these traversals in order. -/
inductive Thread (C : WRel V) : List (V × ℕ × V) → ℕ → V → V → Prop
  | nil (a : V) : Thread C [] 0 a a
  | step {l : List (V × ℕ × V)} {j k : ℕ} {a m c : V} : C j a m → Thread C l k m c → Thread C l (j + k) a c
  | use {l : List (V × ℕ × V)} {j k : ℕ} {x y c : V} : Thread C l k y c → Thread C ((x, j, y) :: l) (j + k) x c

theorem route_iff_performs {C : WRel V} {P : WRel (V × S)} {In Face : V → Prop}
    (hP : PartOf P (In ·.1) (Face ·.1)) (hC : CtxOf C In) {k : ℕ} {a c : V} (ha : ¬ In a) (hc : ¬ In c) (s : S) :
    (∃ t, WSteps (union (still C) P) k (a, s) (c, t)) ↔
      ∃ l, Performs (Trav P (Face ·.1)) l s ∧ Thread C l k a c := by
  have hC' : CtxOf (still C : WRel (V × S)) (In ·.1) := fun j x y h => hC j x.1 y.1 h.1
  constructor
  · rintro ⟨t, w⟩
    replace w := (plug hP hC' ha hc).1 w
    clear ha hc
    generalize hu : (a, s) = u at w
    generalize hv : (c, t) = v at w
    induction w generalizing a s with
    | nil => cases hu; cases hv; exact ⟨[], trivial, .nil _⟩
    | @cons j k u m v e _ ih =>
      obtain ⟨x, s'⟩ := m
      subst hu
      obtain ⟨l, hl, w⟩ := ih s' rfl hv
      rcases e with ⟨e, rfl⟩ | e
      · exact ⟨l, hl, .step e w⟩
      · exact ⟨(a, j, x) :: l, ⟨s', e, hl⟩, .use w⟩
  · rintro ⟨l, hl, w⟩
    suffices ∃ t, WSteps (union (still C) (Trav P (Face ·.1))) k (a, s) (c, t) from
      this.imp fun t => (plug hP hC' ha hc).2
    clear ha hc
    induction w generalizing s with
    | nil a => exact ⟨s, .nil _⟩
    | @step l j k a m c e _ ih => exact (ih s hl).imp fun t w => .cons (m := (m, s)) (.inl ⟨e, rfl⟩) w
    | use _ ih =>
      obtain ⟨s', e, hl⟩ := hl
      exact (ih s' hl).imp fun t w => .cons (.inr e) w

/-! A passage that can be used once, and one that can be used again. -/
namespace Once

/-- The passage `false → true`; if `once`, using it makes it unavailable. -/
def part (once : Bool) : WRel (Bool × Bool) := fun j u v => j = 1 ∧ u = (false, true) ∧ v = (true, !once)

/-- A way back. -/
def back : WRel Bool := fun j x y => j = 1 ∧ x = true ∧ y = false

theorem single_not_enough :
    (∀ j x y, (∃ t, Trav (part true) (fun _ => True) j (x, true) (y, t)) ↔
        ∃ t, Trav (part false) (fun _ => True) j (x, true) (y, t)) ∧
      (∃ t, WSteps (union (still back) (part false)) 3 (false, true) (true, t)) ∧
      ¬ ∃ t, WSteps (union (still back) (part true)) 3 (false, true) (true, t) := by
  have h : ∀ (o : Bool) j x y, (∃ t, Trav (part o) (fun _ => True) j (x, true) (y, t)) ↔
      j = 1 ∧ x = false ∧ y = true := by
    refine fun o j x y => ⟨fun ⟨t, _, _, i, m, r, hj, ⟨hi, hx, hm⟩, w⟩ => ?_, fun ⟨hj, hx, hy⟩ =>
      ⟨!o, trivial, trivial, 1, (true, !o), 0, hj, ⟨rfl, by rw [hx], rfl⟩, hy ▸ .nil _⟩⟩
    subst hm
    cases w with
    | nil => exact ⟨by omega, congrArg Prod.fst hx, rfl⟩
    | cons e _ => simp [part] at e
  refine ⟨fun j x y => (h ..).trans (h ..).symm, ⟨true, ?_⟩, ?_⟩
  · exact .cons (j := 1) (m := (true, true)) (.inr ⟨rfl, rfl, rfl⟩) (.cons (j := 1) (k := 1) (m := (false, true))
      (.inl ⟨⟨rfl, rfl, rfl⟩, rfl⟩) (single (.inr ⟨rfl, rfl, rfl⟩)))
  · rintro ⟨t, w⟩
    generalize hk : 3 = k at w
    cases w with | @cons _ _ _ m _ e w => ?_
    rcases e with ⟨⟨-, h, -⟩, -⟩ | ⟨rfl, -, rfl⟩
    · cases h
    cases w with
    | nil => omega
    | @cons _ _ _ m _ e w =>
      obtain ⟨x, s⟩ := m
      rcases e with ⟨⟨rfl, -, rfl⟩, rfl⟩ | ⟨-, h, -⟩
      · cases w with | cons e _ => simp [union, still, back, part] at e
      · cases h

end Once

end Cascade.Excursion.Hiding.ChangingParts
