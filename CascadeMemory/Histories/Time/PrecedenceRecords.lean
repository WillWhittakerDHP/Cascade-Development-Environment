import Mathlib.Order.Comparable
import Mathlib.Order.Extension.Linear

/-!
# What a partial order, a scalar clock and stamps settle about precedence

A history known up to a partial order settles that `a` comes no later than `b` in every linear order extending it only
when the partial order already says so (`precedence_settled_iff`).  The linear orders that agree with the stamps of the
occurrences, those with one stamp standing in either order, settle the order of two distinct occurrences only when their
stamps differ (`precedence_settled_by_stamps_iff`).  A scalar clock that respects a partial order need not reflect it:
it orders some incomparable pair as soon as there are `x < y` and an occurrence incomparable to both
(`exists_incomparable_lt`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

variable {E T : Type*}

theorem precedence_settled_iff (p : E → E → Prop) [IsPartialOrder E p] {a b : E} :
    (∀ r, IsLinearOrder E r → p ≤ r → r a b) ↔ p a b := by
  refine ⟨fun H => by_contra fun hab => ?_, fun h r _ hr => hr _ _ h⟩
  have tr : ∀ {x y z}, p x y → p y z → p x z := fun h h' => _root_.trans h h'
  have : IsPartialOrder E fun x y => p x y ∨ p x b ∧ p a y :=
    { refl := fun x => .inl (refl x)
      trans := by
        rintro x y z (h | h) (h' | h')
        exacts [.inl (tr h h'), .inr ⟨tr h h'.1, h'.2⟩, .inr ⟨h.1, tr h.2 h'⟩, .inr ⟨h.1, h'.2⟩]
      antisymm := by
        rintro x y (h | h) (h' | h')
        exacts [antisymm h h', (hab (tr h'.2 (tr h h'.1))).elim, (hab (tr h.2 (tr h' h.1))).elim,
          (hab (tr h.2 h'.1)).elim] }
  obtain ⟨r, hr, hle⟩ := extend_partialOrder fun x y => p x y ∨ p x b ∧ p a y
  have h1 : r a b := H r hr fun x y h => hle _ _ (.inl h)
  have h2 : r b a := hle _ _ (.inr ⟨refl b, refl a⟩)
  exact hab (antisymm h1 h2 ▸ refl a)

theorem precedence_settled_by_stamps_iff [Preorder T] (s : E → T) {a b : E} :
    (∀ r, IsLinearOrder E r → (∀ i j, s i < s j → r i j) → r a b) ↔ a = b ∨ s a < s b := by
  have : IsPartialOrder E fun i j => i = j ∨ s i < s j :=
    { refl := fun _ => .inl rfl
      trans := by
        rintro x y z (rfl | h) (rfl | h')
        exacts [.inl rfl, .inr h', .inr h, .inr (h.trans h')]
      antisymm := by rintro x y (h | h) (h' | h') <;> first | exact h | exact h'.symm | exact (lt_asymm h h').elim }
  rw [← precedence_settled_iff fun i j => i = j ∨ s i < s j]
  refine forall₂_congr fun r hr => ⟨fun H h => H fun i j e => h _ _ (.inr e), fun H h => H ?_⟩
  rintro i j (rfl | e)
  exacts [refl i, h i j e]

theorem exists_incomparable_lt [Preorder E] [LinearOrder T] {C : E → T} (hC : StrictMono C) {x y z : E} (hxy : x < y)
    (hxz : IncompRel (· ≤ ·) x z) (hzy : IncompRel (· ≤ ·) z y) : ∃ a b, IncompRel (· ≤ ·) a b ∧ C a < C b :=
  (lt_or_ge (C x) (C z)).elim (fun h => ⟨x, z, hxz, h⟩) fun h => ⟨z, y, hzy, h.trans_lt (hC hxy)⟩

end Cascade.Histories.Time
