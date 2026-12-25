import Mathlib.Algebra.Ring.Periodic

/-!
# The offsets that align two traces of one signal

Two traces of a signal `g`, one displaced by `d₀`, agree on an overlap at the offset `d` exactly when `g` repeats
itself there after `d - d₀` (`aligns_on_iff`).  When they are compared at all times the offsets are `d₀` plus the
periods of `g` (`aligns_iff`), a coset of a group: a constant signal, which has every period, leaves every offset
possible, and `d₀` alone is left exactly when `g` has no period but `0` (`offset_determined_iff`).  On a proper
overlap the differences `d - d₀` need not be closed under negation or addition, so the offsets need not form a coset
(`local_translations_not_closed`).
-/

set_option autoImplicit false

namespace Cascade.JointIdentification.Gauge

variable {G X : Type*} [AddCommGroup G] {g f : G → X} {d₀ : G}

theorem aligns_on_iff {I : Set G} (hf : ∀ t ∈ I, f t = g (t + d₀)) (d : G) :
    (∀ t ∈ I, g (t + d) = f t) ↔ ∀ s ∈ (· + d₀) '' I, g (s + (d - d₀)) = g s := by
  rw [Set.forall_mem_image]
  exact forall₂_congr fun t ht => by rw [hf t ht, add_assoc, add_sub_cancel]

theorem local_translations_not_closed : ∃ (g : ℤ → Bool) (I : Set ℤ),
    (∀ s ∈ I, g (s + 1) = g s) ∧ (¬ ∀ s ∈ I, g (s + -1) = g s) ∧ ¬ ∀ s ∈ I, g (s + (1 + 1)) = g s :=
  ⟨fun n => n = 0 ∨ n = 1, {0}, by simp⟩

theorem aligns_iff (hf : ∀ t, f t = g (t + d₀)) (d : G) :
    (∀ t, g (t + d) = f t) ↔ Function.Periodic g (d - d₀) := by
  simpa [Set.image_univ_of_surjective (add_right_surjective d₀)] using aligns_on_iff (I := Set.univ) (fun t _ => hf t) d

theorem offset_determined_iff (hf : ∀ t, f t = g (t + d₀)) :
    (∀ d, (∀ t, g (t + d) = f t) → d = d₀) ↔ ∀ c, Function.Periodic g c → c = 0 := by
  simp only [aligns_iff hf]
  exact ⟨fun h c hc => by simpa using h (c + d₀) (by simpa using hc), fun h d hd => sub_eq_zero.1 (h _ hd)⟩

end Cascade.JointIdentification.Gauge
