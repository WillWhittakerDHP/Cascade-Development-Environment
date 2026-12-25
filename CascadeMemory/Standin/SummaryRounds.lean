import Cascade.Standin.Summary
import CascadeMemory.FinHigraph.Descendants.Cyclic
import Combined.Summary

/-!
# Port summaries need no more rounds than there are slots

A walk whose intermediate slots are all hidden can be replaced by one of length at most `n`, the number of slots
(`exists_hiddenWalk_le`).  So both port summaries, of a known interior (`summary_min`) and of an unknown one
(`summarizeG_min`), are the same when built for the bound `min ℓ n` as for `ℓ`.
-/

set_option autoImplicit false

namespace Cascade.Standin.Summary
open Prep Reduce Combined

variable {n : ℕ} {es : List GEdge}

theorem hiddenWalk_lt {hid : ℕ → Bool} {k p q : ℕ} (h : HW n es hid k p q) : q < n := by
  induction h with
  | edge h => exact h.1
  | step _ _ _ ih => exact ih

theorem exists_hiddenWalk_le {hid : ℕ → Bool} {k p q : ℕ} (h : HW n es hid k p q) : ∃ j ≤ n, HW n es hid j p q := by
  refine FinHigraph.Descendants.fuel_of_card_le (V := Fin n) (f := fun k x => ∃ j ≤ k, HW n es hid j p x)
    (base := fun x => ER n es p x) (r := fun x y => hid y = true ∧ ER n es y x) (x := ⟨q, hiddenWalk_lt h⟩) ?_
    (fun k x => ?_)
    ⟨k, le_rfl, h⟩ (by simp)
  · rintro x ⟨j, hj, h⟩
    have := h.pos; omega
  · constructor
    · rintro ⟨_ | _ | j, hj, h⟩
      · have := h.pos; omega
      · cases h with
        | edge h => exact .inl h
        | step _ _ h => have := h.pos; omega
      · obtain ⟨m, h, hm, hr⟩ := h.unsnoc (by omega)
        exact .inr ⟨⟨m, hiddenWalk_lt h⟩, ⟨hm, hr⟩, _, by omega, h⟩
    · rintro (h | ⟨y, ⟨hy, hr⟩, j, hj, h⟩)
      exacts [⟨1, by omega, .edge h⟩, ⟨j + 1, by omega, h.snoc hy hr⟩]

theorem firstIdx_min {p : ℕ → Bool} {m : ℕ} (h : ∀ k, p k = true → ∃ j ≤ m, p j = true) (N : ℕ) :
    firstIdx p (min N m + 1) = firstIdx p (N + 1) := by
  cases e : firstIdx p (N + 1) with
  | none => exact (firstIdx_none _ _).2 fun k hk => (firstIdx_none _ _).1 e k (by omega)
  | some k =>
    obtain ⟨hk, hp, hmin⟩ := (firstIdx_spec _ _ _).1 e
    obtain ⟨j, hj, hpj⟩ := h k hp
    have : k ≤ j := by
      by_contra hlt
      rw [hmin j (by omega)] at hpj; cases hpj
    exact (firstIdx_spec _ _ _).2 ⟨by omega, hp, hmin⟩

theorem summary_min (hid : ℕ → Bool) (ℓ : ℕ) : summary n es hid (min ℓ n) = summary n es hid ℓ := by
  have (p q : ℕ) : hdist n es hid (min ℓ n) p q = hdist n es hid ℓ p q := by
    refine firstIdx_min (fun k hk => ?_) ℓ
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hk ⊢
    obtain ⟨j, hj, h⟩ := exists_hiddenWalk_le ((mem_hlay n es hid p k q hk.1).1 hk.2)
    exact ⟨j, hj, h.pos, (mem_hlay n es hid p j q h.pos).2 h⟩
  simp only [summary, this]

theorem uwalk_iff_hiddenWalk {k : ℕ} {a z : Fin n} :
    UWalk n es (k + 1) a z ↔ HW n es (fun _ => true) (k + 1) a z := by
  induction k generalizing a with
  | zero =>
    constructor
    · rintro (_ | ⟨e, he, hs, hd, _ | _⟩)
      exact .edge ⟨z.2, e, he, hs, hd⟩
    · intro h
      cases h with
      | edge h => obtain ⟨-, e, he, hs, hd⟩ := h; exact .cons e he hs hd (.nil _)
      | step _ _ h => have := h.pos; omega
  | succ k ih =>
    constructor
    · rintro (_ | ⟨e, he, hs, hd, w⟩)
      exact .step ⟨Fin.isLt _, e, he, hs, hd⟩ rfl (ih.1 w)
    · intro h
      cases h with
      | step h _ w => obtain ⟨hm, e, he, hs, hd⟩ := h; exact .cons (m := ⟨_, hm⟩) e he hs hd (ih.2 w)

theorem thr_min (s t : Fin n) (ℓ : ℕ) : thr es s t (min ℓ n) = thr es s t ℓ := by
  refine firstIdx_min (fun k hk => ?_) ℓ
  obtain ⟨a, ha, z, hz, k, h1, -, w⟩ := routeB_iff.1 hk
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨j, hj, h⟩ := exists_hiddenWalk_le (uwalk_iff_hiddenWalk.1 w)
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by have := h.pos; omega⟩
  exact ⟨j + 1, hj, routeB_iff.2 ⟨a, ha, z, hz, j + 1, by omega, le_rfl, uwalk_iff_hiddenWalk.2 h⟩⟩

theorem summarizeG_min (p : Standin n) (ℓ : ℕ) : summarizeG p (min ℓ n) = summarizeG p ℓ := by
  simp only [summarizeG, gentry, entry, thr_min]

end Cascade.Standin.Summary
