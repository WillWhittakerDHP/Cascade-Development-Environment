import Mathlib.Data.Fintype.Card
import Mathlib.Order.Iterate
import Mathlib.Data.Set.Basic

/-!
# Sequences that become constant

If the sets `F^[n] S` of elements of a finite type increase with `n`, they are constant from the cardinality of the
type on (`iterate_eq_of_card_le`).  The same holds for any increasing sequence of subsets `F k` of a finite set `V` in
which a layer that adds nothing is followed by one that adds nothing: nothing is added from the cardinality of `V` on
(`layers_stable`).

In general, let a sequence stay constant once two successive terms are equal, and let a rank in the natural numbers
drop at every change.  Then it is constant from any bound `b` of the rank of the first term on (`eq_of_rank_le`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FiniteIterates

theorem iterate_eq_of_card_le {V : Type*} [Fintype V] {F : Finset V → Finset V} {S : Finset V}
    (h : Monotone fun n => F^[n] S) {m : ℕ} (hm : Fintype.card V ≤ m) : F^[m] S = F^[Fintype.card V] S := by
  refine (Finset.eq_of_subset_of_card_le (h hm) (Nat.stabilises_of_monotone (f := fun n => (F^[n] S).card)
    (fun _ _ e => Finset.card_le_card (h e)) (fun _ => Finset.card_le_univ _) (fun n hn => ?_) hm).le).symm
  have e := Finset.eq_of_subset_of_card_le (h n.le_succ) hn.ge
  simp only [Function.iterate_succ_apply'] at e ⊢
  rw [← e, ← e]

theorem eq_of_rank_le {α : Type*} (E : ℕ → α) (ρ : α → ℕ) {b n : ℕ} (h0 : ρ (E 0) ≤ b)
    (hfix : ∀ n, E (n + 1) = E n → E (n + 2) = E (n + 1))
    (hρ : ∀ n, E (n + 1) ≠ E n → ρ (E (n + 1)) < ρ (E n)) (hn : b ≤ n) : E n = E b := by
  have eq (n) (h : ρ (E n) = ρ (E (n + 1))) : E (n + 1) = E n := by_contra fun k => (hρ n k).ne' h
  have anti : Antitone fun n => ρ (E n) := antitone_nat_of_succ_le fun n => by
    by_cases h : E (n + 1) = E n
    exacts [h ▸ le_rfl, (hρ n h).le]
  have lb (n) : ρ (E n) ≤ b := (anti (Nat.zero_le n)).trans h0
  have st (m) (hm : b ≤ m) : ρ (E m) = ρ (E b) := by
    have := Nat.stabilises_of_monotone (f := fun n => b - ρ (E n)) (b := b) (n := m)
      (fun _ _ h => Nat.sub_le_sub_left (anti h) b) (fun _ => Nat.sub_le ..)
      (fun m h => by have := lb m; have := lb (m + 1); rw [hfix m (eq m (by omega))]) hm
    have := lb m; have := lb b; omega
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (eq n ((st n hn).trans (st _ (hn.trans n.le_succ)).symm)).trans ih

theorem layers_stable {α : Type*} (V : Finset α) (F : ℕ → Set α) (hV : ∀ k, F k ⊆ V) (mono : Monotone F)
    (step : ∀ k, F (k + 1) ⊆ F k → F (k + 2) ⊆ F (k + 1)) :
    ∀ k, V.card ≤ k → F (k + 1) ⊆ F k := by
  classical
  intro k hk
  have key (n) (hn : V.card ≤ n) : F n = F V.card :=
    eq_of_rank_le F (fun S => (V.filter (· ∉ S)).card) (Finset.card_filter_le _ _)
      (fun n h => (step n h.le).antisymm (mono (Nat.le_succ _)))
      (fun n h => Finset.card_lt_card <| by
        obtain ⟨x, hx, hn⟩ := Set.not_subset.1 fun h' => h (h'.antisymm (mono n.le_succ))
        refine Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.2 ⟨x, ?_, ?_⟩
        · rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, fun h => hy.2 (mono n.le_succ h)⟩
        · exact Finset.mem_filter.2 ⟨hV _ hx, hn⟩
        · exact fun h => (Finset.mem_filter.1 h).2 hx) hn
  rw [key k hk, key (k + 1) (hk.trans k.le_succ)]

end Cascade.Dynamics.FiniteIterates
