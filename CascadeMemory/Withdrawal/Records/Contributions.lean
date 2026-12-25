import CascadeMemory.Withdrawal.Records.Signature

/-!
# What an aggregate and its values with one contribution left out determine

A sum in a cancellative commutative monoid and its values with one contribution left out determine every contribution
(`eq_of_sum_erase`).  For a join, leaving out `i` changes nothing exactly when the others already supply `x i`
(`sup_erase_eq_iff`).  Appending a report changes the count of `true` reports by a function of the count and the report
(`countT_full_snoc`), and the count takes the `n + 1` values up to `n` after `n` reports (`range_countT_full`), while
"an odd number" and "some" take two once there is a report (`range_parity_full`, `range_anyT_full`).  The
signature for "some report is `true`", with one withdrawal, before a new report determines, with the report, the one
after it (`sig_anyT_snoc`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Signature

open Finset

variable {I M : Type*} [Fintype I] [DecidableEq I]

theorem eq_of_sum_erase [AddCommMonoid M] [IsRightCancelAdd M] {x y : I → M} (h : ∑ i, x i = ∑ i, y i)
    (h' : ∀ i, ∑ j ∈ univ.erase i, x j = ∑ j ∈ univ.erase i, y j) : x = y := by
  funext i
  rw [← add_sum_erase _ x (mem_univ i), ← add_sum_erase _ y (mem_univ i), h' i] at h
  exact add_right_cancel h

theorem sup_erase_eq_iff [SemilatticeSup M] [OrderBot M] (x : I → M) (i : I) :
    (univ.erase i).sup x = univ.sup x ↔ x i ≤ (univ.erase i).sup x := by
  rw [← insert_erase (mem_univ i), sup_insert, erase_insert (notMem_erase i _), eq_comm, sup_eq_right]

variable {n : ℕ}

theorem range_countT_full : Set.range (fun x : Fin n → Bool => countT (full x)) = Set.Iic n := by
  ext m
  constructor
  · rintro ⟨x, rfl⟩
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  · intro hm
    refine ⟨fun i => decide (i.1 < m), ?_⟩
    have := Fin.card_filter_val_lt (n := n) (m := m)
    simp_all [countT, full]

theorem countT_full_snoc (x : Fin n → Bool) (b : Bool) :
    countT (full (Fin.snoc x b : Fin (n + 1) → Bool)) = countT (full x) + b.toNat := by
  rw [countT, card_filter, Fin.sum_univ_castSucc]
  cases b <;> simp [countT, full]

theorem sig_anyT_snoc {x y : Fin n → Bool} (h : sig anyT x = sig anyT y) (b : Bool) :
    sig anyT (Fin.snoc x b : Fin (n + 1) → Bool) = sig anyT (Fin.snoc y b : Fin (n + 1) → Bool) := by
  have two {x : Fin n → Bool} : TwoTrue x → TwoTrue (Fin.snoc x b : Fin (n + 1) → Bool) :=
    fun ⟨i, j, hij, hi, hj⟩ => ⟨i.castSucc, j.castSucc, by simpa using hij, by simpa using hi, by simpa using hj⟩
  obtain rfl | ⟨hx, hy⟩ := (sig_any_eq_iff x y).1 h
  exacts [rfl, (sig_any_eq_iff _ _).2 (.inr ⟨two hx, two hy⟩)]

theorem range_parity_full (hn : 1 ≤ n) : Set.range (fun x : Fin n → Bool => parity (full x)) = Set.univ := by
  have h (m : ℕ) (hm : m ≤ n) : decide (m % 2 = 1) ∈ Set.range fun x : Fin n → Bool => parity (full x) := by
    obtain ⟨x, hx⟩ : m ∈ Set.range fun x : Fin n → Bool => countT (full x) := by rw [range_countT_full]; exact hm
    exact ⟨x, by simp only at hx; simp only [parity]; rw [hx]⟩
  exact Set.eq_univ_of_forall (Bool.forall_bool.2 ⟨h 0 (by omega), h 1 hn⟩)

theorem range_anyT_full (hn : 1 ≤ n) : Set.range (fun x : Fin n → Bool => anyT (full x)) = Set.univ :=
  Set.eq_univ_of_forall (Bool.forall_bool.2 ⟨⟨fun _ => false, by simp [anyT, full]⟩,
    ⟨fun _ => true, decide_eq_true ⟨⟨0, hn⟩, rfl⟩⟩⟩)

end Cascade.Withdrawal.Signature
