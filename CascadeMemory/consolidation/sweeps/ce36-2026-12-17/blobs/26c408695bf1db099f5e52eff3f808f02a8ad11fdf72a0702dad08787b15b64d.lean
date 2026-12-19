import Cascade.DescriptionCount
import Mathlib.Data.Nat.Count
/-! Step-level trial for `choice_count_interval` (outward): the counting steps it uses
(`cntR_succ`, `cntR_le`, `cntR_mono`) are Mathlib's `Nat.count` lemmas once `cntR` is identified
with `Nat.count`. Each step lemma restated exactly. -/
open Cascade.DescriptionCount

namespace ReuseBlind

theorem cntR_eq_count (p : Nat → Bool) (n : Nat) : cntR p n = Nat.count (fun x => p x = true) n := by
  simp [cntR, Nat.count, List.countP_eq_length_filter]

theorem cntR_succ' (p : Nat → Bool) (n : Nat) :
    cntR p (n + 1) = cntR p n + if p n then 1 else 0 := by
  simp only [cntR_eq_count, Nat.count_succ]

theorem cntR_le' (p : Nat → Bool) (n : Nat) : cntR p n ≤ n := by
  rw [cntR_eq_count]; exact Nat.count_le _

theorem cntR_mono' {p p' : Nat → Bool} (n : Nat) (h : ∀ x < n, p x = true → p' x = true) :
    cntR p n ≤ cntR p' n := by
  simp only [cntR_eq_count, Nat.count_eq_card_filter_range]
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; exact ⟨hx.1, h x hx.1 hx.2⟩

#print axioms cntR_succ'
#print axioms cntR_le'
#print axioms cntR_mono'
#print axioms Cascade.DescriptionCount.cntR_succ
#print axioms Cascade.DescriptionCount.cntR_le
#print axioms Cascade.DescriptionCount.cntR_mono

end ReuseBlind
