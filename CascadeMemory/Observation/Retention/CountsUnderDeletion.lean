import Mathlib
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Counts kept while elements are deleted

A finite set is retained only as the number of its elements at each value of `f`.  Taking one off the count at `f p`
when `p` is deleted is right exactly when `p` is present, or, for truncated subtraction, when the count is already `0`
(`counts_erase_iff`, `counts_erase_int_iff`).  So the rule is exact on every word without repetition that deletes only
what is present (`counts_foldl_erase`).  When any element may be named, states alike in their counts after every word
are equal (`fut_counts_erase_iff`).  Sets with equal counts at two functions can have different counts after one
deletion (`counts_both_not_sufficient`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

variable {P X : Type} [DecidableEq P] [DecidableEq X]

/-- The number of elements of `G` at each value of `f`. -/
def counts (f : P → X) (G : Finset P) (x : X) : ℕ := (G.filter (f · = x)).card

/-- Take one off the count at `x`. -/
def decrement (c : X → ℕ) (x : X) : X → ℕ := Function.update c x (c x - 1)

theorem counts_erase_iff (f : P → X) (G : Finset P) (p : P) :
    counts f (G.erase p) = decrement (counts f G) (f p) ↔ p ∈ G ∨ counts f G (f p) = 0 := by
  by_cases hp : p ∈ G
  · simp only [hp, true_or, iff_true]
    funext x
    by_cases hx : x = f p
    · subst hx
      simp [counts, decrement, Finset.filter_erase, Finset.card_erase_of_mem, hp]
    · simp [counts, decrement, hx, Finset.filter_erase, Finset.erase_eq_of_notMem, Ne.symm hx]
  · simp only [Finset.erase_eq_of_notMem hp, hp, false_or, decrement, funext_iff, Function.update_apply]
    refine ⟨fun h => by have := h (f p); simp at this; omega, fun h x => ?_⟩
    split_ifs with hx
    · subst hx; omega
    · rfl

theorem counts_erase_int_iff (f : P → X) (G : Finset P) (p : P) :
    (counts f (G.erase p) (f p) : ℤ) = counts f G (f p) - 1 ↔ p ∈ G := by
  by_cases hp : p ∈ G
  · have h := congrFun ((counts_erase_iff f G p).2 (.inl hp)) (f p)
    have : 0 < counts f G (f p) := Finset.card_pos.2 ⟨p, by simp [hp]⟩
    simp only [decrement, Function.update_self] at h
    simp only [hp, iff_true]; omega
  · simp only [Finset.erase_eq_of_notMem hp, hp, iff_false]; omega

theorem counts_foldl_erase (f : P → X) (w : List P) (G : Finset P) (hw : w.Nodup) (h : ∀ p ∈ w, p ∈ G) :
    counts f (w.foldl Finset.erase G) = (w.map f).foldl decrement (counts f G) := by
  induction w generalizing G with
  | nil => rfl
  | cons p w ih =>
    simp only [List.nodup_cons, List.mem_cons, forall_eq_or_imp] at hw h
    simp only [List.foldl_cons, List.map_cons, ← (counts_erase_iff f G p).2 (.inl h.1)]
    exact ih _ hw.2 fun q hq => Finset.mem_erase.2 ⟨fun e => hw.1 (e ▸ hq), h.2 q hq⟩

theorem counts_foldl_erase_reported (f : P → X) (w : List P) (G : Finset P) :
    counts f (w.foldl Finset.erase G) = (w.foldl (fun s p =>
      (s.1.erase p, if p ∈ s.1 then decrement s.2 (f p) else s.2)) (G, counts f G)).2 := by
  induction w generalizing G with
  | nil => rfl
  | cons p w ih =>
    rw [List.foldl_cons, ih, List.foldl_cons]
    split_ifs with h
    · rw [(counts_erase_iff f G p).2 (.inl h)]
    · rw [Finset.erase_eq_of_notMem h]

theorem fut_counts_erase_iff (f : P → X) (G G' : Finset P) :
    Withdrawal.Ledgers.EntryLedger.Fut Finset.erase (counts f) Set.univ G G' ↔ G = G' := by
  refine ⟨fun h => ?_, fun h => h ▸ fun _ _ => rfl⟩
  have key {G G' : Finset P} (h : Withdrawal.Ledgers.EntryLedger.Fut Finset.erase (counts f) Set.univ G G') :
      G ⊆ G' := fun p hp => by
    have h0 : counts f G = counts f G' := h [] (by simp)
    have h1 : counts f (G.erase p) = counts f (G'.erase p) := h [p] (by simp)
    rw [← counts_erase_int_iff f, ← h1, ← h0]
    exact (counts_erase_int_iff f G p).2 hp
  exact (key h).antisymm (key fun w hw => (h w hw).symm)

theorem counts_both_not_sufficient :
    let D : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}
    let C : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
    counts Prod.fst D = counts Prod.fst C ∧ counts Prod.snd D = counts Prod.snd C ∧
      counts Prod.fst (D.erase (0, 0)) 0 = 0 ∧ counts Prod.fst (C.erase (0, 0)) 0 = 1 := by
  decide

end Cascade.Observation.Retention
