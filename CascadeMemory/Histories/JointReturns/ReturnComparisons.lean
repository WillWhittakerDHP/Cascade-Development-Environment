import CascadeMemory.Histories.JointReturns.BlockReturns

/-!
# A possible joint return is decided by comparing states within each part

For two fixed words that agree on their shared letters, a possible joint return depends on the local state
sequences only through which positions of one part have equal states (`exists_rule_of_comparisons`).  For words of
lengths `m` and `n` these are `m (m + 1) / 2 + n (n + 1) / 2` comparisons (`card_comparisons`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.BlockReturns

open UnavoidableCuts (PossibleReturn)

/-- The pairs `(j, i)` of positions with `i < j ≤ n`. -/
def comparisons (n : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range (n + 1)).sigma Finset.range

theorem card_comparisons (n : ℕ) : (comparisons n).card = n * (n + 1) / 2 := by
  simp [comparisons, Finset.sum_range_id, Nat.mul_comm]

theorem exists_rule_of_comparisons {L : Type} (A B : L → Prop) [DecidablePred A] [DecidablePred B] {u v : List L}
    (hu : ∀ a ∈ u, A a) (hv : ∀ b ∈ v, B b)
    (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) :
    ∃ rule : (comparisons u.length → Prop) → (comparisons v.length → Prop) → Prop,
      ∀ {X Y : Type} (sA : ℕ → X) (sB : ℕ → Y), PossibleReturn A B u v sA sB ↔
        rule (fun p => sA p.1.2 = sA p.1.1) (fun p => sB p.1.2 = sB p.1.1) := by
  have mem : ∀ {n i j}, i < j → j ≤ n → (⟨j, i⟩ : Σ _ : ℕ, ℕ) ∈ comparisons n := fun h h' => by
    simp [comparisons, h]; omega
  have lt : ∀ {n} (p : comparisons n), p.1.2 < p.1.1 ∧ p.1.1 ≤ n := fun p => by
    have := p.2; simp [comparisons] at this; omega
  refine ⟨fun e f => (∃ p, e p ∧ block A B u p.1.2 = block A B u p.1.1) ∨
    (∃ p, f p ∧ block A B v p.1.2 = block A B v p.1.1) ∨
    ∃ p q, e p ∧ f q ∧ block A B u p.1.2 = block A B v q.1.2 ∧ block A B u p.1.1 = block A B v q.1.1,
    fun sA sB => (joint_return_iff_blocks A B hu hv hj sA sB).trans (or_congr ?_ (or_congr ?_ ?_))⟩
  · exact ⟨fun ⟨_, _, h, h', e, b⟩ => ⟨⟨_, mem h h'⟩, e, b⟩, fun ⟨p, e, b⟩ => ⟨_, _, (lt p).1, (lt p).2, e, b⟩⟩
  · exact ⟨fun ⟨_, _, h, h', e, b⟩ => ⟨⟨_, mem h h'⟩, e, b⟩, fun ⟨p, e, b⟩ => ⟨_, _, (lt p).1, (lt p).2, e, b⟩⟩
  · exact ⟨fun ⟨_, _, _, _, h, h', k, k', e, f, b, b'⟩ => ⟨⟨_, mem h h'⟩, ⟨_, mem k k'⟩, e, f, b, b'⟩,
      fun ⟨p, q, e, f, b, b'⟩ => ⟨_, _, _, _, (lt p).1, (lt p).2, (lt q).1, (lt q).2, e, f, b, b'⟩⟩

end Cascade.Histories.JointReturns.BlockReturns
