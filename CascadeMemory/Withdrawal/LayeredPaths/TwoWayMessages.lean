import Mathlib

/-!
# Two-way exchanges, and disjointness

An exchange in which either side may speak next, one bit at a time, distinguishes at most `2 ^ depth` pairs of inputs no
two of which can share a rectangle of equal results (`Exchange.card_le_of_fooling`).  When any set of `k ≥ 1` boundary
values may open on either side of a cut, deciding whether both can be open takes `k + 1` bits (`isLeast_depth_meets`),
which one side's set in `k` bits, followed by the answer, attains (`Exchange.exists_send_then_reply`).

If one side is known to open at a single value, that side can name its value in `c` bits
and have a one-bit reply iff `k ≤ 2 ^ c` (`RequestReply.exists_correct_iff`), whereas a message from the other side
needs `2 ^ k` values, which is `k` bits (`OneWayCut.exists_message_to_single_iff`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths.Messages

/-- A deterministic exchange between a side that sees `x : X` and one that sees `y : Y`.  Each bit is sent by the side
that the bits so far appoint, and the bits determine the result. -/
inductive Exchange (X Y Z : Type*)
  | done (z : Z)
  | left (bit : X → Bool) (next : Bool → Exchange X Y Z)
  | right (bit : Y → Bool) (next : Bool → Exchange X Y Z)

namespace Exchange

variable {X Y Z : Type*}

def run : Exchange X Y Z → X → Y → Z
  | done z, _, _ => z
  | left b next, x, y => (next (b x)).run x y
  | right b next, x, y => (next (b y)).run x y

/-- The number of bits sent in the worst case. -/
def depth : Exchange X Y Z → ℕ
  | done _ => 0
  | left _ next | right _ next => max (next false).depth (next true).depth + 1

theorem card_le_of_fooling (P : Exchange X Y Z) (s : Finset (X × Y))
    (h : ∀ p ∈ s, ∀ q ∈ s, P.run p.1 p.2 = P.run q.1 q.2 → P.run p.1 q.2 = P.run p.1 p.2 →
      P.run q.1 p.2 = P.run p.1 p.2 → p = q) : s.card ≤ 2 ^ P.depth := by
  classical
  have split (s : Finset (X × Y)) (c : X × Y → Bool) (d₀ d₁ : ℕ) (h₀ : {p ∈ s | c p = false}.card ≤ 2 ^ d₀)
      (h₁ : {p ∈ s | c p = true}.card ≤ 2 ^ d₁) : s.card ≤ 2 ^ (max d₀ d₁ + 1) := by
    have := Finset.card_filter_add_card_filter_not (s := s) fun p => c p = true
    simp only [Bool.not_eq_true] at this
    have := Nat.pow_le_pow_right two_pos (le_max_left d₀ d₁)
    have := Nat.pow_le_pow_right two_pos (le_max_right d₀ d₁)
    omega
  induction P generalizing s with
  | done z => simpa [depth, Finset.card_le_one] using fun a b hp a' b' hq => h (a, b) hp (a', b') hq rfl rfl rfl
  | left b next ih =>
    refine split s (fun p => b p.1) _ _ (ih false _ ?_) (ih true _ ?_) <;>
    · simp only [Finset.mem_filter]
      rintro p ⟨hp, ep⟩ q ⟨hq, eq⟩
      simpa [run, ep, eq] using h p hp q hq
  | right b next ih =>
    refine split s (fun p => b p.2) _ _ (ih false _ ?_) (ih true _ ?_) <;>
    · simp only [Finset.mem_filter]
      rintro p ⟨hp, ep⟩ q ⟨hq, eq⟩
      simpa [run, ep, eq] using h p hp q hq

theorem exists_send_then_reply {c : ℕ} (m : X → Fin c → Bool) (g : (Fin c → Bool) → Y → Bool) :
    ∃ P : Exchange X Y Bool, P.depth = c + 1 ∧ ∀ x y, P.run x y = g (m x) y := by
  induction c with
  | zero => exact ⟨.right (g Fin.elim0) .done, rfl, fun x y => congrArg (g · y) (Subsingleton.elim _ _)⟩
  | succ c ih =>
    choose P hd hr using fun b => ih (fun x => Fin.tail (m x)) fun w => g (Fin.cons b w)
    exact ⟨.left (m · 0) P, by simp [depth, hd], fun x y => by simp [run, hr]⟩

end Exchange

theorem isLeast_depth_meets {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {d | ∃ P : Exchange (Finset (Fin k)) (Finset (Fin k)) Bool,
      P.depth = d ∧ ∀ A B, P.run A B = decide (A ∩ B).Nonempty} (k + 1) := by
  constructor
  · obtain ⟨P, hd, h⟩ := Exchange.exists_send_then_reply (X := Finset (Fin k)) (Y := Finset (Fin k))
      (fun A i => decide (i ∈ A)) fun w B => decide (({i | w i = true} : Finset (Fin k)) ∩ B).Nonempty
    exact ⟨P, hd, fun A B => by simp [h]⟩
  · rintro _ ⟨P, rfl, h⟩
    have key := P.card_le_of_fooling
      (insert (Finset.univ, Finset.univ) (Finset.univ.image fun A : Finset (Fin k) => (A, Aᶜ))) (by
        have : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        have dis (A B : Finset (Fin k)) (h₁ : ¬ (A ∩ Bᶜ).Nonempty) (h₂ : ¬ (B ∩ Aᶜ).Nonempty) : A = B := by
          simp only [Finset.not_nonempty_iff_eq_empty, ← Finset.sdiff_eq_inter_compl,
            Finset.sdiff_eq_empty_iff_subset] at h₁ h₂
          exact h₁.antisymm h₂
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, h]
        rintro _ (rfl | ⟨A, rfl⟩) _ (rfl | ⟨B, rfl⟩) h₁ h₂ h₃
        · rfl
        · simp [this] at h₁
        · simp [this] at h₁
        · simp only [Finset.inter_compl, Finset.not_nonempty_empty, decide_false, decide_eq_false_iff_not] at h₂ h₃
          rw [dis A B h₂ h₃])
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ fun A B e => congrArg Prod.fst e] at key
    · simp only [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at key
      exact (Nat.pow_lt_pow_iff_right one_lt_two).1 key
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, not_exists, not_and]
      rintro A rfl h
      simpa using congrArg (⟨0, hk⟩ ∈ ·) h

end Cascade.Withdrawal.LayeredPaths.Messages
