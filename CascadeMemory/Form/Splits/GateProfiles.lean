import Mathlib

/-!
# Binary gates as relations among the response profiles of one side of a cut

For a total criterion `Q : U → V → Bool`, the response profile of `u` is `Q u : V → Bool`.
* An AND split `Q u v = f u && g v` exists iff every profile is constantly `false` or one fixed `g` (`and_split_iff`).
* An OR split exists iff every profile is constantly `true` or one fixed `g` (`or_split_iff`).
* An XOR split exists iff every profile is one fixed `g` or its complement (`xor_split_iff`).
* A one-bit message suffices iff at most two profiles occur (`one_bit_iff`).

So a cut has none of the three splits iff more than two profiles occur, or exactly two occur, neither constant and not
complementary.
-/

namespace Cascade.Form.Splits.GateProfiles

variable {U V : Type*}

theorem and_split_iff (Q : U → V → Bool) :
    (∃ f : U → Bool, ∃ g : V → Bool, ∀ u v, Q u v = (f u && g v)) ↔
      ∃ g : V → Bool, ∀ u, Q u = (fun _ => false) ∨ Q u = g := by
  constructor
  · rintro ⟨f, g, h⟩
    refine ⟨g, fun u => ?_⟩
    cases hf : f u
    · left; funext v; simp [h, hf]
    · right; funext v; simp [h, hf]
  · rintro ⟨g, h⟩
    classical
    refine ⟨fun u => decide (Q u = g ∧ Q u ≠ fun _ => false), g, fun u v => ?_⟩
    rcases h u with h0 | h1
    · simp [h0]
    · by_cases hz : g = fun _ => false
      · subst hz; simp [h1]
      · simp [h1, hz]

theorem or_split_iff (Q : U → V → Bool) :
    (∃ f : U → Bool, ∃ g : V → Bool, ∀ u v, Q u v = (f u || g v)) ↔
      ∃ g : V → Bool, ∀ u, Q u = (fun _ => true) ∨ Q u = g := by
  constructor
  · rintro ⟨f, g, h⟩
    refine ⟨g, fun u => ?_⟩
    cases hf : f u
    · right; funext v; simp [h, hf]
    · left; funext v; simp [h, hf]
  · rintro ⟨g, h⟩
    classical
    refine ⟨fun u => decide (Q u = fun _ => true), g, fun u v => ?_⟩
    rcases h u with h0 | h1
    · simp [h0]
    · by_cases hz : g = fun _ => true
      · subst hz; simp [h1]
      · simp [h1, hz]

theorem xor_split_iff (Q : U → V → Bool) :
    (∃ f : U → Bool, ∃ g : V → Bool, ∀ u v, Q u v = xor (f u) (g v)) ↔
      ∃ g : V → Bool, ∀ u, Q u = g ∨ Q u = fun v => !g v := by
  constructor
  · rintro ⟨f, g, h⟩
    refine ⟨g, fun u => ?_⟩
    cases hf : f u
    · left; funext v; simp [h, hf]
    · right; funext v; simp [h, hf]
  · rintro ⟨g, h⟩
    classical
    refine ⟨fun u => decide (Q u ≠ g), g, fun u v => ?_⟩
    rcases h u with h0 | h1
    · simp [h0]
    · by_cases hg : (fun v => !g v) = g
      · have := congrFun hg v
        cases hv : g v <;> simp [hv] at this
      · have hne : Q u ≠ g := by rw [h1]; exact hg
        have hv : Q u v = !g v := by rw [h1]
        rw [hv]; simp [hne]

theorem one_bit_iff (Q : U → V → Bool) :
    (∃ f : U → Bool, ∃ φ : Bool → V → Bool, ∀ u v, Q u v = φ (f u) v) ↔
      ∃ g₀ g₁ : V → Bool, ∀ u, Q u = g₀ ∨ Q u = g₁ := by
  constructor
  · rintro ⟨f, φ, h⟩
    refine ⟨φ false, φ true, fun u => ?_⟩
    cases hf : f u
    · left; funext v; simp [h, hf]
    · right; funext v; simp [h, hf]
  · rintro ⟨g₀, g₁, h⟩
    classical
    refine ⟨fun u => decide (Q u = g₁), fun b => if b then g₁ else g₀, fun u v => ?_⟩
    by_cases h1 : Q u = g₁
    · simp [h1]
    · have h0 : Q u = g₀ := (h u).resolve_right h1
      have hd : decide (Q u = g₁) = false := by simp [h1]
      show Q u v = (if decide (Q u = g₁) then g₁ else g₀) v
      rw [hd, h0]
      simp

end Cascade.Form.Splits.GateProfiles
