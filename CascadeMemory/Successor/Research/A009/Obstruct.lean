import Research.A009.Settle

/-!
# A009 — obstructions that survive every available continuation; recognizing what an outcome shows

(Copied from workspace `a009-settle-c`, file `A009/Obstruct.lean`, for commission B011; only the
import path changed.)

`Inseparable t A Δ`: every accessible test is constant on `Δ`. If such a nonempty `Δ` inside the live
family has no common acceptable response, no strategy using tests from `A`, of any length, settles.
This is a certificate that the line of inquiry is at its limit *relative to the access `A`*; it says
which supply would remove it (a test separating `Δ`'s members with disjoint acceptable sets).

Recognition: uncertainty about how a test behaves is uncertainty about an enlarged situation
`X × E`. A test can be reliable in each possible behaviour (each `e` alone settleable) while its
outcome does not establish anything (jointly unsettleable); a calibration test restores it.
-/

namespace A009.Settle

open Inquiry.Resolution

variable {X Y ι O : Type}

/-- Every test in `A` takes one value on `Δ`. -/
def Inseparable (t : ι → X → O) (A : Set ι) (Δ : Set X) : Prop :=
  ∀ i ∈ A, ∀ x ∈ Δ, ∀ x' ∈ Δ, t i x = t i x'

theorem warrant_of_settles_inseparable (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) :
    ∀ (σ : Strat ι O Y) (n : ℕ) {Γ Δ : Set X}, σ.Within A n → settles R t σ Γ →
      Δ ⊆ Γ → Δ.Nonempty → Inseparable t A Δ → Δ ∈ mentionSome R
  | .stop y, _, _, _, _, hs, hΔ, _, _ => ⟨y, fun x hx => hs x (hΔ hx)⟩
  | .ask _ _, 0, _, _, hw, _, _, _, _ => hw.elim
  | .ask i k, n + 1, Γ, Δ, hw, hs, hΔ, ⟨d, hd⟩, hsep => by
      refine warrant_of_settles_inseparable R t A (k (t i d)) n (hw.2 _) (hs (t i d)) ?_ ⟨d, hd⟩ hsep
      intro x hx
      exact (⟨hΔ hx, hsep i hw.1 x hx d hd⟩ : x ∈ Γ ∧ t i x = t i d)

/-- **Obstruction certificate.** A nonempty part of the live family that no accessible test can
split, and that has no common acceptable response, blocks settlement at every allowance. -/
theorem not_settleable_of_obstruction (R : X → Y → Prop) (t : ι → X → O) (A : Set ι)
    {Γ Δ : Set X} (hΔ : Δ ⊆ Γ) (hne : Δ.Nonempty) (hsep : Inseparable t A Δ)
    (hno : Δ ∉ mentionSome R) (n : ℕ) : ¬ Settleable R t A n Γ := by
  rintro ⟨σ, hw, hs⟩
  exact hno (warrant_of_settles_inseparable R t A σ n hw hs hΔ hne hsep)

/-! ## Reliability versus recognition: an uncalibrated test -/

namespace Uncalibrated

/-- Situation: the true state `x`, and how the instrument behaves `e` (`false`: reports `x`,
`true`: reports `¬x`). The question asks for `x` only. Test `0` is the instrument; test `1`,
calibration against a known reference, reports `e`. -/
def R (s : Bool × Bool) (y : Bool) : Prop := y = s.1
def t (i : Fin 2) (s : Bool × Bool) : Bool := if i = 0 then xor s.1 s.2 else s.2

/-- With the behaviour known (either one), the instrument alone settles the question. -/
theorem each_behaviour_settles (e : Bool) :
    Settleable R t {0} 1 {s : Bool × Bool | s.2 = e} := by
  refine ⟨.ask 0 (fun o => .stop (xor o e)), ⟨rfl, fun _ => trivial⟩, ?_⟩
  intro o s hs
  obtain ⟨hs2, hso⟩ := hs
  simp only [Set.mem_ofPred_eq] at hs2
  subst hs2 hso
  simp [R, t]

/-- Behaviour unknown: no use of the instrument, however often, establishes `x`. -/
theorem instrument_alone_never (n : ℕ) :
    ¬ Settleable R t {0} n (Set.univ : Set (Bool × Bool)) := by
  refine not_settleable_of_obstruction R t {0} (Δ := {(false, false), (true, true)})
    (Set.subset_univ _) ⟨(false, false), by simp⟩ ?_ ?_ n
  · intro i hi x hx x' hx'
    simp only [Set.mem_singleton_iff] at hi
    subst hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> rfl
  · rintro ⟨y, hy⟩
    have a := hy (false, false) (by simp)
    have b := hy (true, true) (by simp)
    simp [R] at a b
    rw [a] at b
    exact Bool.false_ne_true b

/-- Calibration supplies recognition: with the reference test, two readings settle. -/
theorem calibrated_settles : Settleable R t Set.univ 2 (Set.univ : Set (Bool × Bool)) := by
  refine ⟨.ask 1 (fun e => .ask 0 (fun o => .stop (xor o e))),
    ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ?_⟩
  intro e o s hs
  obtain ⟨⟨-, he⟩, ho⟩ := hs
  subst he ho
  simp [R, t]

end Uncalibrated

end A009.Settle
