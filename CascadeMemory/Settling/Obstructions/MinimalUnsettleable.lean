import CascadeMemory.Settling.Obstructions.AccessWitnessBound
import CascadeMemory.Settling.Obstructions.Characterization

/-!
# Minimal unsettleable families

With some response available and an allowance of at least the number of accessible tests, which are finitely many, the
minimal families not settleable within the allowance are the minimal A-obstructions (`minimal_not_settleable_iff`), so a
demand witnessed by `k` cases bounds their size by `k` (`AccessWitness.minimal_aObstruction_iff`).

With a smaller allowance this bound fails.  With the identity as demand, which is witnessed by pairs, minimal families
not settleable within one reading can have every positive even size: for every `m ≥ 1` the pairs `(i, b)` with `i < m`
form one, when test `i` blanks out the cases with first coordinate `i` and the tests below `m` are accessible
(`Examples.BlankedPairs.minimal_G`, `Examples.BlankedPairs.encard_G`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

open AccessWitness

theorem minimal_not_settleable_iff {X Y ι O : Type} [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {A : Finset ι}
    {n : ℕ}
    (hn : A.card ≤ n) (Δ : Set X) :
    Minimal (fun S => ¬ Settleable R t ↑A n S) Δ ↔ Minimal (IsAObstruction R t ↑A) Δ := by
  have h (Γ : Set X) : ¬ Settleable R t ↑A n Γ ↔ ∃ S ⊆ Γ, IsAObstruction R t ↑A S := by
    rw [settleable_iff_of_card_le hn]; simp [IsAObstruction]
  constructor
  · rintro ⟨hΔ, hm⟩
    obtain ⟨S, hS, ho⟩ := (h Δ).1 hΔ
    obtain rfl : S = Δ := hS.antisymm (hm ((h S).2 ⟨S, subset_rfl, ho⟩) hS)
    exact ⟨ho, fun T hT => hm ((h T).2 ⟨T, subset_rfl, hT⟩)⟩
  · rintro ⟨hΔ, hm⟩
    refine ⟨(h Δ).2 ⟨Δ, subset_rfl, hΔ⟩, fun T hT hle => ?_⟩
    obtain ⟨S, hS, ho⟩ := (h T).1 hT
    exact (hm ho (hS.trans hle)).trans hS

end Cascade.Settling.Obstructions

namespace Cascade.Settling.Obstructions.Examples.BlankedPairs

open Settling

/-- Test `i` reads the case, except that it shows nothing on the cases with first coordinate `i`. -/
def t (i : ℕ) (x : ℕ × Bool) : Option (ℕ × Bool) := if x.1 = i then none else some x

/-- The cases with first coordinate below `m`. -/
def G (m : ℕ) : Set (ℕ × Bool) := {x | x.1 < m}

theorem encard_G (m : ℕ) : (G m).encard = 2 * m := by
  have : G m = ↑(Finset.range m ×ˢ (Finset.univ : Finset Bool)) := by ext; simp [G]
  rw [this, Set.encard_coe_eq_coe_finsetCard]; simp [mul_comm]

theorem minimal_G {m : ℕ} (hm : 1 ≤ m) :
    Minimal (fun S => ¬ Settleable (· = ·) t (Set.Iio m) 1 S) (G m) := by
  refine ⟨fun h => ?_, fun S hS hSG x hx => ?_⟩
  · rcases (Settling.settleable_succ_iff ..).1 h with ⟨y, hy⟩ | ⟨i, hi, h⟩
    · exact Bool.false_ne_true (congrArg Prod.snd ((hy (0, false) hm).trans (hy (0, true) hm).symm))
    · obtain ⟨y, hy⟩ := (Settling.settleable_zero_iff ..).1 (h none)
      have := (hy (i, false) ⟨hi, by simp [t]⟩).trans (hy (i, true) ⟨hi, by simp [t]⟩).symm
      simp at this
  · by_contra hxS
    refine hS ((Settling.settleable_succ_iff ..).2 (.inr ⟨x.1, hx, fun o => (Settling.settleable_zero_iff ..).2 ?_⟩))
    cases o with
    | none =>
      refine ⟨(x.1, !x.2), fun z ⟨hz, hzo⟩ => ?_⟩
      have h1 : z.1 = x.1 := by by_contra e; simp [t, e] at hzo
      have h2 : z.2 ≠ x.2 := fun e => hxS (by rwa [← Prod.ext h1 e])
      exact Prod.ext h1 (by revert h2; cases z.2 <;> cases x.2 <;> simp)
    | some y => exact ⟨y, fun z ⟨_, hzo⟩ => by unfold t at hzo; split_ifs at hzo; simpa using hzo⟩

end Cascade.Settling.Obstructions.Examples.BlankedPairs
