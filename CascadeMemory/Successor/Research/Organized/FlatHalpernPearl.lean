import Mathlib

/-!
# Original, updated and modified Halpern–Pearl causation in a flat root-copy model

Card s6kn8mzg (B3-A08).  Supplied model (the card's bridge): finitely many individually intervenable
Boolean roots, each copying a fixed actual value `a j`; every configuration is admitted; the effect is a
Boolean formula `C` of the roots; the candidate cause is a singleton `X_i = a i`.  Under an intervention
setting `X_i := v` and a set `W` of other roots to `w`, every remaining root keeps its actual value
(`cfg`).  Since roots have no parents, resetting variables of `Z` to their actual values changes nothing,
so the three AC2 clauses take the forms below (Halpern 2015, §2.3: AC2(a), AC2(b), AC2(bᵘ), AC2(aᵐ)).
These definitions are this file's reading of the source in this model; they are not a general
structural-equation semantics.

`Pivotal`, `OnlyAt`, `CanMatterAt` are copied verbatim from `B3A08.Contribution` (lab/rr15-a08 6507490).

* `origHP_iff_canMatterAt`: original HP singleton causation ⇔ A08 `CanMatterAt` on the full cube.
* `modHP_iff_pivotal`: modified HP singleton causation ⇔ actual but-for (`Pivotal` at the actual
  configuration).
* `Idle.*`: for `C = x₁ ∨ (x₀ ∧ x₂)` at `(1,1,0)`, `x₀ = 1` is an original-HP cause, but neither an
  updated-HP nor a modified-HP cause.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace RR18.FlatHalpernPearl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Configuration after setting `X_i := v` and `W := w`; all other roots keep their actual values. -/
def cfg (a : ι → Bool) (i : ι) (v : Bool) (W : Finset ι) (w : ι → Bool) : ι → Bool :=
  fun j => if j = i then v else if j ∈ W then w j else a j

/-- Original HP (AC1, AC2(a), AC2(b)) for the singleton `X_i = a i`. -/
def OrigHP (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) : Prop :=
  C a = true ∧ ∃ W : Finset ι, i ∉ W ∧ ∃ w : ι → Bool, ∃ v : Bool,
    C (cfg a i v W w) = false ∧ C (cfg a i (a i) W w) = true

/-- Updated HP (AC1, AC2(a), AC2(bᵘ)): every sub-contingency `W' ⊆ W` keeps `C` at the actual `X_i`. -/
def UpdHP (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) : Prop :=
  C a = true ∧ ∃ W : Finset ι, i ∉ W ∧ ∃ w : ι → Bool, ∃ v : Bool,
    C (cfg a i v W w) = false ∧ ∀ W' ⊆ W, C (cfg a i (a i) W' w) = true

/-- Modified HP (AC1, AC2(aᵐ)): the contingency fixes `W` at its actual values. -/
def ModHP (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) : Prop :=
  C a = true ∧ ∃ W : Finset ι, i ∉ W ∧ ∃ v : Bool, C (cfg a i v W a) = false

/-! Verbatim copies from `B3A08.Contribution` (with `X := fun _ => Bool`). -/

def OnlyAt (i : ι) (x x' : ι → Bool) : Prop := ∀ j, j ≠ i → x j = x' j

def Pivotal (Γ C : Set (ι → Bool)) (i : ι) (x : ι → Bool) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ x' ∈ Γ, OnlyAt i x x' ∧ x' ∉ C

def CanMatterAt (Γ C : Set (ι → Bool)) (i : ι) (x : ι → Bool) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ w, w i = x i ∧ Pivotal Γ C i w

/-- The formula as a set of configurations. -/
def toSet (C : (ι → Bool) → Bool) : Set (ι → Bool) := {x | C x = true}

/-- **Original HP singleton causation is A08's `CanMatterAt` in the flat root-copy model.** -/
theorem origHP_iff_canMatterAt (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) :
    OrigHP C a i ↔ CanMatterAt Set.univ (toSet C) i a := by
  constructor
  · rintro ⟨ha, W, hiW, w, v, hfail, hhold⟩
    refine ⟨trivial, ha, cfg a i (a i) W w, by simp [cfg], trivial, hhold, cfg a i v W w, trivial,
      ?_, by simp [toSet, hfail]⟩
    intro j hj
    simp [cfg, hj]
  · rintro ⟨-, ha, w, hwi, -, hw, x', -, hx', hx'C⟩
    refine ⟨ha, Finset.univ.erase i, by simp, w, x' i, ?_, ?_⟩
    · have e : cfg a i (x' i) (Finset.univ.erase i) w = x' := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [cfg]
        · simp [cfg, hj, hx' j hj]
      rw [e]; simpa [toSet] using hx'C
    · have e : cfg a i (a i) (Finset.univ.erase i) w = w := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [cfg, hwi]
        · simp [cfg, hj]
      rw [e]; exact hw

/-- **Modified HP singleton causation is actual but-for** in the flat root-copy model. -/
theorem modHP_iff_pivotal (C : (ι → Bool) → Bool) (a : ι → Bool) (i : ι) :
    ModHP C a i ↔ Pivotal Set.univ (toSet C) i a := by
  have e : ∀ v W, cfg a i v W a = Function.update a i v := by
    intro v W; funext j
    by_cases hj : j = i
    · subst hj; simp [cfg]
    · simp [cfg, hj, Function.update_of_ne hj]
  constructor
  · rintro ⟨ha, W, -, v, hv⟩
    refine ⟨trivial, ha, Function.update a i v, trivial, fun j hj => ?_, ?_⟩
    · simp [Function.update_of_ne hj]
    · rw [e] at hv; simp [toSet, hv]
  · rintro ⟨-, ha, x', -, hx', hx'C⟩
    refine ⟨ha, ∅, by simp, x' i, ?_⟩
    have : Function.update a i (x' i) = x' := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, hx' j hj]
    rw [e, this]; simpa [toSet] using hx'C

namespace Idle

/-- `C = x₁ ∨ (x₀ ∧ x₂)`. -/
def C (x : Fin 3 → Bool) : Bool := x 1 || (x 0 && x 2)

def act : Fin 3 → Bool := ![true, true, false]

/-- **Original HP accepts `x₀ = 1`.** -/
theorem orig : OrigHP C act 0 := by
  refine ⟨rfl, {1, 2}, by decide, ![false, false, true], false, by decide, by decide⟩

/-- **Updated HP rejects it.** -/
theorem not_upd : ¬ UpdHP C act 0 := by
  rintro ⟨-, W, hiW, w, v, hfail, hall⟩
  have hhold := hall W (subset_refl _)
  -- the failing and holding configurations force 1 ∈ W, w 1 = false, 2 ∈ W, w 2 = true
  have h1 : 1 ∈ W ∧ w 1 = false := by
    by_contra hn
    have : cfg act 0 v W w 1 = true := by
      by_cases h : (1 : Fin 3) ∈ W
      · have : w 1 = true := by
          by_contra hw; exact hn ⟨h, by simpa using hw⟩
        simp [cfg, h, this]
      · simp [cfg, h, act]
    simp [C, this] at hfail
  have h2 : 2 ∈ W ∧ w 2 = true := by
    by_contra hn
    have : cfg act 0 (act 0) W w 2 = false := by
      by_cases h : (2 : Fin 3) ∈ W
      · have : w 2 = false := by
          by_contra hw; exact hn ⟨h, by simpa using hw⟩
        simp [cfg, h, this]
      · simp [cfg, h, act]
    have h1' : cfg act 0 (act 0) W w 1 = false := by simp [cfg, h1.1, h1.2]
    simp [C, this, h1'] at hhold
  have hsub : ({1} : Finset (Fin 3)) ⊆ W := by simpa using h1.1
  have := hall {1} hsub
  have e1 : cfg act 0 (act 0) {1} w 1 = false := by simp [cfg, h1.2]
  have e2 : cfg act 0 (act 0) {1} w 2 = false := by simp [cfg, act]
  simp [C, e1, e2] at this

/-- **Modified HP rejects it**: `x₀` is not actually but-for. -/
theorem not_mod : ¬ ModHP C act 0 := by
  rw [modHP_iff_pivotal]
  rintro ⟨-, -, x', -, hx', hx'C⟩
  apply hx'C
  have h1 : x' 1 = true := (hx' 1 (by decide)).symm
  simp [toSet, C, h1]

end Idle

end RR18.FlatHalpernPearl
