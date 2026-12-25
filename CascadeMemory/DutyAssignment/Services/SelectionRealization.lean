import CascadeMemory.DutyAssignment.Services.Selection

/-!
# Division by selection: which compliant sets occur

* `realize`: the converse of `compliant_selection`: every hull-closed covering selection
  `S ⊆ Γ ∩ W` is exactly the compliant set of an adequate division (`canon u S`).
* `exactly_full_not_both_sound`, `noLaw_not_both_sound`: no window-local and sound division of `Exactly` keeps both
  alternatives, on the full windows or with a leader bit for each pump and no law that the bits agree.  Neither uses
  covering.
* `exactly_asym_compliant_eq`: under the windows `asym` every adequate division has the same
  compliant set as `primaryA`.
* `fallback_keeps_both`: with no leader bit and no law on `Γ`, a window-local adequate division of `Exactly` keeps both
  alternatives when B's window holds A's output `dA`.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Selection.Realization

open Form.Splits.LocalHull Selection

section General

open Division

variable {ι J Cir : Type} {X : ι → Type} (u : J → Set ι)

theorem realize {Γ W S : Set (∀ i, X i)} {circ : (∀ i, X i) → Cir} {Owed : Set Cir}
    (hS : HullClosed u Γ S) (hW : S ⊆ W) (hcov : ∀ c ∈ Owed, ∃ s ∈ S, circ s = c) :
    Adequate u Γ W circ Owed (canon u S) ∧ Γ ∩ ⋂ j, canon u S j = S := by
  have heq : Γ ∩ ⋂ j, canon u S j = S := by
    rw [iInter_canon]
    exact Set.Subset.antisymm hS.2 (fun s hs => ⟨hS.1 hs, subset_hull u S hs⟩)
  refine ⟨⟨windowLocal_canon u S, ?_, ?_⟩, heq⟩
  · intro x hx; rw [heq] at hx; exact hW hx
  · intro c hc
    obtain ⟨s, hs, rfl⟩ := hcov c hc
    exact ⟨s, by rw [heq]; exact hs, rfl⟩

end General

end Cascade.DutyAssignment.Services.Selection.Realization
namespace Cascade.DutyAssignment.Services.Selection.Examples.Pumps
open Cascade.Form.Splits.LocalHull Cascade.DutyAssignment.Services.Selection

open Division (WindowLocal Sound)
open TwoPumps

theorem exactly_full_not_both_sound :
    ¬ ∃ D : TwoPumps.Pump → Set TwoPumps.Hist, WindowLocal TwoPumps.full D ∧ Sound TwoPumps.Γ TwoPumps.Exactly D ∧
      (∃ x ∈ TwoPumps.Γ ∩ ⋂ j, D j, x .rA = true ∧ x .rB = true ∧ x .dA = true) ∧
      (∃ y ∈ TwoPumps.Γ ∩ ⋂ j, D j, y .rA = true ∧ y .rB = true ∧ y .dB = true) := by
  rintro ⟨D, hL, hS, ⟨x, hx, hxa, hxb, hxd⟩, ⟨y, hy, hya, hyb, hyd⟩⟩
  obtain rfl := TwoPumps.pin_ex_11A x (hS hx) hxa hxb hxd
  obtain rfl := TwoPumps.pin_ex_11B y (hS hy) hya hyb hyd
  exact TwoPumps.atLeast_full_not_both ⟨D, hL, sound_mono TwoPumps.exactly_subset_atLeast hS, hx.2, hy.2⟩

theorem exactly_asym_compliant_eq (D : TwoPumps.Pump → Set TwoPumps.Hist)
    (hD : Adequate TwoPumps.asym TwoPumps.Γ TwoPumps.Exactly TwoPumps.circ TwoPumps.Owed D) :
    TwoPumps.Γ ∩ ⋂ j, D j = TwoPumps.Γ ∩ ⋂ j, TwoPumps.primaryA j := by
  have hF := TwoPumps.exactly_asym_forced D hD
  obtain ⟨hL, hS, hC⟩ := hD
  ext x; constructor
  · intro hx
    have hW := hS hx
    have h1 := hF.1 x hx
    have h2 := hF.2 x hx
    have hΓ := hx.1
    refine ⟨hΓ, Set.mem_iInter.2 fun j => ?_⟩
    clear hx
    revert hW h1 h2 hΓ
    cases j <;> hist_cases x <;> simp [TwoPumps.Γ, TwoPumps.Exactly, TwoPumps.primaryA]
  · intro hx
    have hΓ := hx.1
    have hA := Set.mem_iInter.1 hx.2 .A
    have hB := Set.mem_iInter.1 hx.2 .B
    obtain ⟨c10, hc10, e10⟩ := hC (true, false) (by simp [TwoPumps.Owed])
    obtain rfl := TwoPumps.pin_ex_10 c10 hc10.1 (hS hc10) e10
    obtain ⟨c01, hc01, e01⟩ := hC (false, true) (by simp [TwoPumps.Owed])
    obtain rfl := TwoPumps.pin_ex_01 c01 hc01.1 (hS hc01) e01
    obtain ⟨c11, hc11, e11⟩ := hC (true, true) (by simp [TwoPumps.Owed])
    simp only [TwoPumps.circ, Prod.mk.injEq] at e11
    obtain rfl := TwoPumps.pin_ex_11A c11 (hS hc11) e11.1 e11.2 (hF.1 c11 hc11 e11.1)
    clear hx
    revert hΓ hA hB
    hist_cases x <;> intro hΓ hA hB <;> simp [TwoPumps.Γ, TwoPumps.primaryA] at hΓ hA hB <;>
      first | exact hc10 | exact hc01 | exact hc11

/-! ### B reads A's output -/

/-- A reads both readiness bits and its own delivery; B reads its readiness, A's delivery
and its own delivery. -/
def seq : TwoPumps.Pump → Set TwoPumps.Coord
  | .A => {.rA, .rB, .dA}
  | .B => {.rB, .dA, .dB}

/-- A must deliver when ready alone and is otherwise free; B covers exactly when A does not. -/
def fallback : TwoPumps.Pump → Set TwoPumps.Hist
  | .A => {x | (x .rA && !x .rB) = true → x .dA = true}
  | .B => {x | x .dB = (x .rB && !x .dA)}

theorem windowLocal_fallback : WindowLocal seq fallback := by
  intro j x y h; cases j
  · simp only [fallback, Set.mem_setOf_eq, h .rA (by simp [seq]), h .rB (by simp [seq]),
      h .dA (by simp [seq])]
  · simp only [fallback, Set.mem_setOf_eq, h .rB (by simp [seq]), h .dA (by simp [seq]),
      h .dB (by simp [seq])]

theorem adequate_fallback : Adequate seq TwoPumps.Γ TwoPumps.Exactly TwoPumps.circ TwoPumps.Owed fallback := by
  refine ⟨windowLocal_fallback, ?_, ?_⟩
  · rintro x ⟨hΓ, hD⟩
    have hA := Set.mem_iInter.1 hD .A; have hB := Set.mem_iInter.1 hD .B
    clear hD; revert hΓ hA hB; hist_cases x <;> simp [TwoPumps.Γ, TwoPumps.Exactly, fallback]
  · rintro ⟨a, b⟩ hc; cases a <;> cases b
    · simp [TwoPumps.Owed] at hc
    · exact ⟨TwoPumps.mk false true false true,
        ⟨by simp [TwoPumps.Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [fallback]⟩, rfl⟩
    · exact ⟨TwoPumps.mk true false true false,
        ⟨by simp [TwoPumps.Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [fallback]⟩, rfl⟩
    · exact ⟨TwoPumps.mk true true true false,
        ⟨by simp [TwoPumps.Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [fallback]⟩, rfl⟩

theorem fallback_keeps_both :
    ∃ D : TwoPumps.Pump → Set TwoPumps.Hist, Adequate seq TwoPumps.Γ TwoPumps.Exactly TwoPumps.circ TwoPumps.Owed D ∧
      TwoPumps.mk true true true false ∈ TwoPumps.Γ ∩ ⋂ j, D j ∧
      TwoPumps.mk true true false true ∈ TwoPumps.Γ ∩ ⋂ j, D j :=
  ⟨fallback, adequate_fallback,
    ⟨by simp [TwoPumps.Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [fallback]⟩,
    ⟨by simp [TwoPumps.Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [fallback]⟩⟩

end Cascade.DutyAssignment.Services.Selection.Examples.Pumps

namespace Cascade.DutyAssignment.Services.Selection.Examples.SharedLaw
open Cascade.Form.Splits.LocalHull Cascade.DutyAssignment.Services.Selection

open Division (WindowLocal Sound)
open SharedChoice
open TwoPumps (Pump)

theorem noLaw_not_both_sound :
    ¬ ∃ D : TwoPumps.Pump → Set SharedChoice.Hist,
      WindowLocal SharedChoice.win D ∧ Sound SharedChoice.Γ0 SharedChoice.Exactly D ∧
      (∃ x ∈ SharedChoice.Γ0 ∩ ⋂ j, D j, x .rA = true ∧ x .rB = true ∧ x .dA = true) ∧
      (∃ y ∈ SharedChoice.Γ0 ∩ ⋂ j, D j, y .rA = true ∧ y .rB = true ∧ y .dB = true) := by
  rintro ⟨D, hL, hS, ⟨x, hx, hxa, hxb, hxd⟩, ⟨y, hy, hya, hyb, hyd⟩⟩
  have ex := SharedChoice.pin_11A x (hS hx) hxa hxb hxd
  have ey := SharedChoice.pin_11B y (hS hy) hya hyb hyd
  have hx2 := hx.2; have hy2 := hy.2
  rw [ex] at hx2; rw [ey] at hy2
  have hz : SharedChoice.mk true true true true (x .kA) (y .kB) ∈ ⋂ j, D j :=
      mem_iInter_of_agree SharedChoice.win hL fun j => by
    cases j
    · exact ⟨_, hx2, by intro i hi; cases i <;> simp [SharedChoice.win] at hi ⊢⟩
    · exact ⟨_, hy2, by intro i hi; cases i <;> simp [SharedChoice.win] at hi ⊢⟩
  have := hS ⟨by simp [SharedChoice.Γ0], hz⟩
  simp [SharedChoice.Exactly] at this

end Cascade.DutyAssignment.Services.Selection.Examples.SharedLaw

#print axioms Cascade.DutyAssignment.Services.Selection.Realization.realize
#print axioms Cascade.DutyAssignment.Services.Selection.Examples.Pumps.exactly_full_not_both_sound
#print axioms Cascade.DutyAssignment.Services.Selection.Examples.Pumps.exactly_asym_compliant_eq
#print axioms Cascade.DutyAssignment.Services.Selection.Examples.Pumps.fallback_keeps_both
#print axioms Cascade.DutyAssignment.Services.Selection.Examples.SharedLaw.noLaw_not_both_sound
