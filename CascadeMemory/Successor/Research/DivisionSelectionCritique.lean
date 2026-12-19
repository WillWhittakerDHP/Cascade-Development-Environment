import Research.DivisionSelection

/-!
# Critique of frrc6eg7 (B057 critic-1): division by selection

* `realize`: the converse of `compliant_selection` — every hull-closed covering selection
  `S ⊆ Γ ∩ W` is exactly the compliant set of an adequate division (`canon u S`).
* `exactly_full_not_both_sound`, `noLaw_not_both_sound`: the "no keeping both" results with
  only window-locality and soundness (no covering), as the card's prose states them.
* `exactly_asym_compliant_eq`: under asym windows every adequate division has the same
  compliant set as `primaryA` (the forced priority, at the level of compliant sets).
* `Seq`: a rival to "shared choice needs a law, a bearer or a merged coordinate". With no
  leader bit and no law on `Γ`, a window-local adequate division of Exactly keeps both
  alternatives when B's window holds A's output `dA` (B covers whatever A does).
-/

set_option autoImplicit false

namespace B057.DivisionSelectionCritique

open RR18.LocalHull B057.DivisionSelection

section General

open B055.DutyDivision

variable {ι J Cir : Type} {X : ι → Type} (u : J → Set ι)

/-- Converse of `compliant_selection`: a hull-closed selection covering `Owed` inside `W`
is the compliant set of an adequate division. -/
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

namespace Pumps

open B055.DutyDivision (WindowLocal Sound)
open TwoPumps

/-- `exactly_full_not_both` needs only window-locality and soundness. -/
theorem exactly_full_not_both_sound :
    ¬ ∃ D : Pump → Set Hist, WindowLocal full D ∧ Sound Γ Exactly D ∧
      (∃ x ∈ Γ ∩ ⋂ j, D j, x .rA = true ∧ x .rB = true ∧ x .dA = true) ∧
      (∃ y ∈ Γ ∩ ⋂ j, D j, y .rA = true ∧ y .rB = true ∧ y .dB = true) := by
  rintro ⟨D, hL, hS, ⟨x, hx, hxa, hxb, hxd⟩, ⟨y, hy, hya, hyb, hyd⟩⟩
  obtain rfl := pin_ex_11A x (hS hx) hxa hxb hxd
  obtain rfl := pin_ex_11B y (hS hy) hya hyb hyd
  have hz : mk true true true true ∈ ⋂ j, D j := mem_iInter_of_agree full hL fun j => by
    cases j
    · exact ⟨_, hx.2, by agree_tac⟩
    · exact ⟨_, hy.2, by agree_tac⟩
  have := hS ⟨by simp [Γ], hz⟩
  simp [Exactly] at this

/-- Under asym windows every adequate division has exactly `primaryA`'s compliant set. -/
theorem exactly_asym_compliant_eq (D : Pump → Set Hist)
    (hD : Adequate asym Γ Exactly circ Owed D) :
    Γ ∩ ⋂ j, D j = Γ ∩ ⋂ j, primaryA j := by
  have hF := exactly_asym_forced D hD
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
    cases j <;> hist_cases x <;> simp [Γ, Exactly, primaryA]
  · intro hx
    have hΓ := hx.1
    have hA := Set.mem_iInter.1 hx.2 .A
    have hB := Set.mem_iInter.1 hx.2 .B
    obtain ⟨c10, hc10, e10⟩ := hC (true, false) (by simp [Owed])
    obtain rfl := pin_ex_10 c10 hc10.1 (hS hc10) e10
    obtain ⟨c01, hc01, e01⟩ := hC (false, true) (by simp [Owed])
    obtain rfl := pin_ex_01 c01 hc01.1 (hS hc01) e01
    obtain ⟨c11, hc11, e11⟩ := hC (true, true) (by simp [Owed])
    simp only [circ, Prod.mk.injEq] at e11
    obtain rfl := pin_ex_11A c11 (hS hc11) e11.1 e11.2 (hF.1 c11 hc11 e11.1)
    clear hx
    revert hΓ hA hB
    hist_cases x <;> intro hΓ hA hB <;> simp [Γ, primaryA] at hΓ hA hB <;>
      first | exact hc10 | exact hc01 | exact hc11

/-! ### Rival: B reads A's output (no leader bit, no law on Γ) -/

/-- A reads both readiness bits and its own delivery; B reads its readiness, A's delivery
and its own delivery. -/
def seq : Pump → Set Coord
  | .A => {.rA, .rB, .dA}
  | .B => {.rB, .dA, .dB}

/-- A must deliver when ready alone and is otherwise free; B covers exactly when A does not. -/
def fallback : Pump → Set Hist
  | .A => {x | (x .rA && !x .rB) = true → x .dA = true}
  | .B => {x | x .dB = (x .rB && !x .dA)}

theorem windowLocal_fallback : WindowLocal seq fallback := by
  intro j x y h; cases j
  · simp only [fallback, Set.mem_setOf_eq, h .rA (by simp [seq]), h .rB (by simp [seq]),
      h .dA (by simp [seq])]
  · simp only [fallback, Set.mem_setOf_eq, h .rB (by simp [seq]), h .dA (by simp [seq]),
      h .dB (by simp [seq])]

theorem adequate_fallback : Adequate seq Γ Exactly circ Owed fallback := by
  refine ⟨windowLocal_fallback, ?_, ?_⟩
  · rintro x ⟨hΓ, hD⟩
    have hA := Set.mem_iInter.1 hD .A; have hB := Set.mem_iInter.1 hD .B
    clear hD; revert hΓ hA hB; hist_cases x <;> simp [Γ, Exactly, fallback]
  · rintro ⟨a, b⟩ hc; cases a <;> cases b
    · simp [Owed] at hc
    · exact ⟨mk false true false true, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [fallback]⟩, rfl⟩
    · exact ⟨mk true false true false, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [fallback]⟩, rfl⟩
    · exact ⟨mk true true true false, ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [fallback]⟩, rfl⟩

/-- **Both alternatives kept, with no shared bit and no law**: the leader in the both-ready
row is A's own choice, which B's window reads. -/
theorem fallback_keeps_both :
    ∃ D : Pump → Set Hist, Adequate seq Γ Exactly circ Owed D ∧
      mk true true true false ∈ Γ ∩ ⋂ j, D j ∧ mk true true false true ∈ Γ ∩ ⋂ j, D j :=
  ⟨fallback, adequate_fallback,
    ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [fallback]⟩,
    ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [fallback]⟩⟩

end Pumps

namespace Shared

open B055.DutyDivision (WindowLocal Sound)
open SharedChoice
open TwoPumps (Pump)

/-- `noLaw_not_both` needs only window-locality and soundness. -/
theorem noLaw_not_both_sound :
    ¬ ∃ D : Pump → Set Hist, WindowLocal win D ∧ Sound Γ0 Exactly D ∧
      (∃ x ∈ Γ0 ∩ ⋂ j, D j, x .rA = true ∧ x .rB = true ∧ x .dA = true) ∧
      (∃ y ∈ Γ0 ∩ ⋂ j, D j, y .rA = true ∧ y .rB = true ∧ y .dB = true) := by
  rintro ⟨D, hL, hS, ⟨x, hx, hxa, hxb, hxd⟩, ⟨y, hy, hya, hyb, hyd⟩⟩
  have ex := pin_11A x (hS hx) hxa hxb hxd
  have ey := pin_11B y (hS hy) hya hyb hyd
  have hx2 := hx.2; have hy2 := hy.2
  rw [ex] at hx2; rw [ey] at hy2
  have hz : mk true true true true (x .kA) (y .kB) ∈ ⋂ j, D j := mem_iInter_of_agree win hL fun j => by
    cases j
    · exact ⟨_, hx2, by intro i hi; cases i <;> simp [win] at hi ⊢⟩
    · exact ⟨_, hy2, by intro i hi; cases i <;> simp [win] at hi ⊢⟩
  have := hS ⟨by simp [Γ0], hz⟩
  simp [Exactly] at this

end Shared

end B057.DivisionSelectionCritique

#print axioms B057.DivisionSelectionCritique.realize
#print axioms B057.DivisionSelectionCritique.Pumps.exactly_full_not_both_sound
#print axioms B057.DivisionSelectionCritique.Pumps.exactly_asym_compliant_eq
#print axioms B057.DivisionSelectionCritique.Pumps.fallback_keeps_both
#print axioms B057.DivisionSelectionCritique.Shared.noLaw_not_both_sound
