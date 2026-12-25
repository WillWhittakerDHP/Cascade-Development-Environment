import CascadeMemory.DutyAssignment.Services.Selection

/-!
# When a part that cannot tell the circumstance must act

Let `D` be adequate, `c` an owed circumstance and `A` a part.  Suppose that for every admitted history `y` with the
service in circumstance `c`, some admitted history without the service joins what `A` sees in `x` to what the others see
in `y`.  Then `x` does not comply with `D` (`not_compliant_of_untold`).

Two pumps, at least one of which must deliver: on the windows `asym`, A delivers whenever it is ready in every compliant
history (`Examples.TwoPumps.atLeast_asym_forced`).  With the same window for A and another for B, A may be idle when it
is ready (`Examples.TwoPumps.atLeast_observed_idle`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Selection

open Form.Splits.LocalHull Division

theorem not_compliant_of_untold {ι J Cir : Type} {X : ι → Type} {u : J → Set ι} {Γ W : Set (∀ i, X i)}
    {circ : (∀ i, X i) → Cir} {Owed : Set Cir} {D : J → Set (∀ i, X i)} (hD : Adequate u Γ W circ Owed D) {A : J}
    {x : ∀ i, X i} {c : Cir} (hc : c ∈ Owed)
    (h : ∀ y ∈ Γ ∩ W, circ y = c → ∃ z ∈ Γ \ W, AgreeOn (u A) z x ∧ ∀ j ≠ A, AgreeOn (u j) z y) :
    x ∉ ⋂ j, D j := by
  intro hx
  obtain ⟨y, hy, hyc⟩ := hD.2.2 c hc
  obtain ⟨z, hz, hzx, hzy⟩ := h y ⟨hy.1, hD.2.1 hy⟩ hyc
  refine hz.2 (hD.2.1 ⟨hz.1, mem_iInter_of_agree u hD.1 fun j => ?_⟩)
  by_cases hj : j = A
  · exact ⟨x, hx, hj ▸ hzx⟩
  · exact ⟨y, hy.2, hzy j hj⟩

theorem Examples.TwoPumps.atLeast_asym_forced {D : Pump → Set Hist} (hD : Adequate asym Γ AtLeast circ Owed D)
    {x : Hist} (hx : x ∈ ⋂ j, D j) (hr : x .rA = true) : x .dA = true := by
  by_contra hd
  rw [Bool.not_eq_true] at hd
  refine not_compliant_of_untold (A := .A) hD (c := (true, false)) (by simp [Owed]) (fun y hy hyc => ?_) hx
  have hB : y .dB = false := by
    have hr' : y .rB = false := congrArg Prod.snd hyc
    simpa [hr'] using hy.1.2.2
  refine ⟨mk true false false false, ⟨by simp [Γ], by simp [AtLeast]⟩, ?_, ?_⟩
  · intro i hi; cases i <;> simp_all [asym]
  · rintro (_ | _) hj
    · exact absurd rfl hj
    · have h1 : y .rA = true := congrArg Prod.fst hyc
      have h2 : y .rB = false := congrArg Prod.snd hyc
      intro i hi; cases i <;> simp_all [asym]

theorem Examples.TwoPumps.atLeast_observed_idle :
    ∃ (u : Pump → Set Coord) (D : Pump → Set Hist), u .A = asym .A ∧ Adequate u Γ AtLeast circ Owed D ∧
      ∃ x ∈ Γ ∩ ⋂ j, D j, x .rA = true ∧ x .dA = false := by
  refine ⟨fun | .A => asym .A | .B => Set.univ, fun | .A => Set.univ | .B => AtLeast, rfl,
    ⟨?_, fun x hx => Set.mem_iInter.1 hx.2 .B, fun c hc => ?_⟩, mk true true false true,
    ⟨by simp [Γ], Set.mem_iInter.2 fun j => by cases j <;> simp [AtLeast]⟩, rfl, rfl⟩
  · rintro (_ | _) x y h
    · simp
    · rw [funext fun i => h i trivial]
  · obtain ⟨x, hx, h⟩ := covering_each c hc
    exact ⟨x, ⟨hx.1, Set.mem_iInter.2 fun | .A => trivial | .B => sound_each hx⟩, h⟩

end Cascade.DutyAssignment.Services.Selection
