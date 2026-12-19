import Cascade.Sufficiency
/-! Trials for Cascade.Sufficiency (outward: Mathlib `Function.FactorsThrough`). -/
open Cascade.Sufficiency

namespace ReuseBlind
variable {M V : Type}

/-- `recognizes_iff_factor`, restated exactly, through Mathlib's `Function.factorsThrough_iff`
applied on the subtype `D`. -/
theorem recognizes_iff_factor_via_factorsThrough {D : Set M} {α : M → V} {e : M → Prop} :
    Recognizes D α e ↔ ∃ ē : V → Prop, ∀ m ∈ D, (e m ↔ ē (α m)) := by
  have h : Recognizes D α e ↔
      Function.FactorsThrough (fun x : D => e x) (fun x : D => α x) :=
    ⟨fun h x y hxy => propext (h x x.2 y y.2 hxy),
     fun h m hm m' hm' hα => Iff.of_eq (@h ⟨m, hm⟩ ⟨m', hm'⟩ hα)⟩
  rw [h, Function.factorsThrough_iff]
  exact ⟨fun ⟨ē, hē⟩ => ⟨ē, fun m hm => Iff.of_eq (congrFun hē ⟨m, hm⟩)⟩,
         fun ⟨ē, hē⟩ => ⟨ē, funext fun x => propext (hē x x.2)⟩⟩

#print axioms recognizes_iff_factor_via_factorsThrough

/-- Lead (not sampled): `cache_sound_iff` is Mathlib's `Function.factorsThrough_iff`, up to
orientation of the equation. -/
theorem cache_sound_iff_via_factorsThrough {K X W : Type} [Nonempty W] (κ : X → K) (val : X → W) :
    (∃ c : K → W, ∀ x, c (κ x) = val x) ↔ ∀ x y, κ x = κ y → val x = val y := by
  rw [show (∀ x y, κ x = κ y → val x = val y) ↔ Function.FactorsThrough val κ from
    ⟨fun h _ _ => h _ _, fun h _ _ => @h _ _⟩, Function.factorsThrough_iff]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, funext fun x => (hc x).symm⟩,
         fun ⟨c, hc⟩ => ⟨c, fun x => (congrFun hc x).symm⟩⟩

#print axioms cache_sound_iff_via_factorsThrough
#print axioms Cascade.Sufficiency.cache_sound_iff

end ReuseBlind
