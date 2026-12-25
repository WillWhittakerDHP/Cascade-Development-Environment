import CascadeMemory.Excursion.Hiding.PortTesting

/-!
# Testing from the accessible vertices of an assembled whole

With the surrounding organization `C₀` left in place and only the vertices of `Acc` within reach, everything
inaccessible is one hidden part whose interface is `Acc`.  A question about the configuration is settled by all
bounded route experiments made from `Acc`, with any added positive passages between accessible vertices, exactly
when it is settled by the least lengths between accessible vertices through the assembled whole
(`resolves_iff_portBound`).  All passages have positive length, and an experiment does not change the part.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.AccessibleEndpoints

open Cascade.Observation Passage Interfaces

theorem resolves_iff_portBound {V Cfg A : Type} {Acc : V → Prop} {C₀ : WRel V} {P : Cfg → WRel V}
    (h₀ : Pos C₀) (h : ∀ g, Pos (P g)) (Γ : Set Cfg) (q : Cfg → A) :
    Resolves Γ (Cascade.Agreement.view (outcome (In := fun x => ¬ Acc x) fun g => union C₀ (P g))) q ↔
      Resolves Γ (fun g => portBound (union C₀ (P g)) Acc) q :=
  have r := bounded_restates (In := fun x => ¬ Acc x) (Face := Acc) (fun g => union C₀ (P g))
    (fun _ h => not_not.2 h) (fun _ _ x y _ => ⟨(em (Acc x)).symm, (em (Acc y)).symm⟩)
    (fun g => pos_union h₀ (h g)) Γ
  ⟨r.1.trans, r.2.trans⟩

end Cascade.Excursion.Hiding.AccessibleEndpoints
