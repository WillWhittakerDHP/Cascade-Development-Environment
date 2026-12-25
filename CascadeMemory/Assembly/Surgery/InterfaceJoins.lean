import Cascade.Assembly

/-!
# Joins over one interface value

Every family of pairs is the join of its own two sides under membership in the family (`eq_join_mem`).  Given the sides,
a join is one over the values of a single interface iff its compatibility is difunctional between them
(`join_eq_interface_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Surgery.InterfaceJoins

variable {X Y : Type}

theorem eq_join_mem (Γ : Set (X × Y)) : Γ = join (Prod.fst '' Γ) (Prod.snd '' Γ) fun x y => (x, y) ∈ Γ :=
  Set.ext fun p => ⟨fun h => ⟨⟨p, h, rfl⟩, ⟨p, h, rfl⟩, h⟩, fun h => h.2.2⟩

theorem join_eq_interface_iff (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) :
    (∃ (I : Type) (ι : X → I) (κ : Y → I), join Γ₁ Γ₂ K = join Γ₁ Γ₂ fun x y => ι x = κ y) ↔
      Difunctional fun (x : Γ₁) (y : Γ₂) => K x y := by
  classical
  rw [← eqRep_iff_difunctional]
  constructor
  · rintro ⟨I, ι, κ, h⟩
    exact ⟨I, fun x => ι x, fun y => κ y, fun x y => by
      simpa [join] using Set.ext_iff.1 h (x.1, y.1)⟩
  · rintro ⟨I, ι, κ, h⟩
    refine ⟨Option I, fun x => if hx : x ∈ Γ₁ then some (ι ⟨x, hx⟩) else none,
      fun y => if hy : y ∈ Γ₂ then some (κ ⟨y, hy⟩) else none, Set.ext fun ⟨x, y⟩ => ?_⟩
    refine and_congr_right fun hx => and_congr_right fun hy => ?_
    simpa [show x ∈ Γ₁ from hx, show y ∈ Γ₂ from hy] using h ⟨x, hx⟩ ⟨y, hy⟩

end Cascade.Assembly.Surgery.InterfaceJoins
