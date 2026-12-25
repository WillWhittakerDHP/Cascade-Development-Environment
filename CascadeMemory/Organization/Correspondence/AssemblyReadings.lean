import CascadeMemory.Organization.Correspondence.AssemblyOrder

/-!
# When the two readings of assembly order along correspondences agree

Exactness of the composite of transports (`CompExactC`) always implies exactness of the join of the transported
families.  For correspondences that each relate something, the converse holds for all families and compatibilities
exactly when both are difunctional: coarse elements that share a fine element have the same fine elements.
If either relates nothing, both exactness statements hold trivially and the readings agree (`compExact_of_empty`).
Functional correspondences are difunctional (`difunctional_of_rightUnique`); one fine element in two coarse elements is
difunctional and not functional.  Transitive co-participation is not enough
(`CoParticipation.Examples.NonDifunctional`).

For maps, exactness of the whole assembly can hold while exactness fails at each of its two interfaces.  Exactness at
the second interface can fail only if the map there identifies something (`binY_of_injective`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Correspondence.AssemblyOrder
open Cascade.Relational _root_.Organization.Incidence _root_.Organization.Correspondence Cascade.Assembly

theorem exact3_not_binX_not_binY : ∃ (f : Fin 3 → Bool) (Γ : Set (Fin 3)) (K : Fin 3 → Fin 3 → Prop),
    Exact3 f f Γ Γ K ∧ ¬ BinX f f Γ K ∧ ¬ BinY f f Γ K ∧ (assembleThen f f Γ Γ K).Nonempty := by
  refine ⟨fun x => decide (x = 2), {0}, fun x y => (x, y) ∈ [(0, 0), (1, 2), (2, 1)], ?_, ?_, ?_, ?_⟩
  · rw [exact3_iff_exchange]
    rintro x rfl y rfl _ _ _ _ _
    exact ⟨0, rfl, 0, rfl, rfl, rfl, by decide⟩
  · intro h
    obtain ⟨x, y, -, hy, _, ⟨rfl, rfl⟩, hk⟩ :=
      h false true ⟨false, ⟨0, 0, rfl, rfl, rfl, rfl⟩, ⟨1, 2, rfl, rfl, by decide⟩⟩
    revert y; decide
  · intro h
    obtain ⟨x, y, hx, -, _, hk, ⟨rfl, rfl⟩⟩ :=
      h true false ⟨false, ⟨2, 1, rfl, rfl, by decide⟩, ⟨0, 0, rfl, rfl, rfl, rfl⟩⟩
    revert x; decide
  · exact ⟨_, (0, 0), ⟨rfl, rfl, by decide⟩, rfl⟩

theorem binY_of_injective {X Y X' Y' : Type} {f : X → X'} {g : Y → Y'} (hg : Function.Injective g) (Γ : Set Y)
    (K : X → Y → Prop) : BinY f g Γ K := by
  rintro _ _ ⟨_, ⟨x, y, rfl, rfl, hk⟩, y', _, h, rfl, hy, rfl⟩
  obtain rfl := hg h
  exact ⟨x, y', rfl, rfl, y', hk, hy, rfl⟩

variable {X Y X' Y' : Type} {C₁ : X → X' → Prop} {C₂ : Y → Y' → Prop}

theorem compExact_of_empty (h : (∀ x x', ¬ C₁ x x') ∨ ∀ y y', ¬ C₂ y y') (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) : CompExactC C₁ C₂ Γ₁ Γ₂ K := by
  rw [orderC_exact_iff_explicit]
  rintro x'' y'' x x₀ y₀ y - hx - - - - hy
  exact h.elim (fun h => (h _ _ hx).elim) fun h => (h _ _ hy).elim

theorem forall_joinExact_iff_compExact_iff (h₁ : ∃ x x', C₁ x x') (h₂ : ∃ y y', C₂ y y') :
    (∀ (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop),
      thenAssembleC C₁ C₂ Γ₁ Γ₂ (tH C₁ C₂ K) ⊆ assembleThenC C₁ C₂ Γ₁ Γ₂ K ↔ CompExactC C₁ C₂ Γ₁ Γ₂ K) ↔
      Difunctional C₁ ∧ Difunctional C₂ := by
  refine ⟨fun H => ⟨fun x₀ x x' x'' h1 h2 h3 => ?_, fun y₀ y y' y'' h1 h2 h3 => ?_⟩,
    fun h _ _ _ => joinExact_iff_compExact_of_difunctional h.1 h.2⟩
  · obtain ⟨y, y', hy⟩ := h₂
    have := (orderC_exact_iff_explicit ..).1 ((H {x, x₀} {y} (fun a _ => a = x₀)).1 ((joinExact_iff ..).2 (by
      rintro _ _ _ _ _ _ rfl hb a _ ha _ rfl
      exact ⟨a, .inr rfl, _, rfl, ha, hb, rfl⟩)))
      x'' y' x x₀ y y (.inl rfl) h3 ⟨x', h2, h1⟩ rfl ⟨y', hy, hy⟩ rfl hy
    obtain ⟨_, _, _, _, h, _, rfl⟩ := this
    exact h
  · obtain ⟨x, x', hx⟩ := h₁
    have := (orderC_exact_iff_explicit ..).1 ((H {x} {y, y₀} (fun _ b => b = y₀)).1 ((joinExact_iff ..).2 (by
      rintro _ _ _ rfl ha _ _ _ _ b _ hb rfl
      exact ⟨_, rfl, b, .inr rfl, ha, hb, rfl⟩)))
      x' y'' x x y₀ y rfl hx ⟨x', hx, hx⟩ rfl ⟨y', h1, h2⟩ (.inl rfl) h3
    obtain ⟨_, _, _, _, _, h, rfl⟩ := this
    exact h

end Cascade.Organization.Correspondence.AssemblyOrder
