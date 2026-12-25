import CascadeMemory.Organization.Correspondence.Wholes

/-!
# Varying grains, the pair law without a retraction, and products of correspondences

1. `every_readout_varying`: every readout has the form of one whose grain varies, so a varying grain by itself is no
   restriction.
2. `pairLaw_fails_without_retraction`: the converse of `presRetraction_breaks_pairLaw` fails.  Adjoining a whole can
   break the pair law although no retraction preserving incidence exists.
3. `pres2_eq_pres1_prod`, `pooled_prod`: preservation of a binary question is preservation of a unary one by the product
   of the two correspondences, and the product of pools is the pool of products.  So `pres2_pooled_iff` is
   `pres1_pooled_iff` for the family of products `{ρ ⊗ σ}`, and the pairs that mix two alternatives are the product of
   the pools.
-/

namespace Cascade.Organization.Correspondence.Wholes.Limits

open Wholes

section One
variable {Ω X Y : Type}

theorem every_readout_varying (g : Ω → Y) (s : Ω → X) :
    ∃ π : Ω → X → Y, ∀ ω, g ω = π ω (s ω) := ⟨fun ω _ => g ω, fun _ => rfl⟩

end One

section Two

/-- One whole, with members `0` and `1` and not `2`. -/
def I3 : Fin 3 → Unit → Prop := fun m _ => m ≠ 2

theorem pairLaw_fails_without_retraction :
    ¬ PairLaw (adjoin I3 Set.univ) ∧ ¬ ∃ r, PresRetraction I3 Set.univ r := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 0 1 none (some ()) (by decide) trivial trivial
      (show I3 0 () by simp [I3]) (show I3 1 () by simp [I3])
    exact absurd this (by simp)
  · obtain ⟨w, hw⟩ := (presRetraction_iff I3 Set.univ).1 h
    exact absurd (hw (Set.mem_univ (2 : Fin 3))) (by simp [Organization.Incidence.fib, I3])

end Two

section Three
variable {M N : Type}

/-- Product of two correspondences, on ordered pairs. -/
def prod (ρ σ : M → N → Prop) : M × M → N × N → Prop := fun x y => ρ x.1 y.1 ∧ σ x.2 y.2

theorem pres2_eq_pres1_prod (ρ σ : M → N → Prop) (P : M → M → Prop) (Q : N → N → Prop) :
    Pres2 ρ σ P Q ↔ Pres1 (prod ρ σ) (fun x => P x.1 x.2) (fun y => Q y.1 y.2) := by
  constructor
  · rintro h ⟨x, x'⟩ ⟨y, y'⟩ ⟨h1, h2⟩; exact propext (h x x' y y' h1 h2)
  · intro h x x' y y' h1 h2; exact Eq.to_iff (h (x, x') (y, y') ⟨h1, h2⟩)

theorem pooled_prod (R : Set (M → N → Prop)) :
    prod (pooled R) (pooled R) = pooled (Set.image2 prod R R) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨⟨ρ, hρ, h1⟩, ⟨σ, hσ, h2⟩⟩; exact ⟨prod ρ σ, ⟨ρ, hρ, σ, hσ, rfl⟩, h1, h2⟩
  · rintro ⟨_, ⟨ρ, hρ, σ, hσ, rfl⟩, h1, h2⟩; exact ⟨⟨ρ, hρ, h1⟩, ⟨σ, hσ, h2⟩⟩

/-- `pres2_pooled_iff` from `pres1_pooled_iff` at the product family. -/
example (R : Set (M → N → Prop)) (P : M → M → Prop) (Q : N → N → Prop) :
    Pres2 (pooled R) (pooled R) P Q ↔ ∀ ρ ∈ R, ∀ σ ∈ R, Pres2 ρ σ P Q := by
  rw [pres2_eq_pres1_prod, pooled_prod, pres1_pooled_iff]
  constructor
  · intro h ρ hρ σ hσ; exact (pres2_eq_pres1_prod ρ σ P Q).2 (h _ ⟨ρ, hρ, σ, hσ, rfl⟩)
  · rintro h _ ⟨ρ, hρ, σ, hσ, rfl⟩; exact (pres2_eq_pres1_prod ρ σ P Q).1 (h ρ hρ σ hσ)

end Three

end Cascade.Organization.Correspondence.Wholes.Limits
