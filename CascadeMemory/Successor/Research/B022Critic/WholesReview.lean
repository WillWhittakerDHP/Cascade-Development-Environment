import Research.B022.Wholes
import Cascade.Observation

/-!
# Critic witnesses for B022 `CascadeResearch.Wholes`

1. `stable_eq_resolves`: `Stable` is the release's `Cascade.Observation.Resolves` (definitionally);
   `stable_iff_suffOn` is `Cascade.Observation.resolves_iff_factor`.
   `every_readout_varying`: every readout has the varying-grain form, so `StableVarying` adds nothing.
2. `retained_from_release`: `retained_supports_iff` is `resolves_iff_factor` at the curried payload
   `O → Q → A`; `profile_supports` / `supports_refines_profile`: the later-answer profile is the
   coarsest supporting description (canonical up to relabelling).
3. `pairLaw_fails_without_retraction`: the converse of `presRetraction_breaks_pairLaw` fails
   (the docstring of `adjoin_pairLaw_fails` says "exactly when").
   `fixing_map_not_injective`: non-injectivity holds for every map fixing old wholes, with no incidence.
4. `pres2_eq_pres1_prod`, `pooled_prod`, `pres2_pooled_iff'`: the binary pooling theorem is the unary
   one applied to the family of products `{ρ ⊗ σ}`; the "mixed pairs" are the product of pools.
-/

namespace CascadeResearch.WholesCritic

open CascadeResearch.Wholes

section One
variable {Ω X Y : Type}

theorem stable_eq_resolves (Γ : Set Ω) (s : Ω → X) (g : Ω → Y) :
    Stable Γ s g ↔ Cascade.Observation.Resolves Γ s g := Iff.rfl

theorem stable_iff_suffOn' [Nonempty Y] {Γ : Set Ω} {s : Ω → X} {g : Ω → Y} :
    Stable Γ s g ↔ ∃ h : X → Y, Cascade.Sufficiency.SuffOn Γ g s h :=
  Cascade.Observation.resolves_iff_factor

theorem every_readout_varying (g : Ω → Y) (s : Ω → X) :
    ∃ π : Ω → X → Y, ∀ ω, g ω = π ω (s ω) := ⟨fun ω _ => g ω, fun _ => rfl⟩

end One

section Two
variable {S D O Q A : Type}

theorem retained_from_release [Nonempty A] (Γ : Set S) (r : S → D)
    (run : O → S → S) (ans : S → Q → A) :
    (∃ F : D → (O → Q → A), ∀ σ ∈ Γ, (fun o q => ans (run o σ) q) = F (r σ)) ↔
      Cascade.Observation.Resolves Γ r (fun σ o q => ans (run o σ) q) :=
  Cascade.Observation.resolves_iff_factor.symm

/-- The later-answer profile itself supports every later answer. -/
theorem profile_supports (Γ : Set S) (run : O → S → S) (ans : S → Q → A) :
    ∃ F : (O → Q → A) → O → Q → A, ∀ σ ∈ Γ, ∀ o q,
      ans (run o σ) q = F (fun o q => ans (run o σ) q) o q :=
  ⟨fun p => p, fun _ _ _ _ => rfl⟩

/-- Every supporting description refines the profile: it is the coarsest, hence canonical. -/
theorem supports_refines_profile (Γ : Set S) (r : S → D) (run : O → S → S) (ans : S → Q → A)
    (h : ∃ F : D → O → Q → A, ∀ σ ∈ Γ, ∀ o q, ans (run o σ) q = F (r σ) o q) :
    ∀ σ ∈ Γ, ∀ σ' ∈ Γ, r σ = r σ' →
      (fun o q => ans (run o σ) q) = (fun o q => ans (run o σ') q) := by
  obtain ⟨F, hF⟩ := h
  intro σ hσ σ' hσ' e
  funext o q
  rw [hF σ hσ, hF σ' hσ', e]

end Two

section Three

/-- Fibre {0,1}; S = all three members. The adjoined structure breaks the pair law at 0,1,
yet no old fibre contains S, so no retraction exists. -/
def I3 : Fin 3 → Unit → Prop := fun m _ => m ≠ 2

theorem pairLaw_fails_without_retraction :
    ¬ PairLaw (adjoin I3 Set.univ) ∧ ¬ ∃ r, PresRetraction I3 Set.univ r := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h 0 1 none (some ()) (by decide) trivial trivial
      (show I3 0 () by simp [I3]) (show I3 1 () by simp [I3])
    exact absurd this (by simp)
  · obtain ⟨w, hw⟩ := (presRetraction_iff I3 Set.univ).1 h
    exact absurd (hw (Set.mem_univ (2 : Fin 3))) (by simp [C, I3])

theorem fixing_map_not_injective {W : Type} (r : Option W → W) (hfix : ∀ w, r (some w) = w) :
    ¬ Function.Injective r := fun hi =>
  absurd (hi ((hfix (r none)).symm)) (by simp)

end Three

section Four
variable {M N : Type}

/-- Product of two correspondences, on ordered pairs. -/
def prod (ρ σ : M → N → Prop) : M × M → N × N → Prop := fun x y => ρ x.1 y.1 ∧ σ x.2 y.2

theorem pres2_eq_pres1_prod (ρ σ : M → N → Prop) (P : M → M → Prop) (Q : N → N → Prop) :
    Pres2 ρ σ P Q ↔ Pres1 (prod ρ σ) (fun x => P x.1 x.2) (fun y => Q y.1 y.2) := by
  constructor
  · rintro h ⟨x, x'⟩ ⟨y, y'⟩ ⟨h1, h2⟩; exact propext (h x x' y y' h1 h2)
  · intro h x x' y y' h1 h2; exact Eq.to_iff (h (x, x') (y, y') ⟨h1, h2⟩)

/-- The product of pools is the pool of products. -/
theorem pooled_prod (R : Set (M → N → Prop)) :
    prod (pooled R) (pooled R) = pooled (Set.image2 prod R R) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨⟨ρ, hρ, h1⟩, ⟨σ, hσ, h2⟩⟩; exact ⟨prod ρ σ, ⟨ρ, hρ, σ, hσ, rfl⟩, h1, h2⟩
  · rintro ⟨_, ⟨ρ, hρ, σ, hσ, rfl⟩, h1, h2⟩; exact ⟨⟨ρ, hρ, h1⟩, ⟨σ, hσ, h2⟩⟩

/-- `pres2_pooled_iff` recovered from `pres1_pooled_iff` at the product family. -/
theorem pres2_pooled_iff' (R : Set (M → N → Prop)) (P : M → M → Prop) (Q : N → N → Prop) :
    Pres2 (pooled R) (pooled R) P Q ↔ ∀ ρ ∈ R, ∀ σ ∈ R, Pres2 ρ σ P Q := by
  rw [pres2_eq_pres1_prod, pooled_prod, pres1_pooled_iff]
  constructor
  · intro h ρ hρ σ hσ; exact (pres2_eq_pres1_prod ρ σ P Q).2 (h _ ⟨ρ, hρ, σ, hσ, rfl⟩)
  · rintro h _ ⟨ρ, hρ, σ, hσ, rfl⟩; exact (pres2_eq_pres1_prod ρ σ P Q).1 (h ρ hρ σ hσ)

end Four

end CascadeResearch.WholesCritic
