import Cascade.Observation
import CascadeMemory.State.Present.RecordProfiles

/-!
# Lifting derived states along a coarser record language

A derived state is a maximal coherent set of records.  When each coarse record is read as a fine one and coarse
coherence is the coherence of the fine readings, every coarse derived state is the restriction of a fine derived
state, provided fine coherence passes to subsets and every coherent fine set extends to a maximal one
(`maximal_lift`).  Joint coherence over the coarse
images of the fine worlds is such a reading (`jointCoh_image_iff`), and it has the maximal extensions when every fine
record has a contrary (`jointCoh_maximal_lift`).

Then the derived states are the profiles of the worlds, and the lifts of the coarse profile of a world are the profiles
of the worlds with the same coarse profile (`lifts_eq`).  Two worlds always have the same profile when they agree on a
function `g` of it exactly when `g` is injective on the derived states (`injOn_maximal_iff_resolves`).  With `g S`
the restriction `ρ ⁻¹' S`, this says when every coarse derived state has one lift; with `g S = (ρ ⁻¹' S, S ∩ E)`, when
the fine records in `E` make up for what the coarse ones leave out.  Nothing is left out when every fine record has the
truth values of some coarse one (`resolves_of_expressed`).
-/

set_option autoImplicit false

namespace Cascade.State.Present.Accounts

open Support (fam)

variable {R R' W W' : Type}

theorem maximal_lift (ρ : R' → R) {Coh : Set R → Prop} (anti : ∀ S T, S ⊆ T → Coh T → Coh S)
    (extend : ∀ S, Coh S → ∃ T, S ⊆ T ∧ Maximal Coh T) {S' : Set R'}
    (h : Maximal (fun S => Coh (ρ '' S)) S') : ∃ S, Maximal Coh S ∧ S' = ρ ⁻¹' S := by
  obtain ⟨S, hS, hmax⟩ := extend _ h.1
  exact ⟨S, hmax, h.eq_of_subset (anti _ _ (Set.image_preimage_subset ρ S) hmax.1) (Set.image_subset_iff.1 hS)⟩

theorem jointCoh_image_iff {sem : R → W → Prop} {sem' : R' → W' → Prop} {ρ : R' → R} {π : W → W'}
    (hsem : ∀ r w, sem' r (π w) ↔ sem (ρ r) w) (Γ : Set W) (S : Set R') :
    (fam (π '' Γ) sem' S).Nonempty ↔ (fam Γ sem (ρ '' S)).Nonempty := by
  simp [fam, Set.Nonempty, hsem]

theorem jointCoh_maximal_lift {sem : R → W → Prop} {sem' : R' → W' → Prop} {ρ : R' → R} {π : W → W'}
    (hsem : ∀ r w, sem' r (π w) ↔ sem (ρ r) w) (Γ : Set W) (neg : R → R)
    (hneg : ∀ r w, sem (neg r) w ↔ ¬ sem r w) {S' : Set R'}
    (h : Maximal (fun S => (fam (π '' Γ) sem' S).Nonempty) S') :
    ∃ S, Maximal (fun S => (fam Γ sem S).Nonempty) S ∧ S' = ρ ⁻¹' S := by
  rw [funext fun S => propext (jointCoh_image_iff hsem Γ S)] at h
  exact maximal_lift ρ (fun _ _ hST ⟨w, hw, a⟩ => ⟨w, hw, fun r hr => a r (hST hr)⟩)
    (fun _ ⟨_, hw, a⟩ => ⟨_, fun r hr => a r hr, profile_maximal_of_negations sem neg hneg hw⟩) h

open _root_.Organization.Incidence (fib)

theorem preimage_profile {sem : R → W → Prop} {sem' : R' → W' → Prop} {ρ : R' → R} {π : W → W'}
    (hsem : ∀ r w, sem' r (π w) ↔ sem (ρ r) w) (w : W) : ρ ⁻¹' fib sem w = fib sem' (π w) :=
  Set.ext fun r => (hsem r w).symm

theorem lifts_eq {sem : R → W → Prop} {sem' : R' → W' → Prop} {ρ : R' → R} {π : W → W'}
    (hsem : ∀ r w, sem' r (π w) ↔ sem (ρ r) w) (Γ : Set W) (neg : R → R)
    (hneg : ∀ r w, sem (neg r) w ↔ ¬ sem r w) (w : W) :
    {S | Maximal (fun S => (fam Γ sem S).Nonempty) S ∧ ρ ⁻¹' S = fib sem' (π w)} =
      fib sem '' {x | x ∈ Γ ∧ fib sem' (π x) = fib sem' (π w)} := by
  ext S
  constructor
  · rintro ⟨hS, e⟩
    obtain ⟨x, hx, rfl⟩ := maximal_is_profile sem hS
    exact ⟨x, ⟨hx, (preimage_profile hsem x).symm.trans e⟩, rfl⟩
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact ⟨profile_maximal_of_negations sem neg hneg hx, (preimage_profile hsem x).trans e⟩

theorem injOn_maximal_iff_resolves {O : Type} (sem : R → W → Prop) (Γ : Set W) (neg : R → R)
    (hneg : ∀ r w, sem (neg r) w ↔ ¬ sem r w) (g : Set R → O) :
    Set.InjOn g {S | Maximal (fun S => (fam Γ sem S).Nonempty) S} ↔
      Observation.Resolves Γ (g ∘ fib sem) (fib sem) := by
  constructor
  · exact fun h x hx y hy e => h (profile_maximal_of_negations sem neg hneg hx)
      (profile_maximal_of_negations sem neg hneg hy) e
  · intro h S hS T hT e
    obtain ⟨x, hx, rfl⟩ := maximal_is_profile sem hS
    obtain ⟨y, hy, rfl⟩ := maximal_is_profile sem hT
    exact h x hx y hy e

theorem resolves_of_expressed {sem : R → W → Prop} {sem' : R' → W' → Prop} {π : W → W'} {Γ : Set W}
    (h : ∀ r, ∃ r', ∀ w ∈ Γ, sem' r' (π w) ↔ sem r w) :
    Observation.Resolves Γ (fun w => fib sem' (π w)) (fib sem) := by
  refine fun x hx y hy e => Set.ext fun r => ?_
  obtain ⟨r', hr⟩ := h r
  exact (hr x hx).symm.trans ((Set.ext_iff.1 e r').trans (hr y hy))

end Cascade.State.Present.Accounts
