import CascadeMemory.State.Present.RecordProfiles

/-!
# Lifting derived states along a coarser record language

A derived state is a maximal coherent set of records.  When each coarse record is read as a fine one and coarse
coherence is the coherence of the fine readings, every coarse derived state is the restriction of a fine derived
state, provided fine coherence passes to subsets and every coherent fine set extends to a maximal one
(`maximal_lift`).  Joint coherence over the coarse
images of the fine worlds is such a reading (`jointCoh_image_iff`), and it has the maximal extensions when every fine
record has a contrary (`jointCoh_maximal_lift`).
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

end Cascade.State.Present.Accounts
