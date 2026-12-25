import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import CascadeMemory.Organization.Views.Separation
import CascadeMemory.Reference.Kinds.DegreesOfFreedom

/-!
# Changes and grounds read through views

The present attribution after a change, read through the views, is the image under the later-time views of the
histories that satisfy the law and the grounds (`profile_update`).  A question about the later condition is free beyond
the organization on those histories exactly when it is on the present attribution (`freeOf_dated_iff`).

Two operations, each acting on one of two components alone, commute as far as any report determined by the components
tells (`report_comm_of_separate`), whatever the operations are.  Operations that commute need not act on separate
components: a switch and itself do not (`comm_not_separate`).

Let a state be the organization in force, by which the conditions are read through the views `v o`, and the set of
conditions admitted.  Accepting a given ground keeps the conditions in `φ` and also puts the organization `o₁` in force;
a reorganization puts `o₀` in force.  If for some `Γ` the two organizations report differently on `Γ ∩ φ`, no pair of
components that determines the report has the ground acting on one component alone and the reorganization on the other
alone (`ground_not_separate`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views

open Agreement.Rejoining.Reconstruction (E)

open Inquiry.ChangeVersusRevision in
theorem profile_update {W ι : Type} {L : ι → Type} (v : ∀ i, W → L i) (τ : W → W → Prop) (A φ : Set W) :
    E v (update τ A φ) = E (fun i h => v i h.2) (lawful τ ∩ before A ∩ after φ) := by
  rw [update_eq_present]
  exact funext fun i => Set.image_image (v i) Prod.snd _

open Inquiry.ChangeVersusRevision Reference.Kinds.DegreesOfFreedom in
theorem freeOf_dated_iff {W Org K : Type} (τ : W → W → Prop) (A φ : Set W) (q : W → K) (org : W → Org) :
    FreeOf (lawful τ ∩ before A ∩ after φ) (fun h => q h.2) (fun h => org h.2) ↔ FreeOf (update τ A φ) q org := by
  rw [update_eq_present]
  constructor
  · rintro ⟨h, hh, h', hh', e⟩
    exact ⟨_, ⟨h, hh, rfl⟩, _, ⟨h', hh', rfl⟩, e⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨h', hh', rfl⟩, e⟩
    exact ⟨h, hh, h', hh', e⟩

theorem report_comm_of_separate {S X A B : Type*} (r g : S → S) (rep : S → X) (enc : S → A × B) (read : A × B → X)
    (hread : ∀ s, read (enc s) = rep s) (f : A → A) (k : B → B) (hr : ∀ s, enc (r s) = (f (enc s).1, (enc s).2))
    (hg : ∀ s, enc (g s) = ((enc s).1, k (enc s).2)) (s : S) : rep (r (g s)) = rep (g (r s)) := by
  rw [← hread, ← hread, hr, hg, hg, hr]

theorem comm_not_separate :
    ¬ ∃ (A B : Type) (enc : Bool → A × B) (read : A × B → Bool) (f : A → A) (k : B → B),
      (∀ s, read (enc s) = s) ∧ (∀ s, enc (!s) = (f (enc s).1, (enc s).2)) ∧ ∀ s, enc (!s) = ((enc s).1, k (enc s).2) := by
  rintro ⟨A, B, enc, read, f, k, hread, hr, hg⟩
  have e : enc (!true) = enc true :=
    Prod.ext ((congrArg Prod.fst (hg true)).trans rfl) ((congrArg Prod.snd (hr true)).trans rfl)
  have := (hread (!true)).symm.trans ((congrArg read e).trans (hread true))
  exact absurd this (by decide)

theorem ground_not_separate {W ι O : Type} {L : ι → Type} (v : O → ∀ i, W → L i) {o₀ o₁ : O} {Γ φ : Set W}
    (h : E (v o₀) (Γ ∩ φ) ≠ E (v o₁) (Γ ∩ φ)) {A B : Type*} (enc : O × Set W → A × B)
    (read : A × B → ∀ i, Set (L i)) (hread : ∀ s, read (enc s) = E (v s.1) s.2) (f : A → A) (g : B → B)
    (reorganize : ∀ s, enc (o₀, s.2) = (f (enc s).1, (enc s).2)) :
    ¬ ∀ s, enc (o₁, s.2 ∩ φ) = ((enc s).1, g (enc s).2) := fun ground =>
  h (report_comm_of_separate (fun s => (o₀, s.2)) (fun s => (o₁, s.2 ∩ φ)) (fun s => E (v s.1) s.2) enc read hread f g
    reorganize ground (o₀, Γ))

end Cascade.Organization.Views
