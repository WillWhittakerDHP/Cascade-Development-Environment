import CascadeMemory.Reference.Identity.ProfileRival
import CascadeMemory.Reference.Kinds.DegreesOfFreedom
import Mathlib.Logic.Equiv.Basic

/-!
# Records of tracking reidentify twins without naming them

The bodies `B` fill the places `P` on two occasions.  Records of tracking between the occasions leave exactly the
renamings of the bodies open (`tracked_profile_iff`).  For two bodies alike in every attribute they settle whether the
item at a place is the one that was there, which records of the attributes at each place leave open, and they leave open
which body it is (`tracking_reidentifies_twins`).  When two bodies fill the places, a record tracking one settles the
other (`tracked_other`).

`Cascade.Language.Identifications.CoherentAssignment` treats records of tracking over any number of occasions as
equalities between observations, and different places on one occasion as distinctness.  It says which observations are
of one body in every identification (`forall_ident_eq_iff`) and which are of two (`forall_ident_ne_iff`).  When no two
observations recorded as distinct are forced equal, the identifications with values in a given type are the colourings
of the conflict graph by it (`identEquivColoring`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.ProfileRival

open _root_.Organization.Incidence (wholesOf)
open Kinds.DegreesOfFreedom (FreeOf)

variable {B P : Type}

/-- The body at the place `r.1` on the first occasion is at `r.2` on the second; `s` holds the two placements. -/
def Tracked (s : (B ≃ P) × (B ≃ P)) (r : P × P) : Prop := s.2 (s.1.symm r.1) = r.2

theorem tracked_profile_iff (s s' : (B ≃ P) × (B ≃ P)) :
    wholesOf Tracked s = wholesOf Tracked s' ↔ ∃ π : Equiv.Perm B, s' = (π.trans s.1, π.trans s.2) := by
  rw [profile_eq_iff]
  constructor
  · refine fun h => ⟨s'.1.trans s.1.symm, Prod.ext (by ext; simp) (Equiv.ext fun b => ?_)⟩
    simpa [Tracked] using ((h (s'.1 b, s'.2 b)).2 (by simp [Tracked])).symm
  · rintro ⟨π, rfl⟩ r
    simp [Tracked]

theorem tracked_other {s : (Bool ≃ P) × (Bool ≃ P)} {p p' q q' : P} (h : Tracked s (p, p')) (hq : q ≠ p)
    (hq' : q' ≠ p') : Tracked s (q, q') := by
  obtain ⟨b, rfl⟩ := s.1.surjective p
  obtain ⟨c, rfl⟩ := s.1.surjective q
  obtain ⟨d, rfl⟩ := s.2.surjective q'
  simp only [Tracked, Equiv.symm_apply_apply] at h ⊢
  subst h
  cases b <;> cases c <;> cases d <;> simp_all

theorem tracking_reidentifies_twins {A : Type} (attr : Bool → A) (twins : attr false = attr true) :
    let same (s : (Bool ≃ Bool) × (Bool ≃ Bool)) : Prop := s.1.symm false = s.2.symm false
    (∀ s, same s ↔ Tracked s (false, false)) ∧
      FreeOf Set.univ same (fun s p => (attr (s.1.symm p), attr (s.2.symm p))) ∧
      FreeOf Set.univ (fun s => s.2.symm false) (wholesOf (Tracked (B := Bool) (P := Bool))) := by
  have ha (b : Bool) : attr b = attr true := by cases b <;> simp [twins]
  refine ⟨fun s => (Equiv.apply_eq_iff_eq_symm_apply _).symm,
    ⟨(.refl _, .refl _), trivial, (.refl _, Equiv.swap false true), trivial, by simp [ha], ?_⟩,
    ⟨(.refl _, .refl _), trivial, (Equiv.swap false true, Equiv.swap false true), trivial,
      (tracked_profile_iff _ _).2 ⟨Equiv.swap false true, rfl⟩, ?_⟩⟩
  · simp
  · simp

end Cascade.Reference.Identity.ProfileRival
