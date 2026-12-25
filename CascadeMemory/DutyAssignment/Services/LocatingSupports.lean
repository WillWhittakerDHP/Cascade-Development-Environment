import CascadeMemory.DutyAssignment.Services.Division
import CascadeMemory.Support.Transversals.ViolationFamily
import CascadeMemory.Withdrawal.Exclusion

/-!
# Locating sets as supports

With the duties as premises and the evidence as background, a set of components locates the evidence exactly when it
excludes every case of it (`locatedTo_iff_excludes`), and the minimal locating sets are the supports of that exclusion
(`minimal_locatedTo_iff_isSupport`).  With finitely many components, the evidence is located to the components outside
`Y` exactly when some minimal locating set avoids `Y` (`not_locatedTo_compl_iff`).  Empty evidence has the empty set as
its only minimal locating set (`minimal_locatedTo_empty`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

variable {H J : Type} (E : Set H) (D : J → Set H)

theorem locatedTo_iff_excludes (K : Set J) :
    LocatedTo E D K ↔ Support.Excludes E (fun j v => v ∈ D j) (fun _ => ()) Set.univ K := by
  simp [LocatedTo, Support.Excludes, Support.fam]

theorem viol_duties (v : H) :
    Support.Transversals.viol (fun j v => v ∈ D j) Set.univ v = {j | v ∉ D j} := by
  simp [Support.Transversals.viol]

theorem minimal_locatedTo_empty {K : Set J} : Minimal (LocatedTo ∅ D) K ↔ K = ∅ := by
  have h (K : Set J) : LocatedTo ∅ D K := by simp [LocatedTo]
  exact ⟨fun hK => Set.subset_empty_iff.1 (hK.le_of_le (h ∅) (Set.empty_subset K)),
    fun e => e ▸ ⟨h ∅, fun T _ _ => Set.empty_subset T⟩⟩

theorem minimal_locatedTo_iff_isSupport (K : Set J) :
    Minimal (LocatedTo E D) K ↔ Support.IsSupport E (fun j v => v ∈ D j) (fun _ => ()) Set.univ Set.univ K := by
  simp only [Set.minimal_iff_forall_ssubset, locatedTo_iff_excludes, Support.IsSupport, Set.subset_univ, true_and]

theorem not_locatedTo_compl_iff [Finite J] (Y : Set J) :
    ¬ LocatedTo E D Yᶜ ↔ ∀ K, Minimal (LocatedTo E D) K → (K ∩ Y).Nonempty := by
  simp only [minimal_locatedTo_iff_isSupport, locatedTo_iff_excludes, Set.compl_eq_univ_sdiff]
  exact Withdrawal.exclusion_dies_iff (Withdrawal.minComplete_of_finite _ Set.finite_univ) Y

end Cascade.DutyAssignment.Services.Division
