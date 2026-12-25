import CascadeMemory.Organization.Sections.BorneConditions
import CascadeMemory.Agreement.Rejoining.Factorization

/-!
# Gluing conditions of overlapping memberships

Configurations are organizations with a condition on each member, and a class `C` of them is admitted.  Local
conditions are given on overlapping memberships `m i`.  They are realized by admitted configurations that have all of
these members exactly when they are realized among the conditions `C` leaves on the union of the `m i`
(`exists_realized_iff`).  So they glue exactly when that class satisfies the join dependency for the `m i` and free
realization (`glue_members_iff`); if finitely many of them have a running-intersection order the join dependency
suffices (`Factorization.free_of_running`), and for three memberships that meet in a cycle it need not
(`JoinDependency.Examples.NoRunningIntersection.full_jd_not_glue`).

If the local conditions also record who is absent, they are windows on the padded assignments, and
`Factorization.glue_iff_jd_and_free` applies to the image of `C` under `sigma_equiv_padded`.
-/

set_option autoImplicit false

namespace Cascade.Organization.Sections

open Form.Glue.Windows.JoinDependency Agreement.Rejoining.Factorization

variable {B ι : Type} {St : B → Type} (C : Set (Σ m : Set B, Asg St m)) (m : ι → Set B)

/-- The conditions on `N` left by the admitted configurations that have all of `N` as members. -/
def onMembers (N : Set B) : Set (∀ p : N, St p) :=
  {a : ∀ p : N, St p | ∃ x ∈ C, ∃ h : N ⊆ x.1, a = fun p : N => x.2 p.1 (h p.2)}

/-- The membership `m i` as a window on the union of all of them. -/
def memberWindow (i : ι) : Set (⋃ i, m i) := {p | p.1 ∈ m i}

/-- Some admitted configurations with all the members have exactly the local conditions `e`. -/
def RealizedByConfigurations (e : ∀ i, Set (∀ p : memberWindow m i, St p.1)) : Prop :=
  ∃ G ⊆ C, (∀ x ∈ G, ⋃ i, m i ⊆ x.1) ∧
    ∀ i, {a : ∀ p : memberWindow m i, St p.1 |
      ∃ x ∈ G, ∃ h : ⋃ i, m i ⊆ x.1, a = fun p : memberWindow m i => x.2 p.1 (h p.1.2)} = e i

theorem exists_realized_iff (e : ∀ i, Set (∀ p : memberWindow m i, St p.1)) :
    RealizedByConfigurations C m e ↔ ∃ G, Realized (onMembers C (⋃ i, m i)) (memberWindow m) e G := by
  constructor
  · rintro ⟨G, hG, -, h⟩
    refine ⟨onMembers G (⋃ i, m i), fun a ⟨x, hx, ha⟩ => ⟨x, hG hx, ha⟩, fun i => (Set.ext fun a => ?_).trans (h i)⟩
    constructor
    · rintro ⟨_, ⟨x, hx, hN, rfl⟩, rfl⟩; exact ⟨x, hx, hN, rfl⟩
    · rintro ⟨x, hx, hN, rfl⟩; exact ⟨_, ⟨x, hx, hN, rfl⟩, rfl⟩
  · rintro ⟨G, hG, h⟩
    refine ⟨{x | x ∈ C ∧ ∃ hN : ⋃ i, m i ⊆ x.1, (fun p : ↥(⋃ i, m i) => x.2 p.1 (hN p.2)) ∈ G}, fun _ hx => hx.1,
      fun _ hx => hx.2.1, fun i => (Set.ext fun a => ?_).trans (h i)⟩
    constructor
    · rintro ⟨x, ⟨-, hN, hx⟩, _, rfl⟩; exact ⟨_, hx, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨x, hx, hN, rfl⟩ := hG hb
      exact ⟨x, ⟨hx, hN, hb⟩, hN, rfl⟩

theorem glue_members_iff [Nonempty ι] :
    (∀ e, LocallyAttainable (onMembers C (⋃ i, m i)) (memberWindow m) e →
      PairwiseCompatible (V := fun p => St p.1) (memberWindow m) e → RealizedByConfigurations C m e) ↔
    JD (onMembers C (⋃ i, m i)) (memberWindow m) ∧ FreeRealization (onMembers C (⋃ i, m i)) (memberWindow m) := by
  simp only [exists_realized_iff]
  exact glue_iff_jd_and_free (V := fun p : ↥(⋃ i, m i) => St p.1) fun p =>
    let ⟨i, h⟩ := Set.mem_iUnion.1 p.2; ⟨i, h⟩

end Cascade.Organization.Sections
