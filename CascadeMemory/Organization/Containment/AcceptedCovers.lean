import CascadeMemory.Dynamics.FiniteIterates
import CascadeMemory.Organization.Containment.PointUpsets

/-!
# What an order and accepted covers entail

Accepted union inclusions `Φ` constrain a faithful realization point by point, each point giving an up-set of names
that respects `Φ` (`Respects`); unions of such up-sets respect `Φ` too (`Respects.sUnion`). Together with any set of
negated inclusions they are realizable iff they are realizable alone and each negated inclusion fails at some such
up-set (`realizable_with_negations_iff`). If `Φ` is realizable, it entails an inclusion iff every name on the left is
derived from the right side by going down the order and applying the accepted covers (`entails_iff`), and one
realization, `coverRep Φ`, satisfies exactly the entailed inclusions (`coverRep_iff`). Whether `Φ` is realizable is
read off the same derivations (`coverRep_faithful_iff`). For finitely many names and covers, derivation ends within as
many rounds as there are names (`mem_iterate_coverRound`).
-/

set_option autoImplicit false

universe u

namespace Cascade.Organization.Containment

variable {G : Type u} [Preorder G] {Φ : Set (Set G × Set G)}

/-- An up-set of names that could be the names of one point: it meets the right side of an accepted cover
whenever it meets the left. -/
def Respects (Φ : Set (Set G × Set G)) (S : Set G) : Prop :=
  IsUpperSet S ∧ ∀ φ ∈ Φ, (S ∩ φ.1).Nonempty → (S ∩ φ.2).Nonempty

theorem Respects.sUnion {𝒮 : Set (Set G)} (h : ∀ S ∈ 𝒮, Respects Φ S) : Respects Φ (⋃₀ 𝒮) := by
  refine ⟨isUpperSet_sUnion fun S hS => (h S hS).1, fun φ hφ ⟨g, ⟨S, hS, hg⟩, hg₁⟩ => ?_⟩
  exact ((h S hS).2 φ hφ ⟨g, hg, hg₁⟩).mono (Set.inter_subset_inter_left _ (Set.subset_sUnion_of_mem hS))

/-- The names whose fibre must lie in the union over `R`. -/
inductive CoverDerives (Φ : Set (Set G × Set G)) (R : Set G) : G → Prop
  | base {g} : g ∈ R → CoverDerives Φ R g
  | down {g h} : g ≤ h → CoverDerives Φ R h → CoverDerives Φ R g
  | cover {φ g} : φ ∈ Φ → (∀ r ∈ φ.2, CoverDerives Φ R r) → g ∈ φ.1 → CoverDerives Φ R g

theorem isGreatest_not_coverDerives (Φ : Set (Set G × Set G)) (R : Set G) :
    IsGreatest {S | Respects Φ S ∧ Disjoint S R} {g | ¬ CoverDerives Φ R g} := by
  refine ⟨⟨⟨fun g h hgh hg hh => hg (.down hgh hh), fun φ hφ ⟨g, hg, hgφ⟩ => ?_⟩,
    Set.disjoint_left.2 fun g hg hR => hg (.base hR)⟩, fun S ⟨⟨hu, hS⟩, hd⟩ g hg hD => ?_⟩
  · by_contra h
    exact hg (.cover hφ (fun r hr => by_contra fun hn => h ⟨r, hn, hr⟩) hgφ)
  · induction hD with
    | base hR => exact Set.disjoint_left.1 hd hg hR
    | down hgh _ ih => exact ih (hu hgh hg)
    | cover hφ _ hgφ ih =>
      obtain ⟨r, hr, hrφ⟩ := hS _ hφ ⟨_, hg, hgφ⟩
      exact ih r hrφ hr

theorem respects_point {U : Type u} {F : G → Set U} (hF : Faithful F)
    (hΦ : ∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) (x : U) : Respects Φ {g | x ∈ F g} := by
  refine ⟨(faithful_iff_points.1 hF).1 x, fun φ hφ ⟨g, hx, hg⟩ => ?_⟩
  obtain ⟨r, hr, hxr⟩ := unionF_subset_iff_points.1 (hΦ φ hφ) x ⟨g, hg, hx⟩
  exact ⟨r, hxr, hr⟩

/-- The point `R` lies in the names not derived from `R`. -/
def coverRep (Φ : Set (Set G × Set G)) (g : G) : Set (Set G) := {R | ¬ CoverDerives Φ R g}

theorem coverRep_iff (L R : Set G) :
    unionF (coverRep Φ) L ⊆ unionF (coverRep Φ) R ↔ ∀ g ∈ L, CoverDerives Φ R g := by
  rw [unionF_subset_iff_points]
  refine ⟨fun h g hg => ?_, fun h S ⟨g, hg, hS⟩ => ?_⟩
  · by_contra hn
    obtain ⟨r, hr, hrn⟩ := h R ⟨g, hg, hn⟩
    exact hrn (.base hr)
  · by_contra! hR
    exact (isGreatest_not_coverDerives Φ R).2 ⟨(isGreatest_not_coverDerives Φ S).1.1,
      Set.disjoint_left.2 fun r hr hrR => hR r hrR hr⟩ hS (h g hg)

theorem coverRep_satisfies : ∀ φ ∈ Φ, unionF (coverRep Φ) φ.1 ⊆ unionF (coverRep Φ) φ.2 :=
  fun _ hφ => (coverRep_iff _ _).2 fun _ hg => .cover hφ (fun _ => .base) hg

theorem realizable_iff_separated :
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ ∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ↔
      ∀ g h, ¬ g ≤ h → ∃ S, Respects Φ S ∧ g ∈ S ∧ h ∉ S := by
  refine ⟨fun ⟨U, F, hF, hΦ⟩ g h hgh => ?_, fun H => ⟨_, _, faithful_iff_points.2
    ⟨fun S => (isGreatest_not_coverDerives Φ S).1.1.1, fun g h hgh => ?_⟩, coverRep_satisfies⟩⟩
  · obtain ⟨x, hg, hh⟩ := (faithful_iff_points.1 hF).2 g h hgh
    exact ⟨_, respects_point hF hΦ x, hg, hh⟩
  · obtain ⟨S, hS, hg, hh⟩ := H g h hgh
    exact ⟨{h}, (isGreatest_not_coverDerives Φ {h}).2 ⟨hS, by simpa using hh⟩ hg, fun hn => hn (.base rfl)⟩

theorem coverRep_faithful_iff : Faithful (coverRep Φ) ↔ ∀ g h, CoverDerives Φ {h} g → g ≤ h := by
  refine ⟨fun H g h hD => (H g h).2 ?_, fun H => faithful_iff_points.2
    ⟨fun S => (isGreatest_not_coverDerives Φ S).1.1.1, fun g h hgh => ⟨{h}, mt (H g h) hgh, fun hn => hn (.base rfl)⟩⟩⟩
  simpa [unionF] using (coverRep_iff {g} {h}).2 (by simpa using hD)

theorem coverRep_faithful {U : Type u} {F : G → Set U} (hF : Faithful F)
    (hΦ : ∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) : Faithful (coverRep Φ) := by
  refine coverRep_faithful_iff.2 fun g h hD => by_contra fun hgh => ?_
  obtain ⟨S, hS, hg, hh⟩ := realizable_iff_separated.1 ⟨U, F, hF, hΦ⟩ g h hgh
  exact (isGreatest_not_coverDerives Φ {h}).2 ⟨hS, by simpa using hh⟩ hg hD

theorem entails_iff (h : ∃ (U : Type u) (F : G → Set U), Faithful F ∧ ∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2)
    (L R : Set G) :
    (∀ (U : Type u) (F : G → Set U), Faithful F → (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) →
      unionF F L ⊆ unionF F R) ↔ ∀ g ∈ L, CoverDerives Φ R g := by
  refine ⟨fun H => (coverRep_iff L R).1 (h.elim fun _ ⟨_, hF, hΦ⟩ =>
    H _ _ (coverRep_faithful hF hΦ) coverRep_satisfies), fun H U F hF hΦ =>
    unionF_subset_iff_points.2 fun x ⟨g, hg, hx⟩ => ?_⟩
  by_contra! hR
  exact (isGreatest_not_coverDerives Φ R).2 ⟨respects_point hF hΦ x,
    Set.disjoint_left.2 fun r hr hrR => hR r hrR hr⟩ hx (H g hg)

theorem realizable_with_negations_iff (Ψ : Set (Set G × Set G)) :
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧
      ∀ ψ ∈ Ψ, ¬ unionF F ψ.1 ⊆ unionF F ψ.2) ↔
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ ∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧
      ∀ ψ ∈ Ψ, ∃ S, Respects Φ S ∧ (S ∩ ψ.1).Nonempty ∧ Disjoint S ψ.2 := by
  refine ⟨fun ⟨U, F, hF, hΦ, hΨ⟩ => ⟨⟨U, F, hF, hΦ⟩, fun ψ hψ => ?_⟩, fun ⟨h, hΨ⟩ =>
    ⟨_, _, h.elim fun _ ⟨_, hF, hΦ⟩ => coverRep_faithful hF hΦ, coverRep_satisfies, fun ψ hψ hs => ?_⟩⟩
  · have := hΨ ψ hψ
    rw [unionF_subset_iff_points] at this
    push Not at this
    obtain ⟨x, ⟨g, hg, hx⟩, hR⟩ := this
    exact ⟨_, respects_point hF hΦ x, ⟨g, hx, hg⟩, Set.disjoint_left.2 fun r hr hrR => hR r hrR hr⟩
  · obtain ⟨S, hS, ⟨g, hgS, hg⟩, hd⟩ := hΨ ψ hψ
    exact (isGreatest_not_coverDerives Φ ψ.2).2 ⟨hS, hd⟩ hgS ((coverRep_iff _ _).1 hs g hg)

section Finite

variable [Fintype G] [DecidableEq G] [DecidableLE G]

/-- One round of derivation: add the names below one already derived, and the left side of every cover whose
right side is derived. -/
def coverRound (Φ : Finset (Finset G × Finset G)) (S : Finset G) : Finset G :=
  S ∪ Finset.univ.filter fun g => (∃ h ∈ S, g ≤ h) ∨ ∃ φ ∈ Φ, φ.2 ⊆ S ∧ g ∈ φ.1

theorem mem_coverRound {Φ : Finset (Finset G × Finset G)} {S : Finset G} {g : G} :
    g ∈ coverRound Φ S ↔ g ∈ S ∨ (∃ h ∈ S, g ≤ h) ∨ ∃ φ ∈ Φ, φ.2 ⊆ S ∧ g ∈ φ.1 := by
  simp [coverRound]

theorem mem_iterate_coverRound (Φ : Finset (Finset G × Finset G)) (R : Finset G) (g : G) :
    g ∈ (coverRound Φ)^[Fintype.card G] R ↔
      CoverDerives {ψ | ∃ φ ∈ Φ, ψ = ((φ.1 : Set G), (φ.2 : Set G))} R g := by
  have hsub : ∀ S, S ⊆ coverRound Φ S := fun S => Finset.subset_union_left
  have hmono : Monotone fun n => (coverRound Φ)^[n] R := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']; exact hsub _
  have hfix : (coverRound Φ)^[Fintype.card G + 1] R = (coverRound Φ)^[Fintype.card G] R :=
    Dynamics.FiniteIterates.iterate_eq_of_card_le hmono (Nat.le_succ _)
  rw [Function.iterate_succ_apply'] at hfix
  constructor
  · generalize Fintype.card G = n
    induction n generalizing g with
    | zero => exact fun h => .base h
    | succ n ih =>
      rw [Function.iterate_succ_apply', mem_coverRound]
      rintro (h | ⟨h, hh, hgh⟩ | ⟨φ, hφ, hs, hg⟩)
      exacts [ih g h, .down hgh (ih h hh), .cover ⟨φ, hφ, rfl⟩ (fun r hr => ih r (hs hr)) hg]
  · intro h
    induction h with
    | base h => exact hmono (Nat.zero_le _) h
    | down hgh _ ih => rw [← hfix, mem_coverRound]; exact .inr (.inl ⟨_, ih, hgh⟩)
    | cover hφ _ hg ih =>
      obtain ⟨φ, hφ, rfl⟩ := hφ
      rw [← hfix, mem_coverRound]; exact .inr (.inr ⟨φ, hφ, ih, hg⟩)

end Finite

end Cascade.Organization.Containment
