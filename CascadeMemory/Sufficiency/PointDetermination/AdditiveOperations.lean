import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Assembly
import CascadeMemory.Family.UpperSets.Boundary

/-!
# Point determination of additive family operations

An operation on families that is a union of per-situation contributions (`ext R Γ = ⋃ m ∈ Γ, R m`) is invariant under
equal view images on all subfamilies of `D` iff its contributions are constant on view fibres within `D`
(`ext_descent_iff`; `ext_mono_iff` is the monotone form and `ext_factor_iff` the form with a factor, for which `descend`
serves).  For the singleton contributions `{q m}` this is `field_factors_iff`, and for the gated view constancy is
recognition (`resolves_gate_iff`).

Two additive operations agree on every evidence iff they agree on point evidences (`ext_eq_iff_points`).  Applied to the
columns of a family, the relative Beck–Chevalley equation holds for every outside evidence iff the family amalgamates
(`beckChevalley_iff_amalg`).

For a system of nonempty sets of ambient answers, the intersection of the hitting sets is the set of forced answers
(`sInter_hitting_eq_forced`).  If the forced answers hit the system, the hitting sets form the interval from them to the
ambient set (`hitting_eq_Icc_forced`), and otherwise they form no interval (`hitting_interval_iff_general`).
-/

namespace Cascade.Sufficiency.PointDetermination
open Cascade.Observation Cascade.Answer Cascade.Family Cascade.Sufficiency

section Trunk
variable {M V X : Type}

/-- The additive extension of a set-valued contribution to families. -/
def ext (R : M → Set X) (Γ : Set M) : Set X := {x | ∃ m ∈ Γ, x ∈ R m}

@[simp] theorem ext_singleton (R : M → Set X) (m : M) : PointDetermination.ext R {m} = R m := by
  ext x; simp [PointDetermination.ext]

theorem ext_union (R : M → Set X) (Γ Δ : Set M) :
    PointDetermination.ext R (Γ ∪ Δ) = PointDetermination.ext R Γ ∪ PointDetermination.ext R Δ := by
  ext x; constructor
  · rintro ⟨m, hm | hm, hx⟩
    · exact Or.inl ⟨m, hm, hx⟩
    · exact Or.inr ⟨m, hm, hx⟩
  · rintro (⟨m, hm, hx⟩ | ⟨m, hm, hx⟩)
    · exact ⟨m, Or.inl hm, hx⟩
    · exact ⟨m, Or.inr hm, hx⟩

theorem ext_mono_iff {D : Set M} {α : M → V} {R : M → Set X} :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ ⊆ α '' Γ₂ → ext R Γ₁ ⊆ ext R Γ₂) ↔ Resolves D α R := by
  constructor
  · intro h m hm m' hm' e
    have s1 := h {m} (Set.singleton_subset_iff.2 hm) {m'} (Set.singleton_subset_iff.2 hm')
      (by rw [Set.image_singleton, Set.image_singleton, e])
    have s2 := h {m'} (Set.singleton_subset_iff.2 hm') {m} (Set.singleton_subset_iff.2 hm)
      (by rw [Set.image_singleton, Set.image_singleton, e])
    simp only [ext_singleton] at s1 s2
    exact le_antisymm s1 s2
  · intro h Γ hΓ Γ' hΓ' e' x ⟨m, hm, hx⟩
    obtain ⟨m', hm', hα⟩ := e' ⟨m, hm, rfl⟩
    exact ⟨m', hm', (h m' (hΓ' hm') m (hΓ hm) hα) ▸ hx⟩

theorem ext_descent_iff {D : Set M} {α : M → V} {R : M → Set X} :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = α '' Γ₂ → ext R Γ₁ = ext R Γ₂) ↔ Resolves D α R := by
  constructor
  · intro h m hm m' hm' e
    have := h {m} (Set.singleton_subset_iff.2 hm) {m'} (Set.singleton_subset_iff.2 hm')
      (by rw [Set.image_singleton, Set.image_singleton, e])
    simpa using this
  · intro h Γ₁ h₁ Γ₂ h₂ e
    exact le_antisymm (ext_mono_iff.2 h Γ₁ h₁ Γ₂ h₂ e.le) (ext_mono_iff.2 h Γ₂ h₂ Γ₁ h₁ e.ge)

/-- The canonical (choice-free) descended operation on view images. -/
def descend (D : Set M) (α : M → V) (R : M → Set X) (S : Set V) : Set X :=
  {x | ∃ m ∈ D, α m ∈ S ∧ x ∈ R m}

theorem descend_apply {D : Set M} {α : M → V} {R : M → Set X} (h : Resolves D α R)
    {Γ : Set M} (hΓ : Γ ⊆ D) : descend D α R (α '' Γ) = PointDetermination.ext R Γ := by
  ext x; constructor
  · rintro ⟨m, hm, ⟨m0, hm0, hα⟩, hx⟩
    exact ⟨m0, hm0, (h m hm m0 (hΓ hm0) hα.symm) ▸ hx⟩
  · rintro ⟨m, hm, hx⟩
    exact ⟨m, hΓ hm, ⟨m, hm, rfl⟩, hx⟩

theorem ext_factor_iff {D : Set M} {α : M → V} {R : M → Set X} :
    (∃ Φ : Set V → Set X, ∀ Γ ⊆ D, Φ (α '' Γ) = ext R Γ) ↔ Resolves D α R := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ext_descent_iff.1 fun Γ₁ h₁ Γ₂ h₂ e => by rw [← hΦ Γ₁ h₁, ← hΦ Γ₂ h₂, e]
  · intro h
    exact ⟨descend D α R, fun Γ hΓ => descend_apply h hΓ⟩

end Trunk

/-! ## Fields and survivors -/
section Corollaries
variable {M V A : Type}

theorem field_eq_ext (Γ : Set M) (q : M → A) : Field Γ q = PointDetermination.ext (fun m => {q m}) Γ := by
  ext a; constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩

theorem resolves_singleton_iff {D : Set M} {α : M → V} {q : M → A} :
    Resolves D α (fun m => ({q m} : Set A)) ↔ Resolves D α q :=
  ⟨fun h m hm m' hm' e => Set.singleton_eq_singleton_iff.1 (h m hm m' hm' e),
   fun h m hm m' hm' e => by simp only [h m hm m' hm' e]⟩

theorem field_factors_iff {D : Set M} {α : M → V} {q : M → A} :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = α '' Γ₂ → Field Γ₁ q = Field Γ₂ q) ↔ Resolves D α q := by
  simp only [field_eq_ext]
  exact ext_descent_iff.trans resolves_singleton_iff

theorem image_restrict_eq_ext (α : M → V) (e : M → Prop) (Γ : Set M) :
    α '' restrict Γ e = PointDetermination.ext (fun m => {v | v = α m ∧ e m}) Γ := by
  ext v; constructor
  · rintro ⟨m, ⟨hm, he⟩, rfl⟩; exact ⟨m, hm, rfl, he⟩
  · rintro ⟨m, hm, rfl, he⟩; exact ⟨m, ⟨hm, he⟩, rfl⟩

theorem resolves_gate_iff {D : Set M} {α : M → V} {e : M → Prop} :
    Resolves D α (fun m => {v | v = α m ∧ e m}) ↔ Recognizes D α e := by
  constructor
  · intro h m hm m' hm' hα
    have hs : {v | v = α m ∧ e m} = {v | v = α m' ∧ e m'} := h m hm m' hm' hα
    constructor
    · intro he
      have : α m' ∈ {v | v = α m ∧ e m} := ⟨hα.symm, he⟩
      rw [hs] at this; exact this.2
    · intro he
      have : α m ∈ {v | v = α m' ∧ e m'} := ⟨hα, he⟩
      rw [← hs] at this; exact this.2
  · intro h m hm m' hm' hα
    ext v; constructor
    · rintro ⟨rfl, he⟩; exact ⟨hα, (h m hm m' hm' hα).1 he⟩
    · rintro ⟨rfl, he⟩; exact ⟨hα.symm, (h m hm m' hm' hα).2 he⟩


end Corollaries

/-! ## Amalgamation -/
section Amalgamation
variable {M X Y I : Type} {Γ : Set M}
open Cascade.Assembly

theorem ext_eq_iff_points {Y X : Type} (R R' : Y → Set X) :
    (∀ O : Set Y, ext R O = ext R' O) ↔ ∀ y, R y = R' y :=
  ⟨fun h y => by simpa using h {y}, fun h O => by simp only [ext, h]⟩

/-- Column of the family at outside part `y`: the inside parts co-occurring with it. -/
def col (S : PreSurgery Γ X Y I) (y : Y) : Set X := {x | ∃ m ∈ Γ, S.ins m = x ∧ S.out m = y}

/-- What the interface predicts at outside part `y`: occurring inside parts matching it, if `y`
occurs. -/
def predicted (S : PreSurgery Γ X Y I) (y : Y) : Set X :=
  {x | (∃ m ∈ Γ, S.out m = y) ∧ (∃ m ∈ Γ, S.ins m = x) ∧ S.ι x = S.κ y}

theorem ins_image_conditioned (S : PreSurgery Γ X Y I) (O : Set Y) :
    S.ins '' {m | m ∈ Γ ∧ S.out m ∈ O} = PointDetermination.ext (col S) O := by
  ext x; constructor
  · rintro ⟨m, ⟨hm, hO⟩, rfl⟩; exact ⟨S.out m, hO, m, hm, rfl, rfl⟩
  · rintro ⟨y, hy, m, hm, rfl, rfl⟩; exact ⟨m, ⟨hm, hy⟩, rfl⟩

theorem col_eq_predicted_iff (S : PreSurgery Γ X Y I) :
    (∀ y, col S y = predicted S y) ↔ Amalg S := by
  constructor
  · intro h m hm m' hm' e
    have hx : S.ins m ∈ predicted S (S.out m') := ⟨⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, e⟩
    rw [← h] at hx
    obtain ⟨m'', hm'', e1, e2⟩ := hx
    exact ⟨m'', hm'', e1, e2⟩
  · intro hA y
    ext x; constructor
    · rintro ⟨m, hm, rfl, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, e⟩
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' e
      exact ⟨m'', hm'', e1, e2⟩

theorem beckChevalley_iff_amalg (S : PreSurgery Γ X Y I) :
    (∀ O : Set Y, S.ins '' {m | m ∈ Γ ∧ S.out m ∈ O} = ext (predicted S) O) ↔ Amalg S := by
  simp only [ins_image_conditioned]
  exact (ext_eq_iff_points _ _).trans (col_eq_predicted_iff S)

end Amalgamation

/-! ## Hitting families -/
section Hitting
open Family.UpperSets.Boundary (blocker)
variable {X : Type*}

/-- The forced answers: those forming a singleton member of the system. -/
def forced (𝒜 : Set (Set X)) : Set X := {x | ({x} : Set X) ∈ 𝒜}

/-- The hitting family inside an ambient set `U`. -/
def hitting (𝒜 : Set (Set X)) (U : Set X) : Set (Set X) := {F | F ⊆ U ∧ F ∈ blocker 𝒜}

theorem univ_mem_hitting {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U ∧ A.Nonempty) : U ∈ hitting 𝒜 U :=
  ⟨le_rfl, fun A hA => by obtain ⟨a, ha⟩ := (h𝒜 A hA).2; exact ⟨a, ha, (h𝒜 A hA).1 ha⟩⟩

theorem sInter_hitting_eq_forced {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U ∧ A.Nonempty) : ⋂₀ hitting 𝒜 U = forced 𝒜 := by
  ext x; constructor
  · intro hx
    by_contra hnf
    have hhit : U \ {x} ∈ hitting 𝒜 U := by
      refine ⟨fun a ha => ha.1, fun A hA => ?_⟩
      by_contra hno
      have hsub : A ⊆ {x} := fun a ha => by
        by_contra hax
        exact hno ⟨a, ha, (h𝒜 A hA).1 ha, hax⟩
      have hAx : A = {x} := by
        obtain ⟨a, ha⟩ := (h𝒜 A hA).2
        have hax := hsub ha
        rw [Set.mem_singleton_iff] at hax; subst hax
        exact le_antisymm hsub (Set.singleton_subset_iff.2 ha)
      apply hnf
      show ({x} : Set X) ∈ 𝒜
      rw [← hAx]; exact hA
    exact (hx _ hhit).2 rfl
  · intro hx F ⟨_, hF⟩
    obtain ⟨a, ha, haF⟩ := hF {x} hx
    rw [Set.mem_singleton_iff] at ha; subst ha; exact haF

theorem hitting_eq_Icc_forced {𝒜 : Set (Set X)} {U : Set X} (h𝒜 : ∀ B ∈ 𝒜, B ⊆ U ∧ B.Nonempty)
    (hf : forced 𝒜 ∈ blocker 𝒜) : hitting 𝒜 U = Set.Icc (forced 𝒜) U := by
  ext F; constructor
  · intro hF
    exact ⟨(sInter_hitting_eq_forced h𝒜) ▸ Set.sInter_subset_of_mem hF, hF.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun B hB => ?_⟩
    obtain ⟨a, ha, haf⟩ := hf B hB
    exact ⟨a, ha, h1 haf⟩

theorem hitting_interval_iff_general {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U ∧ A.Nonempty) :
    (∃ L H, hitting 𝒜 U = Set.Icc L H) ↔ forced 𝒜 ∈ blocker 𝒜 := by
  refine ⟨fun ⟨L, H, h⟩ => ?_, fun hf => ⟨_, _, hitting_eq_Icc_forced h𝒜 hf⟩⟩
  have hU : U ∈ Set.Icc L H := h ▸ univ_mem_hitting h𝒜
  have hL : L ∈ hitting 𝒜 U := h ▸ ⟨le_rfl, hU.1.trans hU.2⟩
  have e : L = forced 𝒜 := by
    rw [← sInter_hitting_eq_forced h𝒜, h]
    exact (Set.subset_sInter fun F (hF : F ∈ Set.Icc L H) => hF.1).antisymm
      (Set.sInter_subset_of_mem ⟨le_rfl, hU.1.trans hU.2⟩)
  exact e ▸ hL.2

theorem hitting_interval_iff {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U ∧ A.Nonempty) :
    (∃ L, hitting 𝒜 U = Set.Icc L U) ↔ forced 𝒜 ∈ blocker 𝒜 :=
  ⟨fun ⟨L, h⟩ => (hitting_interval_iff_general h𝒜).1 ⟨L, U, h⟩, fun hf => ⟨_, hitting_eq_Icc_forced h𝒜 hf⟩⟩

end Hitting
end Cascade.Sufficiency.PointDetermination
