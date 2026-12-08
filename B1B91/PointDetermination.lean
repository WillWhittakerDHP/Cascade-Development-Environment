import Cascade.Sufficiency
import Cascade.Observation
import Cascade.Assembly

/-!
# B1-B91 — point determination of additive family operations

Research Lean, not adopted.  Built on Cascade 1.0.1.

The trunk: an operation on families that is a union of per-situation contributions
(`ext R Γ = ⋃ m ∈ Γ, R m`) is invariant under equal view images on all subfamilies of `D`
iff its contributions are constant on view fibres within `D`.  This is RR-06's
`SupplyRecovery.every_image_iff`; here it is restated with a choice-free factor form, a
monotone form, and the Book I results that are its specializations derived as corollaries.

Second principle: two additive operations agree on every evidence iff they agree on point
evidences.  Amalgamation's relative Beck–Chevalley / field-locality characterizations are this
principle applied to the column map of the family.

Third: attainable families computed as hitting families of a fibre system are intervals exactly
when the forced answers hit the system.
-/

namespace B1B91
open Cascade.Observation Cascade.Answer Cascade.Family Cascade.Sufficiency

section Trunk
variable {M V X : Type}

/-- The additive extension of a set-valued contribution to families. -/
def ext (R : M → Set X) (Γ : Set M) : Set X := {x | ∃ m ∈ Γ, x ∈ R m}

@[simp] theorem ext_singleton (R : M → Set X) (m : M) : ext R {m} = R m := by
  ext x; simp [ext]

theorem ext_union (R : M → Set X) (Γ Δ : Set M) : ext R (Γ ∪ Δ) = ext R Γ ∪ ext R Δ := by
  ext x; constructor
  · rintro ⟨m, hm | hm, hx⟩
    · exact Or.inl ⟨m, hm, hx⟩
    · exact Or.inr ⟨m, hm, hx⟩
  · rintro (⟨m, hm, hx⟩ | ⟨m, hm, hx⟩)
    · exact ⟨m, Or.inl hm, hx⟩
    · exact ⟨m, Or.inr hm, hx⟩

/-- **Monotone point determination.** -/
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

/-- **The trunk (additive descent).**  Equal view images give equal additive outputs on all
subfamilies of `D` iff the contributions are fibre-constant on `D`.  (= RR-06
`SupplyRecovery.every_image_iff`.) -/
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

/-- Under fibre constancy, the canonical descended operation computes the additive output from the
view image. -/
theorem descend_apply {D : Set M} {α : M → V} {R : M → Set X} (h : Resolves D α R)
    {Γ : Set M} (hΓ : Γ ⊆ D) : descend D α R (α '' Γ) = ext R Γ := by
  ext x; constructor
  · rintro ⟨m, hm, ⟨m0, hm0, hα⟩, hx⟩
    exact ⟨m0, hm0, (h m hm m0 (hΓ hm0) hα.symm) ▸ hx⟩
  · rintro ⟨m, hm, hx⟩
    exact ⟨m, hΓ hm, ⟨m, hm, rfl⟩, hx⟩

/-- **Factor form of the trunk**, with an explicit choice-free factor (`descend`). -/
theorem ext_factor_iff {D : Set M} {α : M → V} {R : M → Set X} :
    (∃ Φ : Set V → Set X, ∀ Γ ⊆ D, Φ (α '' Γ) = ext R Γ) ↔ Resolves D α R := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ext_descent_iff.1 fun Γ₁ h₁ Γ₂ h₂ e => by rw [← hΦ Γ₁ h₁, ← hΦ Γ₂ h₂, e]
  · intro h
    exact ⟨descend D α R, fun Γ hΓ => descend_apply h hΓ⟩

end Trunk

/-! ## Corollaries: the Book I specializations -/
section Corollaries
variable {M V A : Type}

/-- The field is the additive extension of the singleton answer. -/
theorem field_eq_ext (Γ : Set M) (q : M → A) : Field Γ q = ext (fun m => {q m}) Γ := by
  ext a; constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩

theorem resolves_singleton_iff {D : Set M} {α : M → V} {q : M → A} :
    Resolves D α (fun m => ({q m} : Set A)) ↔ Resolves D α q :=
  ⟨fun h m hm m' hm' e => Set.singleton_eq_singleton_iff.1 (h m hm m' hm' e),
   fun h m hm m' hm' e => by simp only [h m hm m' hm' e]⟩

/-- **Corollary (B1-A03 `field_factors_iff`).**  Field factorization through the image map on all
subfamilies is pointwise resolving. -/
theorem field_factors_iff {D : Set M} {α : M → V} {q : M → A} :
    (∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = α '' Γ₂ → Field Γ₁ q = Field Γ₂ q) ↔ Resolves D α q := by
  simp only [field_eq_ext]
  exact ext_descent_iff.trans resolves_singleton_iff

/-- The survivors' image is the additive extension of the gated view. -/
theorem image_restrict_eq_ext (α : M → V) (e : M → Prop) (Γ : Set M) :
    α '' restrict Γ e = ext (fun m => {v | v = α m ∧ e m}) Γ := by
  ext v; constructor
  · rintro ⟨m, ⟨hm, he⟩, rfl⟩; exact ⟨m, hm, rfl, he⟩
  · rintro ⟨m, hm, rfl, he⟩; exact ⟨m, ⟨hm, he⟩, rfl⟩

/-- Fibre constancy of the gated view is recognition. -/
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

/-- **Corollary (adopted `Cascade.Sufficiency.image_update_iff`, same statement).**  Exact image
update is the trunk's factor form for the gated view. -/
theorem image_update_iff' (D : Set M) (α : M → V) (e : M → Prop) :
    (∃ Φ : Set V → Set V, ∀ Γ ⊆ D, Φ (α '' Γ) = α '' restrict Γ e) ↔ Recognizes D α e := by
  simp only [image_restrict_eq_ext]
  exact ext_factor_iff.trans resolves_gate_iff

end Corollaries

/-! ## Point determination along evidence: amalgamation -/
section Amalgamation
variable {M X Y I : Type} {Γ : Set M}
open Cascade.Assembly

/-- Two additive operations on evidences agree on every evidence iff they agree on points. -/
theorem ext_eq_iff_points {Y X : Type} (R R' : Y → Set X) :
    (∀ O : Set Y, ext R O = ext R' O) ↔ ∀ y, R y = R' y :=
  ⟨fun h y => by simpa using h {y}, fun h O => by simp only [ext, h]⟩

/-- Column of the family at outside part `y`: the inside parts co-occurring with it. -/
def col (S : PreSurgery Γ X Y I) (y : Y) : Set X := {x | ∃ m ∈ Γ, S.ins m = x ∧ S.out m = y}

/-- What the interface predicts at outside part `y`: occurring inside parts matching it, if `y`
occurs. -/
def predicted (S : PreSurgery Γ X Y I) (y : Y) : Set X :=
  {x | (∃ m ∈ Γ, S.out m = y) ∧ (∃ m ∈ Γ, S.ins m = x) ∧ S.ι x = S.κ y}

/-- Outside-conditioned inside image is additive in the outside evidence. -/
theorem ins_image_conditioned (S : PreSurgery Γ X Y I) (O : Set Y) :
    S.ins '' {m | m ∈ Γ ∧ S.out m ∈ O} = ext (col S) O := by
  ext x; constructor
  · rintro ⟨m, ⟨hm, hO⟩, rfl⟩; exact ⟨S.out m, hO, m, hm, rfl, rfl⟩
  · rintro ⟨y, hy, m, hm, rfl, rfl⟩; exact ⟨m, ⟨hm, hy⟩, rfl⟩

/-- Points of the column equation are amalgamation. -/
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

/-- **Relative Beck–Chevalley is amalgamation, by point determination.**  For every outside
evidence `O`, the outside-conditioned inside image equals the interface prediction from `O` iff the
family amalgamates. -/
theorem beckChevalley_iff_amalg (S : PreSurgery Γ X Y I) :
    (∀ O : Set Y, S.ins '' {m | m ∈ Γ ∧ S.out m ∈ O} = ext (predicted S) O) ↔ Amalg S := by
  simp only [ins_image_conditioned]
  exact (ext_eq_iff_points _ _).trans (col_eq_predicted_iff S)

end Amalgamation

/-! ## Attainable families as hitting families: when are they intervals? -/
section Hitting
variable {X : Type}

/-- `F` meets every set of the fibre system. -/
def Hits (𝒜 : Set (Set X)) (F : Set X) : Prop := ∀ A ∈ 𝒜, ∃ x ∈ A, x ∈ F

/-- The forced answers: those forming a singleton member of the system. -/
def forced (𝒜 : Set (Set X)) : Set X := {x | ({x} : Set X) ∈ 𝒜}

/-- The hitting family inside an ambient set `U`. -/
def hitting (𝒜 : Set (Set X)) (U : Set X) : Set (Set X) := {F | F ⊆ U ∧ Hits 𝒜 F}

theorem univ_mem_hitting {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U ∧ A.Nonempty) : U ∈ hitting 𝒜 U :=
  ⟨le_rfl, fun A hA => by obtain ⟨a, ha⟩ := (h𝒜 A hA).2; exact ⟨a, ha, (h𝒜 A hA).1 ha⟩⟩

/-- **The meet of all hitting sets is the forced set** (members nonempty, inside `U`). -/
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

/-- **When a hitting family is an interval.**  The hitting family is an order interval of subsets of
`U` iff the forced answers themselves hit the system; it is then `[forced, U]`. -/
theorem hitting_interval_iff {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : ∀ A ∈ 𝒜, A ⊆ U ∧ A.Nonempty) :
    (∃ L, hitting 𝒜 U = Set.Icc L U) ↔ Hits 𝒜 (forced 𝒜) := by
  have hle : ∀ F ∈ hitting 𝒜 U, forced 𝒜 ⊆ F := fun F hF =>
    (sInter_hitting_eq_forced h𝒜) ▸ Set.sInter_subset_of_mem hF
  constructor
  · rintro ⟨L, hL⟩
    have hU := univ_mem_hitting h𝒜
    have hLU : L ⊆ U := by rw [hL] at hU; exact hU.1
    have hLmem : L ∈ hitting 𝒜 U := by rw [hL]; exact ⟨le_rfl, hLU⟩
    have hLf : L ⊆ forced 𝒜 := by
      rw [← sInter_hitting_eq_forced h𝒜]
      intro x hx F hF
      rw [hL] at hF
      exact hF.1 hx
    intro A hA
    obtain ⟨a, ha, haL⟩ := hLmem.2 A hA
    exact ⟨a, ha, hLf haL⟩
  · intro hf
    refine ⟨forced 𝒜, Set.ext fun F => ⟨fun hF => ⟨hle F hF, hF.1⟩, fun ⟨h1, h2⟩ => ⟨h2, ?_⟩⟩⟩
    intro A hA
    obtain ⟨a, ha, haf⟩ := hf A hA
    exact ⟨a, ha, h1 haf⟩

end Hitting
end B1B91
