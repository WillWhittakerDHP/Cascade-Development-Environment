import CascadeMemory.Sufficiency.PointDetermination.AdditiveOperations
import CascadeMemory.Observation.FibreConstancy.Limits
import Cascade.Substitution
import Cascade.Assembly
import Cascade.Answer.Readings


/-!
# Fields at a fixed image, point evidences, hitting families

The fields attained by the subfamilies of `D` with one given view image `S` are the hitting family of the fibre system
over `S` (`attainable_eq_hitting`); so are the possible updated fields, with the fibre system of the update
(`updated_eq_hitting`).  For `S ⊆ α '' D`, uniqueness at `S` asks that every answer over `S` be pinned on
*some* fibre over `S` (`uniqueAt_iff_pinned`).  Resolving on the situations over `S` asks that it be pinned on *its
own* fibre (`resolves_sat_iff_own`), and this is uniqueness at every sub-image of `S` (`resolves_sat_iff_uniqueAt_sub`),
which uniqueness at `S` does not give (`uniqueAt_not_sub`) unless some subfamily with image `S` has at most one answer
(`uniqueAt_iff_resolves_sat_of_subsingleton`).  Resolving on `D` is uniqueness at every image
(`resolves_iff_uniqueAt_all`).  Replaceability is uniqueness at one image (`replaceable_iff_uniqueAt`).

The two sides of the field equation for one question are images of additive extensions, of the column map and of the
predicted columns (`fieldEq_lhs`, `fieldEq_rhs`).  An `example` derives from this that the equations hold iff the family
amalgamates (`Assembly.LocalAmalgamation.fieldEqQ_iff_amalg`).

For `S ⊆ α '' D`, the attainable fields are an interval up to the ambient answers iff the forced answers, those that
are the only answer on some fibre of the system, hit every fibre of the system (`attainable_interval_iff`).  The same
equivalence holds for the possible updated fields, with the fibre system of the update (`updated_interval_iff`); under a
sufficient view they are always an interval (`updated_fields_eq_Icc`).  If every stratum member has a reading within its
contract, it holds for the possible fields of multi-readings, with the fibre system of the reading space
(`reading_interval_iff`).
-/

namespace Cascade.Sufficiency.PointDetermination.Ladder
open Cascade.Observation Cascade.Answer Cascade.Family Cascade.Sufficiency
open Sufficiency.PointDetermination
open Family.UpperSets.Boundary (blocker)

/-! ## 1. One question at a fixed image -/
section Ladder
variable {M V A : Type}

/-- The fields attained by subfamilies of `D` whose view image is `S`. -/
def attainable (D : Set M) (α : M → V) (q : M → A) (S : Set V) : Set (Set A) :=
  {F | ∃ Γ ⊆ D, α '' Γ = S ∧ Field Γ q = F}

/-- The answers on the fibre of `D` over the view `s`. -/
def fibreField (D : Set M) (α : M → V) (q : M → A) (s : V) : Set A :=
  q '' {m | m ∈ D ∧ α m = s}

/-- The fibre system over `S`. -/
def fibres (D : Set M) (α : M → V) (q : M → A) (S : Set V) : Set (Set A) :=
  {B | ∃ s ∈ S, fibreField D α q s = B}

/-- The ambient answers: those of the saturated family over `S`. -/
def amb (D : Set M) (α : M → V) (q : M → A) (S : Set V) : Set A :=
  q '' {m | m ∈ D ∧ α m ∈ S}

/-- The field is determined by the view image *at the one image `S`*. -/
def UniqueAt (D : Set M) (α : M → V) (q : M → A) (S : Set V) : Prop :=
  ∀ Γ₁ ⊆ D, ∀ Γ₂ ⊆ D, α '' Γ₁ = S → α '' Γ₂ = S → Field Γ₁ q = Field Γ₂ q

variable {D : Set M} {α : M → V} {q : M → A} {S : Set V}

theorem fibres_wf (hS : S ⊆ α '' D) :
    ∀ B ∈ fibres D α q S, B ⊆ amb D α q S ∧ B.Nonempty := by
  rintro B ⟨s, hs, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨m, ⟨hm, rfl⟩, rfl⟩; exact ⟨m, ⟨hm, hs⟩, rfl⟩
  · obtain ⟨m, hm, rfl⟩ := hS hs; exact ⟨q m, m, ⟨hm, rfl⟩, rfl⟩

theorem attainable_eq_hitting :
    attainable D α q S = hitting (fibres D α q S) (amb D α q S) := by
  ext F; constructor
  · rintro ⟨Γ, hΓ, rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨m, hm, rfl⟩; exact ⟨m, ⟨hΓ hm, m, hm, rfl⟩, rfl⟩
    · rintro B ⟨s, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨q m, ⟨m, ⟨hΓ hm, rfl⟩, rfl⟩, m, hm, rfl⟩
  · rintro ⟨hF, hhit⟩
    refine ⟨{m | m ∈ D ∧ α m ∈ S ∧ q m ∈ F}, fun m hm => hm.1, ?_, ?_⟩
    · ext s; constructor
      · rintro ⟨m, ⟨-, hs, -⟩, rfl⟩; exact hs
      · intro hs
        obtain ⟨a, ⟨m, ⟨hm, hms⟩, rfl⟩, haF⟩ := hhit _ ⟨s, hs, rfl⟩
        exact ⟨m, ⟨hm, by rw [hms]; exact hs, haF⟩, hms⟩
    · ext a; constructor
      · rintro ⟨m, ⟨-, -, h⟩, rfl⟩; exact h
      · intro ha
        obtain ⟨m, ⟨hm, hs⟩, rfl⟩ := hF ha
        exact ⟨m, ⟨hm, hs, ha⟩, rfl⟩

theorem attainable_interval_iff (hS : S ⊆ α '' D) :
    (∃ L, attainable D α q S = Set.Icc L (amb D α q S)) ↔
      forced (fibres D α q S) ∈ blocker (fibres D α q S) := by
  rw [attainable_eq_hitting]; exact hitting_interval_iff (fibres_wf hS)

theorem attainable_eq_Icc_forced (hS : S ⊆ α '' D)
    (hf : forced (fibres D α q S) ∈ blocker (fibres D α q S)) :
    attainable D α q S = Set.Icc (forced (fibres D α q S)) (amb D α q S) := by
  rw [attainable_eq_hitting]; exact hitting_eq_Icc_forced (fibres_wf hS) hf

theorem amb_mem_attainable (hS : S ⊆ α '' D) : amb D α q S ∈ attainable D α q S := by
  rw [attainable_eq_hitting]; exact univ_mem_hitting (fibres_wf hS)

theorem uniqueAt_iff_forced_eq (hS : S ⊆ α '' D) :
    UniqueAt D α q S ↔ forced (fibres D α q S) = amb D α q S := by
  have hsI := sInter_hitting_eq_forced (fibres_wf (q := q) hS)
  have hU := amb_mem_attainable (q := q) hS
  constructor
  · intro hu
    rw [← hsI]
    apply le_antisymm
    · exact Set.sInter_subset_of_mem (by rw [← attainable_eq_hitting]; exact hU)
    · intro a ha F hF
      rw [← attainable_eq_hitting] at hF
      obtain ⟨Γ₁, h₁, i₁, rfl⟩ := hF
      obtain ⟨Γ₂, h₂, i₂, e₂⟩ := hU
      rw [hu Γ₁ h₁ Γ₂ h₂ i₁ i₂, e₂]; exact ha
  · intro hfe Γ₁ h₁ Γ₂ h₂ i₁ i₂
    have key : ∀ Γ ⊆ D, α '' Γ = S → Field Γ q = amb D α q S := by
      intro Γ hΓ iΓ
      have hmem : Field Γ q ∈ hitting (fibres D α q S) (amb D α q S) := by
        rw [← attainable_eq_hitting]; exact ⟨Γ, hΓ, iΓ, rfl⟩
      apply le_antisymm hmem.1
      rw [← hfe, ← hsI]; exact Set.sInter_subset_of_mem hmem
    rw [key Γ₁ h₁ i₁, key Γ₂ h₂ i₂]

theorem fibreField_eq_singleton_iff {s : V} (hs : s ∈ α '' D) (a : A) :
    fibreField D α q s = {a} ↔ ∀ n ∈ D, α n = s → q n = a := by
  constructor
  · intro h n hn hns
    have : q n ∈ fibreField D α q s := ⟨n, ⟨hn, hns⟩, rfl⟩
    rw [h] at this; exact this
  · intro h
    ext b; constructor
    · rintro ⟨n, ⟨hn, hns⟩, rfl⟩; exact h n hn hns
    · rintro rfl
      obtain ⟨n, hn, hns⟩ := hs
      exact ⟨n, ⟨hn, hns⟩, h n hn hns⟩

theorem uniqueAt_iff_pinned (hS : S ⊆ α '' D) :
    UniqueAt D α q S ↔ ∀ m ∈ D, α m ∈ S → ∃ s ∈ S, ∀ n ∈ D, α n = s → q n = q m := by
  rw [uniqueAt_iff_forced_eq hS]
  constructor
  · intro h m hm hmS
    have : q m ∈ forced (fibres D α q S) := by rw [h]; exact ⟨m, ⟨hm, hmS⟩, rfl⟩
    obtain ⟨s, hs, hB⟩ := this
    exact ⟨s, hs, (fibreField_eq_singleton_iff (hS hs) _).1 hB⟩
  · intro h
    apply le_antisymm
    · intro a ha
      exact ((fibres_wf hS) _ ha).1 rfl
    · rintro _ ⟨m, ⟨hm, hmS⟩, rfl⟩
      obtain ⟨s, hs, hp⟩ := h m hm hmS
      exact ⟨s, hs, (fibreField_eq_singleton_iff (hS hs) _).2 hp⟩

theorem resolves_sat_iff_own :
    Resolves (D ∩ α ⁻¹' S) α q ↔ ∀ m ∈ D, α m ∈ S → ∀ n ∈ D, α n = α m → q n = q m := by
  constructor
  · intro h m hm hmS n hn hnm
    exact h n ⟨hn, by rw [Set.mem_preimage, hnm]; exact hmS⟩ m ⟨hm, hmS⟩ hnm
  · intro h m hm m' hm' e
    exact (h m' hm'.1 hm'.2 m hm.1 e)

theorem resolves_sat_iff_uniqueAt_sub :
    Resolves (D ∩ α ⁻¹' S) α q ↔ ∀ S' ⊆ S, UniqueAt D α q S' := by
  rw [← field_factors_iff]
  constructor
  · intro h S' hS' Γ₁ h₁ Γ₂ h₂ i₁ i₂
    have sub : ∀ Γ ⊆ D, α '' Γ = S' → Γ ⊆ D ∩ α ⁻¹' S := fun Γ hΓ iΓ m hm =>
      ⟨hΓ hm, hS' (iΓ ▸ ⟨m, hm, rfl⟩)⟩
    exact h Γ₁ (sub Γ₁ h₁ i₁) Γ₂ (sub Γ₂ h₂ i₂) (i₁.trans i₂.symm)
  · intro h Γ₁ h₁ Γ₂ h₂ e
    refine h (α '' Γ₁) ?_ Γ₁ (fun m hm => (h₁ hm).1) Γ₂ (fun m hm => (h₂ hm).1) rfl e.symm
    rintro _ ⟨m, hm, rfl⟩; exact (h₁ hm).2

theorem resolves_iff_uniqueAt_all :
    Resolves D α q ↔ ∀ S ⊆ α '' D, UniqueAt D α q S := by
  have hD : D ∩ α ⁻¹' (α '' D) = D :=
    Set.inter_eq_left.2 fun m hm => ⟨m, hm, rfl⟩
  rw [← resolves_sat_iff_uniqueAt_sub, hD]

theorem uniqueAt_iff_resolves_sat_of_subsingleton (hS : S ⊆ α '' D) {Γ₀ : Set M}
    (h₀ : Γ₀ ⊆ D) (i₀ : α '' Γ₀ = S) (hsub : (Field Γ₀ q).Subsingleton) :
    UniqueAt D α q S ↔ Resolves (D ∩ α ⁻¹' S) α q := by
  constructor
  · intro hu m hm m' hm' _
    have isat : α '' (D ∩ α ⁻¹' S) = S := by
      apply le_antisymm
      · rintro _ ⟨n, hn, rfl⟩; exact hn.2
      · intro s hs
        obtain ⟨n, hn, rfl⟩ := hS hs
        exact ⟨n, ⟨hn, hs⟩, rfl⟩
    have he := hu _ Set.inter_subset_left Γ₀ h₀ isat i₀
    have a1 : q m ∈ Field Γ₀ q := he ▸ ⟨m, hm, rfl⟩
    have a2 : q m' ∈ Field Γ₀ q := he ▸ ⟨m', hm', rfl⟩
    exact hsub a1 a2
  · intro h
    exact (resolves_sat_iff_uniqueAt_sub.1 h) S le_rfl

end Ladder

/-! ### Replaceability -/
section Replace
variable {M V A : Type}


theorem replaceable_iff_uniqueAt {Γ Rest : Set M} {v : M → V} {q : M → A} {a : A}
    (hΓ : Γ ⊆ Rest) (hd : Field.Determined Γ q a) :
    Cascade.Substitution.Replaceable Set.univ Γ Rest v q ↔ UniqueAt Rest v q (v '' Γ) :=
  (FibreConstancy.Limits.replaceable_univ_iff_resolves_sat hΓ hd).trans
    (uniqueAt_iff_resolves_sat_of_subsingleton (Set.image_mono hΓ) hΓ rfl
      (Field.determined_iff.1 hd ▸ Set.subsingleton_singleton)).symm

theorem uniqueAt_not_sub :
    UniqueAt Set.univ FibreConstancy.Limits.v4 FibreConstancy.Limits.q4 (FibreConstancy.Limits.v4 '' Set.univ) ∧
      ¬ ∀ S' ⊆ FibreConstancy.Limits.v4 '' Set.univ,
        UniqueAt Set.univ FibreConstancy.Limits.v4 FibreConstancy.Limits.q4 S' := by
  obtain ⟨h1, h2⟩ := FibreConstancy.Limits.family_fibre_const_not_pointwise
  refine ⟨fun Γ₁ _ Γ₂ _ i₁ i₂ => (h1 Γ₁ i₁).trans (h1 Γ₂ i₂).symm, fun h => h2 ?_⟩
  exact resolves_sat_iff_uniqueAt_sub.2 h

end Replace

/-! ## 2. The field equation and point evidences -/
section Points
variable {M X Y I A : Type} {Γ : Set M}
open Cascade.Assembly

theorem fieldEq_lhs (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) :
    Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
      q '' ({x | i x} ∩ PointDetermination.ext (col S) {y | o y}) := by
  ext a; constructor
  · rintro ⟨m, ⟨hm, hi, ho⟩, rfl⟩
    exact ⟨S.ins m, ⟨hi, S.out m, ho, m, hm, rfl, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨hi, y, hy, m, hm, rfl, rfl⟩, rfl⟩
    exact ⟨m, ⟨hm, hi, hy⟩, rfl⟩

theorem fieldEq_rhs (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) :
    (⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
        Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)) =
      q '' ({x | i x} ∩ PointDetermination.ext (predicted S) {y | o y}) := by
  ext a; constructor
  · intro ha
    obtain ⟨v, hv, ha⟩ := Set.mem_iUnion₂.1 ha
    obtain ⟨m', hm', ho, rfl⟩ := hv
    obtain ⟨m, ⟨hm, hi, hι⟩, rfl⟩ := ha
    exact ⟨S.ins m, ⟨hi, S.out m', ho, ⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, hι⟩, rfl⟩
  · rintro ⟨_, ⟨hi, y, hy, ⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, hι⟩, rfl⟩
    exact Set.mem_iUnion₂.2 ⟨S.κ (S.out m'), ⟨m', hm', hy, rfl⟩, m, ⟨hm, hi, hι⟩, rfl⟩

theorem mem_iff_of_point_image {P Q : Set X} {q : X → A} {x : X}
    (h : q '' ({x' | x' = x} ∩ P) = q '' ({x' | x' = x} ∩ Q)) : x ∈ P ↔ x ∈ Q := by
  constructor
  · intro hx
    have : q x ∈ q '' ({x' | x' = x} ∩ P) := ⟨x, ⟨rfl, hx⟩, rfl⟩
    rw [h] at this
    obtain ⟨x', ⟨rfl, hx'⟩, -⟩ := this; exact hx'
  · intro hx
    have : q x ∈ q '' ({x' | x' = x} ∩ Q) := ⟨x, ⟨rfl, hx⟩, rfl⟩
    rw [← h] at this
    obtain ⟨x', ⟨rfl, hx'⟩, -⟩ := this; exact hx'

/-- A second proof of `Assembly.LocalAmalgamation.fieldEqQ_iff_amalg`, through columns: the equation for `q ∘ ins` is
`q '' (i ∩ ext col O) = q '' (i ∩ ext predicted O)`; point inside evidences strip `q ''`, and `ext_eq_iff_points` and
`col_eq_predicted_iff` finish. -/
example (S : PreSurgery Γ X Y I) (q : X → A) :
    (∀ (i : X → Prop) (o : Y → Prop),
      Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
        ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
          Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)) ↔
      Amalg S := by
  simp only [fieldEq_lhs, fieldEq_rhs]
  constructor
  · intro h
    rw [← col_eq_predicted_iff, ← ext_eq_iff_points]
    intro O
    ext x
    exact mem_iff_of_point_image (h (fun x' => x' = x) (fun y => y ∈ O))
  · intro hA i o
    rw [(col_eq_predicted_iff S).2 hA |> funext]

/-! ### Relative base change

The right side of the relative Beck–Chevalley equation (`Assembly.Compatibility.BeckChevalley.bc_iff_amalg`) is the
additive extension of the predicted columns (`bc_rhs_eq_ext`), the right side of `beckChevalley_iff_amalg`. -/

theorem bc_rhs_eq_ext (S : PreSurgery Γ X Y I) (O : Set Y) :
    (S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ O)) = PointDetermination.ext (predicted S) O := by
  ext x; constructor
  · rintro ⟨⟨m, hm, rfl⟩, _, ⟨⟨m', hm', rfl⟩, ho⟩, he⟩
    exact ⟨S.out m', ho, ⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, he.symm⟩
  · rintro ⟨y, hy, ⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, he⟩
    exact ⟨⟨m, hm, rfl⟩, S.out m', ⟨⟨m', hm', rfl⟩, hy⟩, he.symm⟩

end Points

/-! ## 3. Hitting families under an update -/
section Update
variable {M V A : Type} {D : Set M} {α : M → V} {e : M → Prop} {q : M → A} {S : Set V}

/-- The fibre system of the update: fibres over the lower bound. -/
def gFibres (D : Set M) (α : M → V) (e : M → Prop) (q : M → A) (S : Set V) : Set (Set A) :=
  {B | ∃ w ∈ lowerS D α e S, fibreField D α q w = B}

/-- Ambient answers: passing situations over `S`. -/
def gAmb (D : Set M) (α : M → V) (e : M → Prop) (q : M → A) (S : Set V) : Set A :=
  q '' {m | m ∈ D ∧ α m ∈ S ∧ e m}

/-- Possible updated fields given the retained image. -/
def updated (D : Set M) (α : M → V) (e : M → Prop) (q : M → A) (S : Set V) : Set (Set A) :=
  {F | ∃ Γ ⊆ D, α '' Γ = S ∧ Field (restrict Γ e) q = F}

theorem gFibres_wf (hS : S ⊆ α '' D) :
    ∀ B ∈ gFibres D α e q S, B ⊆ gAmb D α e q S ∧ B.Nonempty := by
  rintro B ⟨w, hw, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨m, ⟨hm, rfl⟩, rfl⟩; exact ⟨m, ⟨hm, hw.1, hw.2 m hm rfl⟩, rfl⟩
  · obtain ⟨m, hm, hmw⟩ := hS hw.1; exact ⟨q m, m, ⟨hm, hmw⟩, rfl⟩

theorem updated_eq_hitting :
    updated D α e q S = hitting (gFibres D α e q S) (gAmb D α e q S) := by
  by_cases hS : S ⊆ α '' D
  swap
  · obtain ⟨w, hw, hn⟩ := Set.not_subset.1 hS
    refine Set.ext fun F => iff_of_false ?_ ?_
    · rintro ⟨Γ, hΓ, rfl, -⟩; exact hn (Set.image_mono hΓ hw)
    · rintro ⟨-, h⟩
      obtain ⟨_, ⟨m, ⟨hm, rfl⟩, -⟩, -⟩ := h _ ⟨w, ⟨hw, fun m hm h => (hn ⟨m, hm, h⟩).elim⟩, rfl⟩
      exact hn ⟨m, hm, rfl⟩
  ext F
  show (∃ Γ ⊆ D, α '' Γ = S ∧ Field (restrict Γ e) q = F) ↔ _
  rw [FibreConstancy.Limits.updated_fields_general hS]
  apply and_congr Iff.rfl
  constructor
  · rintro h B ⟨w, hw, rfl⟩
    obtain ⟨m, hm, hmw, hq⟩ := h w hw
    exact ⟨q m, ⟨m, ⟨hm, hmw⟩, rfl⟩, hq⟩
  · intro h w hw
    obtain ⟨_, ⟨m, ⟨hm, hmw⟩, rfl⟩, hq⟩ := h _ ⟨w, hw, rfl⟩
    exact ⟨m, hm, hmw, hq⟩

theorem updated_interval_iff (hS : S ⊆ α '' D) :
    (∃ L, updated D α e q S = Set.Icc L (gAmb D α e q S)) ↔
      forced (gFibres D α e q S) ∈ blocker (gFibres D α e q S) := by
  rw [updated_eq_hitting]; exact hitting_interval_iff (gFibres_wf hS)

theorem updated_eq_Icc_forced (hS : S ⊆ α '' D)
    (hf : forced (gFibres D α e q S) ∈ blocker (gFibres D α e q S)) :
    updated D α e q S = Set.Icc (forced (gFibres D α e q S)) (gAmb D α e q S) := by
  rw [updated_eq_hitting]; exact hitting_eq_Icc_forced (gFibres_wf hS) hf

theorem fibreField_of_suff {q' : V → A} (hq : SuffOn D q α q') {w : V} (hw : w ∈ α '' D) :
    fibreField D α q w = {q' w} :=
  (fibreField_eq_singleton_iff hw _).2 fun n hn hnw => by rw [hq n hn, hnw]

theorem forced_gFibres_of_suff {q' : V → A} (hq : SuffOn D q α q') (hS : S ⊆ α '' D) :
    forced (gFibres D α e q S) = q' '' lowerS D α e S := by
  ext a; constructor
  · rintro ⟨w, hw, hB⟩
    rw [fibreField_of_suff hq (hS hw.1)] at hB
    exact ⟨w, hw, Set.singleton_eq_singleton_iff.1 hB⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, fibreField_of_suff hq (hS hw.1)⟩

theorem gAmb_of_suff {q' : V → A} (hq : SuffOn D q α q') :
    gAmb D α e q S = q' '' upperS D α e S := by
  ext a; constructor
  · rintro ⟨m, ⟨hm, hmS, he⟩, rfl⟩
    exact ⟨α m, ⟨hmS, m, hm, rfl, he⟩, (hq m hm).symm⟩
  · rintro ⟨_, ⟨hvS, m, hm, rfl, he⟩, rfl⟩
    exact ⟨m, ⟨hm, hvS, he⟩, hq m hm⟩

theorem updated_fields_eq_Icc {q' : V → A} (hq : SuffOn D q α q') (hS : S ⊆ α '' D) :
    {F | ∃ Γ ⊆ D, α '' Γ = S ∧ Field (restrict Γ e) q = F} =
      Set.Icc (q' '' lowerS D α e S) (q' '' upperS D α e S) := by
  have hf : forced (gFibres D α e q S) ∈ blocker (gFibres D α e q S) := by
    rintro B ⟨w, hw, rfl⟩
    exact ⟨q' w, by rw [fibreField_of_suff hq (hS hw.1)]; rfl,
      by rw [forced_gFibres_of_suff hq hS]; exact ⟨w, hw, rfl⟩⟩
  have := updated_eq_Icc_forced hS hf
  rw [forced_gFibres_of_suff hq hS, gAmb_of_suff hq] at this
  exact this

end Update

/-! ### Fibres `{a}` and `{a, b}` give the interval `[{a}, {a, b}]` -/
section Example

/-- Three situations: view `false` with answer `a = false`; view `true` with answers `a` and
`b = true`. -/
def wα : Fin 3 → Bool
  | 0 => false | 1 => true | 2 => true
def wq : Fin 3 → Bool
  | 0 => false | 1 => false | 2 => true

theorem w_fibre_false : fibreField Set.univ wα wq false = {false} := by
  rw [fibreField_eq_singleton_iff (show false ∈ wα '' Set.univ from ⟨0, trivial, rfl⟩)]
  intro n _ hn
  fin_cases n <;> simp_all [wα, wq]

theorem w_fibre_true : fibreField Set.univ wα wq true = Set.univ := by
  ext b; simp only [Set.mem_univ, iff_true]
  cases b
  · exact ⟨1, ⟨trivial, rfl⟩, rfl⟩
  · exact ⟨2, ⟨trivial, rfl⟩, rfl⟩

theorem w_forced : forced (fibres Set.univ wα wq Set.univ) = {false} := by
  ext a; constructor
  · rintro ⟨s, -, hs⟩
    cases s
    · rw [w_fibre_false] at hs; exact (Set.singleton_eq_singleton_iff.1 hs).symm
    · rw [w_fibre_true] at hs
      exfalso
      have h1 : (true : Bool) ∈ ({a} : Set Bool) := hs ▸ Set.mem_univ _
      have h2 : (false : Bool) ∈ ({a} : Set Bool) := hs ▸ Set.mem_univ _
      rw [Set.mem_singleton_iff] at h1 h2
      exact Bool.noConfusion (h1.trans h2.symm)
  · rintro rfl
    exact ⟨false, trivial, w_fibre_false⟩

theorem w_amb : amb Set.univ wα wq Set.univ = Set.univ := by
  ext b; simp only [Set.mem_univ, iff_true]
  cases b
  · exact ⟨0, ⟨trivial, trivial⟩, rfl⟩
  · exact ⟨2, ⟨trivial, trivial⟩, rfl⟩

theorem will_example :
    attainable Set.univ wα wq Set.univ = Set.Icc {false} Set.univ ∧
      ¬ Resolves Set.univ wα wq := by
  have hS : (Set.univ : Set Bool) ⊆ wα '' Set.univ := by
    intro b _; cases b
    · exact ⟨0, trivial, rfl⟩
    · exact ⟨1, trivial, rfl⟩
  refine ⟨?_, fun h => ?_⟩
  · have hf : forced (fibres Set.univ wα wq Set.univ) ∈ blocker (fibres Set.univ wα wq Set.univ) := by
      rw [w_forced]
      rintro B ⟨s, -, rfl⟩
      cases s
      · exact ⟨false, by rw [w_fibre_false]; rfl, rfl⟩
      · exact ⟨false, by rw [w_fibre_true]; trivial, rfl⟩
    rw [attainable_eq_Icc_forced hS hf, w_forced, w_amb]
  · have := h 1 trivial 2 trivial rfl
    exact Bool.noConfusion this

end Example

/-! ## Multi-readings -/
section Readings
open Cascade.Answer.Readings
variable {Xr Sig A : Type}

/-- At every stratum member some in-contract meaning either fails the constraints or answers in `F`: the condition of
`Cascade.Answer.Readings.FieldsOfReadings.multiField_attained_iff`. -/
def ReadHits (Sp : Space Xr Sig A) (F : Set A) : Prop :=
  ∀ x, Sp.base x → ∃ σ, Sp.within x σ ∧ (Sp.cons x σ → Sp.ans x σ ∈ F)

/-- The fibre system of a reading space: at each stratum member none of whose in-contract
meanings fails the constraints, its set of answers. -/
def readFibres (Sp : Space Xr Sig A) : Set (Set A) :=
  {B | ∃ x, Sp.base x ∧ (∀ σ, Sp.within x σ → Sp.cons x σ) ∧
    B = {a | ∃ σ, Sp.within x σ ∧ Sp.ans x σ = a}}

theorem readFibres_wf (Sp : Space Xr Sig A) (hne : ∀ x, Sp.base x → ∃ σ, Sp.within x σ) :
    ∀ B ∈ readFibres Sp, B ⊆ {a | Sp.Possible a} ∧ B.Nonempty := by
  rintro B ⟨x, hb, hc, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro a ⟨σ, hσ, rfl⟩; exact ⟨x, hb, σ, hσ, hc σ hσ, rfl⟩
  · obtain ⟨σ, hσ⟩ := hne x hb; exact ⟨_, σ, hσ, rfl⟩

theorem readHits_iff (Sp : Space Xr Sig A) (F : Set A) :
    ReadHits Sp F ↔ F ∈ blocker (readFibres Sp) := by
  classical
  constructor
  · rintro h B ⟨x, hb, hc, rfl⟩
    obtain ⟨σ, hσ, hi⟩ := h x hb
    exact ⟨_, ⟨σ, hσ, rfl⟩, hi (hc σ hσ)⟩
  · intro h x hb
    by_cases hall : ∀ σ, Sp.within x σ → Sp.cons x σ
    · obtain ⟨_, ⟨σ, hσ, rfl⟩, hF⟩ := h _ ⟨x, hb, hall, rfl⟩
      exact ⟨σ, hσ, fun _ => hF⟩
    · push Not at hall
      obtain ⟨σ, hσ, hnc⟩ := hall
      exact ⟨σ, hσ, fun hc => absurd hc hnc⟩

theorem forced_readFibres (Sp : Space Xr Sig A) (hne : ∀ x, Sp.base x → ∃ σ, Sp.within x σ) :
    forced (readFibres Sp) = {a | Sp.Forced a} := by
  ext a; constructor
  · rintro ⟨x, hb, hc, hB⟩
    refine ⟨x, hb, fun σ hσ => ⟨hc σ hσ, ?_⟩⟩
    have : Sp.ans x σ ∈ ({a} : Set A) := hB ▸ ⟨σ, hσ, rfl⟩
    exact this
  · rintro ⟨x, hb, hf⟩
    refine ⟨x, hb, fun σ hσ => (hf σ hσ).1, ?_⟩
    ext b; constructor
    · rintro rfl; obtain ⟨σ, hσ⟩ := hne x hb; exact ⟨σ, hσ, (hf σ hσ).2⟩
    · rintro ⟨σ, hσ, rfl⟩; exact (hf σ hσ).2

theorem reading_interval_iff (Sp : Space Xr Sig A) (hne : ∀ x, Sp.base x → ∃ σ, Sp.within x σ) :
    (∃ L, {F | F ⊆ {a | Sp.Possible a} ∧ ReadHits Sp F} = Set.Icc L {a | Sp.Possible a}) ↔
      ReadHits Sp {a | Sp.Forced a} := by
  have hset : {F | F ⊆ {a | Sp.Possible a} ∧ ReadHits Sp F} =
      hitting (readFibres Sp) {a | Sp.Possible a} := by
    ext F; exact and_congr Iff.rfl (readHits_iff Sp F)
  rw [hset, hitting_interval_iff (readFibres_wf Sp hne), readHits_iff Sp,
    forced_readFibres Sp hne]

end Readings
end Cascade.Sufficiency.PointDetermination.Ladder
