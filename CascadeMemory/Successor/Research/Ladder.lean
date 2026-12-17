import Research.PointDetermination
import Research.Critic1
import Cascade.Substitution
import Cascade.Assembly
import Cascade.Answer.Readings

/-!
# B1-B91 formalizer-1 — the fixed-image ladder, point evidences, hitting families

Research Lean, not adopted.  Cascade 1.0.1.  Builds on the lead's trunk
(`PointDetermination.lean`, namespace `B1B91`, copied unchanged from lab/b1b91-lead @ e2805433).
-/

namespace B1B91.Ladder
open Cascade.Observation Cascade.Answer Cascade.Family Cascade.Sufficiency
open B1B91

/-! ## 1. The fixed-image ladder for one question -/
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

/-- **Attainable fields at a fixed image are the hitting family of the fibre system.**
(No feasibility hypothesis needed.) -/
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

/-- **Interval at `S` iff the forced answers hit the fibre system.** -/
theorem attainable_interval_iff (hS : S ⊆ α '' D) :
    (∃ L, attainable D α q S = Set.Icc L (amb D α q S)) ↔
      Hits (fibres D α q S) (forced (fibres D α q S)) := by
  rw [attainable_eq_hitting]; exact hitting_interval_iff (fibres_wf hS)

/-- A hitting family whose forced set hits is exactly `[forced, U]`. -/
theorem hitting_eq_Icc_forced {X : Type} {𝒜 : Set (Set X)} {U : Set X}
    (h𝒜 : ∀ B ∈ 𝒜, B ⊆ U ∧ B.Nonempty) (hf : Hits 𝒜 (forced 𝒜)) :
    hitting 𝒜 U = Set.Icc (forced 𝒜) U := by
  ext F; constructor
  · intro hF
    exact ⟨(sInter_hitting_eq_forced h𝒜) ▸ Set.sInter_subset_of_mem hF, hF.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun B hB => ?_⟩
    obtain ⟨a, ha, haf⟩ := hf B hB
    exact ⟨a, ha, h1 haf⟩

theorem attainable_eq_Icc_forced (hS : S ⊆ α '' D)
    (hf : Hits (fibres D α q S) (forced (fibres D α q S))) :
    attainable D α q S = Set.Icc (forced (fibres D α q S)) (amb D α q S) := by
  rw [attainable_eq_hitting]; exact hitting_eq_Icc_forced (fibres_wf hS) hf

theorem amb_mem_attainable (hS : S ⊆ α '' D) : amb D α q S ∈ attainable D α q S := by
  rw [attainable_eq_hitting]; exact univ_mem_hitting (fibres_wf hS)

/-- **Unique at `S` iff every ambient answer is forced (the hitting family is the point `{U}`).** -/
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

/-- **Unique at `S`, RR-06 form** (`SupplyRecovery.fixed_image_exact_iff` for singleton
contributions): every answer occurring over `S` is pinned on *some* fibre over `S`. -/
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

/-- **Pointwise resolving on the saturated domain, written out**: every answer is pinned on *its
own* fibre.  (Compare `uniqueAt_iff_pinned`: there the fibre is existential.) -/
theorem resolves_sat_iff_own :
    Resolves (D ∩ α ⁻¹' S) α q ↔ ∀ m ∈ D, α m ∈ S → ∀ n ∈ D, α n = α m → q n = q m := by
  constructor
  · intro h m hm hmS n hn hnm
    exact h n ⟨hn, by rw [Set.mem_preimage, hnm]; exact hmS⟩ m ⟨hm, hmS⟩ hnm
  · intro h m hm m' hm' e
    exact (h m' hm'.1 hm'.2 m hm.1 e)

/-- **The missing quantifier.**  Resolving on the saturated domain over `S` is uniqueness at every
sub-image `S' ⊆ S` (the trunk on `D ∩ α⁻¹' S`). -/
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

/-- **The trunk as the top of the ladder**: fibre constancy on `D` is uniqueness at every
feasible image. -/
theorem resolves_iff_uniqueAt_all :
    Resolves D α q ↔ ∀ S ⊆ α '' D, UniqueAt D α q S := by
  have hD : D ∩ α ⁻¹' (α '' D) = D :=
    Set.inter_eq_left.2 fun m hm => ⟨m, hm, rfl⟩
  rw [← resolves_sat_iff_uniqueAt_sub, hD]

/-- **One fibre suffices when the field there is a subsingleton.**  If some subfamily with image
`S` has at most one answer (e.g. a determined `Γ`), uniqueness at `S` alone is resolving on the
saturated domain. -/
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

/-! ### Replaceability (§9.6) on the ladder -/
section Replace
variable {M V A : Type}

theorem field_eq_singleton_of_determined {Γ : Set M} {q : M → A} {a : A}
    (hd : Field.Determined Γ q a) : Field Γ q = {a} := by
  ext b; constructor
  · rintro ⟨m, hm, rfl⟩; exact hd.2 m hm
  · rintro rfl
    obtain ⟨m, hm⟩ := hd.1
    exact ⟨m, hm, hd.2 m hm⟩

/-- **Replaceability is uniqueness at the one image `v '' Γ`** (determined `Γ`). -/
theorem replaceable_iff_uniqueAt {Γ Rest : Set M} {v : M → V} {q : M → A} {a : A}
    (hΓ : Γ ⊆ Rest) (hd : Field.Determined Γ q a) :
    Cascade.Substitution.Replaceable Set.univ Γ Rest v q ↔ UniqueAt Rest v q (v '' Γ) := by
  rw [Cascade.Substitution.replaceable_univ_iff hΓ hd]
  constructor
  · intro h
    have key : ∀ Γ' ⊆ Rest, v '' Γ' = v '' Γ → Field Γ' q = {a} := by
      intro Γ' hΓ' e
      ext b; constructor
      · rintro ⟨s, hs, rfl⟩
        have : v s ∈ v '' Γ := e ▸ ⟨s, hs, rfl⟩
        obtain ⟨t, ht, et⟩ := this
        exact h s (hΓ' hs) ⟨t, ht, et⟩
      · rintro rfl
        obtain ⟨t, ht⟩ := hd.1
        have : v t ∈ v '' Γ' := e.symm ▸ ⟨t, ht, rfl⟩
        obtain ⟨s, hs, es⟩ := this
        exact ⟨s, hs, h s (hΓ' hs) ⟨t, ht, es.symm⟩⟩
    intro Γ₁ h₁ Γ₂ h₂ i₁ i₂
    rw [key Γ₁ h₁ i₁, key Γ₂ h₂ i₂]
  · intro hu s hs ⟨t, ht, et⟩
    have himg : v '' (Γ ∪ {s}) = v '' Γ := by
      rw [Set.image_union, Set.image_singleton]
      exact Set.union_eq_left.2 (Set.singleton_subset_iff.2 ⟨t, ht, et⟩)
    have hsub : Γ ∪ {s} ⊆ Rest := Set.union_subset hΓ (Set.singleton_subset_iff.2 hs)
    have := hu _ hsub Γ hΓ himg rfl
    have hq : q s ∈ Field (Γ ∪ {s}) q := ⟨s, Or.inr rfl, rfl⟩
    rw [this, field_eq_singleton_of_determined hd] at hq
    exact hq

/-- **B1-A03 critic-1's `replaceable_univ_iff_resolves_sat`, derived on the ladder**:
replaceability = uniqueness at `v '' Γ` = (determinedness makes the field a subsingleton)
resolving on the saturated domain. -/
theorem replaceable_univ_iff_resolves_sat {Γ Rest : Set M} {v : M → V} {q : M → A}
    {a : A} (hΓ : Γ ⊆ Rest) (hd : Field.Determined Γ q a) :
    Cascade.Substitution.Replaceable Set.univ Γ Rest v q ↔
      Resolves (Rest ∩ v ⁻¹' (v '' Γ)) v q := by
  rw [replaceable_iff_uniqueAt hΓ hd]
  refine uniqueAt_iff_resolves_sat_of_subsingleton (Set.image_mono hΓ) hΓ rfl ?_
  rw [field_eq_singleton_of_determined hd]; exact Set.subsingleton_singleton

/-- Same statement as the critic's declaration (checked by proof irrelevance). -/
example : @replaceable_univ_iff_resolves_sat = @B1A03C1.replaceable_univ_iff_resolves_sat := rfl

/-- **The separation, on the ladder** (witness `B1A03C1.family_fibre_const_not_pointwise`):
uniqueness at one image does not give uniqueness at its sub-images. -/
theorem uniqueAt_not_sub :
    UniqueAt Set.univ B1A03C1.v4 B1A03C1.q4 (B1A03C1.v4 '' Set.univ) ∧
      ¬ ∀ S' ⊆ B1A03C1.v4 '' Set.univ, UniqueAt Set.univ B1A03C1.v4 B1A03C1.q4 S' := by
  obtain ⟨h1, h2⟩ := B1A03C1.family_fibre_const_not_pointwise
  refine ⟨fun Γ₁ _ Γ₂ _ i₁ i₂ => (h1 Γ₁ i₁).trans (h1 Γ₂ i₂).symm, fun h => h2 ?_⟩
  exact resolves_sat_iff_uniqueAt_sub.2 h

end Replace

/-! ## 2. Point evidences: FieldEq through the trunk -/
section Points
variable {M X Y I A : Type} {Γ : Set M}
open Cascade.Assembly

theorem fieldEq_lhs (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) :
    Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
      q '' ({x | i x} ∩ ext (col S) {y | o y}) := by
  ext a; constructor
  · rintro ⟨m, ⟨hm, hi, ho⟩, rfl⟩
    exact ⟨S.ins m, ⟨hi, S.out m, ho, m, hm, rfl, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨hi, y, hy, m, hm, rfl, rfl⟩, rfl⟩
    exact ⟨m, ⟨hm, hi, hy⟩, rfl⟩

theorem fieldEq_rhs (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) :
    (⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
        Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)) =
      q '' ({x | i x} ∩ ext (predicted S) {y | o y}) := by
  ext a; constructor
  · intro ha
    obtain ⟨v, hv, ha⟩ := Set.mem_iUnion₂.1 ha
    obtain ⟨m', hm', ho, rfl⟩ := hv
    obtain ⟨m, ⟨hm, hi, hι⟩, rfl⟩ := ha
    exact ⟨S.ins m, ⟨hi, S.out m', ho, ⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, hι⟩, rfl⟩
  · rintro ⟨_, ⟨hi, y, hy, ⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, hι⟩, rfl⟩
    exact Set.mem_iUnion₂.2 ⟨S.κ (S.out m'), ⟨m', hm', hy, rfl⟩, m, ⟨hm, hi, hι⟩, rfl⟩

/-- The non-additive step: `q ''` of an intersection with an inside evidence.  A point inside
evidence recovers membership. -/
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

/-- **RR-14 `fieldEq_q_iff_amalg`, derived through the trunk**: FieldEq for `q ∘ ins` is
`q '' (i ∩ ext col O) = q '' (i ∩ ext predicted O)`; point inside evidences strip `q ''`, and
`ext_eq_iff_points` + `col_eq_predicted_iff` finish. -/
theorem fieldEq_q_iff_amalg (S : PreSurgery Γ X Y I) (q : X → A) :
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

/-- **RR-14 `Points.fieldEq_q_points_iff_amalg`, derived through the trunk**: only the point
evidences (inside part of `m`, outside part of `m'`) are used; they give the column equation at
every occurring pair, which is all of it. -/
theorem fieldEq_q_points_iff_amalg (S : PreSurgery Γ X Y I) (q : X → A) :
    (∀ m ∈ Γ, ∀ m' ∈ Γ,
      Field (restrict Γ (fun m₀ => S.ins m₀ = S.ins m ∧ S.out m₀ = S.out m')) (q ∘ S.ins) =
        ⋃ v ∈ {v | ∃ m₀ ∈ Γ, S.out m₀ = S.out m' ∧ S.κ (S.out m₀) = v},
          Field (restrict Γ (fun m₀ => S.ins m₀ = S.ins m ∧ S.ι (S.ins m₀) = v)) (q ∘ S.ins)) ↔
      Amalg S := by
  constructor
  · intro h
    rw [← col_eq_predicted_iff]
    intro y
    ext x
    constructor
    · rintro hx
      obtain ⟨m, hm, rfl, rfl⟩ := hx
      have e := (fieldEq_lhs S q (fun x' => x' = S.ins m) (fun y' => y' = S.out m)).symm.trans
        ((h m hm m hm).trans (fieldEq_rhs S q (fun x' => x' = S.ins m) (fun y' => y' = S.out m)))
      have := (mem_iff_of_point_image e).1 ⟨S.out m, rfl, m, hm, rfl, rfl⟩
      obtain ⟨y', rfl, hp⟩ := this
      exact hp
    · rintro hx
      obtain ⟨⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, -⟩ := id hx
      have e := (fieldEq_lhs S q (fun x' => x' = S.ins m) (fun y' => y' = S.out m')).symm.trans
        ((h m hm m' hm').trans (fieldEq_rhs S q (fun x' => x' = S.ins m) (fun y' => y' = S.out m')))
      have := (mem_iff_of_point_image e).2 ⟨S.out m', rfl, hx⟩
      obtain ⟨y', rfl, hc⟩ := this
      exact hc
  · intro hA m _ m' _
    exact ((fieldEq_q_iff_amalg S q).2 hA) (fun x => x = S.ins m) (fun y => y = S.out m')

/-! ### A12's relative base change is the same statement as `beckChevalley_iff_amalg` -/

/-- B3-A12's `Hiding.BC` (exp:63fcec7a…, `COMMISSIONS/B3-A12/attachment/Hiding.lean`), restated. -/
def BC (S : PreSurgery Γ X Y I) : Prop :=
  ∀ O : Set Y, S.ins '' (Γ ∩ S.out ⁻¹' O) =
    (S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ O))

theorem bc_rhs_eq_ext (S : PreSurgery Γ X Y I) (O : Set Y) :
    (S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ O)) = ext (predicted S) O := by
  ext x; constructor
  · rintro ⟨⟨m, hm, rfl⟩, _, ⟨⟨m', hm', rfl⟩, ho⟩, he⟩
    exact ⟨S.out m', ho, ⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, he.symm⟩
  · rintro ⟨y, hy, ⟨m', hm', rfl⟩, ⟨m, hm, rfl⟩, he⟩
    exact ⟨⟨m, hm, rfl⟩, S.out m', ⟨⟨m', hm', rfl⟩, hy⟩, he.symm⟩

/-- **Evidence by evidence, A12's `BC` is the trunk's Beck–Chevalley equation.** -/
theorem bc_iff_trunk (S : PreSurgery Γ X Y I) :
    BC S ↔ ∀ O : Set Y, S.ins '' {m | m ∈ Γ ∧ S.out m ∈ O} = ext (predicted S) O := by
  unfold BC
  simp only [bc_rhs_eq_ext]
  rfl

theorem bc_iff_amalg (S : PreSurgery Γ X Y I) : BC S ↔ Amalg S :=
  (bc_iff_trunk S).trans (beckChevalley_iff_amalg S)

end Points

/-! ## 3. Hitting families in the §6.4 update setting -/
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

/-- **The possible updated fields are the hitting family of the lower-bound fibres**
(B1-A03 critic-1's `updated_fields_general`, in trunk terms). -/
theorem updated_eq_hitting (hS : S ⊆ α '' D) :
    updated D α e q S = hitting (gFibres D α e q S) (gAmb D α e q S) := by
  ext F
  show (∃ Γ ⊆ D, α '' Γ = S ∧ Field (restrict Γ e) q = F) ↔ _
  rw [B1A03C1.updated_fields_general hS]
  apply and_congr Iff.rfl
  constructor
  · rintro h B ⟨w, hw, rfl⟩
    obtain ⟨m, hm, hmw, hq⟩ := h w hw
    exact ⟨q m, ⟨m, ⟨hm, hmw⟩, rfl⟩, hq⟩
  · intro h w hw
    obtain ⟨_, ⟨m, ⟨hm, hmw⟩, rfl⟩, hq⟩ := h _ ⟨w, hw, rfl⟩
    exact ⟨m, hm, hmw, hq⟩

/-- **The possible updated fields form an interval iff the forced answers hit the lower-bound
fibres.** -/
theorem updated_interval_iff (hS : S ⊆ α '' D) :
    (∃ L, updated D α e q S = Set.Icc L (gAmb D α e q S)) ↔
      Hits (gFibres D α e q S) (forced (gFibres D α e q S)) := by
  rw [updated_eq_hitting hS]; exact hitting_interval_iff (gFibres_wf hS)

theorem updated_eq_Icc_forced (hS : S ⊆ α '' D)
    (hf : Hits (gFibres D α e q S) (forced (gFibres D α e q S))) :
    updated D α e q S = Set.Icc (forced (gFibres D α e q S)) (gAmb D α e q S) := by
  rw [updated_eq_hitting hS]; exact hitting_eq_Icc_forced (gFibres_wf hS) hf

/-- Under a sufficient view each lower-bound fibre is the singleton of its decoded answer. -/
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

/-- **B1-A03 `updated_fields_eq_Icc` as the special case**: a sufficient view makes every
lower-bound fibre a singleton, so the forced answers hit, and the interval is
`[q' '' lowerS, q' '' upperS]`.  (Statement identical to `B1A03.updated_fields_eq_Icc`.) -/
theorem updated_fields_eq_Icc {q' : V → A} (hq : SuffOn D q α q') (hS : S ⊆ α '' D) :
    {F | ∃ Γ ⊆ D, α '' Γ = S ∧ Field (restrict Γ e) q = F} =
      Set.Icc (q' '' lowerS D α e S) (q' '' upperS D α e S) := by
  have hf : Hits (gFibres D α e q S) (forced (gFibres D α e q S)) := by
    rintro B ⟨w, hw, rfl⟩
    exact ⟨q' w, by rw [fibreField_of_suff hq (hS hw.1)]; rfl,
      by rw [forced_gFibres_of_suff hq hS]; exact ⟨w, hw, rfl⟩⟩
  have := updated_eq_Icc_forced hS hf
  rw [forced_gFibres_of_suff hq hS, gAmb_of_suff hq] at this
  exact this

end Update

/-! ### Will's example: fibres `{a}` and `{a, b}` give the interval `[{a}, {a, b}]` -/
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

/-- **Will's example as an instance**: the attainable fields are exactly `[{a}, {a, b}]`, although
the question is not fibre-constant. -/
theorem will_example :
    attainable Set.univ wα wq Set.univ = Set.Icc {false} Set.univ ∧
      ¬ Resolves Set.univ wα wq := by
  have hS : (Set.univ : Set Bool) ⊆ wα '' Set.univ := by
    intro b _; cases b
    · exact ⟨0, trivial, rfl⟩
    · exact ⟨1, trivial, rfl⟩
  refine ⟨?_, fun h => ?_⟩
  · have hf : Hits (fibres Set.univ wα wq Set.univ) (forced (fibres Set.univ wα wq Set.univ)) := by
      rw [w_forced]
      rintro B ⟨s, -, rfl⟩
      cases s
      · exact ⟨false, by rw [w_fibre_false]; rfl, rfl⟩
      · exact ⟨false, by rw [w_fibre_true]; trivial, rfl⟩
    rw [attainable_eq_Icc_forced hS hf, w_forced, w_amb]
  · have := h 1 trivial 2 trivial rfl
    exact Bool.noConfusion this

end Example

/-! ## Chapter 8 (multi-readings) on the same theorem -/
section Readings
open Cascade.Answer.Readings
variable {Xr Sig A : Type}

/-- B1-A07's hitting condition (`B1A07.Hits`, exp:86495bf6…), written out. -/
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

/-- B1-A07's hitting condition is hitting the reading fibre system (no hypothesis). -/
theorem readHits_iff (Sp : Space Xr Sig A) (F : Set A) :
    ReadHits Sp F ↔ Hits (readFibres Sp) F := by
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

/-- The forced answers of the fibre system are the space's forced answers (nonempty contracts). -/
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

/-- **Chapter 8: the hitting sets of possible answers (= multi-reading fields, by
`B1A07.multiField_attained_iff`) form an interval iff the forced answers hit**; it is then
`[Forced, Possible]`. -/
theorem reading_interval_iff (Sp : Space Xr Sig A) (hne : ∀ x, Sp.base x → ∃ σ, Sp.within x σ) :
    (∃ L, {F | F ⊆ {a | Sp.Possible a} ∧ ReadHits Sp F} = Set.Icc L {a | Sp.Possible a}) ↔
      ReadHits Sp {a | Sp.Forced a} := by
  have hset : {F | F ⊆ {a | Sp.Possible a} ∧ ReadHits Sp F} =
      hitting (readFibres Sp) {a | Sp.Possible a} := by
    ext F; exact and_congr Iff.rfl (readHits_iff Sp F)
  rw [hset, hitting_interval_iff (readFibres_wf Sp hne), readHits_iff Sp,
    forced_readFibres Sp hne]

end Readings
end B1B91.Ladder
