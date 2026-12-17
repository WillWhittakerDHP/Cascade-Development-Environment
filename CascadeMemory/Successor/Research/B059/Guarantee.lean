import Mathlib

/-!
# B059: guarantees, diagnosis from evidence, catalogues vs joint relations, the pump model,
and three purposes on a finite table

Self-contained (Mathlib only).

* Histories `H`, constituents `ι`, admissible settings `Γ : Set H`, duties `P : ι → Set H`,
  success `W : Set H`, breach set `breaches P h = {i | h ∉ P i}`.
-/

namespace B059
open Set

/-! ## A. Guarantee -/

section Guarantee
variable {H ι κ : Type*}

/-- Breach set: the constituents whose duty the history `h` violates. -/
def breaches (P : ι → Set H) (h : H) : Set ι := {i | h ∉ P i}

@[simp] lemma mem_breaches {P : ι → Set H} {h : H} {i : ι} :
    i ∈ breaches P h ↔ h ∉ P i := Iff.rfl

lemma breaches_eq_empty_iff {P : ι → Set H} {h : H} :
    breaches P h = ∅ ↔ h ∈ ⋂ i, P i := by
  constructor
  · intro hF
    refine mem_iInter.2 fun i => ?_
    by_contra hi
    have : i ∈ breaches P h := hi
    rw [hF] at this
    exact this
  · intro hP
    ext i
    simp only [mem_breaches, mem_empty_iff_false, iff_false, not_not]
    exact mem_iInter.1 hP i

/-- A(1): the guarantee `Γ ∩ ⋂ P ⊆ W` says exactly that every failure in `Γ` lies outside
some duty. -/
theorem guarantee_iff_failures_covered (Γ W : Set H) (P : ι → Set H) :
    Γ ∩ (⋂ i, P i) ⊆ W ↔ Γ \ W ⊆ ⋃ i, (Γ \ P i) := by
  constructor
  · intro hg h ⟨hΓ, hW⟩
    by_contra hc
    simp only [mem_iUnion, mem_sdiff, not_exists, not_and, not_not] at hc
    exact hW (hg ⟨hΓ, mem_iInter.2 fun i => hc i hΓ⟩)
  · intro hd h ⟨hΓ, hP⟩
    by_contra hW
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hd ⟨hΓ, hW⟩)
    exact hi.2 (mem_iInter.1 hP i)

/-- A(2): organization-failure witness. The guarantee fails iff some admissible history fails
with an empty breach set. -/
theorem not_guarantee_iff (Γ W : Set H) (P : ι → Set H) :
    ¬ (Γ ∩ (⋂ i, P i) ⊆ W) ↔ ∃ h ∈ Γ, h ∉ W ∧ breaches P h = ∅ := by
  simp only [not_subset, mem_inter_iff, breaches_eq_empty_iff]
  constructor
  · rintro ⟨h, ⟨hΓ, hP⟩, hW⟩; exact ⟨h, hΓ, hW, hP⟩
  · rintro ⟨h, hΓ, hW, hP⟩; exact ⟨h, ⟨hΓ, hP⟩, hW⟩

/-- The guarantee holds iff the set of compliant failures is empty. -/
theorem guarantee_iff_compliantFailures_empty (Γ W : Set H) (P : ι → Set H) :
    Γ ∩ (⋂ i, P i) ⊆ W ↔ (Γ ∩ (⋂ i, P i)) \ W = ∅ :=
  sdiff_eq_empty.symm

/-- A(3): two divisions of labour with the same joint compliant set (within `Γ`) have the same
compliant failures. -/
theorem compliantFailures_redivision (Γ W : Set H) (P : ι → Set H) (Q : κ → Set H)
    (hPQ : Γ ∩ (⋂ i, P i) = Γ ∩ (⋂ j, Q j)) :
    (Γ ∩ (⋂ i, P i)) \ W = (Γ ∩ (⋂ j, Q j)) \ W := by
  rw [hPQ]

/-- A(3): redivision invariance of the guarantee. -/
theorem guarantee_redivision (Γ W : Set H) (P : ι → Set H) (Q : κ → Set H)
    (hPQ : Γ ∩ (⋂ i, P i) = Γ ∩ (⋂ j, Q j)) :
    Γ ∩ (⋂ i, P i) ⊆ W ↔ Γ ∩ (⋂ j, Q j) ⊆ W := by
  rw [hPQ]

end Guarantee

/-! ## B. Diagnosis from evidence -/

section Diagnosis
variable {H ι O O' : Type*}

/-- `S` diagnoses the evidence `E`: every history in `E` breaches some duty in `S`. -/
def Diagnoses (P : ι → Set H) (E : Set H) (S : Set ι) : Prop :=
  ∀ h ∈ E, ∃ i ∈ S, h ∉ P i

/-- B(1): diagnosis is a hitting-set condition on the breach sets. -/
theorem diagnoses_iff_hitting (P : ι → Set H) (E : Set H) (S : Set ι) :
    Diagnoses P E S ↔ ∀ h ∈ E, (S ∩ breaches P h).Nonempty := by
  simp [Diagnoses, Set.Nonempty, breaches]

/-- B(2): some `S` diagnoses `E` iff `univ` does. -/
theorem exists_diagnoses_iff_univ (P : ι → Set H) (E : Set H) :
    (∃ S, Diagnoses P E S) ↔ Diagnoses P E univ := by
  constructor
  · rintro ⟨S, hS⟩ h hh
    obtain ⟨i, -, hi⟩ := hS h hh
    exact ⟨i, mem_univ _, hi⟩
  · intro hu; exact ⟨univ, hu⟩

/-- B(2): `univ` diagnoses `E` iff every history in `E` has a nonempty breach set. -/
theorem diagnoses_univ_iff (P : ι → Set H) (E : Set H) :
    Diagnoses P E univ ↔ ∀ h ∈ E, breaches P h ≠ ∅ := by
  simp only [Diagnoses, mem_univ, true_and, ne_eq, breaches_eq_empty_iff, mem_iInter, not_forall]

/-- B(2): one compliant history in the evidence defeats every candidate diagnosis. -/
theorem not_diagnoses_of_compliant (P : ι → Set H) (E : Set H) {h : H} (hE : h ∈ E)
    (hF : breaches P h = ∅) (S : Set ι) : ¬ Diagnoses P E S := by
  intro hS
  obtain ⟨i, -, hi⟩ := hS h hE
  have : i ∈ breaches P h := hi
  rw [hF] at this
  exact this

/-- Observation `o` (under `obs`, within `Γ`) reveals a breach. -/
def Reveals (P : ι → Set H) (Γ : Set H) (obs : H → O) (o : O) : Prop :=
  ∀ h ∈ Γ, obs h = o → breaches P h ≠ ∅

theorem reveals_iff_diagnoses (P : ι → Set H) (Γ : Set H) (obs : H → O) (o : O) :
    Reveals P Γ obs o ↔ Diagnoses P {h | h ∈ Γ ∧ obs h = o} univ := by
  rw [diagnoses_univ_iff]
  constructor
  · rintro hr h ⟨hΓ, ho⟩; exact hr h hΓ ho
  · intro hd h hΓ ho; exact hd h ⟨hΓ, ho⟩

/-- B(3): monotonicity under refinement of the observation. -/
theorem reveals_refine (P : ι → Set H) (Γ : Set H) {obs : H → O} (obs' : H → O') (g : O' → O)
    (hfac : obs = g ∘ obs') {o : O} (hr : Reveals P Γ obs o) {o' : O'} (hg : g o' = o) :
    Reveals P Γ obs' o' := by
  intro h hΓ ho'
  apply hr h hΓ
  rw [hfac, Function.comp_apply, ho', hg]

/-- B(3): antitonicity in `Γ`: enlarging the admissible histories can only destroy
revelations. -/
theorem reveals_antitone (P : ι → Set H) {Γ Γ' : Set H} (hΓ : Γ ⊆ Γ') (obs : H → O) (o : O)
    (hr : Reveals P Γ' obs o) : Reveals P Γ obs o :=
  fun h hh ho => hr h (hΓ hh) ho

/-- B(4): bare failure (observing only whether `W` held, value `false`) reveals a breach
iff the guarantee holds. -/
theorem bareFailure_reveals_iff (P : ι → Set H) (Γ W : Set H) [DecidablePred (· ∈ W)] :
    Reveals P Γ (fun h => decide (h ∈ W)) false ↔ Γ ∩ (⋂ i, P i) ⊆ W := by
  constructor
  · intro hr h ⟨hΓ, hP⟩
    by_contra hW
    exact hr h hΓ (by simpa using hW) (breaches_eq_empty_iff.2 hP)
  · intro hg h hΓ hobs hF
    have hW : h ∉ W := by simpa using hobs
    exact hW (hg ⟨hΓ, breaches_eq_empty_iff.1 hF⟩)

end Diagnosis

/-! ## C. Local catalogues vs the joint relation -/

section Catalogue
variable {α β : Type*}

/-- Product hull of a relation: the product of its two catalogues (projections). -/
def hull (R : Set (α × β)) : Set (α × β) := (Prod.fst '' R) ×ˢ (Prod.snd '' R)

theorem subset_hull (R : Set (α × β)) : R ⊆ hull R :=
  fun p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩

/-- The hull is the least product set containing `R`. -/
theorem hull_subset_of_subset_prod (R : Set (α × β)) (A : Set α) (B : Set β)
    (h : R ⊆ A ×ˢ B) : hull R ⊆ A ×ˢ B := by
  rintro ⟨a, b⟩ ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩
  exact ⟨(h hp).1, (h hq).2⟩

theorem fst_image_hull (R : Set (α × β)) : Prod.fst '' hull R = Prod.fst '' R := by
  apply Subset.antisymm
  · rintro a ⟨x, hx, rfl⟩; exact hx.1
  · exact image_mono (subset_hull R)

theorem snd_image_hull (R : Set (α × β)) : Prod.snd '' hull R = Prod.snd '' R := by
  apply Subset.antisymm
  · rintro b ⟨x, hx, rfl⟩; exact hx.2
  · exact image_mono (subset_hull R)

/-- A certificate `Φ` that reads only the two catalogues is sound for success set `S` if
whenever it accepts the catalogues of a relation, that relation lies inside `S`. -/
def CatalogueSound (S : Set (α × β)) (Φ : Set α → Set β → Prop) : Prop :=
  ∀ R : Set (α × β), Φ (Prod.fst '' R) (Prod.snd '' R) → R ⊆ S

/-- C(2): any guarantee derivable from the catalogues alone holds for the product hull. -/
theorem catalogue_guarantee_hull {S : Set (α × β)} {Φ : Set α → Set β → Prop}
    (hΦ : CatalogueSound S Φ) {R : Set (α × β)} (hR : Φ (Prod.fst '' R) (Prod.snd '' R)) :
    hull R ⊆ S :=
  hΦ (hull R) (by rw [fst_image_hull, snd_image_hull]; exact hR)

/-- Equivalently: a catalogue certificate can certify `R` only if it could certify its hull. -/
theorem no_catalogue_certificate_of_hull {S : Set (α × β)} {R : Set (α × β)}
    (hhull : ¬ hull R ⊆ S) : ¬ ∃ Φ, CatalogueSound S Φ ∧ Φ (Prod.fst '' R) (Prod.snd '' R) := by
  rintro ⟨Φ, hΦ, hR⟩
  exact hhull (catalogue_guarantee_hull hΦ hR)

/-! ### C(1): the pump instance -/

/-- Admissible pump rates. -/
def rates : Set ℕ := {9, 10, 11}

/-- Coordinated settings: both rates equal. -/
def diagRel : Set (ℕ × ℕ) := {p | p.1 ∈ rates ∧ p.2 = p.1}

/-- Uncoordinated settings: all pairs. -/
def fullRel : Set (ℕ × ℕ) := rates ×ˢ rates

/-- Success at `T = 5` on the admissible rates (see `pump_T5`): equal rates. -/
def eqSuccess : Set (ℕ × ℕ) := {p | p.1 = p.2}

theorem fst_image_diagRel : Prod.fst '' diagRel = rates := by
  ext a; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · intro ha; exact ⟨(a, a), ⟨ha, rfl⟩, rfl⟩

theorem snd_image_diagRel : Prod.snd '' diagRel = rates := by
  ext a; constructor
  · rintro ⟨p, hp, rfl⟩; rw [hp.2]; exact hp.1
  · intro ha; exact ⟨(a, a), ⟨ha, rfl⟩, rfl⟩

theorem fst_image_fullRel : Prod.fst '' fullRel = rates :=
  fst_image_prod _ ⟨9, by simp [rates]⟩

theorem snd_image_fullRel : Prod.snd '' fullRel = rates :=
  snd_image_prod ⟨9, by simp [rates]⟩ _

theorem hull_diagRel : hull diagRel = fullRel := by
  rw [hull, fst_image_diagRel, snd_image_diagRel]; rfl

theorem diagRel_subset_eqSuccess : diagRel ⊆ eqSuccess := fun _ hp => hp.2.symm

theorem fullRel_not_subset_eqSuccess : ¬ fullRel ⊆ eqSuccess := by
  intro h
  have : ((9, 10) : ℕ × ℕ) ∈ eqSuccess := h ⟨by simp [rates], by simp [rates]⟩
  simp [eqSuccess] at this

/-- C(1): equal catalogues, different verdicts on `R ⊆ S`. -/
theorem pump_catalogues_differ :
    Prod.fst '' diagRel = Prod.fst '' fullRel ∧ Prod.snd '' diagRel = Prod.snd '' fullRel ∧
      diagRel ⊆ eqSuccess ∧ ¬ fullRel ⊆ eqSuccess :=
  ⟨by rw [fst_image_diagRel, fst_image_fullRel], by rw [snd_image_diagRel, snd_image_fullRel],
    diagRel_subset_eqSuccess, fullRel_not_subset_eqSuccess⟩

/-- No sound catalogue certificate can certify the coordinated pump at `T = 5`. -/
theorem pump_no_catalogue_certificate :
    ¬ ∃ Φ, CatalogueSound eqSuccess Φ ∧ Φ (Prod.fst '' diagRel) (Prod.snd '' diagRel) :=
  no_catalogue_certificate_of_hull (by rw [hull_diagRel]; exact fullRel_not_subset_eqSuccess)

end Catalogue

/-! ## D. The pump model -/

section Pump

/-- Volume at (real) time `t` with inlet rate `a` and outlet rate `b`. -/
def vol (a b : ℤ) (t : ℝ) : ℝ := 10 + ((a : ℝ) - b) * t

/-- Success over `[0, T]`: the volume stays in `[6, 14]` throughout. -/
def SafeOn (a b : ℤ) (T : ℝ) : Prop := ∀ t ∈ Icc (0 : ℝ) T, 6 ≤ vol a b t ∧ vol a b t ≤ 14

/-- Linearity: checking the endpoint suffices. -/
theorem safeOn_iff_endpoint (a b : ℤ) {T : ℝ} (hT : 0 ≤ T) :
    SafeOn a b T ↔ 6 ≤ vol a b T ∧ vol a b T ≤ 14 := by
  constructor
  · intro h; exact h T ⟨hT, le_rfl⟩
  · rintro ⟨h6, h14⟩ t ⟨h0, h1⟩
    unfold vol at *
    rcases le_total 0 ((a : ℝ) - b) with hd | hd
    · have e1 := mul_le_mul_of_nonneg_left h1 hd
      have e2 := mul_nonneg hd h0
      constructor <;> linarith
    · have e1 := mul_le_mul_of_nonpos_left h1 hd
      have e2 := mul_nonpos_of_nonpos_of_nonneg hd h0
      constructor <;> linarith

/-- Integer endpoint test. -/
def okEnd (a b T : ℤ) : Prop := 6 ≤ 10 + (a - b) * T ∧ 10 + (a - b) * T ≤ 14

instance (a b T : ℤ) : Decidable (okEnd a b T) := by unfold okEnd; infer_instance

theorem safeOn_iff_okEnd (a b T : ℤ) (hT : 0 ≤ T) : SafeOn a b T ↔ okEnd a b T := by
  rw [safeOn_iff_endpoint a b (by exact_mod_cast hT)]
  have key : vol a b T = ((10 + (a - b) * T : ℤ) : ℝ) := by unfold vol; push_cast; ring
  rw [key, okEnd]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> first | exact_mod_cast h1 | exact_mod_cast h2

/-- The admissible rates, as integers. -/
def pumpRates : Finset ℤ := {9, 10, 11}

theorem okEnd_T2 : ∀ a ∈ pumpRates, ∀ b ∈ pumpRates, okEnd a b 2 := by decide

theorem okEnd_T4 : ∀ a ∈ pumpRates, ∀ b ∈ pumpRates, (okEnd a b 4 ↔ -1 ≤ a - b ∧ a - b ≤ 1) := by
  decide

theorem okEnd_T5 : ∀ a ∈ pumpRates, ∀ b ∈ pumpRates, (okEnd a b 5 ↔ a = b) := by decide

/-- D: at `T = 2` every pair of admissible rates succeeds. -/
theorem pump_T2 : ∀ a ∈ pumpRates, ∀ b ∈ pumpRates, SafeOn a b 2 := by
  intro a ha b hb
  have := (safeOn_iff_okEnd a b 2 (by norm_num)).2 (okEnd_T2 a ha b hb)
  simpa using this

/-- D: at `T = 4` success iff `|a - b| ≤ 1`. -/
theorem pump_T4 : ∀ a ∈ pumpRates, ∀ b ∈ pumpRates, (SafeOn a b 4 ↔ |a - b| ≤ 1) := by
  intro a ha b hb
  have := safeOn_iff_okEnd a b 4 (by norm_num)
  push_cast at this
  rw [this, okEnd_T4 a ha b hb, abs_le]

/-- D: at `T = 5` success iff `a = b`. -/
theorem pump_T5 : ∀ a ∈ pumpRates, ∀ b ∈ pumpRates, (SafeOn a b 5 ↔ a = b) := by
  intro a ha b hb
  have := safeOn_iff_okEnd a b 5 (by norm_num)
  push_cast at this
  rw [this, okEnd_T5 a ha b hb]

/-! ### Diagnosis table: settings (11, 9), actual rates in `0..30`, horizon `T = 4`. -/

/-- The two constituents. -/
inductive Station | inlet | outlet
  deriving DecidableEq

/-- Histories: (actual inlet rate, actual outlet rate) within `0..30`. -/
def pumpΓ : Set (ℤ × ℤ) := {h | 0 ≤ h.1 ∧ h.1 ≤ 30 ∧ 0 ≤ h.2 ∧ h.2 ≤ 30}

/-- Duties: actual rate equals the setting (inlet 11, outlet 9). -/
def pumpDuty : Station → Set (ℤ × ℤ)
  | .inlet => {h | h.1 = 11}
  | .outlet => {h | h.2 = 9}

/-- Final volume at `T = 4` (integer form of `vol _ _ 4`). -/
def final4 (h : ℤ × ℤ) : ℤ := 10 + (h.1 - h.2) * 4

theorem final4_eq_vol (h : ℤ × ℤ) : ((final4 h : ℤ) : ℝ) = vol h.1 h.2 4 := by
  unfold final4 vol; push_cast; ring

theorem pump_breaches_eq_empty_iff (h : ℤ × ℤ) :
    breaches pumpDuty h = ∅ ↔ h.1 = 11 ∧ h.2 = 9 := by
  rw [breaches_eq_empty_iff, mem_iInter]
  constructor
  · intro hh; exact ⟨hh .inlet, hh .outlet⟩
  · rintro ⟨h1, h2⟩ i; cases i
    · exact h1
    · exact h2

/-- Every *successful* final volume at `T = 4` reveals a breach (compliance gives 18). -/
theorem success_reveals_breach (v : ℤ) (hv : 6 ≤ v ∧ v ≤ 14) :
    Reveals pumpDuty pumpΓ final4 v := by
  intro h _ ho hF
  rw [pump_breaches_eq_empty_iff] at hF
  unfold final4 at ho
  rw [hF.1, hF.2] at ho
  omega

theorem reveals_final10 : Reveals pumpDuty pumpΓ final4 10 :=
  success_reveals_breach 10 (by norm_num)

theorem reveals_final22 : Reveals pumpDuty pumpΓ final4 22 := by
  intro h _ ho hF
  rw [pump_breaches_eq_empty_iff] at hF
  unfold final4 at ho
  rw [hF.1, hF.2] at ho
  omega

/-- Evidence set for an observed final volume. -/
def evidence4 (v : ℤ) : Set (ℤ × ℤ) := {h | h ∈ pumpΓ ∧ final4 h = v}

theorem diagnoses_final22_univ : Diagnoses pumpDuty (evidence4 22) univ :=
  (reveals_iff_diagnoses _ _ _ _).1 reveals_final22

/-- Final 22: `{inlet}` alone is not a hitting set (history (11, 8)). -/
theorem not_diagnoses_final22_inlet : ¬ Diagnoses pumpDuty (evidence4 22) {Station.inlet} := by
  intro hd
  obtain ⟨i, hi, hb⟩ := hd (11, 8) ⟨by simp [pumpΓ], by simp [final4]⟩
  rw [mem_singleton_iff] at hi; subst hi
  exact hb rfl

/-- Final 22: `{outlet}` alone is not a hitting set (history (12, 9)). -/
theorem not_diagnoses_final22_outlet : ¬ Diagnoses pumpDuty (evidence4 22) {Station.outlet} := by
  intro hd
  obtain ⟨i, hi, hb⟩ := hd (12, 9) ⟨by simp [pumpΓ], by simp [final4]⟩
  rw [mem_singleton_iff] at hi; subst hi
  exact hb rfl

/-- Final 18: a compliant history (11, 9) and a doubly breaching one (10, 8). -/
theorem final18_witnesses :
    ((11, 9) ∈ evidence4 18 ∧ breaches pumpDuty (11, 9) = ∅) ∧
      ((10, 8) ∈ evidence4 18 ∧ breaches pumpDuty (10, 8) = univ) := by
  refine ⟨⟨⟨by simp [pumpΓ], by simp [final4]⟩, (pump_breaches_eq_empty_iff _).2 ⟨rfl, rfl⟩⟩,
    ⟨⟨by simp [pumpΓ], by simp [final4]⟩, ?_⟩⟩
  refine eq_univ_of_forall fun i => ?_
  show ((10, 8) : ℤ × ℤ) ∉ pumpDuty i
  cases i <;> simp [pumpDuty]

theorem final18_no_diagnosis (S : Set Station) : ¬ Diagnoses pumpDuty (evidence4 18) S :=
  not_diagnoses_of_compliant _ _ final18_witnesses.1.1 final18_witnesses.1.2 S

/-- Refined observation: inlet reading together with final volume. -/
def inletFinal (h : ℤ × ℤ) : ℤ × ℤ := (h.1, final4 h)

theorem final4_factor : final4 = Prod.snd ∘ inletFinal := rfl

/-- By monotonicity (B(3)), the refined observation (11, 22) still reveals a breach. -/
theorem reveals_inlet11_final22 : Reveals pumpDuty pumpΓ inletFinal (11, 22) :=
  reveals_refine pumpDuty pumpΓ inletFinal Prod.snd final4_factor reveals_final22 rfl

/-- Inlet reading 11 and final 22 force an outlet breach. -/
theorem inlet11_final22_outlet :
    Diagnoses pumpDuty {h | h ∈ pumpΓ ∧ inletFinal h = (11, 22)} {Station.outlet} := by
  rintro h ⟨_, ho⟩
  refine ⟨.outlet, rfl, ?_⟩
  simp only [inletFinal, final4, Prod.mk.injEq] at ho
  show ¬ h.2 = 9
  omega

/-- Inlet reading 11 and final 18 force compliance (empty breach set). -/
theorem inlet11_final18_compliant :
    ∀ h ∈ pumpΓ, inletFinal h = (11, 18) → breaches pumpDuty h = ∅ := by
  intro h _ ho
  simp only [inletFinal, final4, Prod.mk.injEq] at ho
  rw [pump_breaches_eq_empty_iff]
  omega

end Pump

/-! ## E. Three purposes on a finite table -/

section Purposes
variable {m n : ℕ}

/-- `C` is a choosing set: every row succeeds in some column of `C`. -/
def IsChoosing (M : Fin m → Fin n → Bool) (C : Finset (Fin n)) : Prop :=
  ∀ r, ∃ c ∈ C, M r c = true

/-- `K` is an exact rectangle cover: the union of the rectangles is exactly the success set
(so each rectangle lies inside the successes). -/
def IsExactCover (M : Fin m → Fin n → Bool) (K : Finset (Finset (Fin m) × Finset (Fin n))) :
    Prop :=
  ∀ r c, M r c = true ↔ ∃ k ∈ K, r ∈ k.1 ∧ c ∈ k.2

instance (M : Fin m → Fin n → Bool) (C : Finset (Fin n)) : Decidable (IsChoosing M C) := by
  unfold IsChoosing; infer_instance

instance (M : Fin m → Fin n → Bool) (K : Finset (Finset (Fin m) × Finset (Fin n))) :
    Decidable (IsExactCover M K) := by
  unfold IsExactCover; infer_instance

/-- Least size of a choosing set (one-way message to a column chooser). -/
noncomputable def chooseNum (M : Fin m → Fin n → Bool) : ℕ :=
  sInf {k | ∃ C : Finset (Fin n), C.card = k ∧ IsChoosing M C}

/-- Least size of an exact rectangle cover. -/
noncomputable def coverNum (M : Fin m → Fin n → Bool) : ℕ :=
  sInf {k | ∃ K : Finset (Finset (Fin m) × Finset (Fin n)), K.card = k ∧ IsExactCover M K}

/-- Number of distinct rows. -/
def rowsNum (M : Fin m → Fin n → Bool) : ℕ := (Finset.univ.image M).card

theorem chooseNum_le (M : Fin m → Fin n → Bool) {C : Finset (Fin n)} (hC : IsChoosing M C) :
    chooseNum M ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

theorem chooseNum_spec (M : Fin m → Fin n → Bool) (hM : ∀ r, ∃ c, M r c = true) :
    ∃ C : Finset (Fin n), C.card = chooseNum M ∧ IsChoosing M C := by
  have hne : ∃ k, ∃ C : Finset (Fin n), C.card = k ∧ IsChoosing M C :=
    ⟨_, Finset.univ, rfl, fun r => let ⟨c, hc⟩ := hM r; ⟨c, Finset.mem_univ _, hc⟩⟩
  exact Nat.sInf_mem (s := {k | ∃ C : Finset (Fin n), C.card = k ∧ IsChoosing M C}) hne

theorem coverNum_le (M : Fin m → Fin n → Bool) {K : Finset (Finset (Fin m) × Finset (Fin n))}
    (hK : IsExactCover M K) : coverNum M ≤ K.card :=
  Nat.sInf_le ⟨K, rfl, hK⟩

/-- The cover by singleton rectangles, one per success cell. -/
def singletonCover (M : Fin m → Fin n → Bool) : Finset (Finset (Fin m) × Finset (Fin n)) :=
  (Finset.univ.filter (fun p : Fin m × Fin n => M p.1 p.2 = true)).image
    (fun p => ({p.1}, {p.2}))

theorem singletonCover_exact (M : Fin m → Fin n → Bool) : IsExactCover M (singletonCover M) := by
  intro r c
  simp only [singletonCover, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact ⟨_, ⟨(r, c), h, rfl⟩, Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
  · rintro ⟨k, ⟨p, hp, rfl⟩, hr, hc⟩
    rw [Finset.mem_singleton] at hr hc
    subst hr; subst hc; exact hp

theorem coverNum_spec (M : Fin m → Fin n → Bool) :
    ∃ K : Finset (Finset (Fin m) × Finset (Fin n)), K.card = coverNum M ∧ IsExactCover M K := by
  have hne : ∃ k, ∃ K : Finset (Finset (Fin m) × Finset (Fin n)),
      K.card = k ∧ IsExactCover M K := ⟨_, _, rfl, singletonCover_exact M⟩
  exact Nat.sInf_mem
    (s := {k | ∃ K : Finset (Finset (Fin m) × Finset (Fin n)), K.card = k ∧ IsExactCover M K}) hne

/-- A transversal: at most one chosen element per member with nonempty second component. -/
theorem exists_transversal {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : Finset (α × Finset β)) :
    ∃ C : Finset β, C.card ≤ K.card ∧ ∀ k ∈ K, k.2.Nonempty → ∃ c ∈ C, c ∈ k.2 := by
  induction K using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert k K hk ih =>
    obtain ⟨C, hcard, hC⟩ := ih
    by_cases hne : k.2.Nonempty
    · obtain ⟨c, hc⟩ := hne
      refine ⟨insert c C, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hk]
        exact (Finset.card_insert_le _ _).trans (by omega)
      · intro k' hk' hne'
        rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact ⟨c, Finset.mem_insert_self _ _, hc⟩
        · obtain ⟨c', hc', hc'k⟩ := hC k' hk' hne'
          exact ⟨c', Finset.mem_insert_of_mem hc', hc'k⟩
    · refine ⟨C, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hk]; omega
      · intro k' hk' hne'
        rcases Finset.mem_insert.1 hk' with rfl | hk'
        · exact absurd hne' hne
        · exact hC k' hk' hne'

/-- Any exact rectangle cover of size `k` yields a choosing set of size at most `k`. -/
theorem choosing_of_exactCover (M : Fin m → Fin n → Bool) (hM : ∀ r, ∃ c, M r c = true)
    {K : Finset (Finset (Fin m) × Finset (Fin n))} (hK : IsExactCover M K) :
    ∃ C : Finset (Fin n), C.card ≤ K.card ∧ IsChoosing M C := by
  obtain ⟨C, hcard, hC⟩ := exists_transversal K
  refine ⟨C, hcard, fun r => ?_⟩
  obtain ⟨c, hc⟩ := hM r
  obtain ⟨k, hk, hr, hck⟩ := (hK r c).1 hc
  obtain ⟨c', hc'C, hc'k⟩ := hC k hk ⟨c, hck⟩
  exact ⟨c', hc'C, (hK r c').2 ⟨k, hk, hr, hc'k⟩⟩

/-- The cover by distinct-row classes. -/
def rowClassCover (M : Fin m → Fin n → Bool) : Finset (Finset (Fin m) × Finset (Fin n)) :=
  (Finset.univ.image M).image
    (fun v => (Finset.univ.filter (fun r => M r = v), Finset.univ.filter (fun c => v c = true)))

theorem rowClassCover_exact (M : Fin m → Fin n → Bool) : IsExactCover M (rowClassCover M) := by
  intro r c
  constructor
  · intro h
    refine ⟨(Finset.univ.filter (fun r' => M r' = M r),
      Finset.univ.filter (fun c => M r c = true)), ?_, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨M r, Finset.mem_image_of_mem _ (Finset.mem_univ r), rfl⟩
    · simp
    · simpa using h
  · rintro ⟨k, hk, hr, hc⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hc
    rw [hr]; exact hc

theorem rowClassCover_card (M : Fin m → Fin n → Bool) : (rowClassCover M).card ≤ rowsNum M :=
  Finset.card_image_le

/-- E: choosing needs no more columns than an optimal exact cover has rectangles. -/
theorem chooseNum_le_coverNum (M : Fin m → Fin n → Bool) (hM : ∀ r, ∃ c, M r c = true) :
    chooseNum M ≤ coverNum M := by
  obtain ⟨K, hKc, hK⟩ := coverNum_spec M
  obtain ⟨C, hCc, hC⟩ := choosing_of_exactCover M hM hK
  exact (chooseNum_le M hC).trans (hKc ▸ hCc)

/-- E: an optimal exact cover has no more rectangles than there are distinct rows. -/
theorem coverNum_le_rowsNum (M : Fin m → Fin n → Bool) : coverNum M ≤ rowsNum M :=
  (coverNum_le M (rowClassCover_exact M)).trans (rowClassCover_card M)

theorem chooseNum_le_coverNum_le_rowsNum (M : Fin m → Fin n → Bool)
    (hM : ∀ r, ∃ c, M r c = true) :
    chooseNum M ≤ coverNum M ∧ coverNum M ≤ rowsNum M :=
  ⟨chooseNum_le_coverNum M hM, coverNum_le_rowsNum M⟩

/-! ### The 3×3 pump table at `T = 4` (rows: inlet 9,10,11; columns: outlet 9,10,11) -/

def pumpTable4 : Fin 3 → Fin 3 → Bool :=
  fun i j => decide ((i : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (i : ℕ) + 1)

/-- The table is the `T = 4` endpoint test on rates `9 + i`, `9 + j`. -/
theorem pumpTable4_spec :
    ∀ i j : Fin 3, pumpTable4 i j = true ↔ okEnd (9 + (i : ℕ)) (9 + (j : ℕ)) 4 := by decide

theorem pumpTable4_rows : ∀ r, ∃ c, pumpTable4 r c = true := by decide

theorem pumpTable4_choose1 : IsChoosing pumpTable4 {1} := by decide

theorem pumpTable4_cover2 : IsExactCover pumpTable4 {({0, 1}, {0, 1}), ({1, 2}, {1, 2})} := by
  decide

/-- The success set is not a product: no single rectangle covers exactly. -/
theorem pumpTable4_no_single (A : Finset (Fin 3)) (B : Finset (Fin 3)) :
    ¬ IsExactCover pumpTable4 {(A, B)} := by
  intro hK
  have h00 := (hK 0 0).1 (by decide)
  have h22 := (hK 2 2).1 (by decide)
  simp only [Finset.mem_singleton, exists_eq_left] at h00 h22
  have h02 := (hK 0 2).2 ⟨(A, B), Finset.mem_singleton_self _, h00.1, h22.2⟩
  exact absurd h02 (by decide)

theorem pumpTable4_distinct_rows :
    ∀ i j : Fin 3, i ≠ j → ∃ c, pumpTable4 i c ≠ pumpTable4 j c := by decide

theorem pumpTable4_chooseNum : chooseNum pumpTable4 = 1 := by
  apply le_antisymm
  · exact (chooseNum_le _ pumpTable4_choose1).trans (by decide)
  · obtain ⟨C, hc, hC⟩ := chooseNum_spec _ pumpTable4_rows
    rw [← hc, Nat.one_le_iff_ne_zero]
    intro h0
    rw [Finset.card_eq_zero] at h0
    obtain ⟨c, hcC, -⟩ := hC 0
    simp [h0] at hcC

theorem pumpTable4_coverNum : coverNum pumpTable4 = 2 := by
  apply le_antisymm
  · exact (coverNum_le _ pumpTable4_cover2).trans (by decide)
  · obtain ⟨K, hc, hK⟩ := coverNum_spec pumpTable4
    rw [← hc]
    by_contra hlt
    rw [not_le] at hlt
    interval_cases h : K.card
    · rw [Finset.card_eq_zero] at h
      obtain ⟨k, hk, -⟩ := (hK 0 0).1 (by decide)
      simp [h] at hk
    · obtain ⟨⟨A, B⟩, rfl⟩ := Finset.card_eq_one.1 h
      exact pumpTable4_no_single A B hK

theorem pumpTable4_rowsNum : rowsNum pumpTable4 = 3 := by decide

/-! ### Gap family: `M r c = (r ≠ c)` on `Fin n`, `n ≥ 2` -/

def gapTable (n : ℕ) : Fin n → Fin n → Bool := fun r c => decide (r ≠ c)

theorem gapTable_choose2 (hn : 2 ≤ n) :
    IsChoosing (gapTable n) {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  intro r
  by_cases h : r = ⟨0, by omega⟩
  · refine ⟨⟨1, by omega⟩, by simp, ?_⟩
    subst h; simp [gapTable, Fin.ext_iff]
  · exact ⟨⟨0, by omega⟩, by simp, by simp [gapTable, h]⟩

theorem gapTable_chooseNum (hn : 2 ≤ n) : chooseNum (gapTable n) = 2 := by
  apply le_antisymm
  · refine (chooseNum_le _ (gapTable_choose2 hn)).trans (le_of_eq ?_)
    rw [Finset.card_pair]; simp [Fin.ext_iff]
  · have hrows : ∀ r, ∃ c, gapTable n r c = true := fun r =>
      ⟨if r = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
        split_ifs with h
        · subst h; simp [gapTable, Fin.ext_iff]
        · simp [gapTable, h]⟩
    obtain ⟨C, hc, hC⟩ := chooseNum_spec _ hrows
    rw [← hc]
    by_contra hlt
    rw [not_le] at hlt
    interval_cases h : C.card
    · rw [Finset.card_eq_zero] at h
      obtain ⟨c, hcC, -⟩ := hC ⟨0, by omega⟩
      simp [h] at hcC
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 h
      obtain ⟨c', hc', hM⟩ := hC c
      rw [Finset.mem_singleton] at hc'
      subst hc'
      simp [gapTable] at hM

theorem gapTable_rowsNum (n : ℕ) : rowsNum (gapTable n) = n := by
  unfold rowsNum
  rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_fin]
  intro r r' h
  have := congrFun h r
  simp [gapTable] at this
  exact this.symm

/-- The gap family: two columns suffice to choose, while all `n` rows are distinct; the exact
cover number lies between. -/
theorem gapTable_gap (hn : 2 ≤ n) :
    chooseNum (gapTable n) = 2 ∧ rowsNum (gapTable n) = n ∧
      2 ≤ coverNum (gapTable n) ∧ coverNum (gapTable n) ≤ n := by
  have hrows : ∀ r, ∃ c, gapTable n r c = true := fun r =>
    ⟨if r = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
      split_ifs with h
      · subst h; simp [gapTable, Fin.ext_iff]
      · simp [gapTable, h]⟩
  refine ⟨gapTable_chooseNum hn, gapTable_rowsNum n, ?_, ?_⟩
  · rw [← gapTable_chooseNum hn]; exact chooseNum_le_coverNum _ hrows
  · exact (coverNum_le_rowsNum _).trans (gapTable_rowsNum n).le

end Purposes

end B059
