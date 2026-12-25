import Mathlib
import CascadeMemory.Agreement.Rejoining.MarginalHull
import CascadeMemory.DutyAssignment.Services.Location

/-!
# Guarantees, diagnosis from evidence, catalogues, and choosing, covering and judging on a finite table

Histories `H`, constituents `ι`, admissible settings `Γ : Set H`, duties `P : ι → Set H`,
success `W : Set H`, breach set `breaches P h = {i | h ∉ P i}`.

* The duties guarantee success if `Γ ∩ ⋂ i, P i ⊆ W`: every failure in `Γ` then lies outside some duty
  (`guarantee_iff_failures_covered`).  The guarantee fails iff some admissible history fails with no breach
  (`not_guarantee_iff`; `Drain.sound_iff_compliantFailures_empty`).
* A set `S` of constituents diagnoses the evidence `E`, `LocatedTo E P S`, iff it meets the breach set of every history
  in it (`diagnoses_iff_hitting`).  A finer observation keeps what a coarser one reveals (`reveals_refine`), and a
  larger `Γ` can only destroy revelations (`reveals_antitone`).  Bare failure reveals a breach iff the guarantee holds
  (`bareFailure_reveals_iff`).
* A sound certificate that reads only the two catalogues of a relation certifies its product hull with it
  (`catalogue_guarantee_hull`), so one accepting the catalogues of `R` exists iff `hull R ⊆ S`
  (`catalogue_certifiable_iff`).  Two pump relations with equal catalogues get different verdicts
  (`pump_catalogues_differ`).
* The pump: at horizons 2, 4 and 5 every pair of admissible rates succeeds, those at most 1 apart, and the equal ones
  (`pump_T2`, `pump_T4`, `pump_T5`).
* On a finite table in which every row has a success, choosing a column needs no more messages than a smallest exact
  rectangle cover has rectangles (`chooseNum_le_coverNum`).  In every table that number is at most the number of
  distinct rows with a success (`coverNum_le_nonempty_rows`), and so at most the number of distinct rows
  (`coverNum_le_rowsNum`).  For choosing, a row cover is enough (`choosing_of_rowCover`), and an exact cover is one if
  every row has a success (`rowCover_of_exact`).  On `gapTable n`, for `n ≥ 2`, two messages are enough for choosing,
  and there are `n` distinct rows (`gapTable_gap`).
-/

namespace Cascade.Organization.Guarantees
open Set
open DutyAssignment.Services.Division (LocatedTo not_locatedTo_of_compliant)

/-! ## Guarantee -/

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

theorem not_guarantee_iff (Γ W : Set H) (P : ι → Set H) :
    ¬ (Γ ∩ (⋂ i, P i) ⊆ W) ↔ ∃ h ∈ Γ, h ∉ W ∧ breaches P h = ∅ := by
  simp only [not_subset, mem_inter_iff, breaches_eq_empty_iff]
  constructor
  · rintro ⟨h, ⟨hΓ, hP⟩, hW⟩; exact ⟨h, hΓ, hW, hP⟩
  · rintro ⟨h, hΓ, hW, hP⟩; exact ⟨h, ⟨hΓ, hP⟩, hW⟩

end Guarantee

/-! ## Diagnosis from evidence -/

section Diagnosis
variable {H ι O O' : Type*}

theorem diagnoses_iff_hitting (P : ι → Set H) (E : Set H) (S : Set ι) :
    LocatedTo E P S ↔ ∀ h ∈ E, (S ∩ breaches P h).Nonempty := by
  simp [LocatedTo, Set.Nonempty, breaches]

theorem exists_diagnoses_iff_univ (P : ι → Set H) (E : Set H) :
    (∃ S, LocatedTo E P S) ↔ LocatedTo E P univ := by
  constructor
  · rintro ⟨S, hS⟩ h hh
    obtain ⟨i, -, hi⟩ := hS h hh
    exact ⟨i, mem_univ _, hi⟩
  · intro hu; exact ⟨univ, hu⟩

theorem diagnoses_univ_iff (P : ι → Set H) (E : Set H) :
    LocatedTo E P univ ↔ ∀ h ∈ E, breaches P h ≠ ∅ := by
  simp only [LocatedTo, mem_univ, true_and, ne_eq, breaches_eq_empty_iff, mem_iInter, not_forall]

/-- Observation `o` (under `obs`, within `Γ`) reveals a breach. It warrants a breach in the actual history
only if that history lies in `Γ`. -/
def Reveals (P : ι → Set H) (Γ : Set H) (obs : H → O) (o : O) : Prop :=
  ∀ h ∈ Γ, obs h = o → breaches P h ≠ ∅

theorem reveals_iff_diagnoses (P : ι → Set H) (Γ : Set H) (obs : H → O) (o : O) :
    Reveals P Γ obs o ↔ LocatedTo {h | h ∈ Γ ∧ obs h = o} P univ := by
  rw [diagnoses_univ_iff]
  constructor
  · rintro hr h ⟨hΓ, ho⟩; exact hr h hΓ ho
  · intro hd h hΓ ho; exact hd h ⟨hΓ, ho⟩

theorem reveals_refine (P : ι → Set H) (Γ : Set H) {obs : H → O} (obs' : H → O') (g : O' → O)
    (hfac : obs = g ∘ obs') {o : O} (hr : Reveals P Γ obs o) {o' : O'} (hg : g o' = o) :
    Reveals P Γ obs' o' := by
  intro h hΓ ho'
  apply hr h hΓ
  rw [hfac, Function.comp_apply, ho', hg]

theorem reveals_antitone (P : ι → Set H) {Γ Γ' : Set H} (hΓ : Γ ⊆ Γ') (obs : H → O) (o : O)
    (hr : Reveals P Γ' obs o) : Reveals P Γ obs o :=
  fun h hh ho => hr h (hΓ hh) ho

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

/-! ## Local catalogues vs the joint relation -/

section Catalogue
variable {α β : Type*}

-- The product hull of a relation, the product of its two catalogues, is `Agreement.Rejoining.MarginalHull.hull`.
open Agreement.Rejoining.MarginalHull (hull subset_hull hull_marginals)

/-- A certificate `Φ` that reads only the two catalogues is sound for success set `S` if
whenever it accepts the catalogues of a relation, that relation lies inside `S`. A catalogue here
is a part's own value set. -/
def CatalogueSound (S : Set (α × β)) (Φ : Set α → Set β → Prop) : Prop :=
  ∀ R : Set (α × β), Φ (Prod.fst '' R) (Prod.snd '' R) → R ⊆ S

theorem catalogue_guarantee_hull {S : Set (α × β)} {Φ : Set α → Set β → Prop}
    (hΦ : CatalogueSound S Φ) {R : Set (α × β)} (hR : Φ (Prod.fst '' R) (Prod.snd '' R)) :
    hull R ⊆ S :=
  hΦ (hull R) (by rw [(hull_marginals R).1, (hull_marginals R).2]; exact hR)

theorem catalogue_certifiable_iff (S R : Set (α × β)) :
    (∃ Φ, CatalogueSound S Φ ∧ Φ (Prod.fst '' R) (Prod.snd '' R)) ↔ hull R ⊆ S := by
  constructor
  · rintro ⟨Φ, hΦ, hR⟩; exact catalogue_guarantee_hull hΦ hR
  · intro h
    refine ⟨fun A B => A ×ˢ B ⊆ S, ?_, h⟩
    intro R' hR'
    exact (subset_hull R').trans hR'

/-! ### The pump instance -/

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

theorem pump_catalogues_differ :
    Prod.fst '' diagRel = Prod.fst '' fullRel ∧ Prod.snd '' diagRel = Prod.snd '' fullRel ∧
      diagRel ⊆ eqSuccess ∧ ¬ fullRel ⊆ eqSuccess :=
  ⟨by rw [fst_image_diagRel, fst_image_fullRel], by rw [snd_image_diagRel, snd_image_fullRel],
    diagRel_subset_eqSuccess, fullRel_not_subset_eqSuccess⟩

theorem pump_no_catalogue_certificate :
    ¬ ∃ Φ, CatalogueSound eqSuccess Φ ∧ Φ (Prod.fst '' diagRel) (Prod.snd '' diagRel) :=
  (catalogue_certifiable_iff _ _).not.2 (by rw [hull_diagRel]; exact fullRel_not_subset_eqSuccess)

end Catalogue

/-! ## The pump model -/

section Pump

/-- Volume at (real) time `t` with inlet rate `a` and outlet rate `b`, both constant. -/
def vol (a b : ℤ) (t : ℝ) : ℝ := 10 + ((a : ℝ) - b) * t

/-- Success over `[0, T]`: the volume stays in `[6, 14]` throughout. -/
def SafeOn (a b : ℤ) (T : ℝ) : Prop := ∀ t ∈ Icc (0 : ℝ) T, 6 ≤ vol a b t ∧ vol a b t ≤ 14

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

theorem pump_T2 : ∀ a ∈ pumpRates, ∀ b ∈ pumpRates, SafeOn a b 2 := by
  intro a ha b hb
  have := (safeOn_iff_okEnd a b 2 (by norm_num)).2 (okEnd_T2 a ha b hb)
  simpa using this

theorem pump_T4 : ∀ a ∈ pumpRates, ∀ b ∈ pumpRates, (SafeOn a b 4 ↔ |a - b| ≤ 1) := by
  intro a ha b hb
  have := safeOn_iff_okEnd a b 4 (by norm_num)
  push_cast at this
  rw [this, okEnd_T4 a ha b hb, abs_le]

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

theorem not_diagnoses_final22_inlet : ¬ LocatedTo (evidence4 22) pumpDuty {Station.inlet} := by
  intro hd
  obtain ⟨i, hi, hb⟩ := hd (11, 8) ⟨by simp [pumpΓ], by simp [final4]⟩
  rw [mem_singleton_iff] at hi; subst hi
  exact hb rfl

theorem not_diagnoses_final22_outlet : ¬ LocatedTo (evidence4 22) pumpDuty {Station.outlet} := by
  intro hd
  obtain ⟨i, hi, hb⟩ := hd (12, 9) ⟨by simp [pumpΓ], by simp [final4]⟩
  rw [mem_singleton_iff] at hi; subst hi
  exact hb rfl

theorem final18_witnesses :
    ((11, 9) ∈ evidence4 18 ∧ breaches pumpDuty (11, 9) = ∅) ∧
      ((10, 8) ∈ evidence4 18 ∧ breaches pumpDuty (10, 8) = univ) := by
  refine ⟨⟨⟨by simp [pumpΓ], by simp [final4]⟩, (pump_breaches_eq_empty_iff _).2 ⟨rfl, rfl⟩⟩,
    ⟨⟨by simp [pumpΓ], by simp [final4]⟩, ?_⟩⟩
  refine eq_univ_of_forall fun i => ?_
  show ((10, 8) : ℤ × ℤ) ∉ pumpDuty i
  cases i <;> simp [pumpDuty]

theorem final18_no_diagnosis (S : Set Station) : ¬ LocatedTo (evidence4 18) pumpDuty S :=
  not_locatedTo_of_compliant final18_witnesses.1.1 (mem_iInter.1 (breaches_eq_empty_iff.1 final18_witnesses.1.2)) S

/-- Refined observation: inlet reading, by an exact sensor, together with final volume. -/
def inletFinal (h : ℤ × ℤ) : ℤ × ℤ := (h.1, final4 h)

theorem inlet11_final22_outlet :
    LocatedTo {h | h ∈ pumpΓ ∧ inletFinal h = (11, 22)} pumpDuty {Station.outlet} := by
  rintro h ⟨_, ho⟩
  refine ⟨.outlet, rfl, ?_⟩
  simp only [inletFinal, final4, Prod.mk.injEq] at ho
  show ¬ h.2 = 9
  omega

theorem inlet11_final18_compliant :
    ∀ h ∈ pumpΓ, inletFinal h = (11, 18) → breaches pumpDuty h = ∅ := by
  intro h _ ho
  simp only [inletFinal, final4, Prod.mk.injEq] at ho
  rw [pump_breaches_eq_empty_iff]
  omega

end Pump

/-! ## Choosing, covering and judging on a finite table -/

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

/-- Least size of a choosing set: when every row has a success, the fewest messages, sent once by
someone who sees only the row, from which a receiver can secure success by choosing one column for
the whole run. -/
noncomputable def chooseNum (M : Fin m → Fin n → Bool) : ℕ :=
  sInf {k | ∃ C : Finset (Fin n), C.card = k ∧ IsChoosing M C}

/-- Least size of an exact rectangle cover: the fewest shared modes, each a set of rows with a set of
columns, that describe the success relation exactly. -/
noncomputable def coverNum (M : Fin m → Fin n → Bool) : ℕ :=
  sInf {k | ∃ K : Finset (Finset (Fin m) × Finset (Fin n)), K.card = k ∧ IsExactCover M K}

/-- Number of distinct rows (response profiles): the fewest messages, sent once by someone who sees
only the row, from which a receiver can judge every column. -/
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

/-- Rectangles inside the successes such that every row lies in one with a nonempty column set. -/
def IsRowCover (M : Fin m → Fin n → Bool)
    (K : Finset (Finset (Fin m) × Finset (Fin n))) : Prop :=
  (∀ k ∈ K, ∀ r ∈ k.1, ∀ c ∈ k.2, M r c = true) ∧ ∀ r, ∃ k ∈ K, r ∈ k.1 ∧ k.2.Nonempty

theorem choosing_of_rowCover (M : Fin m → Fin n → Bool)
    {K : Finset (Finset (Fin m) × Finset (Fin n))} (hK : IsRowCover M K) :
    ∃ C : Finset (Fin n), C.card ≤ K.card ∧ IsChoosing M C := by
  obtain ⟨C, hcard, hC⟩ := exists_transversal K
  refine ⟨C, hcard, fun r => ?_⟩
  obtain ⟨k, hk, hr, hne⟩ := hK.2 r
  obtain ⟨c', hc'C, hc'k⟩ := hC k hk hne
  exact ⟨c', hc'C, hK.1 k hk r hr c' hc'k⟩

theorem rowCover_of_exact (M : Fin m → Fin n → Bool) (hM : ∀ r, ∃ c, M r c = true)
    {K : Finset (Finset (Fin m) × Finset (Fin n))} (hK : IsExactCover M K) : IsRowCover M K := by
  refine ⟨fun k hk r hr c hc => (hK r c).2 ⟨k, hk, hr, hc⟩, fun r => ?_⟩
  obtain ⟨c, hc⟩ := hM r
  obtain ⟨k, hk, hr, hck⟩ := (hK r c).1 hc
  exact ⟨k, hk, hr, c, hck⟩

theorem rowClasses_exact (M : Fin m → Fin n → Bool) :
    IsExactCover M (((Finset.univ.image M).erase fun _ => false).image fun v =>
      (Finset.univ.filter (M · = v), Finset.univ.filter (v · = true))) := fun r c => by
  rw [Finset.exists_mem_image]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_image]
  exact ⟨fun h => ⟨M r, ⟨fun h0 => by simp [h0] at h, r, rfl⟩, rfl, h⟩, fun ⟨_, _, hr, h⟩ => hr ▸ h⟩

theorem chooseNum_le_coverNum (M : Fin m → Fin n → Bool) (hM : ∀ r, ∃ c, M r c = true) :
    chooseNum M ≤ coverNum M := by
  obtain ⟨K, hKc, hK⟩ := coverNum_spec M
  obtain ⟨C, hCc, hC⟩ := choosing_of_rowCover M (rowCover_of_exact M hM hK)
  exact (chooseNum_le M hC).trans (hKc ▸ hCc)

theorem coverNum_le_nonempty_rows (M : Fin m → Fin n → Bool) :
    coverNum M ≤ ((Finset.univ.image M).erase fun _ => false).card :=
  (coverNum_le M (rowClasses_exact M)).trans Finset.card_image_le

theorem coverNum_le_rowsNum (M : Fin m → Fin n → Bool) : coverNum M ≤ rowsNum M :=
  (coverNum_le_nonempty_rows M).trans Finset.card_erase_le

/-! ### The 3×3 pump table at `T = 4` (rows: inlet 9,10,11; columns: outlet 9,10,11) -/

def pumpTable4 : Fin 3 → Fin 3 → Bool :=
  fun i j => decide ((i : ℕ) ≤ (j : ℕ) + 1 ∧ (j : ℕ) ≤ (i : ℕ) + 1)

theorem pumpTable4_spec :
    ∀ i j : Fin 3, pumpTable4 i j = true ↔ okEnd (9 + (i : ℕ)) (9 + (j : ℕ)) 4 := by decide

theorem pumpTable4_rows : ∀ r, ∃ c, pumpTable4 r c = «true» := by decide

theorem pumpTable4_choose1 : IsChoosing pumpTable4 {1} := by decide

theorem pumpTable4_cover2 : IsExactCover pumpTable4 {({0, 1}, {0, 1}), ({1, 2}, {1, 2})} := by
  decide

theorem pumpTable4_no_single (A : Finset (Fin 3)) (B : Finset (Fin 3)) :
    ¬ IsExactCover pumpTable4 {(A, B)} := by
  intro hK
  have h00 := (hK 0 0).1 (by decide)
  have h22 := (hK 2 2).1 (by decide)
  simp only [Finset.mem_singleton, exists_eq_left] at h00 h22
  have h02 := (hK 0 2).2 ⟨(A, B), Finset.mem_singleton_self _, h00.1, h22.2⟩
  exact absurd h02 (by decide)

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
  · have hrows : ∀ r, ∃ c, gapTable n r c = «true» := fun r =>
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

theorem gapTable_gap (hn : 2 ≤ n) :
    chooseNum (gapTable n) = 2 ∧ rowsNum (gapTable n) = n ∧
      2 ≤ coverNum (gapTable n) ∧ coverNum (gapTable n) ≤ n := by
  have hrows : ∀ r, ∃ c, gapTable n r c = «true» := fun r =>
    ⟨if r = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
      split_ifs with h
      · subst h; simp [gapTable, Fin.ext_iff]
      · simp [gapTable, h]⟩
  refine ⟨gapTable_chooseNum hn, gapTable_rowsNum n, ?_, ?_⟩
  · rw [← gapTable_chooseNum hn]; exact chooseNum_le_coverNum _ hrows
  · exact (coverNum_le_rowsNum _).trans (gapTable_rowsNum n).le

end Purposes

end Cascade.Organization.Guarantees
