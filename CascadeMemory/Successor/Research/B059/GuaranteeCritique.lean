import Research.B059.Guarantee

/-!
# Critique of B059 Guarantee: exactness results and boundary witnesses
-/

namespace B059.Critique
open Set B059
open B1A02.TwoErrors (hull subset_hull)

/-! ## A. Adding a constituent is a re-specification only if its duty is not already implied -/

theorem addConstituent_same_iff {H ι : Type*} (Γ : Set H) (P : ι → Set H) (D : Set H) :
    Γ ∩ ((⋂ i, P i) ∩ D) = Γ ∩ (⋂ i, P i) ↔ Γ ∩ (⋂ i, P i) ⊆ D := by
  constructor
  · intro h x hx
    rw [← h] at hx
    exact hx.2.2
  · intro h
    ext x
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · intro hx; exact ⟨hx.1, hx.2, h hx⟩

/-- Per-history form of redivision invariance: on `Γ`, a history is compliant under `P`
iff under `Q`. -/
theorem compliant_redivision {H ι κ : Type*} (Γ : Set H) (P : ι → Set H) (Q : κ → Set H)
    (hPQ : Γ ∩ (⋂ i, P i) = Γ ∩ (⋂ j, Q j)) {h : H} (hΓ : h ∈ Γ) :
    breaches P h = ∅ ↔ breaches Q h = ∅ := by
  rw [breaches_eq_empty_iff, breaches_eq_empty_iff]
  constructor
  · intro hp; exact ((hPQ ▸ (⟨hΓ, hp⟩ : h ∈ Γ ∩ ⋂ i, P i)) : h ∈ Γ ∩ ⋂ j, Q j).2
  · intro hq; exact ((hPQ.symm ▸ (⟨hΓ, hq⟩ : h ∈ Γ ∩ ⋂ j, Q j)) : h ∈ Γ ∩ ⋂ i, P i).2

/-! ## A. "Organization failure" vs "part breach" is not a partition of failures.
Pump, settings (11, 9), horizon 4: the planned history fails (final 18), so the guarantee fails;
and the breached history (11, 8) also fails. A breach on a failing occasion does not exclude
organization failure. -/

def pumpW4 : Set (ℤ × ℤ) := {h | 6 ≤ final4 h ∧ final4 h ≤ 14}

theorem pump_guarantee_fails : ¬ (pumpΓ ∩ (⋂ i, pumpDuty i) ⊆ pumpW4) := by
  rw [not_guarantee_iff]
  refine ⟨(11, 9), by simp [pumpΓ], by simp [pumpW4, final4], ?_⟩
  exact (pump_breaches_eq_empty_iff _).2 ⟨rfl, rfl⟩

theorem pump_breached_failure_with_org_failure :
    ((11, 8) : ℤ × ℤ) ∈ pumpΓ ∧ ((11, 8) : ℤ × ℤ) ∉ pumpW4 ∧
      breaches pumpDuty ((11, 8) : ℤ × ℤ) = {Station.outlet} ∧
      ¬ (pumpΓ ∩ (⋂ i, pumpDuty i) ⊆ pumpW4) := by
  refine ⟨by simp [pumpΓ], by simp [pumpW4, final4], ?_, pump_guarantee_fails⟩
  ext i; cases i <;> simp [pumpDuty]

/-! ## A. Naming the linkage "settings agree" as a third constituent, keeping the inlet and
outlet duties, makes the joint compliant set empty: the guarantee then holds vacuously for every
success set, and every admitted history carries a breach. -/

inductive Station3 | inlet | outlet | link

def pumpDuty3 : Station3 → Set (ℤ × ℤ)
  | .inlet => {h | h.1 = 11}
  | .outlet => {h | h.2 = 9}
  | .link => {h | h.1 = h.2}

theorem pumpDuty3_infeasible : pumpΓ ∩ (⋂ i, pumpDuty3 i) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro h ⟨-, hP⟩
  have h1 : h.1 = 11 := mem_iInter.1 hP .inlet
  have h2 : h.2 = 9 := mem_iInter.1 hP .outlet
  have h3 : h.1 = h.2 := mem_iInter.1 hP .link
  omega

theorem pumpDuty3_vacuous_guarantee (W : Set (ℤ × ℤ)) :
    pumpΓ ∩ (⋂ i, pumpDuty3 i) ⊆ W := by
  rw [pumpDuty3_infeasible]; exact empty_subset W

theorem pumpDuty3_every_history_breached :
    ∀ h ∈ pumpΓ, breaches pumpDuty3 h ≠ ∅ := by
  intro h hΓ hF
  have hm : h ∈ pumpΓ ∩ (⋂ i, pumpDuty3 i) := ⟨hΓ, breaches_eq_empty_iff.1 hF⟩
  rw [pumpDuty3_infeasible] at hm
  exact hm

/-! ## C. Exactness: a sound catalogue certificate for `R` exists iff `hull R ⊆ S`. -/

theorem catalogue_certifiable_iff {α β : Type*} (S R : Set (α × β)) :
    (∃ Φ, CatalogueSound S Φ ∧ Φ (Prod.fst '' R) (Prod.snd '' R)) ↔ hull R ⊆ S := by
  constructor
  · rintro ⟨Φ, hΦ, hR⟩; exact catalogue_guarantee_hull hΦ hR
  · intro h
    refine ⟨fun A B => A ×ˢ B ⊆ S, ?_, h⟩
    intro R' hR'
    exact (subset_hull R').trans hR'

/-! ## D. The first inequality needs no exactness: chooseNum is exactly the least number of
success rectangles (each inside the successes) whose row sets cover every row. -/

def IsRowCover {m n : ℕ} (M : Fin m → Fin n → Bool)
    (K : Finset (Finset (Fin m) × Finset (Fin n))) : Prop :=
  (∀ k ∈ K, ∀ r ∈ k.1, ∀ c ∈ k.2, M r c = true) ∧ ∀ r, ∃ k ∈ K, r ∈ k.1 ∧ k.2.Nonempty

theorem choosing_of_rowCover {m n : ℕ} (M : Fin m → Fin n → Bool)
    {K : Finset (Finset (Fin m) × Finset (Fin n))} (hK : IsRowCover M K) :
    ∃ C : Finset (Fin n), C.card ≤ K.card ∧ IsChoosing M C := by
  obtain ⟨C, hcard, hC⟩ := exists_transversal K
  refine ⟨C, hcard, fun r => ?_⟩
  obtain ⟨k, hk, hr, hne⟩ := hK.2 r
  obtain ⟨c', hc'C, hc'k⟩ := hC k hk hne
  exact ⟨c', hc'C, hK.1 k hk r hr c' hc'k⟩

theorem rowCover_of_choosing {m n : ℕ} (M : Fin m → Fin n → Bool) {C : Finset (Fin n)}
    (hC : IsChoosing M C) :
    ∃ K : Finset (Finset (Fin m) × Finset (Fin n)), K.card ≤ C.card ∧ IsRowCover M K := by
  refine ⟨C.image (fun c => (Finset.univ.filter (fun r => M r c = true), {c})),
    Finset.card_image_le, ?_, ?_⟩
  · intro k hk r hr c hc
    obtain ⟨c0, -, rfl⟩ := Finset.mem_image.1 hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Finset.mem_singleton] at hc; subst hc; exact hr
  · intro r
    obtain ⟨c, hcC, hc⟩ := hC r
    exact ⟨_, Finset.mem_image_of_mem _ hcC, by simpa using hc, Finset.singleton_nonempty _⟩

/-- An exact cover is a row cover once every row has a success. -/
theorem rowCover_of_exact {m n : ℕ} (M : Fin m → Fin n → Bool) (hM : ∀ r, ∃ c, M r c = true)
    {K : Finset (Finset (Fin m) × Finset (Fin n))} (hK : IsExactCover M K) : IsRowCover M K := by
  refine ⟨fun k hk r hr c hc => (hK r c).2 ⟨k, hk, hr, hc⟩, fun r => ?_⟩
  obtain ⟨c, hc⟩ := hM r
  obtain ⟨k, hk, hr, hck⟩ := (hK r c).1 hc
  exact ⟨k, hk, hr, c, hck⟩

/-- Without the every-row-has-a-success hypothesis the Lean inequality holds vacuously
(`chooseNum = sInf ∅ = 0`): the all-false 1×1 table. -/
theorem chooseNum_junk : chooseNum (fun (_ : Fin 1) (_ : Fin 1) => false) = 0 := by
  unfold chooseNum
  have hempty : {k | ∃ C : Finset (Fin 1), C.card = k ∧
      IsChoosing (fun (_ : Fin 1) (_ : Fin 1) => false) C} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro k ⟨C, -, hC⟩
    obtain ⟨c, -, hc⟩ := hC 0
    simp at hc
  rw [hempty, Nat.sInf_empty]

end B059.Critique
