import CascadeMemory.Organization.Guarantees.Diagnosis

/-!
# Limits of guarantees and choosing

* Adding a duty leaves the compliant admissible histories unchanged iff they all meet it already
  (`addConstituent_same_iff`).
* A failing history can breach a duty while the guarantee fails too (`pump_breached_failure_with_org_failure`).
* Duties that no admitted history meets together guarantee every success set (`pumpDuty3_infeasible`,
  `pumpDuty3_vacuous_guarantee`).
* A choosing set gives a row cover with at most as many rectangles (`rowCover_of_choosing`), the converse of
  `choosing_of_rowCover`.  If some row has no success, `chooseNum` can be `sInf ∅ = 0` (`chooseNum_junk`).
-/

namespace Cascade.Organization.Guarantees.Limits
open Set Guarantees

/-! ## Adding a duty -/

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

/-! ## A failure with a breach where the guarantee fails too

Pump, settings (11, 9), horizon 4: the compliant history fails (final 18), so the guarantee fails, and the breaching
history (11, 8) also fails. -/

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

/-! ## An unsatisfiable third duty

With the duty that the rates agree added to the inlet and outlet duties, no admitted history is compliant, so the
guarantee holds vacuously for every success set. -/

inductive Station3 | inlet | outlet | link

/-- The two part duties with a third, that the two rates agree. -/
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

/-! ## Row covers

If every row has a success, `chooseNum` is the least number of success rectangles (each inside the successes) such
that every row lies in one with a nonempty column set. -/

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

theorem chooseNum_junk : chooseNum (fun (_ : Fin 1) (_ : Fin 1) => false) = 0 := by
  unfold chooseNum
  have hempty : {k | ∃ C : Finset (Fin 1), C.card = k ∧
      IsChoosing (fun (_ : Fin 1) (_ : Fin 1) => false) C} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro k ⟨C, -, hC⟩
    obtain ⟨c, -, hc⟩ := hC 0
    simp at hc
  rw [hempty, Nat.sInf_empty]

end Cascade.Organization.Guarantees.Limits
