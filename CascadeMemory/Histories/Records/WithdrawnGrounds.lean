import CascadeMemory.Histories.Records.SteppedRecords
import CascadeMemory.Histories.Records.StepDetermination

/-!
# Withdrawing and correcting admitted grounds

A reading survives the withdrawal of `S` from the admitted grounds `A` exactly when some base history with that reading
violates no ground of `A` outside `S` (`mem_surv_sdiff_iff`).  Two base families give the same readings after every
withdrawal of at most `n` grounds from `A` exactly when, for each reading, the minimal sets of at most `n` grounds whose
withdrawal lets it survive are the same (`surv_sdiff_congr_iff`).

Correcting a report is withdrawing the ground by which it was interpreted and admitting another.  The joint record
answers for the grounds in its repertoire, and need not for another (`unlisted_ground`).  If `i r` is the ground by
which the report `r` is interpreted and `φ` replaces it, the correction is on the admitted set that withdrawal and
admission exactly when no other report is interpreted by `i r`, or `φ = i r` (`image_update_eq_iff`).  Two
interpretations with the same admitted grounds can differ after the same correction
(`equal_grounds_unequal_corrections`).

The answers after admissions and withdrawals followed by a step are the joint record after that step (`mem_step_iff`),
so the joint record of the base gives them exactly when it determines the step (`stepDet_iff_runs`).  In a composite of
two stages every finite set of lifted grounds is a joint combination (`exists_joint_eq`), to which
`joint_mem_D_iff_stage` applies.
-/

set_option autoImplicit false

namespace Cascade.Histories.Records

open Set Withdrawal.Ledgers.Operations
open scoped Classical

variable {Hist Y : Type*} {v : Hist → Y} {Ψ : Set (Set Hist)}

/-! ## Withdrawal alone -/

theorem mem_surv_sdiff_iff {H : Set Hist} {A S : Finset (Set Hist)} {y : Y} :
    y ∈ surv v H (A \ S) ↔ ∃ h ∈ H, v h = y ∧ {ψ ∈ A | h ∉ ψ} ⊆ S := by
  simp only [surv, mem_image, mem_ofPred_eq, Finset.mem_sdiff, Finset.subset_iff, Finset.mem_filter]
  grind

theorem surv_sdiff_congr_iff {H H' : Set Hist} {A : Finset (Set Hist)} {n : ℕ} :
    (∀ S : Finset (Set Hist), S.card ≤ n → surv v H (A \ S) = surv v H' (A \ S)) ↔
      ∀ y, ∀ S : Finset (Set Hist), S.card ≤ n →
        (Minimal (fun S => y ∈ surv v H (A \ S)) S ↔ Minimal (fun S => y ∈ surv v H' (A \ S)) S) := by
  have up {H : Set Hist} {y : Y} {S T : Finset (Set Hist)} (h : S ⊆ T) (hS : y ∈ surv v H (A \ S)) :
      y ∈ surv v H (A \ T) := by
    obtain ⟨x, hx, hy, hs⟩ := mem_surv_sdiff_iff.1 hS
    exact mem_surv_sdiff_iff.2 ⟨x, hx, hy, hs.trans h⟩
  constructor
  · intro h y S hS
    refine and_congr (iff_of_eq (congrArg (y ∈ ·) (h S hS))) (forall_congr' fun T => ?_)
    refine ⟨fun hm hT hTS => hm ?_ hTS, fun hm hT hTS => hm ?_ hTS⟩ <;>
      simpa only [h T ((Finset.card_le_card hTS).trans hS)] using hT
  · intro h S hS
    have key {H H' : Set Hist} (h : ∀ y, ∀ S : Finset (Set Hist), S.card ≤ n →
        (Minimal (fun S => y ∈ surv v H (A \ S)) S ↔ Minimal (fun S => y ∈ surv v H' (A \ S)) S)) :
        surv v H (A \ S) ⊆ surv v H' (A \ S) := fun y hy => by
      obtain ⟨M, hM, hm⟩ := exists_minimal_le_of_wellFoundedLT (fun S => y ∈ surv v H (A \ S)) S hy
      exact up hM ((h y M ((Finset.card_le_card hM).trans hS)).1 hm).prop
    exact (key h).antisymm (key fun y S hS => (h y S hS).symm)

theorem inert_iff_mem_maximal (hΨ : Ψ.Finite) {H : Set Hist} {ψ : Set Hist} :
    Inert Ψ (D v Ψ H) {ψ} ↔ ∀ y M, Maximal (· ∈ D v Ψ H y) M → ψ ∈ M := by
  rw [inert_singleton_iff]
  refine ⟨fun h y M hM => hM.le_of_ge ((h y M).2 hM.prop) (Finset.subset_insert ψ M) (Finset.mem_insert_self ψ M),
    fun h y G => ⟨D_downward v Ψ H y (Finset.subset_insert ψ G), fun hG => ?_⟩⟩
  obtain ⟨M, hGM, hM⟩ := (mem_D_iff_maximal hΨ).1 hG
  exact D_downward v Ψ H y (Finset.insert_subset (h y M hM) hGM) hM.prop

/-! ## Correcting a report -/

theorem unlisted_ground :
    let v : Bool → Unit := fun _ => ()
    D v ∅ {true} = D v ∅ {false} ∧ surv v {true} {{true}} ≠ surv v {false} {{true}} := by
  refine ⟨?_, fun h => by simpa [surv] using Set.ext_iff.1 h ()⟩
  funext y; ext F
  simp only [D, mem_ofPred_eq, subset_empty_iff, Finset.coe_eq_empty]
  exact and_congr_right fun h => by simp [h]

theorem image_update_eq_iff {ι : Type*} [Fintype ι] (i : ι → Set Hist) (r : ι) (φ : Set Hist) :
    Finset.univ.image (Function.update i r φ) = insert φ ((Finset.univ.image i).erase (i r)) ↔
      φ = i r ∨ ∀ s ≠ r, i s ≠ i r := by
  constructor
  · refine fun h => or_iff_not_imp_left.2 fun hφ s hs e => ?_
    have : i r ∈ Finset.univ.image (Function.update i r φ) := Finset.mem_image.2 ⟨s, by simp, by simp [hs, e]⟩
    rw [h] at this
    simp [Ne.symm hφ] at this
  · intro h
    ext χ
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, Function.update_apply]
    grind

theorem equal_grounds_unequal_corrections :
    let i : Fin 3 → Set Bool := ![{true}, univ, univ]
    let j : Fin 3 → Set Bool := ![{true}, {true}, univ]
    Finset.univ.image i = Finset.univ.image j ∧
      surv id univ (Finset.univ.image (Function.update i 0 univ)) ≠
        surv id univ (Finset.univ.image (Function.update j 0 univ)) := by
  refine ⟨by ext; simp [Fin.exists_fin_succ], fun h => ?_⟩
  have := Set.ext_iff.1 h false
  simp [surv, Fin.forall_fin_succ, Function.update_apply] at this
  exact absurd ((this {true}).2.1 rfl) (by simp)

/-! ## Admission and withdrawal before a step -/

section Step
variable {Z Z' Y' : Type*} {fin : Hist → Z} {σ : Z → Z' → Prop} {v' : Z' → Y'} {w : Z → Y}

theorem mem_step_iff {H : Set Hist} {F : Finset (Set Hist)} (hF : ↑F ⊆ Ψ) {y' : Y'} :
    y' ∈ v' '' {z' | ∃ h ∈ H, (∀ ψ ∈ F, h ∈ ψ) ∧ σ (fin h) z'} ↔ F ∈ D' fin σ v' Ψ H y' := by
  simp only [D', mem_image, mem_ofPred_eq, hF, true_and]
  grind

theorem stepDet_iff_runs (𝒞 : Set (Set Hist)) :
    StepDet 𝒞 fin σ v' w Ψ ↔ ∀ H ∈ 𝒞, ∀ H' ∈ 𝒞, D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' →
      ∀ A : Finset (Set Hist), ↑A ⊆ Ψ → ∀ ops : List (Op (Set Hist)), (∀ o ∈ ops, o.ground ∈ Ψ) →
        v' '' {z' | ∃ h ∈ H, (∀ ψ ∈ run ops A, h ∈ ψ) ∧ σ (fin h) z'} =
          v' '' {z' | ∃ h ∈ H', (∀ ψ ∈ run ops A, h ∈ ψ) ∧ σ (fin h) z'} := by
  refine forall₂_congr fun H _ => forall₂_congr fun H' _ => imp_congr_right fun _ =>
    ⟨fun h A hA ops ho => ?_, fun h => ?_⟩
  · ext y'
    rw [mem_step_iff (run_subset Ψ ops A hA ho), h, mem_step_iff (run_subset Ψ ops A hA ho)]
  · funext y'
    ext F
    by_cases hF : ↑F ⊆ Ψ
    · rw [← mem_step_iff hF, ← mem_step_iff hF]
      exact Set.ext_iff.1 (h F hF [] (by simp)) y'
    · exact iff_of_false (fun h => hF h.1) fun h => hF h.1

end Step

/-! ## A composite of two stages -/

theorem exists_joint_eq {X₀ X₁ Y : Type*} {Ψ₁ : Set (Set X₀)} {Ψ₂ : Set (Set X₁)}
    {F : Finset (Set (X₀ × X₁ × Y))} (hF : ↑F ⊆ liftΨ (Y := Y) Ψ₁ Ψ₂) :
    ∃ F₁ F₂, ↑F₁ ⊆ Ψ₁ ∧ ↑F₂ ⊆ Ψ₂ ∧ joint F₁ F₂ = F := by
  have s₁ : ↑(F.filter (· ∈ lift₁ '' Ψ₁)) ⊆ lift₁ (X₁ := X₁) (Y := Y) '' Ψ₁ := fun φ hφ => (Finset.mem_filter.1 hφ).2
  have s₂ : ↑(F.filter (· ∉ lift₁ '' Ψ₁)) ⊆ lift₂ (X₀ := X₀) (Y := Y) '' Ψ₂ := fun φ hφ =>
    (hF (Finset.mem_filter.1 hφ).1).resolve_left (Finset.mem_filter.1 hφ).2
  obtain ⟨F₁, h₁, e₁⟩ := Finset.subset_set_image_iff.1 s₁
  obtain ⟨F₂, h₂, e₂⟩ := Finset.subset_set_image_iff.1 s₂
  exact ⟨F₁, F₂, h₁, h₂, by rw [joint, e₁, e₂, Finset.filter_union_filter_not_eq]⟩

end Cascade.Histories.Records
