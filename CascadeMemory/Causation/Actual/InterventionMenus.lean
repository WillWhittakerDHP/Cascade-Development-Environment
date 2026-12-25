import CascadeMemory.Causation.Actual.CorrelatedFamily

/-!
# Restricted menus of interventions and of observations

When only the configurations in `M`, the actual one among them, can be reached, read each clause over `M`: this is
updated causation for the effect `fun y => y ∈ M → f y`, so its correspondences with minimal defeating edits and minimal
exclusion certificates hold on every such menu, without closure.  Closure under sub-edits is exactly what makes this
agree, for every effect, with asking for a minimal defeating edit all of whose sub-edits are available
(`closed_iff_updatedCause_strict`).
The menu `{00, 11}` of two coordinates that change together is not closed
(`updatedCause_not_fixed_by_correlated_family`).

When only some exclusions can be observed, the minimal certificates among them are the minimal certificates that use no
others (`minimal_available_iff`), so they still name updated causes (`updatedCause_of_minimal_available`), but need not
name all of them (`available_certificate_misses_updatedCause`).
-/

set_option autoImplicit false

namespace Cascade.Causation.Actual.MinimalEdits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, DecidableEq (α i)]

theorem closed_iff_updatedCause_strict {M : Set (∀ i, α i)} {a : ∀ i, α i} (ha : a ∈ M) :
    (∀ b ∈ M, ∀ S ⊆ diff a b, patch a b S ∈ M) ↔
      ∀ (f : (∀ i, α i) → Prop) (i : ι), UpdatedCause (fun y => y ∈ M → f y) a i ↔
        ∃ b, MinimalDefeatingEdit f a b ∧ (∀ S ⊆ diff a b, patch a b S ∈ M) ∧ i ∈ diff a b := by
  simp only [updatedCause_iff_mem_minimalDefeatingEdit]
  constructor
  · refine fun h f i => exists_congr fun b => ⟨fun ⟨⟨hb, hm⟩, hi⟩ => ?_, fun ⟨⟨hb, hm⟩, hS, hi⟩ => ?_⟩
    · obtain ⟨hbM, hb⟩ := Classical.not_imp.1 hb
      exact ⟨⟨hb, fun S hS => hm S hS (h b hbM S hS.subset)⟩, h b hbM, hi⟩
    · exact ⟨⟨fun hn => hb (hn (by simpa [patch_diff] using hS _ subset_rfl)), fun S hS' _ => hm S hS'⟩, hi⟩
  · intro h b hb S hS
    rcases (diff a b).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · rw [show S = ∅ from Finset.subset_empty.1 (h0 ▸ hS), patch_empty]; exact ha
    · obtain ⟨c, hc, hcM, -⟩ := (h (· ≠ b) i).1 ⟨b, ⟨by simp [hb], fun T hT _ hTb => hT.ne (by
        rw [← diff_patch hT.subset, hTb])⟩, hi⟩
      obtain rfl : c = b := not_not.1 hc.1
      exact hcM S hS

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (α i)] in
theorem minimal_available_iff {f : (∀ i, α i) → Prop} {a : ∀ i, α i} {O P : Finset (Σ j, α j)} :
    Minimal (fun P => P ⊆ O ∧ ExclusionCertifies f a P) P ↔ P ⊆ O ∧ Minimal (ExclusionCertifies f a) P :=
  ⟨fun h => ⟨h.1.1, h.1.2, fun _ hQ hQP => h.2 ⟨hQP.trans h.1.1, hQ⟩ hQP⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun _ hQ hQP => h.2.2 hQ.2 hQP⟩⟩

theorem updatedCause_of_minimal_available [∀ i, Fintype (α i)] {f : (∀ i, α i) → Prop} {a : ∀ i, α i}
    {O P : Finset (Σ j, α j)} (hP : Minimal (fun P => P ⊆ O ∧ ExclusionCertifies f a P) P) {i : ι} {v : α i}
    (hv : ⟨i, v⟩ ∈ P) : UpdatedCause f a i :=
  (updatedCause_iff_mem_minimal_exclusionCertificate f a i).2
    ⟨P, (minimal_available_iff.1 hP).2, v, hv⟩

theorem available_certificate_misses_updatedCause :
    let f : (Fin 2 → Bool) → Prop := fun y => ∃ i, y i = true
    let a : Fin 2 → Bool := fun _ => true
    (∀ P, Minimal (fun P => P ⊆ {⟨0, false⟩} ∧ ExclusionCertifies (α := fun _ => Bool) f a P) P ↔ P = {⟨0, false⟩}) ∧
      UpdatedCause (α := fun _ => Bool) f a 1 := by
  intro f a
  have h0 : ¬ ExclusionCertifies (α := fun _ => Bool) f a ∅ := fun h => by
    simpa [f] using h.2 (fun _ => false) (by simp [Avoids])
  have h1 : ExclusionCertifies (α := fun _ => Bool) f a {⟨0, false⟩} :=
    ⟨by simp [a], fun y hy => ⟨0, by simpa [Avoids] using hy⟩⟩
  refine ⟨fun P => ⟨fun h => (Finset.subset_singleton_iff.1 h.1.1).resolve_left fun he => h0 (he ▸ h.1.2), ?_⟩,
    by simp only [UpdatedCause, f, a]; decide +kernel⟩
  rintro rfl
  exact ⟨⟨subset_rfl, h1⟩, fun Q hQ hQP =>
    ((Finset.subset_singleton_iff.1 hQP).resolve_left fun he => h0 (he ▸ hQ.2)).ge⟩

end Cascade.Causation.Actual.MinimalEdits
