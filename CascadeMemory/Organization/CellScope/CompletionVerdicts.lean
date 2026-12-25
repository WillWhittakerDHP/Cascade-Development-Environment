import CascadeMemory.Organization.CellScope.ClassesRead
import CascadeMemory.Organization.CellScope.ExtensionReadings

/-!
# The verdicts a partly decided classification leaves possible

The verdicts over all completions of a classification are one verdict exactly when the verdict is stable
(`completionVerdicts_eq_singleton_iff`).  On the class-blob fragment finitely many completions attain them all
(`mem_completionVerdicts_iff`).  With every membership decided they are the possible verdicts over the listing
extensions (`completionVerdicts_of_decided`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

/-- The verdicts attained when more bearers may be listed and the entries of listed bearers that `D` leaves out may
change. -/
def completionVerdicts (D : ℕ → ℕ → Prop) (S : Spec) (I : Input) (q : Question) : Set Verdict :=
  {v | ∃ S', Completion D S S' ∧ semanticAnswer { I with org := S'.org } q = v}

variable (D : ℕ → ℕ → Prop) (S : Spec) (I : Input) (q : Question)

theorem completionVerdicts_eq_singleton_iff (v : Verdict) : completionVerdicts D S I q = {v} ↔
    (∀ S', Completion D S S' →
      semanticAnswer { I with org := S'.org } q = semanticAnswer { I with org := S.org } q) ∧
    semanticAnswer { I with org := S.org } q = v := by
  have h₀ : Completion D S S := ⟨rfl, rfl, fun _ h => h, fun _ _ _ _ => rfl⟩
  simp only [Set.eq_singleton_iff_unique_mem, completionVerdicts, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨-, h⟩
    have e := h _ ⟨S, h₀, rfl⟩
    exact ⟨fun S' hS => (h _ ⟨S', hS, rfl⟩).trans e.symm, e⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨S, h₀, rfl⟩, fun w ⟨S', hS, e⟩ => e ▸ h S' hS⟩

theorem completionVerdicts_of_decided (hD : ∀ k b, b ∈ S.bs → D k b) :
    completionVerdicts D S I q = {v | (extensionSpace S I q).Possible v} := by
  ext v
  constructor
  · rintro ⟨S', h, e⟩
    exact ⟨(), trivial, S', ⟨h.np_eq, h.ks_eq, h.listed, fun k b hb => h.cls_eq k b hb (hD k b hb)⟩, trivial, e⟩
  · rintro ⟨_, _, S', h, _, e⟩
    exact ⟨S', ⟨h.np_eq, h.ks_eq, h.listed, fun k b hb _ => h.cls_eq k b hb⟩, e⟩

theorem mem_completionVerdicts_iff (hk : ∀ k ∈ relevantKeysC I.toA q, k.whole < S.classBlobBound) (v : Verdict) :
    v ∈ completionVerdicts D S I q ↔
      ∃ T ⊆ readClasses S I q ×ˢ I.toA.candBearers.toFinset, (∀ e ∈ T, ¬ D e.1 e.2) ∧
        ∃ α : (unlistedCands S I).toFinset → Option (readClasses S I q → Bool),
          semanticAnswer { I with org := (extend (changeEntries S T) (unlistedCands S I) (assignOn α)).org } q = v := by
  classical
  constructor
  · rintro ⟨S', hS', rfl⟩
    refine ⟨(readClasses S I q ×ˢ I.toA.candBearers.toFinset).filter
        fun e => e.2 ∈ S.bs ∧ S'.cls e.1 e.2 ≠ S.cls e.1 e.2, Finset.filter_subset _ _,
      fun e he hD => (Finset.mem_filter.1 he).2.2 (hS'.cls_eq _ _ (Finset.mem_filter.1 he).2.1 hD),
      fun b => if (b : ℕ) ∈ S'.bs then some fun j => S'.cls j b else none, .symm ?_⟩
    refine semanticAnswer_congr_read hS'.np_eq hS'.ks_eq hk (fun b hb => ?_) fun b hb hbE j hj => ?_
    · by_cases hbS : b ∈ S.bs
      · simp [extend, changeEntries, hbS, hS'.listed b hbS]
      · by_cases hb' : b ∈ S'.bs <;> simp [extend, changeEntries, hbS, assignOn, mem_unlistedCands, hb, hb']
    · have hj' : j ∈ readClasses S I q := hj
      by_cases hbS : b ∈ S.bs
      · cases h : S'.cls j b <;> cases h' : S.cls j b <;> simp [extend, changeEntries, hbS, hj', hb, h, h']
      · by_cases hb' : b ∈ S'.bs <;> simp_all [extend, changeEntries, assignOn, mem_unlistedCands]
  · rintro ⟨T, _, hT, α, e⟩
    refine ⟨extend (changeEntries S T) (unlistedCands S I) (assignOn α),
      ⟨rfl, rfl, fun b hb => List.mem_append_left _ hb, fun k b hb hD => ?_⟩, e⟩
    have : (k, b) ∉ T := fun hm => hT _ hm hD
    simp [extend, changeEntries, hb, this]

end Cascade.Organization.CellScope.Listing
