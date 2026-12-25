import CascadeMemory.Causation.Actual.MinimalEdits

/-!
# Which certificates name the updated, original and modified causes

Every updated cause lies in a minimal exact-value certificate exactly when each coordinate changed by a minimal
defeating edit lies in some minimal difference set (`exactForm_iff`).  That the difference sets of the minimal defeating
edits are themselves minimal is sufficient, not necessary (`exactForm_with_nonminimal_diff`).  Every updated cause of
every effect lies in one exactly when at most one coordinate can vary or no coordinate has two non-actual values
(`exactForm_forall_iff`).  Where the effect holds, original causes are the updated causes at configurations that share
the candidate's value, and, if the values are finite, modified causes are the coordinates with an excluded value in
every minimal exclusion certificate (`originalCause_iff_updatedCause_at`,
`modifiedCause_iff_forall_minimal_exclusionCertificate`).
-/

set_option autoImplicit false

namespace Cascade.Causation.Actual.MinimalEdits

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, DecidableEq (α i)]
  {f : (∀ i, α i) → Prop} {a : ∀ i, α i}

theorem mem_minimal_exactCertificate_iff (i : ι) :
    (∃ S, Minimal (ExactCertifies f a) S ∧ i ∈ S) ↔
      ∃ D, Minimal (· ∈ {D | ∃ b, ¬ f b ∧ diff a b = D}) D ∧ i ∈ D := by
  rw [show ExactCertifies f a = _ from funext fun S => propext (exactCertifies_iff_isTransversal f a S),
    ← Hypergraph.exists_minimal_edge_mem_iff]

theorem exactForm_iff :
    (∀ i, UpdatedCause f a i → ∃ S, Minimal (ExactCertifies f a) S ∧ i ∈ S) ↔
      ∀ b, MinimalDefeatingEdit f a b → ∀ i ∈ diff a b,
        ∃ D, Minimal (· ∈ {D | ∃ b, ¬ f b ∧ diff a b = D}) D ∧ i ∈ D := by
  simp only [mem_minimal_exactCertificate_iff, updatedCause_iff_mem_minimalDefeatingEdit]
  exact ⟨fun h b hb i hi => h i ⟨b, hb, hi⟩, fun h i ⟨b, hb, hi⟩ => h b hb i hi⟩

theorem exactForm_with_nonminimal_diff :
    let f : (Fin 2 → Fin 3) → Prop := fun x => (x 0 : ℕ) + x 1 ≠ 2
    let a : Fin 2 → Fin 3 := fun _ => 0
    (∀ i, ∃ S, Minimal (ExactCertifies (α := fun _ => Fin 3) f a) S ∧ i ∈ S) ∧
      MinimalDefeatingEdit (α := fun _ => Fin 3) f a (fun _ => 1) ∧
      ¬ Minimal (· ∈ {D | ∃ b, ¬ f b ∧ diff (α := fun _ => Fin 3) a b = D})
        (diff (α := fun _ => Fin 3) a fun _ => 1) := by
  intro f a
  refine ⟨fun i => ⟨Finset.univ, ?_, Finset.mem_univ i⟩, ?_, fun h => ?_⟩
  · simp only [minimal_iff_forall_lt, ExactCertifies, f, a]; decide +kernel
  · simp only [MinimalDefeatingEdit, f, a]; decide +kernel
  · have := h.2 ⟨![0, 2], by simp [f], rfl⟩ (by decide)
    revert this; decide

theorem exactForm_forall_iff (a : ∀ i, α i) :
    (∀ f i, UpdatedCause f a i → ∃ S, Minimal (ExactCertifies f a) S ∧ i ∈ S) ↔
      {i | Nontrivial (α i)}.Subsingleton ∨ TwoValued a := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨hs, h2⟩ := hn
    simp only [TwoValued, not_forall] at h2
    obtain ⟨j, u, v, hu, hv, huv⟩ := h2
    obtain ⟨i, hi, hij⟩ := hs.exists_ne j
    obtain ⟨x, hx⟩ := @exists_ne _ hi (a i)
    let f : (∀ i, α i) → Prop := fun y => y j = a j ∨ y j = v ∧ y i = a i
    obtain ⟨S, hS, hiS⟩ := h f i ⟨.inl rfl, Function.update a j v, x, by simp [hij],
      by simp [f, hij.symm, hv, hx], fun S _ => by by_cases hj : j ∈ S <;> simp [f, hj, hij]⟩
    have hj : j ∈ S := by
      by_contra hj
      have := hS.1 (Function.update a j u) fun k hk => by simp [show k ≠ j from fun h => hj (h ▸ hk)]
      simp [f, hu, huv] at this
    have := hS.2 (y := {j}) (fun y hy => .inl (hy j (by simp))) (by simpa using hj) hiS
    exact hij (by simpa using this)
  · rintro (hs | h2) f i h
    · obtain ⟨b, hb, hi⟩ := (updatedCause_iff_mem_minimalDefeatingEdit f a i).1 h
      have key (c : ∀ i, α i) : diff a c ⊆ {i} := fun j hj =>
        Finset.mem_singleton.2 (hs ⟨_, _, mem_diff.1 hj⟩ ⟨_, _, mem_diff.1 hi⟩)
      refine (mem_minimal_exactCertificate_iff i).2 ⟨_, ⟨⟨b, hb.1, rfl⟩, ?_⟩, hi⟩
      rintro _ ⟨c, hc, rfl⟩ -
      refine (key b).trans (Finset.singleton_subset_iff.2 ?_)
      by_contra hic
      have : diff a c = ∅ := (Finset.subset_singleton_iff.1 (key c)).resolve_right fun h => hic (by simp [h])
      exact hc (by rw [← patch_diff a c, this, patch_empty]; exact h.1)
    · exact (updatedCause_iff_mem_minimal_exactCertificate_of_twoValued h2 i).1 h

theorem originalCause_iff_updatedCause_at {i : ι} :
    OriginalCause f a i ↔ f a ∧ ∃ b, b i = a i ∧ UpdatedCause f b i := by
  refine and_congr_right fun _ => ⟨fun ⟨b, x, hi, hb, hx⟩ => ⟨b, hi, ModifiedCause.updatedCause ⟨hb, x, hx⟩⟩, ?_⟩
  rintro ⟨b, hi, h⟩
  obtain ⟨-, c, x, hc, h⟩ := h.originalCause
  exact ⟨c, x, hc.trans hi, h⟩

theorem modifiedCause_iff_forall_minimal_exclusionCertificate [∀ i, Fintype (α i)] (ha : f a) (i : ι) :
    ModifiedCause f a i ↔ ∀ P, Minimal (ExclusionCertifies f a) P → ∃ v, (⟨i, v⟩ : Σ j, α j) ∈ P := by
  constructor
  · rintro ⟨-, x, hx⟩ P hP
    by_contra! hn
    refine hx (hP.1.2 _ fun ⟨j, v⟩ hp => ?_)
    have hj : j ≠ i := by rintro rfl; exact hn v hp
    simpa [hj] using (hP.1.1 _ hp).symm
  · refine fun h => ⟨ha, ?_⟩
    by_contra! hn
    obtain ⟨P, hle, hP⟩ := exists_minimal_le_of_wellFoundedLT (ExclusionCertifies f a)
      (Finset.univ.filter fun p => p.1 ≠ i ∧ p.2 ≠ a p.1) ⟨by simp, fun y hy => by
        have : y = Function.update a i (y i) := (Function.eq_update_iff.2 ⟨rfl, fun j hj => by
          by_contra hne; exact hy ⟨j, y j⟩ (by simp [hj, hne]) rfl⟩)
        exact this ▸ hn _⟩
    obtain ⟨v, hv⟩ := h P hP
    simpa using hle hv

end

namespace Separating

instance : ∀ c, Fintype (Val c)
  | .X => inferInstanceAs (Fintype Bool)
  | .Y => inferInstanceAs (Fintype (Fin 3))

instance : DecidablePred f :=
  fun z => inferInstanceAs (Decidable (yval z = 0 ∨ (yval z = 1 ∧ xval z = true)))

set_option synthInstance.maxSize 512 in
theorem minimal_edits_and_exclusions :
    (∀ b, MinimalDefeatingEdit f act b ↔ b = mk true 2 ∨ b = mk false 1) ∧
      ∀ P, Minimal (ExclusionCertifies f act) P ↔
        P = {⟨.Y, (2 : Fin 3)⟩, ⟨.Y, (1 : Fin 3)⟩} ∨ P = {⟨.Y, (2 : Fin 3)⟩, ⟨.X, false⟩} := by
  simp only [MinimalDefeatingEdit, minimal_iff_forall_lt, ExclusionCertifies, Avoids]
  constructor <;> decide +kernel

end Separating

end Cascade.Causation.Actual.MinimalEdits
