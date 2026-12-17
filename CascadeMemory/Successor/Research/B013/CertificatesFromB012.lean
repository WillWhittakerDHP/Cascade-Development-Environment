import Research.B012.UpperBoundary

/-!
# B013 — `UpperSetCertificates` statements as corollaries of B012's `UpperBoundary`

Research Lean (not adopted), commission B013, participant formalizer-2, Cascade 1.0.1
(build 1.0.1+lean4.36.0).

Each theorem below restates, word for word (same binders, same conclusion), a declaration of the
B013 module `UpperSetCertificates` (workspace b013-certificates, commit 2f5f1163,
`Research/UpperSetCertificates.lean`), and proves it from B012's
`Research/B012/UpperBoundary.lean` by a one-step instantiation at the poset `Finset α`. That
module is not importable here, so agreement with it is textual.

Not derived here: `eq_of_agree_on_boundary` (it does not assume `U` upper, while B012's
`determines_iff` does), and the Finset blocker lemmas `meets_all_iff_compl_not_mem`,
`minimalTransversal_iff` (B012 states blocker duality on `Set β`, not on `Finset α`).
-/

namespace B013.CertificatesFromB012

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `UpperSetCertificates.boundary U` is B012's `boundary U` at the poset `Finset α`, by `rfl`. -/
theorem boundary_eq (U : Set (Finset α)) :
    B012.UpperBoundary.boundary U = {K | Minimal (· ∈ U) K} ∪ {K | Maximal (· ∉ U) K} := rfl

/-- `UpperSetCertificates.exists_minimal_subset`, from `exists_minimal_le_of_mem`. -/
theorem exists_minimal_subset (U : Set (Finset α)) {s : Finset α} (hs : s ∈ U) :
    ∃ m, m ⊆ s ∧ Minimal (· ∈ U) m := by
  obtain ⟨m, hm, hms⟩ := B012.UpperBoundary.exists_minimal_le_of_mem hs
  exact ⟨m, hms, hm⟩

/-- `UpperSetCertificates.exists_maximal_supset`, from `exists_le_maximal_of_not_mem`. -/
theorem exists_maximal_supset (U : Set (Finset α)) {s : Finset α} (hs : s ∉ U) :
    ∃ M, s ⊆ M ∧ Maximal (· ∉ U) M := by
  obtain ⟨M, hM, hsM⟩ := B012.UpperBoundary.exists_le_maximal_of_not_mem hs
  exact ⟨M, hsM, hM⟩

/-- `UpperSetCertificates.witness_bound`, from `exists_minimal_le_of_mem`. -/
theorem witness_bound (U : Set (Finset α)) (k : ℕ)
    (hk : ∀ m, Minimal (· ∈ U) m → m.card ≤ k) {s : Finset α} (hs : s ∈ U) :
    ∃ t, t ⊆ s ∧ t ∈ U ∧ t.card ≤ k := by
  obtain ⟨m, hm, hms⟩ := B012.UpperBoundary.exists_minimal_le_of_mem hs
  exact ⟨m, hms, hm.prop, hk m hm⟩

/-- `UpperSetCertificates.isUpperSet_diff_minimal`, the B012 lemma of the same name. -/
theorem isUpperSet_diff_minimal {U : Set (Finset α)} (hU : IsUpperSet U) {m : Finset α}
    (hm : Minimal (· ∈ U) m) : IsUpperSet (U \ {m}) :=
  B012.UpperBoundary.isUpperSet_diff_minimal hU hm

/-- `UpperSetCertificates.isUpperSet_insert_maximal`, the B012 lemma of the same name. -/
theorem isUpperSet_insert_maximal {U : Set (Finset α)} (hU : IsUpperSet U) {M : Finset α}
    (hM : Maximal (· ∉ U) M) : IsUpperSet (insert M U) :=
  B012.UpperBoundary.isUpperSet_insert_maximal hU hM

/-- Pointwise agreement on `T` is agreement of the traces on `T`. -/
theorem agree_iff_inter_eq (U V T : Set (Finset α)) :
    (∀ K ∈ T, K ∈ U ↔ K ∈ V) ↔ V ∩ T = U ∩ T := by
  constructor
  · intro h
    ext K
    exact ⟨fun ⟨hV, hT⟩ => ⟨(h K hT).2 hV, hT⟩, fun ⟨hU, hT⟩ => ⟨(h K hT).1 hU, hT⟩⟩
  · intro h K hK
    exact ⟨fun hU => ((Set.ext_iff.1 h K).2 ⟨hU, hK⟩).1,
      fun hV => ((Set.ext_iff.1 h K).1 ⟨hV, hK⟩).1⟩

/-- `UpperSetCertificates.teaches_iff`, from B012's `determines_iff`. -/
theorem teaches_iff {U : Set (Finset α)} (hU : IsUpperSet U) (T : Set (Finset α)) :
    (∀ V, IsUpperSet V → (∀ K ∈ T, K ∈ U ↔ K ∈ V) → V = U) ↔
      B012.UpperBoundary.boundary U ⊆ T := by
  rw [← B012.UpperBoundary.determines_iff hU]
  exact ⟨fun h V hV hagree => h V hV ((agree_iff_inter_eq U V T).2 hagree),
    fun h V hV hagree => h V hV ((agree_iff_inter_eq U V T).1 hagree)⟩

end B013.CertificatesFromB012
