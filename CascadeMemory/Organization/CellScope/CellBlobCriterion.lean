import CascadeMemory.Organization.CellScope.PrefixExtensions

/-!
# Listing stability for every key

Cells are numbered by the realized signatures, in order, so off the class blobs a listing extension can
change a verdict by the signatures of bearers that are no candidate.  An atom at a candidate depends only on
whether it is listed, its classes, and the list of realized signatures (`holds_congr_sigs`), so
`listingStable_iff_tails` decides listing stability with no hypothesis on the keys read, by finitely many
extensions: an assignment to the unlisted candidates, followed by new bearers realizing a repetition-free
list of signatures.  The assignments alone do not suffice once a cell is read (`cell_criterion_fails`); on class blobs
they do (`stable_iff_finite`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing
open Cascade Cascade.Reference _root_.Organization.CellGen

theorem not_holds_of_n_le (S : Spec) {k : Key} (hk : S.n ≤ k.whole) (b : ℕ) : ¬ S.org.atoms.holds k b := by
  cases k with
  | inComponent X c => exact S.not_inComponent X c b
  | _ => rintro ⟨h, -⟩; exact absurd h (Nat.not_lt.2 hk)

theorem holds_congr_sigs {S₁ S₂ : Spec} (hnp : S₂.np = S₁.np) (hks : S₂.ks = S₁.ks)
    (hs : S₂.sigs = S₁.sigs) (k : Key) {b : ℕ} (hmem : b ∈ S₂.bs ↔ b ∈ S₁.bs)
    (hc : b ∈ S₁.bs → ∀ j < S₁.K, S₂.cls j b = S₁.cls j b) :
    S₂.org.atoms.holds k b ↔ S₁.org.atoms.holds k b := by
  have hK : S₂.K = S₁.K := by simp [Spec.K, hks]
  have hB : S₂.classBlobBound = S₁.classBlobBound := by simp [Spec.classBlobBound, hnp, hK]
  have hn : S₂.n = S₁.n := by simp [Spec.n, Spec.nS, hnp, hK, hs]
  by_cases hlo : k.whole < S₁.classBlobBound
  · exact holds_congr hnp hks hlo hmem hc
  by_cases hhi : k.whole < S₁.n
  · rw [holds_cell_iff S₂ (by omega) (by omega), holds_cell_iff S₁ (by omega) hhi, hB, hs, hmem]
    exact keyShape_congr k (and_congr_right fun hb => by rw [sigOf_congr hK (hc hb)])
  · exact iff_of_false (not_holds_of_n_le S₂ (by omega) b) (not_holds_of_n_le S₁ (by omega) b)

/-- `extend S U α`, followed by the bearers `m, m + 1, …` with the signatures of `T` in turn. -/
def extendTail (S : Spec) (U : List ℕ) (α : Assign) (m : ℕ) (T : List (List Bool)) : Spec :=
  extend S (U ++ List.range' m T.length) fun b =>
    if m ≤ b then some fun j => (T.getD (b - m) []).getD j false else α b

theorem sigs_extendTail {S : Spec} {U : List ℕ} {α : Assign} {m : ℕ} {T : List (List Bool)}
    (hS : ∀ b ∈ S.bs, b < m) (hU : ∀ b ∈ U, b < m) (hT : T.Nodup) (hK : ∀ t ∈ T, t.length = S.K)
    (hsub : ∀ b < m, b ∈ (extendTail S U α m T).bs → (extendTail S U α m T).sigOf b ∈ T) :
    (extendTail S U α m T).sigs = T := by
  have hbs : (extendTail S U α m T).bs =
      (S.bs ++ U.filter fun b => (α b).isSome) ++ List.range' m T.length := by
    simp only [extendTail, extend, List.filter_append, List.append_assoc]
    congr 2
    · exact List.filter_congr fun b hb => by simp [Nat.not_le.2 (hU b hb)]
    · exact List.filter_eq_self.2 fun b hb => by simp [(List.mem_range'_1.1 hb).1]
  have htail : (List.range' m T.length).map (extendTail S U α m T).sigOf = T := by
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    have hm : m + i ∉ S.bs := fun h => absurd (hS _ h) (by omega)
    refine List.ext_getElem (by simp [Spec.sigOf, hK _ (List.getElem_mem hi')]; rfl) fun j hj hj' => ?_
    simp [Spec.sigOf, extendTail, extend, hm, hi', hj']
  rw [Spec.sigs, hbs, List.map_append, htail, List.dedup_append, hT.dedup,
    List.Subset.union_eq_right]
  intro s hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hs
  refine hsub b ?_ (hbs ▸ List.mem_append_left _ hb)
  exact (List.mem_append.1 hb).elim (hS b) fun h => hU b (List.mem_filter.1 h).1

theorem listingStable_iff_tails (S : Spec) (I : Input) (q : Question) {m : ℕ} (hS : ∀ b ∈ S.bs, b < m)
    (hI : ∀ b ∈ I.toA.candBearers, b < m) :
    ListingStable S I q ↔ ∀ β ∈ assigns (unlistedCands S I) S.K, ∀ T : List (List Bool), T.Nodup →
      (∀ t ∈ T, t.length = S.K) →
        semanticAnswer { I with org := (extendTail S (unlistedCands S I) β m T).org } q =
          semanticAnswer { I with org := S.org } q := by
  refine ⟨fun h β _ T _ _ => h _ (extend_ext S _ _), fun h S' hS' => ?_⟩
  obtain ⟨β, hβ, hab⟩ := cover_assigns S.K (assignOf S') (unlistedCands S I)
  have hKS : S'.K = S.K := by simp [Spec.K, hS'.ks_eq]
  have hT : ∀ t ∈ S'.sigs, t.length = S.K := fun t ht => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 ht)
    simp [Spec.sigOf, hKS]
  rw [← h β hβ S'.sigs S'.sigs_nodup hT]
  set E := extendTail S (unlistedCands S I) β m S'.sigs with hE
  have hU : ∀ b ∈ unlistedCands S I, b < m := fun b hb => hI b (mem_unlistedCands.1 hb).1
  have hag : ∀ b, b ∈ S.bs ∨ b ∈ unlistedCands S I →
      (b ∈ S'.bs ↔ b ∈ E.bs) ∧ (b ∈ E.bs → ∀ j < S.K, S'.cls j b = E.cls j b) := by
    intro b hb
    by_cases hbS : b ∈ S.bs
    · exact ⟨iff_of_true (hS'.listed b hbS) (List.mem_append_left _ hbS),
        fun _ j _ => by simp [hE, extendTail, extend, hbS, hS'.cls_eq j b hbS]⟩
    · have hbU := hb.resolve_left hbS
      have hm := Nat.not_le.2 (hU b hbU)
      obtain ⟨h1, h2⟩ := hab b hbU
      by_cases hb' : b ∈ S'.bs <;> cases hβb : β b <;> simp [assignOf, hb', hβb] at h1 h2 <;>
        simp [hE, extendTail, extend, hbS, hbU, hm, hb', hβb]
      exact h2
  have hsigs : E.sigs = S'.sigs := by
    refine sigs_extendTail hS hU S'.sigs_nodup hT fun b hbm hb => ?_
    have hb' : b ∈ S.bs ∨ b ∈ unlistedCands S I := by
      simp only [extendTail, extend, List.mem_append, List.mem_filter, List.mem_range'_1] at hb
      exact hb.imp id fun h => h.1.resolve_right fun h => absurd h.1 (by omega)
    obtain ⟨h1, h2⟩ := hag b hb'
    refine List.mem_dedup.2 (List.mem_map.2 ⟨b, h1.2 hb, sigOf_congr (T1 := E) hKS (h2 hb)⟩)
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  refine semanticAnswerA_congrC fun k _ b hb => ?_
  have := hag b (or_iff_not_imp_left.2 fun hn => mem_unlistedCands.2 ⟨hb, hn⟩)
  exact holds_congr_sigs (S₁ := E) hS'.np_eq hS'.ks_eq hsigs.symm k this.1 this.2

end Cascade.Organization.CellScope.Listing
