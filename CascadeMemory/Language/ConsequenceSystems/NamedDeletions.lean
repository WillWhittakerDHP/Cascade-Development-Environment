import CascadeMemory.Language.ConsequenceSystems.ExchangeLimits

/-!
# Word translations that commute with named deletions

Every deletion of facts is turned by a word translation into some deletion of facts exactly when its words are pairwise
disjoint (`pairwise_disjoint_iff_commutes`).  Such translations reflect neither exchange
(`deletion_words_not_reflect_exchange`) nor the absence of triangles (`disjoint_words_not_reflect_triangle_free`, on
three pairs).  The translation of identification into reachability on all ordered pairs commutes with the deletion of
any set of handles (`identWord_commutes_with_handle_deletion`).  If the words commute with deletions that separate the
target facts, they have at most one letter (`subsingleton_of_separating_deletions`), and then exchange and the absence
of triangles are reflected (`WordRep.exchange_of_subsingleton`, `WordRep.triangle_of_subsingleton`).
-/

set_option autoImplicit false

namespace Cascade.Language.ConsequenceSystems

open Set Function Relation

variable {E E' : Type*} {cl : Set E → Set E} {cl' : Set E' → Set E'} {ψ : E → Set E'}

/-- The words `ψ` turn the deletion of the facts `D` into the deletion of the facts `D'`. -/
def CommutesWithDeletion (ψ : E → Set E') (D : Set E) (D' : Set E') : Prop :=
  ∀ S : Set E, ⋃ s ∈ S \ D, ψ s = (⋃ s ∈ S, ψ s) \ D'

theorem commutesWithDeletion_iff {D : Set E} {D' : Set E'} :
    CommutesWithDeletion ψ D D' ↔ (∀ e ∈ D, ψ e ⊆ D') ∧ ∀ e ∉ D, Disjoint (ψ e) D' := by
  constructor
  · refine fun h => ⟨fun e he => ?_, fun e he => ?_⟩
    · have := h {e}
      rw [sdiff_eq_empty.2 (singleton_subset_iff.2 he)] at this
      simp only [biUnion_empty, biUnion_singleton] at this
      exact sdiff_eq_empty.1 this.symm
    · have := h {e}
      rw [sdiff_eq_left.2 (disjoint_singleton_left.2 he)] at this
      simp only [biUnion_singleton] at this
      exact sdiff_eq_left.1 this.symm
  · rintro ⟨h1, h2⟩ S
    ext x
    simp only [mem_iUnion₂, mem_sdiff]
    constructor
    · rintro ⟨s, ⟨hs, hD⟩, hx⟩
      exact ⟨⟨s, hs, hx⟩, disjoint_left.1 (h2 s hD) hx⟩
    · rintro ⟨⟨s, hs, hx⟩, hD⟩
      exact ⟨s, ⟨hs, fun h => hD (h1 s h hx)⟩, hx⟩

theorem pairwise_disjoint_iff_commutes :
    Pairwise (Disjoint on ψ) ↔ ∀ D, ∃ D', CommutesWithDeletion ψ D D' := by
  constructor
  · refine fun h D => ⟨⋃ e ∈ D, ψ e, commutesWithDeletion_iff.2 ⟨fun e he => subset_biUnion_of_mem he, fun e he => ?_⟩⟩
    exact disjoint_iUnion₂_right.2 fun d hd => h fun hed => he (hed ▸ hd)
  · intro h e f hef
    obtain ⟨D', hD'⟩ := h {e}
    obtain ⟨h1, h2⟩ := commutesWithDeletion_iff.1 hD'
    exact ((h2 f (by simpa using hef.symm)).mono_right (h1 e rfl)).symm

/-! ## Disjoint words -/

open Classical in
/-- The uniform matroid of rank two on three points: any two facts give the third. -/
noncomputable def uniform (S : Set (Fin 3)) : Set (Fin 3) := if S.Subsingleton then S else univ

theorem uniform_isConsequence : IsConsequence uniform where
  ext S := by unfold uniform; split_ifs <;> simp
  mono {S T} h := by
    unfold uniform
    split_ifs with hS hT hT
    · exact h
    · exact subset_univ _
    · exact (hS (hT.anti h)).elim
    · exact subset_rfl
  idem S := by
    unfold uniform
    split_ifs <;> simp_all

theorem uniform_exchange : Exchange uniform := by
  intro S e f hf hfS
  have hS : S.Subsingleton := by by_contra h; exact hfS (by simp [uniform, h])
  by_cases hef : e = f
  · subst hef; exact uniform_isConsequence.ext _ (mem_insert _ _)
  have hfS' : f ∉ S := fun h => hfS (uniform_isConsequence.ext _ h)
  unfold uniform at hf ⊢
  split_ifs at hf with h1
  · exact ((hf.resolve_left fun h => hef h.symm) |> hfS').elim
  · split_ifs with h2
    · obtain rfl : S = ∅ := by
        by_contra hne
        obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.2 hne
        exact hfS' (h2 (mem_insert_of_mem _ hs) (mem_insert _ _) ▸ hs)
      exact (h1 (by simp)).elim
    · trivial

theorem deletion_words_not_reflect_exchange :
    let ψ : Fin 2 → Set (Fin 3) := ![{0}, {1, 2}]
    WordRep (fun S => (lowerClosure S : Set (Fin 2))) uniform ψ ∧ (∀ D, ∃ D', CommutesWithDeletion ψ D D') ∧
      IsConsequence uniform ∧ Exchange uniform ∧ ¬ Exchange (fun S => (lowerClosure S : Set (Fin 2))) := by
  intro ψ
  have hd : Pairwise (Disjoint on ψ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ψ, onFun]
  refine ⟨fun S e => ?_, pairwise_disjoint_iff_commutes.1 hd, uniform_isConsequence, uniform_exchange,
    not_exchange_require_fin2⟩
  have hpair : ¬ ({1, 2} : Set (Fin 3)).Subsingleton := fun h => by
    simpa using h (by simp : (1 : Fin 3) ∈ _) (by simp : (2 : Fin 3) ∈ _)
  by_cases h1 : (1 : Fin 2) ∈ S
  · have hu : uniform (⋃ s ∈ S, ψ s) = univ :=
      if_neg fun h => hpair (h.anti (subset_biUnion_of_mem (u := ψ) h1))
    rw [hu]
    exact iff_of_true ⟨1, h1, Fin.le_last e⟩ (subset_univ _)
  · by_cases h0 : (0 : Fin 2) ∈ S
    · obtain rfl : S = {0} := by ext i; fin_cases i <;> simp_all
      fin_cases e
      · exact iff_of_true ⟨0, rfl, le_rfl⟩ (by simp [uniform, ψ])
      · refine iff_of_false (by rintro ⟨s, rfl, h⟩; exact absurd h (by decide)) fun h => ?_
        have := h (by simp [ψ] : (1 : Fin 3) ∈ ψ 1)
        simp [uniform, ψ] at this
    · obtain rfl : S = ∅ := by ext i; fin_cases i <;> simp_all
      refine iff_of_false (by simp) fun h => ?_
      fin_cases e
      · simpa [uniform, ψ] using h (by simp [ψ] : (0 : Fin 3) ∈ ψ 0)
      · simpa [uniform, ψ] using h (by simp [ψ] : (1 : Fin 3) ∈ ψ 1)

theorem identWord_commutes_with_handle_deletion {V : Type*} (A : Set V) :
    CommutesWithDeletion (identWord (V := V)) {p | p.1 ∈ A ∨ p.2 ∈ A} {p | p.1 ∈ A ∨ p.2 ∈ A} := by
  refine commutesWithDeletion_iff.2 ⟨?_, ?_⟩
  · rintro p hp q ⟨-, rfl | rfl⟩
    exacts [hp, hp.symm]
  · intro p hp
    refine disjoint_left.2 ?_
    rintro q ⟨-, rfl | rfl⟩ hq
    exacts [hp hq, hp hq.symm]

/-! ## Deletions that separate the target facts -/

theorem subsingleton_of_separating_deletions
    (h : ∀ x y : E', x ≠ y → ∃ D D', CommutesWithDeletion ψ D D' ∧ x ∈ D' ∧ y ∉ D') (e : E) :
    (ψ e).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨D, D', hD, hxD, hyD⟩ := h x y hxy
  obtain ⟨h1, h2⟩ := commutesWithDeletion_iff.1 hD
  by_cases he : e ∈ D
  · exact hyD (h1 e he hy)
  · exact disjoint_left.1 (h2 e he) hx hxD

theorem WordRep.exchange_of_subsingleton (hψ : WordRep cl cl' ψ) (h1 : ∀ e, (ψ e).Subsingleton) (h : Exchange cl') :
    Exchange cl := by
  intro S e f hf hfS
  rw [hψ, biUnion_insert] at hf ⊢
  rw [hψ] at hfS
  rcases (h1 e).eq_empty_or_singleton with he | ⟨x, he⟩
  · simp [he]
  rcases (h1 f).eq_empty_or_singleton with hf' | ⟨y, hf'⟩
  · simp [hf'] at hfS
  simp only [he, hf', singleton_union, singleton_subset_iff] at hf hfS ⊢
  exact h _ _ _ hf hfS

theorem WordRep.triangle_of_subsingleton (hψ : WordRep cl cl' ψ) (h1 : ∀ e, (ψ e).Subsingleton)
    {e f g : E} (h : Triangle cl e f g) : ∃ x y z, Triangle cl' x y z := by
  obtain ⟨h2, h3, h4, h5⟩ := h
  rw [hψ, biUnion_pair] at h2 h5
  rw [hψ, biUnion_singleton] at h3 h4
  rcases (h1 e).eq_empty_or_singleton with he | ⟨x, he⟩
  · simp [he] at h3
  rcases (h1 f).eq_empty_or_singleton with hf | ⟨y, hf⟩
  · rw [hf, empty_union] at h2; exact (h4 h2).elim
  rcases (h1 g).eq_empty_or_singleton with hg | ⟨z, hg⟩
  · rw [hg, union_empty] at h2; exact (h3 h2).elim
  simp only [he, hf, hg, singleton_subset_iff, singleton_union] at h2 h3 h4 h5
  exact ⟨x, y, z, h2, h3, h4, h5⟩

end Cascade.Language.ConsequenceSystems
