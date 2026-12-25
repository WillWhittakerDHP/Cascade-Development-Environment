import CascadeMemory.Inquiry.Revision.Justification

/-!
# Derivation is neither sound nor complete for the contents, and minimal environments can fail to exist

What the justifications derive leaves the family of cases of every environment unchanged exactly when each
justification is sound at the cases of the base (`derivation_preserves_families_iff`).  In an example with three nodes,
a justification adds a constraint that its antecedent does not imply, and the content of another node holds in every
case left although no justification derives that node (`derivation_unsound_incomplete`).

A justification may have infinitely many antecedents, and a node infinitely many justifications.  When a node is
justified by each tail of the natural numbers, every environment of numbers that derives it is infinite and properly
contains another that does, so none is minimal (`no_minimal_environment`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Justification

theorem derivation_preserves_families_iff {M Tok : Type} (J : JInquiry M Tok) :
    (∀ E, fam J E = Support.fam J.base J.content E) ↔
      ∀ t A, A ∈ J.just t → ∀ m ∈ J.base, (∀ s ∈ A, J.content s m) → J.content t m := by
  constructor
  · intro h t A hA m hm hante
    have hfamily : m ∈ fam J A := (h A).symm ▸ And.intro hm hante
    exact hfamily.2 t (.derived hA (fun _ hs => .asserted hs))
  · intro sound E
    apply Set.Subset.antisymm
    · intro m hm
      exact ⟨hm.1, fun t ht => hm.2 t (.asserted ht)⟩
    · intro m hm
      refine ⟨hm.1, fun t ht => ?_⟩
      induction ht with
      | asserted hmem => exact hm.2 _ hmem
      | derived hA _ ih => exact sound _ _ hA m hm.1 ih

theorem derivation_unsound_incomplete :
    let J : JInquiry Bool (Fin 3) := ⟨.univ, fun t m => t ≠ 0 → m = true, fun t => {A | t = 1 ∧ A = {0}}⟩
    (fam J {0} = {true} ∧ Support.fam J.base J.content {0} = .univ) ∧
      Support.IsSupport J.base J.content id {false} .univ {1} ∧ (∀ m ∈ fam J {1}, J.content 2 m) ∧ ¬ In J {1} 2 := by
  intro J
  have h1 : In J {0} 1 := .derived (A := {0}) ⟨rfl, rfl⟩ fun s hs => .asserted hs
  refine ⟨⟨?_, ?_⟩, ⟨Set.subset_univ _, ?_, fun T hT h => ?_⟩, fun m hm _ => hm.2 1 (.asserted rfl) (by decide), ?_⟩
  · ext m
    exact ⟨fun h => h.2 1 h1 (by decide), fun h => ⟨trivial, fun _ _ _ => h⟩⟩
  · ext m
    simp [Support.fam, J]
  · intro m hm
    simpa using hm.2 1 rfl (by decide)
  · obtain rfl := Set.ssubset_singleton_iff.1 hT
    exact h false ⟨trivial, by simp⟩ rfl
  · rintro (h | ⟨⟨h, -⟩, -⟩) <;> simp at h

/-- The numbers have no justification, and `none` has each tail of the numbers as one. -/
def tails {M : Type} (base : Set M) (content : Option ℕ → M → Prop) : JInquiry M (Option ℕ) :=
  ⟨base, content, fun t => {A | t = none ∧ ∃ n, A = some '' Set.Ici n}⟩

variable {M : Type} (base : Set M) (content : Option ℕ → M → Prop)

theorem in_tails_iff {F : Set (Option ℕ)} (hF : none ∉ F) :
    In (tails base content) F none ↔ ∃ n, some '' Set.Ici n ⊆ F := by
  constructor
  · rintro (h | ⟨⟨-, n, rfl⟩, h⟩)
    · exact absurd h hF
    · refine ⟨n, ?_⟩
      rintro _ ⟨k, hk, rfl⟩
      rcases h _ ⟨k, hk, rfl⟩ with h | ⟨⟨h, -⟩, -⟩
      exacts [h, nomatch h]
  · rintro ⟨n, h⟩
    exact .derived ⟨rfl, n, rfl⟩ fun s hs => .asserted (h hs)

theorem no_minimal_environment :
    In (tails base content) (Set.range some) none ∧ ∀ F ⊆ Set.range some, In (tails base content) F none →
      F.Infinite ∧ ∃ F' ⊂ F, In (tails base content) F' none := by
  refine ⟨(in_tails_iff _ _ (by simp)).2 ⟨0, Set.image_subset_range _ _⟩, fun F hF h => ?_⟩
  have h0 : none ∉ F := fun h => by simpa using hF h
  obtain ⟨n, hn⟩ := (in_tails_iff _ _ h0).1 h
  refine ⟨((Set.Ici_infinite n).image (Option.some_injective ℕ).injOn).mono hn, some '' Set.Ici (n + 1), ?_,
    (in_tails_iff _ _ (by simp)).2 ⟨n + 1, le_rfl⟩⟩
  refine ((Set.image_mono (Set.Ici_subset_Ici.2 n.le_succ)).trans hn).ssubset_of_mem_notMem
    (hn ⟨n, Set.self_mem_Ici, rfl⟩) (by simp)

end Cascade.Inquiry.Revision.Justification
