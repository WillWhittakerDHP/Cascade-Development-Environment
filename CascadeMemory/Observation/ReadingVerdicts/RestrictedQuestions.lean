import CascadeMemory.Observation.ReadingVerdicts.EnlargementTests

/-!
# Restricted values and restricted questions

When the possible values are known to lie in `D`, a set `S ⊆ D` is enlarged to the part of its hull in `D`; the
criteria whose answer fields survive are those whose two classes in `D` are each the part in `D` of their hull
(`restricted_preserves_iff`).  When instead the questions are restricted to a class, two points answer them for a whole
set exactly when they generate the same closures as the set does (`twoSearch_iff_closure`); for the monotone questions
this is `Cascade.Bracket.twoSearch_iff`.
-/

set_option autoImplicit false

namespace Cascade.Observation.ReadingVerdicts.RestrictedQuestions

open Set EnlargementTests

variable {V : Type*} {E : Set V → Set V} {C D F : Set V}

theorem restricted_preserves_iff (hE : Monotone E) (hext : ∀ S, S ⊆ E S) (h0 : E ∅ = ∅) (hCD : C ⊆ D) :
    (∀ S ⊆ D, S.Nonempty → answerField (E S ∩ D) C = answerField S C) ↔
      E C ∩ D ⊆ C ∧ E (D \ C) ∩ D ⊆ D \ C := by
  have key : ∀ S ⊆ D, S.Nonempty → (answerField (E S ∩ D) C = answerField S C ↔ _) := fun S hS hne =>
    answerField_eq_iff_of_subset (C := C) (subset_inter (hext S) hS) hne
  refine ⟨fun h => ⟨?_, ?_⟩, fun h S hS hne => (key S hS hne).2
    ⟨fun hC x hx => h.1 ⟨hE hC hx.1, hx.2⟩, fun hC x hx =>
      (h.2 ⟨hE (subset_diff.2 ⟨hS, subset_compl_iff_disjoint_right.1 hC⟩) hx.1, hx.2⟩).2⟩⟩
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · simp [h0]
    · exact ((key C hCD hne).1 (h C hCD hne)).1 subset_rfl
  · rcases (D \ C).eq_empty_or_nonempty with he | hne
    · simp [he, h0]
    · exact fun x hx => ⟨hx.2, ((key _ diff_subset hne).1 (h _ diff_subset hne)).2 (fun _ h => h.2) hx⟩

theorem twoSearch_iff_closure {𝒬 : Set (Set V)} {b t : V} :
    (∀ Q ∈ 𝒬, ((∃ x ∈ F, x ∈ Q) ↔ t ∈ Q) ∧ ((∃ x ∈ F, x ∉ Q) ↔ b ∉ Q)) ↔
      ⋂₀ {C ∈ compl '' 𝒬 | F ⊆ C} = ⋂₀ {C ∈ compl '' 𝒬 | t ∈ C} ∧
        ⋂₀ {C ∈ 𝒬 | F ⊆ C} = ⋂₀ {C ∈ 𝒬 | b ∈ C} := by
  have key : ∀ (𝒟 : Set (Set V)) (x : V), ⋂₀ {C ∈ 𝒟 | F ⊆ C} = ⋂₀ {C ∈ 𝒟 | x ∈ C} ↔
      ∀ C ∈ 𝒟, F ⊆ C ↔ x ∈ C := fun 𝒟 x => by
    refine ⟨fun h C hC => ⟨fun hF => ?_, fun hx => ?_⟩, fun h => congrArg _ (ext fun C => and_congr_right (h C))⟩
    · exact (h ▸ mem_sInter.2 fun _ h => h.2 : x ∈ ⋂₀ {C ∈ 𝒟 | F ⊆ C}) C ⟨hC, hF⟩
    · exact (h ▸ subset_sInter fun _ h => h.2 : F ⊆ ⋂₀ {C ∈ 𝒟 | x ∈ C}).trans (sInter_subset_of_mem ⟨hC, hx⟩)
  rw [key, key, forall_mem_image, ← forall₂_and]
  refine forall₂_congr fun Q _ => and_congr ?_ ?_ <;> rw [← not_iff_not (b := _ ∈ _)] <;>
    simp [subset_def]

end Cascade.Observation.ReadingVerdicts.RestrictedQuestions
