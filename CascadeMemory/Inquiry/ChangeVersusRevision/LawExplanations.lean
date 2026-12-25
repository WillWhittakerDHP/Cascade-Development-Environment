import CascadeMemory.Inquiry.ChangeVersusRevision.Change

/-!
# Changes under a law and admissions of grounds

Change under a law acts on each possible condition separately, over any union of attributions (`update_iUnion`).  Some
new attribution can be explained as a change and not as an admission iff the law allows a step to another condition
(`only_change_explains_iff`); every admission can also be explained as a change iff the law is reflexive
(`change_explains_revision_iff_refl`).

"The book is on the table", dated earlier, with the book free to move since, leaves only the magazine settled
(`Examples.BookTable.dated_earlier_eq`).  In `same_list_different_changes` a case is the set of members of one whole,
first `{a, b}` or `{b}` and later `{b}`.  The later set is the same if nothing changed and if `a` may have left; the
earlier one is `{b}` in the first case and open in the second.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

variable {W : Type}

theorem update_iUnion {ι : Sort*} (τ : W → W → Prop) (A : ι → Set W) (φ : Set W) :
    update τ (⋃ i, A i) φ = ⋃ i, update τ (A i) φ := by
  ext w'
  simp only [update, _root_.Organization.Incidence.exImg, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  tauto

theorem only_change_explains_iff (τ : W → W → Prop) :
    (∃ A B : Set W, (∃ φ, update τ A φ = B) ∧ ¬ ∃ φ, revise A φ = B) ↔ ∃ w w', τ w w' ∧ w ≠ w' := by
  simp only [change_explains_iff, revision_explains_iff]
  constructor
  · rintro ⟨A, B, h, hB⟩
    obtain ⟨w', hw', hA⟩ := Set.not_subset.1 hB
    obtain ⟨w, hw, ht⟩ := h hw'
    exact ⟨w, w', ht, fun e => hA (e ▸ hw)⟩
  · rintro ⟨w, w', ht, hne⟩
    exact ⟨{w}, {w'}, Set.singleton_subset_iff.2 ⟨w, rfl, ht⟩, by simpa using hne.symm⟩

theorem Examples.BookTable.dated_earlier_eq :
    update onlyBook (revise A bookOn) Set.univ = {(true, false), (false, false)} := by
  rw [revise_eq]
  ext ⟨b, m⟩
  cases b <;> cases m <;> simp [update, _root_.Organization.Incidence.exImg, onlyBook]

theorem same_list_different_changes :
    let A : Set (Set Bool) := {Set.univ, {false}}
    let learned := lawful (fun w w' => w = w') ∩ before A ∩ after {{false}}
    let left := lawful (fun w w' => w' = w ∨ w' = w \ {true}) ∩ before A ∩ after {{false}}
    present learned = {{false}} ∧ present left = {{false}} ∧
      Prod.fst '' learned = {{false}} ∧ Prod.fst '' left = A := by
  intro A learned left
  have hd : (Set.univ \ {true} : Set Bool) = {false} := by ext b; cases b <;> simp
  have hs : ({false} : Set Bool) ≠ Set.univ := fun h => by simpa using h.superset (Set.mem_univ true)
  have h1 : learned = {({false}, {false})} := by
    ext ⟨w, w'⟩; simp only [learned, A, lawful, before, after, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, -⟩, h⟩; exact ⟨h, h⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, .inr rfl⟩, rfl⟩
  have h2 : left = {(Set.univ, {false}), ({false}, {false})} := by
    ext ⟨w, w'⟩; simp only [left, A, lawful, before, after, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩; exact h.imp (⟨·, rfl⟩) (⟨·, rfl⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [⟨⟨.inr hd.symm, .inl rfl⟩, rfl⟩, ⟨⟨.inl rfl, .inr rfl⟩, rfl⟩]
  simp [h1, h2, present, Set.image_insert_eq, A]

end Cascade.Inquiry.ChangeVersusRevision
