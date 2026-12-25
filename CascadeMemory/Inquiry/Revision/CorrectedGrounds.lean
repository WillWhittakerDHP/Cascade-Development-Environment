import CascadeMemory.Inquiry.Revision.Acts

/-!
# Withdrawing and correcting in either order

A correction may replace the content of an entry and also what it rests on (`Inquiry.reground`).  For an active entry
it commutes with a withdrawal exactly when the old and the new grounds agree on whether the entry depends on what is
withdrawn (`Inquiry.withdraw_reground_comm_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Inquiry

variable {M Tok : Type} [DecidableEq Tok]

/-- Correct the content of `t` to `c` and let `t` rest on the entries in `g` and no others. -/
def reground (I : Inquiry M Tok) (t : Tok) (c : M → Prop) (g : Set Tok) : Inquiry M Tok :=
  { I.correct t c with rests := fun u s => if u = t then s ∈ g else I.rests u s }

theorem withdraw_reground_comm_iff (I : Inquiry M Tok) {t : Tok} (ht : t ∈ I.active) (c : M → Prop) (g W : Set Tok) :
    (I.reground t c g).withdraw W = (I.withdraw W).reground t c g ↔
      ((∃ s ∈ W, (I.reground t c g).Depends t s) ↔ ∃ s ∈ W, I.Depends t s) := by
  -- a chain of either kind is a chain of the other, or reaches `t`
  have swap {r r' : Tok → Tok → Prop} (h : ∀ u, u ≠ t → ∀ s, r u s → r' u s) {u s : Tok}
      (hd : Relation.ReflTransGen r u s) : Relation.ReflTransGen r' u s ∨
        Relation.ReflTransGen r' u t ∧ Relation.ReflTransGen r t s := by
    induction hd using Relation.ReflTransGen.head_induction_on with
    | refl => exact .inl .refl
    | @head a b hab hbs ih =>
      by_cases ha : a = t
      · subst ha; exact .inr ⟨.refl, hbs.head hab⟩
      · exact ih.imp (.head (h a ha b hab)) fun k => ⟨k.1.head (h a ha b hab), k.2⟩
  have h1 : ∀ u, u ≠ t → ∀ s, I.rests u s → (I.reground t c g).rests u s := fun u hu s h => by
    simpa [reground, hu] using h
  have h2 : ∀ u, u ≠ t → ∀ s, (I.reground t c g).rests u s → I.rests u s := fun u hu s h => by
    simpa [reground, hu] using h
  have e : (I.reground t c g).withdraw W = (I.withdraw W).reground t c g ↔
      ∀ u ∈ I.active, (∃ s ∈ W, (I.reground t c g).Depends u s) ↔ ∃ s ∈ W, I.Depends u s := by
    simp only [withdraw, reground, correct, Inquiry.mk.injEq, true_and, Set.ext_iff, Set.mem_ofPred_eq,
      ← not_exists]
    refine forall_congr' fun u => ?_
    simp only [not_exists, Depends]
    grind
  rw [e]
  refine ⟨fun h => h t ht, fun h u _ => ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, hd⟩
    obtain k | ⟨k, k'⟩ := swap h2 hd
    · exact ⟨s, hs, k⟩
    · obtain ⟨s', hs', k''⟩ := h.1 ⟨s, hs, k'⟩; exact ⟨s', hs', k.trans k''⟩
  · rintro ⟨s, hs, hd⟩
    obtain k | ⟨k, k'⟩ := swap h1 hd
    · exact ⟨s, hs, k⟩
    · obtain ⟨s', hs', k''⟩ := h.2 ⟨s, hs, k'⟩; exact ⟨s', hs', k.trans k''⟩

end Cascade.Inquiry.Revision.Inquiry
