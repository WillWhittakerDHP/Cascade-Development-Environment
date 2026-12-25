import Cascade.Family
import Cascade.Reference.Varying

/-!
# Verdicts under an added marking

Bearers are added to the constituents of a whole `w`, and the set added varies over a set `S` of alternatives.  A
question that does not read these constituents, in itself or through the constraints and laws of the input, keeps its
verdict when `S` is nonempty.  When `S` is empty no situation is admissible, so the verdict changes unless there was
none before (`semanticAnswerOver_marked_iff`).  More generally, suppliers may be expanded by any added data, each by a
nonempty set of its own, if the relevant keys are left alone (`semanticAnswerOver_expand`).
-/

set_option autoImplicit false

namespace Cascade.Reference

/-- The supplier `A` with the bearers in `m` added to the constituents of `w`. -/
def Atoms.marked (w : ℕ) (A : Atoms) (m : Set ℕ) : Atoms :=
  .ofHolds fun k b => A.holds k b ∨ k = .constituent w ∧ b ∈ m

variable {𝒜 : Set Atoms} {I : InputA} {q : Question}

theorem semanticAnswerOver_expand {X : Type} (F : Atoms → X → Atoms) {Y : Atoms → Set X}
    (hF : ∀ A ∈ 𝒜, ∀ x ∈ Y A, ∀ k ∈ relevantKeys I q, ∀ b ∈ I.candBearers, (F A x).holds k b ↔ A.holds k b)
    (hY : ∀ A ∈ 𝒜, (Y A).Nonempty) :
    semanticAnswerOver ((fun p => F p.1 p.2) '' Family.expand 𝒜 Y) I q = semanticAnswerOver 𝒜 I q := by
  refine semanticAnswerOver_congr fun a => ⟨?_, fun ⟨A, hA, h⟩ => ?_⟩
  · rintro ⟨_, ⟨⟨A, x⟩, ⟨hA, hx⟩, rfl⟩, h⟩
    exact ⟨A, hA, (possibleAnsA_congr (hF A hA x hx) a).1 h⟩
  · obtain ⟨x, hx⟩ := hY A hA
    exact ⟨_, ⟨(A, x), ⟨hA, hx⟩, rfl⟩, (possibleAnsA_congr (hF A hA x hx) a).2 h⟩

theorem semanticAnswerOver_marked_iff {w : ℕ} (hw : .constituent w ∉ relevantKeys I q) (S : Set (Set ℕ)) :
    semanticAnswerOver ((fun p => p.1.marked w p.2) '' Family.expand 𝒜 fun _ => S) I q = semanticAnswerOver 𝒜 I q ↔
      S.Nonempty ∨ semanticAnswerOver 𝒜 I q = .noAdmissible := by
  obtain rfl | hS := S.eq_empty_or_nonempty
  · simp [Family.expand, semanticAnswerOver_empty, eq_comm]
  · refine iff_of_true (semanticAnswerOver_expand (Atoms.marked w) (fun A _ m _ k hk b _ => ?_) fun _ _ => hS) (.inl hS)
    have : k ≠ .constituent w := fun h => hw (h ▸ hk)
    simp [Atoms.marked, this]

end Cascade.Reference
