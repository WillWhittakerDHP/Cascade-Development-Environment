import Inquiry.Countermodels
import Inquiry.Resolution

/-!
# Inquiry.Mention — which-questions as mention-some issues

A `which κ p` question is resolved by an information state when some description is an answer
throughout it (`whichIssue`).  On the countermodel input `IB` this issue is not closed under
overlapping unions (`which_not_overlapClosed`), so no total answer map — of any answer type —
has its resolution conditions (`which_not_partition`).  Since `which` questions are therefore not
partition questions in general, the polar procedure reports every `which` question as unsupported
instead of answering it.
-/

namespace Inquiry
open Cascade

/-- The resolving information states of a `which κ p` question: sets of admissible
interpretations throughout which some description is an answer (`Inquiry.WhichHolds`). -/
def whichIssue (I : Input) (κ p : Fml) : Resolution.Issue {W // Admissible I W} :=
  Resolution.mentionSome (fun (W : {W // Admissible I W}) (x : Nat) =>
    Inquiry.WhichHolds I κ p W.1 x)

open Inquiry.Examples

theorem admIB (x y : Nat) (hx : x < 2) (hy : y < 2) (h : x = 0 ∨ y = 0) : Admissible IB (w2 x y) :=
  adm_w2 _ x y hx hy (fun c hc => by
    simp only [List.mem_singleton] at hc; subst hc; exact (consB_w2 x y).mpr h)

/-- **A `which` question is not overlap-closed** (the input `IB` of `Inquiry.Countermodels`: the
worlds (0,1), (0,0), (1,0) realize the mention-some pattern `Resolution.Pms`). -/
theorem which_not_overlapClosed :
    ¬ Resolution.OverlapUnionClosed (whichIssue IB κw pw) := by
  intro hc
  have hs : {W : {W // Admissible IB W} | WhichHolds IB κw pw W.1 0} ∈ whichIssue IB κw pw :=
    ⟨0, fun _ hW => hW⟩
  have ht : {W : {W // Admissible IB W} | WhichHolds IB κw pw W.1 1} ∈ whichIssue IB κw pw :=
    ⟨1, fun _ hW => hW⟩
  obtain ⟨x, hx⟩ := hc _ _ hs ht
    ⟨⟨w2 0 0, admIB 0 0 (by decide) (by decide) (Or.inl rfl)⟩,
     (which_iff _ _ _).mpr ⟨by decide, rfl⟩, (which_iff _ _ _).mpr ⟨by decide, rfl⟩⟩
  have h01 : WhichHolds IB κw pw (w2 0 1) x :=
    hx ⟨w2 0 1, admIB 0 1 (by decide) (by decide) (Or.inl rfl)⟩
      (Or.inl ((which_iff _ _ _).mpr ⟨by decide, rfl⟩))
  have h10 : WhichHolds IB κw pw (w2 1 0) x :=
    hx ⟨w2 1 0, admIB 1 0 (by decide) (by decide) (Or.inr rfl)⟩
      (Or.inr ((which_iff _ _ _).mpr ⟨by decide, rfl⟩))
  rw [which_iff] at h01 h10
  obtain ⟨hx2, e1⟩ := h01
  obtain ⟨-, e2⟩ := h10
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl
  · simp [w2] at e2
  · simp [w2] at e1

/-- **A `which` question that is not a partition**: on the input `IB`, no total answer map, of any
answer type, has the resolution conditions of `which κw pw`.  This is the semantic reason the polar procedure `Cascade.Reference.run` declines
`which` (`Reference.run_which`) rather than answering it as a polar question. -/
theorem which_not_partition :
    ¬ ∃ (A : Type) (f : {W // Admissible IB W} → A),
      whichIssue IB κw pw = Resolution.partIssue f := by
  rintro ⟨A, f, h⟩
  exact which_not_overlapClosed (h ▸ Resolution.partIssue_overlapUnionClosed f)

end Inquiry
