import Prep.Joint
import Inquiry.Countermodels

/-!
# Prep.Examples — semantic facts about requests (no execution involved)

Kernel-checked examples about the source-level meaning of requests.

* `rSemanticAnswer_determined` — the determined case of the source-level answer, spelled out.
* `missing_meaning_not_a_value` — **a request with an unsupplied slot has no answer to be
  uncertain about**: on one fixed input, the same request is *determined yes* under one slot
  interpretation and *determined no* under another.  So "meaning not supplied" cannot be
  reported as `underdetermined` (which says: meaning supplied, admissible interpretations
  disagree), nor as `no`.  `prepare_rOpen_missing_meaning` shows that `prepare` reports it as
  `blocked`, with the need `meaning 0 1` among the reported needs.
* `no_supply_free_procedure` — consequently **no** procedure that ignores the supply can be
  correct for both interpretations: preparation is not optional bookkeeping.
-/

namespace Prep.Examples
open Cascade Inquiry Prep Inquiry.Examples

open Classical in
/-- If the family is non-empty and every admissible interpretation gives `a`, the request's
source-level answer is `determined a`. -/
theorem rSemanticAnswer_determined (σ : SlotInterp) (I : Input) (r : Request) (a : Ans)
    (hne : ∃ W, Admissible I W) (hall : ∀ W, Admissible I W → rAnswerOf σ I r W = a) :
    rSemanticAnswer σ I r = .determined a := by
  rw [rSemanticAnswer, Verdict.ofPoss_determined_iff]
  intro b
  have hb : (Poss.mk (decide (RPossible σ I r .yes)) (decide (RPossible σ I r .no))
      (decide (RPossible σ I r .inapplicable))).has b = decide (RPossible σ I r b) := by
    cases b <;> rfl
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨W, hW, rfl⟩; exact hall W hW
  · rintro rfl
    obtain ⟨W, hW⟩ := hne
    exact ⟨W, hW, hall W hW⟩

/-- "Is description 0 related (by relation 0) to itself?" — a request with one open slot. -/
def rOpen : Request := ⟨.base .tt, .slot 0 [.d 0]⟩

/-- Two candidate meanings for slot 0. -/
def σHolds : SlotInterp := fun _ _ _ _ => True
def σFails : SlotInterp := fun _ _ _ _ => False

theorem answer_open_holds (W : World) : rAnswerOf σHolds Ifree rOpen W = .yes := by
  unfold rAnswerOf rOpen
  have h1 : rsem σHolds Ifree W Ifree.laws [] (.base .tt) := by
    simp only [rsem]; rw [fsem]; trivial
  have h2 : rsem σHolds Ifree W Ifree.laws [] (.slot 0 [.d 0]) := by
    simp only [rsem, σHolds]
  simp only [h1, h2, ite_true]

theorem answer_open_fails (W : World) : rAnswerOf σFails Ifree rOpen W = .no := by
  unfold rAnswerOf rOpen
  have h1 : rsem σFails Ifree W Ifree.laws [] (.base .tt) := by
    simp only [rsem]; rw [fsem]; trivial
  have h2 : ¬ rsem σFails Ifree W Ifree.laws [] (.slot 0 [.d 0]) := by
    simp only [rsem, σFails, not_false_eq_true]
  simp only [h1, h2, ite_true, ite_false]

/-- **Missing meaning is not an unknown value.** -/
theorem missing_meaning_not_a_value :
    rSemanticAnswer σHolds Ifree rOpen = .determined .yes ∧
    rSemanticAnswer σFails Ifree rOpen = .determined .no :=
  ⟨rSemanticAnswer_determined σHolds Ifree rOpen .yes ⟨_, adm_free true true true⟩
      (fun W _ => answer_open_holds W),
   rSemanticAnswer_determined σFails Ifree rOpen .no ⟨_, adm_free true true true⟩
      (fun W _ => answer_open_fails W)⟩

/-- **No supply-independent procedure is correct** (bookkeeping corollary of
`missing_meaning_not_a_value`: a function that is not given `σ` cannot compute a `σ`-dependent
value). Any function of the input and request alone disagrees with the request's semantic answer
under at least one of two slot interpretations. So an evaluator must consult a supply; with none, it
must decline. -/
theorem no_supply_free_procedure (f : Input → Request → Verdict) :
    f Ifree rOpen ≠ rSemanticAnswer σHolds Ifree rOpen ∨
    f Ifree rOpen ≠ rSemanticAnswer σFails Ifree rOpen := by
  rw [missing_meaning_not_a_value.1, missing_meaning_not_a_value.2]
  by_cases h : f Ifree rOpen = .determined .yes
  · right; rw [h]; decide
  · left; exact h

theorem Ifree_checkWF : Ifree.checkWF = true := by decide

/-- With the empty catalogue, preparation of `rOpen` is blocked on the missing meaning. -/
theorem prepare_rOpen_missing_meaning :
    ∃ ns, prepare [] Ifree rOpen = .blocked ns ∧ PNeed.meaning 0 1 ∈ ns :=
  prepare_missing_meaning [] Ifree rOpen Ifree_checkWF (name := 0) (args := [.d 0])
    (by simp [Request.slots, RFml.slots, rOpen]) rfl

end Prep.Examples
