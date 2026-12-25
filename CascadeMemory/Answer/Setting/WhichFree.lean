import Cascade.Answer.Which
import Cascade.Answer.Polar

/-!
# `which` questions with a unary qualification and body

With a unary qualification `κ` and body `p`, the status of a description is the answer to a polar question about that
description alone, `κ ∧ p` said of it (`statusSem_eq_semanticAnswer`).  On a free acyclic family it is therefore read off
the candidates of that description, once some interpretation is admissible (`statusSem_free`), and the whole question is
answered by one evaluation for each candidate of each description, with no allowance to exhaust (`whichFree_correct`).
-/

set_option autoImplicit false

namespace Cascade.Answer.WhichFree

open Cascade _root_.Inquiry

variable {I : Input} {κ p : Fml} {x : ℕ}

theorem whichHolds_iff_inst (hk : uf κ = true) (hp : uf p = true) (hx : x < I.nDesc) (W : World) :
    WhichHolds I κ p W x ↔ fsem I W I.laws [] (inst x (.and κ p)) := by
  rw [fsem_inst I W I.laws [] x (.and κ p) (by simp [uf, hk, hp])]
  simp only [WhichHolds, usem, hx, true_and]
  rw [fsem_usem I W I.laws x [] κ hk, fsem_usem I W I.laws x [] p hp]

theorem statusSem_eq_semanticAnswer (hk : uf κ = true) (hp : uf p = true) (hx : x < I.nDesc) :
    statusSem I κ p x = semanticAnswer I ⟨.tt, inst x (.and κ p)⟩ := by
  have key W : answerOf I ⟨.tt, inst x (.and κ p)⟩ W = .yes ∧ WhichHolds I κ p W x ∨
      answerOf I ⟨.tt, inst x (.and κ p)⟩ W = .no ∧ ¬ WhichHolds I κ p W x := by
    have h1 : fsem I W I.laws [] Fml.tt := by rw [fsem]; trivial
    by_cases h : WhichHolds I κ p W x
    · exact .inl ⟨by simp [answerOf, h1, (whichHolds_iff_inst hk hp hx W).1 h], h⟩
    · exact .inr ⟨by simp [answerOf, h1, mt (whichHolds_iff_inst hk hp hx W).2 h], h⟩
  have hy W : answerOf I ⟨.tt, inst x (.and κ p)⟩ W = .yes ↔ WhichHolds I κ p W x := by
    rcases key W with ⟨e, h⟩ | ⟨e, h⟩ <;> simp [e, h]
  have hn W : answerOf I ⟨.tt, inst x (.and κ p)⟩ W = .no ↔ ¬ WhichHolds I κ p W x := by
    rcases key W with ⟨e, h⟩ | ⟨e, h⟩ <;> simp [e, h]
  have hi W : answerOf I ⟨.tt, inst x (.and κ p)⟩ W ≠ .inapplicable := by
    rcases key W with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
  rw [statusSem, semanticAnswer, possSem]
  congr 1
  congr 1
  · exact decide_eq_decide.2 (by simp only [PossibleAns, hy])
  · exact decide_eq_decide.2 (by simp only [PossibleAns, hn])
  · exact (@decide_eq_false _ (Classical.propDecidable _) fun ⟨W, _, h⟩ => hi W h).symm

theorem statusSem_free (hf : freeFamily I = true) (hc : I.org.H.acyclicCheck = true) (hk : uf κ = true)
    (hp : uf p = true) (hx : x < I.nDesc) : statusSem I κ p x =
      if globalGuard I then Verdict.ofPoss (regionPoss I x (.and κ p)) else .noAdmissible := by
  rw [statusSem_eq_semanticAnswer hk hp hx]
  cases hg : globalGuard I with
  | false => exact semanticAnswer_guard_false hg
  | true => exact semanticAnswer_oneDescription hf hg hc (by simp [uf, hk, hp])

/-- The status of every description, each read off its own candidates. -/
def whichFree (a : WhichAsk) : WhichStatus :=
  let g := globalGuardFast a.I
  (List.range a.I.nDesc).map fun x =>
    (x, if g then Verdict.ofPoss (regionPoss a.I x (.and a.qual a.body)) else .noAdmissible)

theorem whichFree_correct {a : WhichAsk} (hf : freeFamily a.I = true) (hc : a.I.org.H.acyclicCheck = true)
    (hk : uf a.qual = true) (hp : uf a.body = true) : WhichCorrect a (whichFree a) := by
  simp only [whichFree, globalGuardFast_eq]
  exact List.map_congr_left fun x hx => by rw [statusSem_free hf hc hk hp (List.mem_range.1 hx)]

end Cascade.Answer.WhichFree
