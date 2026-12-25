import Cascade.Answer.Which

/-!
# Candidates read off a correct `which` answer

The descriptions that a correct status list reports as possibly an answer are those that are one in some admissible
interpretation (`mem_candidates_of_whichCorrect`).  So the family of joint answer sets, enumerated over these
descriptions alone, has every answer set of an admissible interpretation and no other (`whichFamily_candidates`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry

open Answer

theorem mem_candidates_of_whichCorrect {a : WhichAsk} {st : WhichStatus} (h : WhichCorrect a st) (x : ℕ) :
    x ∈ (st.filter fun e => e.2.poss.has .yes).map Prod.fst ↔
      ∃ W, Admissible a.I W ∧ _root_.Inquiry.WhichHolds a.I a.qual a.body W x := by
  have yes : (statusSem a.I a.qual a.body x).poss.has .yes = true ↔
      ∃ W, Admissible a.I W ∧ _root_.Inquiry.WhichHolds a.I a.qual a.body W x := by
    have key : ∀ y n, (Verdict.ofPoss ⟨y, n, false⟩).poss.has .yes = y := by decide
    simp only [statusSem, key, decide_eq_true_iff]
  rw [h, ← yes]
  simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨⟨_, -, ⟨⟩⟩, h⟩, rfl⟩; exact h
  · intro h
    obtain ⟨W, -, hW⟩ := yes.1 h
    exact ⟨x, _, ⟨⟨x, hW.1, rfl⟩, h⟩, rfl⟩

theorem whichFamily_candidates (a : WhichAsk) (hwf : a.I.checkWF = true)
    (hw : _root_.Inquiry.whichOK a.I a.qual a.body = true) {st : WhichStatus} (hst : WhichCorrect a st)
    {cap : ℕ} {b : Option ℕ} {fam : List (List ℕ × Outcome)}
    (hf : _root_.Inquiry.whichFamily a.I a.qual a.body ((st.filter fun e => e.2.poss.has .yes).map Prod.fst) cap b =
      some fam) (hall : fam.all (fun e => _root_.Inquiry.isVerdict e.2) = true) :
    (∀ e ∈ fam, (_root_.Inquiry.outPoss e.2).has .yes = true → ∃ W, Admissible a.I W ∧
      ∀ x < a.I.nDesc, (x ∈ e.1 ↔ _root_.Inquiry.WhichHolds a.I a.qual a.body W x)) ∧
    ∀ W, Admissible a.I W → ∃ e ∈ fam, (_root_.Inquiry.outPoss e.2).has .yes = true ∧
      ∀ x < a.I.nDesc, (x ∈ e.1 ↔ _root_.Inquiry.WhichHolds a.I a.qual a.body W x) :=
  _root_.Inquiry.whichFamily_correct a.I a.qual a.body hwf hw hf hall fun W x hW hx =>
    (mem_candidates_of_whichCorrect hst x).2 ⟨W, hW, hx⟩

end Cascade.Inquiry
