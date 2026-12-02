import Form.Pres

/-!
# Form.Ops.Basic — declared mentions and answer fields

Lemmas that everything a well-declared presentation mentions is declared, and the answer field of a route question over the completion family; the base for every operation on presentations.

Part of the operations on presentations; `Form.Ops` imports all of them.
-/

namespace Form
namespace Pres

/-! ## Everything mentioned is declared -/

theorem mentions_parent {P : Pres} (h : P.mentionsOK = true) {q : Nat × Nat} (hq : q ∈ P.parent) :
    q.1 ∈ P.refs ∧ q.2 ∈ P.refs := by
  simp only [mentionsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1 q hq

theorem mentions_openI {P : Pres} (h : P.mentionsOK = true) {x : Nat} (hx : x ∈ P.openI) :
    x ∈ P.refs := by
  simp only [mentionsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2 x hx

theorem mentions_closedB {P : Pres} (h : P.mentionsOK = true) {x : Nat} (hx : x ∈ P.closedB) :
    x ∈ P.refs := by
  simp only [mentionsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2 x hx

theorem mentions_edge {P : Pres} (h : P.mentionsOK = true) {e : Edge}
    (he : e ∈ P.known ∨ e ∈ P.possible ∨ e ∈ P.excluded) : e.1 ∈ P.refs ∧ e.2 ∈ P.refs := by
  simp only [mentionsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_append] at h
  apply h.2 e
  rcases he with h1 | h1 | h1 <;> simp [h1]

theorem find_parent_none {P : Pres} (hm : P.mentionsOK = true) {x : Nat} (hx : x ∉ P.refs) :
    P.parent.find? (fun p => p.1 == x) = none := by
  rw [List.find?_eq_none]
  intro q hq h
  simp only [beq_iff_eq] at h
  exact hx (h ▸ (mentions_parent hm hq).1)

/-! ## Answer fields -/

/-- The exact answer field of the route question over the completion family. -/
def fieldA (P : Pres) (S T : List Nat) (ℓ : Nat) : Set Bool :=
  {b | ∃ G, P.Completes G ∧ (P.Ans G S T ℓ ↔ b = true)}

end Pres
end Form
