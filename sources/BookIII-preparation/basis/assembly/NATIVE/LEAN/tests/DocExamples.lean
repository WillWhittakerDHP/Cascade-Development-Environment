import Cascade.Cases

/-!
# The examples of the documentation, against the compiled library

Each example quoted in `README.md` and the book is restated here and checked: an executed `#guard`
for a reply of `Cascade.ask`, or an `example` whose statement is the claim, proved by the library's
theorem.  `tools/check_docs.py --examples` compiles this file.
-/

open Cascade Cascade.Answer

/- README: "below Gas or below Electric?" — determined yes, by the one-description route. -/
#guard Cascade.Answer.Examples.polarOut
    (ask (.polar ⟨Cascade.Examples.Inference.Idisj, Cascade.Examples.Inference.qGE⟩)) ==
  some (.answered (.determined .yes) .polarOneDescription)

def jointReply (J : Form.Joint.JInput) (q : Form.Joint.JQ) : Option Verdict :=
  match ask (.joint ⟨J, q⟩) with
  | .joint (.answered v _) => some v
  | _ => none

/- Book §5.5: the idle unsupplied slot — both constraint lists answered determined yes by `ask`. -/
#guard jointReply (Form.JointPotentialDemo.JnoT Form.JointSlotsDemo.cJoined) Form.JointSlotsDemo.qAttr ==
  some (.determined .yes)
#guard jointReply (Form.JointPotentialDemo.JnoT Form.JointPotentialDemo.cIdle) Form.JointSlotsDemo.qAttr ==
  some (.determined .yes)

/- Book §5.5: a needed meaning that is missing is refused by `ask`. -/
#guard jointReply Form.JointPotentialDemo.JnoS Form.JointSlotsDemo.qAttr == none

/-- Book §5.3: two slots — unfaithful exactly at `T`. -/
example : (Form.JointPotentialDemo.J2 .ff).slotAdequacy Form.JointSlotsDemo.qAttr =
    .unfaithful [("T", [0])] := Form.JointPotentialDemo.two_slots.1

/-- Book §6.2: an orthogonal decomposition keeps constituency and changes membership. -/
example : Cascade.O2π.memAtom ⟨1, by decide⟩ 0 = false ∧ 0 ∈ Cascade.O2π.constSet ⟨1, by decide⟩ :=
  ⟨Cascade.furnace_member_changes.2.2.1, Cascade.furnace_member_changes.2.2.2⟩

/-- Book §3.1: the field is empty exactly when the family is. -/
example {M A : Type} (Γ : Set M) (q : M → A) : Cascade.Answer.Field Γ q = ∅ ↔ Γ = ∅ :=
  Cascade.Answer.Field.eq_empty_iff

/-- Book §4.7: two searches decide every monotone question iff the family contains its bounds. -/
example {E : Type} (F : Set (Set E)) :
    (∀ Q : Set E → Prop, Cascade.Family.MonoQ Q →
      ((∃ X ∈ F, Q X) ↔ Q (⋃₀ F)) ∧ ((∃ X ∈ F, ¬ Q X) ↔ ¬ Q (⋂₀ F))) ↔ ⋂₀ F ∈ F ∧ ⋃₀ F ∈ F :=
  Cascade.Family.twoSearch_exact_iff F
