import CascadeMemory.Inquiry.Revision.Acts

/-!
# What an objection does, by what it is directed at

A case says whether `r` and whether `c` holds.  Entry `0` reports `r`, entry `1` is the law `r → c`, and entry `2` is
a rival report that `r` fails, which does not stand at first.  `objection_targets` gives, in order, the family without
objection, with the rival report added, with the report withdrawn, with the law withdrawn, and with the report
corrected to leave open whether `r` holds.  The third and the last are the same family, but of these two only the last
keeps entry `0` active.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

theorem objection_targets :
    let I : Inquiry (Bool × Bool) (Fin 3) :=
      ⟨.univ, ![fun m => m.1 = true, fun m => m.1 = true → m.2 = true, fun m => m.1 = false], fun _ _ => False, {0, 1}⟩
    let open_ := I.correct 0 fun m => ∃ r : Bool, m.1 = r
    I.fam = {(true, true)} ∧ { I with active := .univ }.fam = ∅ ∧
      (I.withdraw {0}).fam = {(true, true)} ∪ {m | m.1 = false} ∧ (I.withdraw {1}).fam = {m | m.1 = true} ∧
      open_.fam = (I.withdraw {0}).fam ∧ 0 ∈ (I.withdraw {1}).active ∧
        0 ∈ open_.active ∧ 0 ∉ (I.withdraw {0}).active := by
  intro I open_
  have dep (t s : Fin 3) : I.Depends t s ↔ t = s :=
    ⟨fun h => (Relation.ReflTransGen.cases_head h).elim id fun ⟨_, h, _⟩ => h.elim, fun h => h ▸ .refl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try ext ⟨r, c⟩) <;>
    simp only [Inquiry.fam, Support.fam, Inquiry.withdraw, dep, open_, Inquiry.correct] <;>
    first | (cases r <;> cases c <;> simp [I, Fin.forall_fin_succ, Function.update_apply]) | simp [I]

end Cascade.Inquiry.Revision
