import CascadeMemory.Histories.Edits.EvaluationData

/-!
# Records that do not determine the effect of a later act

* `correction_and_readmission_differ_later`: a correction whose dependents follow it, and a withdrawal followed by a
  fresh entry, have the same family (`Correct.fam_h_rederive`, `Correct.fam_h_reference`, `Correct.fam_hwa`), but a
  later withdrawal of the original entry separates them.
* `withdrawal_target`: on one record, withdrawing an entry, every entry from its source, or every entry with its content
  gives three results.  Entries `0`, `1` come from one source and `2` from another; `0`, `2` say `true` and `1` says
  `false`.
* `objection_policy`: a disputed law, a reading and contrary evidence give a different answer about the condition under
  each way of acting on the dispute.  A situation is the pair of truth values of the reading `r` and the condition `c`;
  entry `0` is the reading, `1` the law `r → c`, `2` the contrary evidence.  In turn, the dispute is only recorded, the
  law is suspended, the objection counts as contrary evidence with the law suspended, and it does so with the law kept.
* `shared_link`: two readings through one link are independent under withdrawal of either, and both together leave the
  value open when the state of the link is open, while a reading that does not use the link settles it.  A situation is
  the pair of the state of the link and the value; entries `0`, `1` read through the link, `2` without it.

A record with all its events does not determine what was warranted at a stage
(`Examples.TwoReports.Q2_depends_on_evaluation_data`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

open Cascade.Answer

theorem Correct.correction_and_readmission_differ_later (pol : Edits.Policy (Fin 4) P) :
    fam S (run S pol (h ++ [.withdraw 0])) = Set.univ ∧ fam S (run S pol (hwa ++ [.withdraw 0])) = {3} := by
  constructor <;> ext m <;>
    simp [mem_famK, h, hwa, pre, run, step, St.init, Function.update_apply, Edits.cond, idL, Fin.forall_fin_succ]

namespace Limits.Examples

theorem withdrawal_target :
    let source : Fin 3 → Fin 2 := ![0, 0, 1]
    let content : Fin 3 → Bool := ![true, false, true]
    let left := fun E : Set (Fin 3) => Support.fam Set.univ (fun e m => m = content e) E
    left Set.univ = ∅ ∧ left {e | e ≠ 0} = ∅ ∧ left {e | source e ≠ source 0} = {true} ∧
      left {e | content e ≠ content 0} = {false} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext m <;> cases m <;> simp [Support.fam, Fin.forall_fin_succ]

theorem objection_policy :
    let left := Support.fam Set.univ (![fun m => m.1 = true, fun m => m.1 = true → m.2 = true, fun m => m.2 = false] :
      Fin 3 → Bool × Bool → Prop)
    left {0, 1} = {(true, true)} ∧ left {0} = {(true, true), (true, false)} ∧ left {0, 2} = {(true, false)} ∧
      left {0, 1, 2} = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext ⟨r, c⟩ <;> cases r <;> cases c <;> simp [Support.fam]

theorem shared_link :
    let reading : Fin 3 → Bool × Bool → Prop := ![fun m => xor m.2 m.1 = true, fun m => xor m.2 m.1 = true,
      fun m => m.2 = true]
    (∀ t : Fin 3, t ≠ 2 → Field.Determined (Support.fam {m | m.1 = false} reading ({0, 1} \ {t})) Prod.snd true) ∧
      Field.Underdetermined (Support.fam Set.univ reading {0, 1}) Prod.snd ∧
      Field.Determined (Support.fam Set.univ reading {0, 1, 2}) Prod.snd true := by
  simp [Field.Determined, Field.Underdetermined, Set.Nonempty, Support.fam, Fin.forall_fin_succ]

end Limits.Examples

end Cascade.Histories.Edits
