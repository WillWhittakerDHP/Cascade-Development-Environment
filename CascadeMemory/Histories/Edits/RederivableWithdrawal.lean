import CascadeMemory.Histories.Edits.EditTargets
import CascadeMemory.Inquiry.Revision.AdditiveJustifications

/-!
# Withdrawing an entry that the other entries justify

A withdrawal of an entry that the other admitted entries justify leaves the same entries in
(`in_withdraw_of_rederivable`), and so the same family.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

open Inquiry.Revision.Justification (Derives derives_diff_singleton_iff)

variable {M E C A : Type} [DecidableEq E]

theorem in_withdraw_of_rederivable (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) {e : E}
    (h : In S (env s \ {e}) e) (t : E) : In S (env (step (A := A) S pol s (.withdraw e))) t ↔ In S (env s) t := by
  have off {t : E} (c : t ≠ e) : t ∈ env (step (A := A) S pol s (.withdraw e)) ↔ t ∈ env s := by
    simp [env, step, Function.update_of_ne c]
  by_cases hc : 1 < s.cnt e
  · have : env (step (A := A) S pol s (.withdraw e)) = env s := by
      ext t
      by_cases c : t = e
      · subst c; simp [env, step]; omega
      · exact off c
    rw [this]
  · have : env (step (A := A) S pol s (.withdraw e)) = env s \ {e} := by
      ext t
      by_cases c : t = e
      · subst c; simp [env, step]; omega
      · simp [off c, c]
    rw [this]
    exact (derives_diff_singleton_iff S.just (env s) e).2 (fun _ => h) t

end Cascade.Histories.Edits
