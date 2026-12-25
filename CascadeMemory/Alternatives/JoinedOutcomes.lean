import Cascade.Alternatives

/-!
# Joined outcomes of the members of a family

If the verdict of each member of a list says exactly which answers are possible for it, a verdict of the joined outcome
says exactly which answers are possible for some member (`combine_sound`).  The members may be anything: organizations
of one input, suppliers of organizational facts, or inputs.
-/

set_option autoImplicit false

namespace Cascade.Alternatives

theorem combine_sound {ι : Type*} {out : ι → Outcome} {P : ι → Ans → Prop} {l : List ι}
    (h : ∀ i ∈ l, ∀ v, out i = .verdict v → ∀ a, (toPoss v).has a = true ↔ P i a) {v : Verdict}
    (hv : combine (l.map out) = .verdict v) : ∃ p, v = Verdict.ofPoss p ∧ ∀ a, p.has a = true ↔ ∃ i ∈ l, P i a := by
  have hall := combine_verdict_all hv
  let w : ι → Verdict := fun i => match out i with | .verdict v => v | _ => .noAdmissible
  have hw : ∀ i ∈ l, out i = .verdict (w i) := fun i hi => by
    obtain ⟨u, hu⟩ := hall _ (List.mem_map_of_mem hi); simp only [w, hu]
  rw [show l.map out = (l.map w).map Outcome.verdict by
    rw [List.map_map]; exact List.map_congr_left hw, combine_verdicts] at hv
  refine ⟨_, (Outcome.verdict.inj hv).symm, fun a => ?_⟩
  clear hv hall
  induction l with
  | nil => cases a <;> simp [possNone, Poss.has]
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, has_join, Bool.or_eq_true, h i List.mem_cons_self _ (hw i List.mem_cons_self) a,
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) fun j hj => hw j (List.mem_cons_of_mem _ hj)]
    simp

end Cascade.Alternatives
