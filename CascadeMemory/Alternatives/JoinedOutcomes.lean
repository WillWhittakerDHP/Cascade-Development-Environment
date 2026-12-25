import Cascade.Alternatives
import Cascade.Reference.VaryingEvaluator

/-!
# Joined outcomes of the members of a family

If the verdict of each member of a list says exactly which answers are possible for it, a verdict of the joined outcome
says exactly which answers are possible for some member (`combine_sound`).  The members may be anything: organizations
of one input, suppliers of organizational facts, or inputs.

Putting a verdict in front joins its possible answers to the rest (`combine_cons_verdict`).  So where the evaluator over
listed tables of organizational facts succeeds on every table, its possible answers are the joined outcome of the runs
on the single tables (`combine_of_possMembers`).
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

theorem combine_cons_verdict (v : Verdict) {os : List Outcome} {p : Poss} (h : combine os = .verdict (.ofPoss p)) :
    combine (.verdict v :: os) = .verdict (.ofPoss (Poss.join v.toPoss p)) := by
  have e : toPoss = Verdict.toPoss := by funext v; rcases v with _ | (_ | _ | _) | _ <;> rfl
  have hall := combine_verdict_all h
  obtain ⟨vs, rfl⟩ : ∃ vs : List Verdict, os = vs.map .verdict := by
    clear h
    induction os with
    | nil => exact ⟨[], rfl⟩
    | cons o os ih =>
      obtain ⟨w, rfl⟩ := hall o List.mem_cons_self
      obtain ⟨vs, rfl⟩ := ih fun o ho => hall o (List.mem_cons_of_mem _ ho)
      exact ⟨w :: vs, rfl⟩
  rw [← List.map_cons, combine_verdicts, List.foldr_cons, e]
  rw [combine_verdicts] at h
  have := congrArg Verdict.toPoss (Outcome.verdict.inj h)
  rw [Verdict.toPoss_ofPoss, Verdict.toPoss_ofPoss, e] at this
  rw [this]

theorem combine_of_possMembers {I : Reference.InputA} {q : Question} {budget : Option ℕ} :
    ∀ {Ts : List Reference.AtomTable} {p : Poss}, Supplied.possMembers I q budget Ts = .ok p →
      combine (Ts.map fun T => Supplied.run I T.decider (.polar q) budget) = .verdict (.ofPoss p)
  | [], p, h => by cases h; rfl
  | T :: Ts, p, h => by
    simp only [Supplied.possMembers] at h
    split at h
    · rename_i v hv
      cases hr : Supplied.possMembers I q budget Ts with
      | error e => rw [hr] at h; cases h
      | ok p' => rw [hr] at h; cases h; rw [List.map_cons, hv]; exact combine_cons_verdict v (combine_of_possMembers hr)
    · cases h

end Cascade.Alternatives
