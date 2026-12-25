import Cascade.Alternatives

/-!
# One work allowance for all listed organizations

`Cascade.Alternatives.runF` gives its state budget to each alternative separately.  `runShared` passes one allowance of
counted search work along the list.  A verdict it returns is the semantic one, and the searches behind it counted no
more than the allowance in total (`runShared_verdict`).  Every verdict of `runF` is the semantic one, whatever the input
(`runF_verdict`).
-/

set_option autoImplicit false

namespace Cascade.Alternatives
open Cascade

theorem combine_semantic {I : Input} {q : Question} {Os : List Org} {os : List Outcome} {v : Verdict}
    (h : List.Forall₂ (fun O o => ∀ w, o = .verdict w → w = semanticAnswer (withOrg I O) q) Os os)
    (hv : combine os = .verdict v) : v = semanticAnswerF I Os q := by
  have e : os = (Os.map fun O => semanticAnswer (withOrg I O) q).map .verdict := by
    have hall := combine_verdict_all hv
    clear hv
    induction h with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨w, rfl⟩ := hall _ List.mem_cons_self
      rw [List.map_cons, List.map_cons, ← h w rfl, ← ih fun o ho => hall o (List.mem_cons_of_mem _ ho)]
  rw [e, combine_verdicts, foldr_semantic] at hv
  exact (Outcome.verdict.inj hv).symm

theorem runF_verdict {I : Input} {Os : List Org} {k : ℕ} {q : Question} {budget : Option ℕ} {v : Verdict}
    (hv : runF I Os k q budget = .verdict v) : v = semanticAnswerF I Os q := by
  unfold runF at hv
  split_ifs at hv
  refine combine_semantic ?_ hv
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  exact fun O _ w => Reference.run_sound _ q budget w

/-- The searches of the alternatives in order, each under the state budget and the work the earlier ones left. -/
def searches (I : Input) (q : Question) (budget : Option ℕ) : List Org → ℕ → List (Outcome × Reference.Stats)
  | [], _ => []
  | O :: Os, w =>
    let r := Reference.runWStats (withOrg I O) (.polar q) budget (some w)
    r :: searches I q budget Os (w - r.2.ops)

/-- `runF` with one allowance `w` for the counted work of all searches together.  Validation and grounding are not
counted, and a search that is stopped has exceeded what was left by its last step. -/
def runShared (I : Input) (Os : List Org) (k : ℕ) (q : Question) (budget : Option ℕ) (w : ℕ) : Outcome :=
  if (blobsIn I q).all (· < k) && Os.all (fun O => decide (k ≤ O.n)) then
    combine ((searches I q budget Os w).map Prod.fst)
  else runF I Os k q budget

theorem ops_le_of_verdict {I : Input} {q : Question} {budget : Option ℕ} {w : ℕ} {v : Verdict}
    (h : (Reference.runWStats I (.polar q) budget (some w)).1 = .verdict v) :
    (Reference.runWStats I (.polar q) budget (some w)).2.ops ≤ w := by
  have key {res st} (h : (Reference.finishRun budget res st).1 = .verdict v) :
      ∃ F S ops mx, res = .done F S ops mx ∧ (Reference.finishRun budget res st).2 = st ops mx := by
    obtain ⟨F, S, ops, mx, rfl, -⟩ := Reference.finishRun_fst_verdict h
    exact ⟨F, S, ops, mx, rfl, rfl⟩
  unfold Reference.runWStats at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with hc
  · unfold Reference.runPolarW at h ⊢
    simp only at h ⊢
    split_ifs at h ⊢
    all_goals
      obtain ⟨F, S, ops, mx, hr, e⟩ := key h
      rw [e]
      exact Frontier.Problem.runW_done_ops (pb := _) hr
  · unfold Reference.runStats at h ⊢
    simp only at h ⊢
    split_ifs at h ⊢; simp_all

theorem runShared_verdict {I : Input} {Os : List Org} {k : ℕ} {q : Question} {budget : Option ℕ} {w : ℕ} {v : Verdict}
    (hv : runShared I Os k q budget w = .verdict v) :
    v = semanticAnswerF I Os q ∧ ((searches I q budget Os w).map (·.2.ops)).sum ≤ w := by
  unfold runShared at hv
  split_ifs at hv with hc
  · refine ⟨combine_semantic ?_ hv, ?_⟩
    · clear hv hc
      induction Os generalizing w with
      | nil => exact .nil
      | cons O Os ih => exact .cons (fun v h => Reference.run_sound _ q budget v (Reference.runWStats_verdict h)) ih
    · have hall := combine_verdict_all hv
      clear hv hc
      induction Os generalizing w with
      | nil => simp [searches]
      | cons O Os ih =>
        simp only [searches, List.map_cons, List.forall_mem_cons, List.sum_cons] at hall ⊢
        have h1 := ops_le_of_verdict hall.1.choose_spec
        have h2 := ih hall.2
        omega
  · unfold runF at hv
    split_ifs at hv; simp_all

end Cascade.Alternatives
