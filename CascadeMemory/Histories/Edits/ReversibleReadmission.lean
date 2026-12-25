import CascadeMemory.Histories.Edits.Readmission

/-!
# Readmission that takes back the last withdrawal

Withdrawing and readmitting an entry that stands, even only through its justifications, restores the family
(`fam_withdraw_readmit`).  It restores the state only when the entry is itself admitted (`step_withdraw_readmit_iff`): a
derived copy becomes an independent assertion, which a later withdrawal of the original does not reach.  No readmission
that reads only the present state undoes every withdrawal (`no_readmission_from_state`).  One that also reads whether
each withdrawal removed an occurrence does (`readmitLast_withdrawNoting`).  Its withdrawals are those of `step`, so an
entry asserted twice still survives one of them (`withdraw_one_occurrence`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

variable {M E C A : Type} [DecidableEq E]

theorem fam_withdraw_readmit (S : Setup M E) (pol : Edits.Policy E C) (s : St M E C) {e : E}
    (he : In S (env s) e) :
    fam S (step (A := A) S pol (step (A := A) S pol s (.withdraw e)) (.readmit e)) = fam S s := by
  have henv : env (step (A := A) S pol (step (A := A) S pol s (.withdraw e)) (.readmit e)) = insert e (env s) := by
    ext t
    by_cases h : t = e <;> simp [env, step, h]
  have hin (t : E) : In S (insert e (env s)) t ↔ In S (env s) t := by
    refine ⟨fun h => ?_, fun h => h.mono (Set.subset_insert _ _)⟩
    induction h with
    | asserted h => exact h.elim (fun h => h ▸ he) .asserted
    | derived hB _ ih => exact .derived hB ih
  ext m
  rw [mem_fam, mem_fam, henv]
  simp only [hin]
  rfl

theorem no_readmission_from_state (S : Setup M E) (pol : Edits.Policy E C) (e : E) :
    ¬ ∃ f : St M E C → St M E C, ∀ s, f (step (A := A) S pol s (.withdraw e)) = s := by
  rintro ⟨f, hf⟩
  let s (n : ℕ) : St M E C := ⟨fun _ => n, fun _ => none, fun _ _ _ => True⟩
  have h : step (A := A) S pol ⟨Function.update (s 0).cnt e 1, (s 0).content, (s 0).law⟩ (.withdraw e) =
      step (A := A) S pol (s 0) (.withdraw e) := by simp [step, s]
  have := congrArg (fun s => s.cnt e) ((hf _).symm.trans ((congrArg f h).trans (hf _)))
  simp [s] at this

/-- Withdraw `e`, and note on the pile of `e` whether an occurrence was removed. -/
noncomputable def withdrawNoting (S : Setup M E) (pol : Edits.Policy E C) (e : E)
    (p : St M E C × (E → List Bool)) : St M E C × (E → List Bool) :=
  (step (A := Empty) S pol p.1 (.withdraw e), Function.update p.2 e (decide (0 < p.1.cnt e) :: p.2 e))

/-- Take back the last withdrawal of `e` not yet taken back: add an occurrence if it removed one.  With none left,
do nothing. -/
noncomputable def readmitLast (S : Setup M E) (pol : Edits.Policy E C) (e : E)
    (p : St M E C × (E → List Bool)) : St M E C × (E → List Bool) :=
  match p.2 e with
  | [] => p
  | b :: l => (if b then step (A := Empty) S pol p.1 (.readmit e) else p.1, Function.update p.2 e l)

theorem readmitLast_withdrawNoting (S : Setup M E) (pol : Edits.Policy E C) (e : E)
    (p : St M E C × (E → List Bool)) : readmitLast S pol e (withdrawNoting S pol e p) = p := by
  obtain ⟨s, l⟩ := p
  by_cases h : 0 < s.cnt e
  · simp [readmitLast, withdrawNoting, h, step_withdraw_readmit_iff]
  · obtain ⟨cnt, content, law⟩ := s
    obtain h : cnt e = 0 := by simpa using h
    have : Function.update cnt e 0 = cnt := h ▸ Function.update_eq_self e cnt
    simp [readmitLast, withdrawNoting, step, h, this]

end Cascade.Histories.Edits
