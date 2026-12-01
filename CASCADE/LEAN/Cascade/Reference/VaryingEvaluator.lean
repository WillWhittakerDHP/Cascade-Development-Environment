import Cascade.Reference.Evaluator
import Cascade.Reference.Varying

/-!
# Cascade.Reference.VaryingEvaluator — the reference evaluator over a declared family of suppliers

`Supplied.runFamily I F Q budget allowance` answers a reference question over a declared family of
suppliers (`Cascade.Reference.SupplierFamily`): one atom table, a listed family of atom tables, or
an interval of known and possible entries.

1. **Admission** — a family with any admission problem is refused as malformed
   (`SupplierFamily.problems`); so is an input that is not well formed for the declared wholes, and
   a question outside its vocabulary is refused as out of scope.
2. **Members** — one table is evaluated as it is; a listed family is evaluated member by member;
   an interval is replaced by the tables that add to its known entries a subset of the question's
   relevant open entries (`SupplierFamily.members`).  When there are more relevant open entries
   than the allowance, the evaluator stops before any search (`none`): a refusal at a resource
   allowance, never an answer.
3. **Join** — each member is evaluated by the certified fixed-supplier evaluator
   (`Supplied.run`), and the possible answers are joined (`Supplied.possMembers`).  A member that
   stops at the state budget stops the whole evaluation with that outcome.

**Theorems.**  Every verdict returned is the semantic verdict over the family's suppliers
(`Supplied.runFamily_sound`); without a budget and within the allowance an admitted family, a
well-formed input and an in-scope question always receive it
(`Supplied.runFamily_eq_semanticAnswerOver`).  Enumerating the subsets of the relevant open
entries is exponential in their number (`AtomInterval.length_members`); it is a reference
procedure, not a tractability claim.
-/

namespace Cascade
namespace Supplied
open Reference

/-- Evaluate a question at each member table and join the possible answers; the first outcome that
is not a verdict is returned as it is. -/
def possMembers (I : InputA) (q : Question) (budget : Option Nat) :
    List AtomTable → Except Outcome Poss
  | [] => .ok ⟨false, false, false⟩
  | T :: Ts =>
    match run I T.decider (.polar q) budget with
    | .verdict v => (possMembers I q budget Ts).map (Poss.join v.toPoss)
    | o => .error o

/-- **Joining is exact**: the joined possible answers are those of some member. -/
theorem possMembers_sound (I : InputA) (q : Question) (budget : Option Nat) :
    ∀ (Ts : List AtomTable) (p : Poss), possMembers I q budget Ts = .ok p →
      ∀ a, p.has a = true ↔ ∃ T ∈ Ts, PossibleAnsA T.toAtoms I q a
  | [], p, h, a => by
    simp only [possMembers, Except.ok.injEq] at h; subst h
    cases a <;> simp [Poss.has]
  | T :: Ts, p, h, a => by
    simp only [possMembers] at h
    split at h
    · rename_i v hv
      cases hrest : possMembers I q budget Ts with
      | error e => rw [hrest] at h; cases h
      | ok p' =>
        rw [hrest] at h
        simp only [Except.map, Except.ok.injEq] at h; subst h
        have hvT : v = semanticAnswerA T.toAtoms I q := run_sound I T.decider T.decides q budget v hv
        have hT : v.toPoss.has a = true ↔ PossibleAnsA T.toAtoms I q a := by
          rw [hvT, semanticAnswerA, Verdict.toPoss_ofPoss, possSemA_has]
        rw [Poss.has_join, Bool.or_eq_true, hT, possMembers_sound I q budget Ts p' hrest a]
        simp only [List.mem_cons, exists_eq_or_imp]
    · cases h

/-- Without a budget, and when every member accepts the input and the question, joining always
succeeds. -/
theorem possMembers_complete (I : InputA) (q : Question) :
    ∀ (Ts : List AtomTable), (∀ T ∈ Ts, checkWF I T.wholes = true ∧ checkQ I T.wholes q = true) →
      ∃ p, possMembers I q none Ts = .ok p
  | [], _ => ⟨_, rfl⟩
  | T :: Ts, h => by
    obtain ⟨v, hv⟩ := run_complete I T.decider q (h T List.mem_cons_self).1 (h T List.mem_cons_self).2
    obtain ⟨p', hp'⟩ := possMembers_complete I q Ts (fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))
    refine ⟨Poss.join v.toPoss p', ?_⟩
    simp only [possMembers, hv, hp']; rfl

/-- Under a budget, a member that accepts the input and the question can only stop at the budget. -/
theorem possMembers_error (I : InputA) (q : Question) (budget : Option Nat) :
    ∀ (Ts : List AtomTable) (o : Outcome),
      (∀ T ∈ Ts, checkWF I T.wholes = true ∧ checkQ I T.wholes q = true) →
      possMembers I q budget Ts = .error o → ∃ k i, o = .exhausted k i
  | [], o, _, h => by cases h
  | T :: Ts, o, hc, h => by
    simp only [possMembers] at h
    split at h
    · cases hrest : possMembers I q budget Ts with
      | ok p' => rw [hrest] at h; cases h
      | error e =>
        rw [hrest] at h
        obtain rfl : e = o := by simpa [Except.map] using h
        exact possMembers_error I q budget Ts e (fun T' hT' => hc T' (List.mem_cons_of_mem _ hT')) hrest
    · rename_i o' hne
      cases h
      obtain ⟨hw, hq⟩ := hc T List.mem_cons_self
      rcases run_budget_cases I T.decider T.decides q hw hq budget with h1 | ⟨k, i, h1⟩
      · exact absurd h1 (hne _)
      · exact ⟨k, i, h1⟩

/-- The verdict of the joined possible answers, or the first outcome that is not a verdict. -/
def joinMembers (I : InputA) (q : Question) (budget : Option Nat) (Ts : List AtomTable) : Outcome :=
  match possMembers I q budget Ts with
  | .ok p => .verdict (Verdict.ofPoss p)
  | .error o => o

/-- An outcome passed on by joining is never a verdict. -/
theorem possMembers_error_ne_verdict (I : InputA) (q : Question) (budget : Option Nat) :
    ∀ (Ts : List AtomTable) (o : Outcome), possMembers I q budget Ts = .error o →
      ∀ v, o ≠ .verdict v
  | [], o, h => by cases h
  | T :: Ts, o, h => by
    simp only [possMembers] at h
    split at h
    · cases hrest : possMembers I q budget Ts with
      | ok p' => rw [hrest] at h; cases h
      | error e =>
        rw [hrest] at h
        obtain rfl : e = o := by simpa [Except.map] using h
        exact possMembers_error_ne_verdict I q budget Ts e hrest
    · rename_i hne
      cases h
      exact fun v e => hne v e

theorem joinMembers_sound {I : InputA} {q : Question} {budget : Option Nat} {Ts : List AtomTable}
    {v : Verdict} (h : joinMembers I q budget Ts = .verdict v) :
    ∃ p, v = Verdict.ofPoss p ∧ ∀ a, p.has a = true ↔ ∃ T ∈ Ts, PossibleAnsA T.toAtoms I q a := by
  unfold joinMembers at h
  split at h
  · rename_i p hp
    cases h
    exact ⟨p, rfl, possMembers_sound I q budget Ts p hp⟩
  · rename_i o ho
    exact absurd h (possMembers_error_ne_verdict I q budget Ts o ho v)

/-- Evaluation of an admitted family: one table as it is, a listed family member by member, an
interval through its relevant members when they are within the allowance. -/
def runAdmitted (I : InputA) (F : SupplierFamily) (q : Question) (budget : Option Nat)
    (allowance : Nat) : Option Outcome :=
  match F with
  | .fixed T => some (run I T.decider (.polar q) budget)
  | .listed _ Ts => some (joinMembers I q budget Ts)
  | .interval V =>
    if (V.relevantOpen I q).length ≤ allowance then some (joinMembers I q budget (V.members I q))
    else none

/-- **The reference evaluator over a declared family of suppliers.**  `none` means that an
interval has more relevant open entries than the allowance. -/
def runFamily (I : InputA) (F : SupplierFamily) (Q : Query) (budget : Option Nat)
    (allowance : Nat) : Option Outcome :=
  match Q with
  | .which _ _ => some (.unsupported (.unsupportedQuestion "which questions are outside the polar \
      core's supported fragment"))
  | .polar q =>
    if F.problems.isEmpty then
      if checkWF I F.wholes then
        if checkQ I F.wholes q then runAdmitted I F q budget allowance
        else some (.unsupported (.outOfScope "question out of scope: unbound variable, undeclared \
          description, undeclared whole, or law call out of range / wrong arity"))
      else some (.unsupported (.malformed "input not well formed for the declared wholes: \
        candidate table length, report description out of range, or a constraint / law body out \
        of scope"))
    else some (.unsupported (.malformed "supplier family not admitted: an entry outside the \
      declared wholes, a member declaring other wholes, or an entry known to hold but not possible"))

theorem problems_isEmpty_iff (F : SupplierFamily) : F.problems.isEmpty = true ↔ F.Admitted := by
  rw [List.isEmpty_iff, F.problems_eq_nil_iff]

theorem runAdmitted_sound {I : InputA} {F : SupplierFamily} (hF : F.Admitted) {q : Question}
    {budget : Option Nat} {allowance : Nat} {v : Verdict}
    (h : runAdmitted I F q budget allowance = some (.verdict v)) :
    v = semanticAnswerOver F.denote I q := by
  have join : ∀ Ts, F.members I q allowance = some Ts → joinMembers I q budget Ts = .verdict v →
      v = semanticAnswerOver F.denote I q := by
    intro Ts hTs hj
    obtain ⟨p, rfl, hp⟩ := joinMembers_sound hj
    unfold semanticAnswerOver
    apply ofPoss_eq_of_has
    intro a
    rw [possSemOver_has, hp a, SupplierFamily.members_spec hF hTs a]
  cases F with
  | fixed T =>
    simp only [runAdmitted, Option.some.injEq] at h
    rw [run_sound I T.decider T.decides q budget v h, SupplierFamily.denote,
      semanticAnswerOver_singleton]
  | listed w Ts =>
    simp only [runAdmitted, Option.some.injEq] at h
    exact join Ts rfl h
  | interval V =>
    simp only [runAdmitted] at h
    split at h
    · rename_i hle
      simp only [Option.some.injEq] at h
      exact join _ (by simp only [SupplierFamily.members, ite_eq_left hle]) h
    · cases h

/-- **Soundness**: every verdict returned, under any budget and allowance, is the semantic verdict
over the family's suppliers. -/
theorem runFamily_sound (I : InputA) (F : SupplierFamily) (q : Question) (budget : Option Nat)
    (allowance : Nat) (v : Verdict)
    (h : runFamily I F (.polar q) budget allowance = some (.verdict v)) :
    v = semanticAnswerOver F.denote I q := by
  simp only [runFamily] at h
  split at h
  · rename_i hadm
    split at h
    · split at h
      · exact runAdmitted_sound ((problems_isEmpty_iff F).1 hadm) h
      · cases h
    · cases h
  · cases h

theorem joinMembers_complete (I : InputA) (q : Question) (Ts : List AtomTable)
    (h : ∀ T ∈ Ts, checkWF I T.wholes = true ∧ checkQ I T.wholes q = true) :
    ∃ v, joinMembers I q none Ts = .verdict v := by
  obtain ⟨p, hp⟩ := possMembers_complete I q Ts h
  exact ⟨Verdict.ofPoss p, by simp only [joinMembers, hp]⟩

theorem joinMembers_cases (I : InputA) (q : Question) (budget : Option Nat) (Ts : List AtomTable)
    (h : ∀ T ∈ Ts, checkWF I T.wholes = true ∧ checkQ I T.wholes q = true) :
    (∃ v, joinMembers I q budget Ts = .verdict v) ∨ ∃ k i, joinMembers I q budget Ts = .exhausted k i := by
  unfold joinMembers
  split
  · exact Or.inl ⟨_, rfl⟩
  · rename_i o ho
    exact Or.inr (possMembers_error I q budget Ts o h ho)

/-- Within the allowance, an admitted family, a well-formed input and an in-scope question always
receive a verdict without a budget. -/
theorem runFamily_complete (I : InputA) (F : SupplierFamily) (q : Question) (allowance : Nat)
    (hF : F.Admitted) (hwf : checkWF I F.wholes = true) (hq : checkQ I F.wholes q = true)
    (hal : ∀ V, F = .interval V → (V.relevantOpen I q).length ≤ allowance) :
    ∃ v, runFamily I F (.polar q) none allowance = some (.verdict v) := by
  have hadm : F.problems.isEmpty = true := (problems_isEmpty_iff F).2 hF
  simp only [runFamily, hadm, hwf, hq, ite_true]
  cases F with
  | fixed T =>
    obtain ⟨v, hv⟩ := run_complete I T.decider q hwf hq
    exact ⟨v, by simp only [runAdmitted, hv]⟩
  | listed w Ts =>
    obtain ⟨v, hv⟩ := joinMembers_complete I q Ts (fun T hT => by
      rw [(hF T hT).1]; exact ⟨hwf, hq⟩)
    exact ⟨v, by simp only [runAdmitted, hv]⟩
  | interval V =>
    have hle := hal V rfl
    obtain ⟨v, hv⟩ := joinMembers_complete I q (V.members I q) (fun T hT => by
      rw [V.members_wholes I q T hT]; exact ⟨hwf, hq⟩)
    exact ⟨v, by simp only [runAdmitted, ite_eq_left hle, hv]⟩

/-- **The evaluator over a declared family of suppliers returns the semantic verdict over the
family** (no budget, within the allowance). -/
theorem runFamily_eq_semanticAnswerOver (I : InputA) (F : SupplierFamily) (q : Question)
    (allowance : Nat) (hF : F.Admitted) (hwf : checkWF I F.wholes = true)
    (hq : checkQ I F.wholes q = true)
    (hal : ∀ V, F = .interval V → (V.relevantOpen I q).length ≤ allowance) :
    runFamily I F (.polar q) none allowance = some (.verdict (semanticAnswerOver F.denote I q)) := by
  obtain ⟨v, hv⟩ := runFamily_complete I F q allowance hF hwf hq hal
  rw [hv, runFamily_sound I F q none allowance v hv]

/-- **How the evaluator ends** on an admitted family, a well-formed input and an in-scope question:
the semantic verdict, a stop at the state budget, or — for an interval only, and exactly when it
has more relevant open entries than the allowance — a stop at the allowance. -/
theorem runFamily_cases (I : InputA) (F : SupplierFamily) (q : Question) (budget : Option Nat)
    (allowance : Nat) (hF : F.Admitted) (hwf : checkWF I F.wholes = true)
    (hq : checkQ I F.wholes q = true) :
    runFamily I F (.polar q) budget allowance = some (.verdict (semanticAnswerOver F.denote I q)) ∨
      (∃ k i, runFamily I F (.polar q) budget allowance = some (.exhausted k i)) ∨
      (runFamily I F (.polar q) budget allowance = none ∧
        ∃ V, F = .interval V ∧ allowance < (V.relevantOpen I q).length) := by
  have hadm : F.problems.isEmpty = true := (problems_isEmpty_iff F).2 hF
  have key : ∀ o, runAdmitted I F q budget allowance = some o →
      (∃ v, o = .verdict v) ∨ ∃ k i, o = .exhausted k i := by
    intro o ho
    cases F with
    | fixed T =>
      simp only [runAdmitted, Option.some.injEq] at ho; subst ho
      rcases run_budget_cases I T.decider T.decides q hwf hq budget with h1 | ⟨k, i, h1⟩
      · exact Or.inl ⟨_, h1⟩
      · exact Or.inr ⟨k, i, h1⟩
    | listed w Ts =>
      simp only [runAdmitted, Option.some.injEq] at ho; subst ho
      rcases joinMembers_cases I q budget Ts (fun T hT => by
        rw [(hF T hT).1]; exact ⟨hwf, hq⟩) with ⟨v, h1⟩ | ⟨k, i, h1⟩
      · exact Or.inl ⟨v, h1⟩
      · exact Or.inr ⟨k, i, h1⟩
    | interval V =>
      simp only [runAdmitted] at ho
      split at ho
      · rename_i hle
        simp only [Option.some.injEq] at ho; subst ho
        rcases joinMembers_cases I q budget (V.members I q) (fun T hT => by
          rw [V.members_wholes I q T hT]; exact ⟨hwf, hq⟩) with ⟨v, h1⟩ | ⟨k, i, h1⟩
        · exact Or.inl ⟨v, h1⟩
        · exact Or.inr ⟨k, i, h1⟩
      · cases ho
  have hrun : runFamily I F (.polar q) budget allowance = runAdmitted I F q budget allowance := by
    simp only [runFamily, hadm, hwf, hq, ite_true]
  cases hr : runAdmitted I F q budget allowance with
  | some o =>
    rw [hrun, hr]
    rcases key o hr with ⟨v, rfl⟩ | ⟨k, i, rfl⟩
    · exact Or.inl (by rw [runAdmitted_sound hF hr])
    · exact Or.inr (Or.inl ⟨k, i, rfl⟩)
  | none =>
    rw [hrun, hr]
    refine Or.inr (Or.inr ⟨rfl, ?_⟩)
    cases F with
    | fixed T => simp [runAdmitted] at hr
    | listed w Ts => simp [runAdmitted] at hr
    | interval V =>
      simp only [runAdmitted] at hr
      split at hr
      · cases hr
      · rename_i hle; exact ⟨V, rfl, Nat.lt_of_not_le hle⟩

/-- An admission problem is refused as malformed, for every question, budget and allowance. -/
theorem runFamily_malformed (I : InputA) (F : SupplierFamily) (q : Question) (budget : Option Nat)
    (allowance : Nat) (hF : ¬ F.Admitted) :
    ∃ s, runFamily I F (.polar q) budget allowance = some (.unsupported (.malformed s)) := by
  have : F.problems.isEmpty = false := by
    cases e : F.problems.isEmpty
    · rfl
    · exact absurd ((problems_isEmpty_iff F).1 e) hF
  simp only [runFamily, this]; exact ⟨_, rfl⟩

/-- A question outside the declared vocabulary is refused as out of scope. -/
theorem runFamily_outOfScope (I : InputA) (F : SupplierFamily) (q : Question) (budget : Option Nat)
    (allowance : Nat) (hF : F.Admitted) (hwf : checkWF I F.wholes = true)
    (hq : checkQ I F.wholes q = false) :
    ∃ s, runFamily I F (.polar q) budget allowance = some (.unsupported (.outOfScope s)) := by
  have hadm : F.problems.isEmpty = true := (problems_isEmpty_iff F).2 hF
  simp only [runFamily, hadm, hwf, hq, ite_true]; exact ⟨_, rfl⟩

end Supplied
end Cascade
