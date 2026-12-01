import Cascade.Answer.Setting
import Cascade.Reference.VaryingEvaluator

/-!
# Cascade.Answer.Supplied — reference questions over declared suppliers of the structural relations

A question of this setting (`SuppliedAsk`) gives a reference input (`Cascade.Reference.InputA`),
a declared family of suppliers of the four structural relations
(`Cascade.Reference.SupplierFamily`: one atom table, a listed family of tables, or an interval of
known and possible entries) and a polar question.  The answer is correct when it is the semantic
verdict over the pairs (supplier of the family, admissible interpretation)
(`SuppliedCorrect`, `Cascade.Reference.semanticAnswerOver`).  The suppliers are declared: nothing
here computes the structural relations from another structure.

**Validation** (`validateSupplied`), in this order:
* a family that fails admission (`SupplierFamily.problems`) → `malformed`;
* an input that is not well formed for the declared wholes (`Supplied.checkWF`) → `malformed`;
* a question that calls a law the input does not supply, or with another arity
  (`Supplied.callsSupplied`) → `missingMeaning`;
* a question that mentions an undeclared description or whole, or an unbound variable
  (`Supplied.checkQ`) → `outOfScope`.

**The route** `supplied/evaluator` (`suppliedRoute budget openEntries`; the setting registers it with
the budget `some states` of its policy): its class is every question of the setting; it runs
`Cascade.Supplied.runFamily` with the state budget for each search and the allowance `openEntries` on
the relevant open entries of an interval.  Every answer is correct
(`supplied_agree`); after validation it declines only at one of these two allowances
(`supplied_declines_resource`), and without a state budget, within the allowance, it always answers
(`supplied_answers`).  The registered, budgeted route answers too, under large enough allowances: every
question has a state budget above which the budgeted procedure is the unbudgeted one
(`suppliedExec_budget_enough`, from `Cascade.Supplied.runFamily_budget_enough`) — the largest frontier
of its unbudgeted searches, which is not computed in advance — so every validated question is answered
with the semantic verdict under every policy allowing at least that budget and at least its relevant
open entries (`supplied_answers_above`, `supplied_askWith_above`), and an answer under one policy is
given under every larger one (`supplied_mono`).  *No admissible situation* is an answer: an empty
listed family, or an input no interpretation admits under any supplier.  A contradictory interval (an
entry known to hold but not possible) is refused at validation: it declares no meaning of the
structural relations, which is a defective supply, not an empty family of situations.

The setting is the value `Setting.supplied`: identifiers `SuppliedRoute`, resource policy
`SuppliedPolicy` (a state allowance per search and an allowance on relevant open entries, by default
100000 and 16, ordered by `SuppliedPolicy.le`).  Its account (`Setting.Account.supplied`) has two
classes: validation refusals, and every other question, covered by `supplied/evaluator`, which declines
there only at an allowance and answers above a large enough one (`suppliedEvaluator_above`).
-/

namespace Cascade

namespace Supplied
open Reference

/-- Every law a formula calls is supplied by the input, with the arity of the call. -/
def callsSupplied (I : InputA) : Fml → Bool
  | .not p => callsSupplied I p
  | .and p q => callsSupplied I p && callsSupplied I q
  | .or p q => callsSupplied I p && callsSupplied I q
  | .law i args => match I.laws[i]? with
    | some lw => args.length == lw.arity
    | none => false
  | .allQ κ p => callsSupplied I κ && callsSupplied I p
  | .someQ κ p => callsSupplied I κ && callsSupplied I p
  | _ => true

/-- The scope check includes the supply of every called law. -/
theorem callsSupplied_of_fmlOK (I : InputA) (w : Nat) :
    ∀ (dep : Nat) (φ : Fml), fmlOK I w I.laws.length dep φ = true → callsSupplied I φ = true
  | _, .tt, _ => rfl
  | _, .ff, _ => rfl
  | dep, .not p, h => callsSupplied_of_fmlOK I w dep p h
  | dep, .and p q, h => by
    simp only [fmlOK, Bool.and_eq_true] at h
    simp only [callsSupplied, Bool.and_eq_true]
    exact ⟨callsSupplied_of_fmlOK I w dep p h.1, callsSupplied_of_fmlOK I w dep q h.2⟩
  | dep, .or p q, h => by
    simp only [fmlOK, Bool.and_eq_true] at h
    simp only [callsSupplied, Bool.and_eq_true]
    exact ⟨callsSupplied_of_fmlOK I w dep p h.1, callsSupplied_of_fmlOK I w dep q h.2⟩
  | _, .denotes _, _ => rfl
  | _, .exists_ _, _ => rfl
  | _, .refIs _ _, _ => rfl
  | _, .coref _ _, _ => rfl
  | _, .attrIs _ _ _, _ => rfl
  | _, .constituent _ _, _ => rfl
  | _, .member _ _, _ => rfl
  | _, .inComponent _ _ _, _ => rfl
  | _, .reaches _ _ _, _ => rfl
  | dep, .law i args, h => by
    simp only [fmlOK, Bool.and_eq_true] at h
    exact h.2
  | dep, .allQ κ p, h => by
    simp only [fmlOK, Bool.and_eq_true] at h
    simp only [callsSupplied, Bool.and_eq_true]
    exact ⟨callsSupplied_of_fmlOK I w (dep + 1) κ h.1, callsSupplied_of_fmlOK I w (dep + 1) p h.2⟩
  | dep, .someQ κ p, h => by
    simp only [fmlOK, Bool.and_eq_true] at h
    simp only [callsSupplied, Bool.and_eq_true]
    exact ⟨callsSupplied_of_fmlOK I w (dep + 1) κ h.1, callsSupplied_of_fmlOK I w (dep + 1) p h.2⟩

end Supplied

/-! ## State budgets: sufficiency and monotonicity

A state budget stops the frontier program at the first variable step whose frontier holds more states
than the budget (`Cascade.Frontier.Problem.loop`).  The run without a budget always finishes; its
largest frontier is a budget above which the budgeted run is the unbudgeted run, step for step
(`Frontier.Problem.loop_some_of_none`), and a run that finishes under a budget finishes, with the same
result, under every larger one (`Frontier.Problem.loop_mono`).  These two facts are carried through
the reference evaluator over a decider and over a declared family of suppliers
(`Supplied.runFamily_budget_enough`, `Supplied.runFamily_mono`). -/

namespace Frontier.Problem
open G

variable (pb : Problem)

/-- The largest frontier recorded by an unbudgeted run never decreases. -/
theorem loop_none_mx_le (lastPos : GV → Nat) :
    ∀ (i : Nat) (pend : List (G × Nat)) (rest F : List GV) (S : List (List Nat)) (ops mx : Nat)
      {F' : List GV} {S' : List (List Nat)} {ops' mx' : Nat},
      pb.loop lastPos none i pend rest F S ops mx = .done F' S' ops' mx' → mx ≤ mx'
  | _, _, [], F, S, ops, mx, F', S', ops', mx', h => by
    simp only [loop, Result.done.injEq] at h
    exact Nat.le_of_eq h.2.2.2
  | i, pend, v :: rest, F, S, ops, mx, F', S', ops', mx', h => by
    simp only [loop] at h
    exact Nat.le_trans (Nat.le_max_left _ _) (loop_none_mx_le lastPos _ _ rest _ _ _ _ h)

/-- **A large enough state budget changes nothing**: an unbudgeted run whose largest frontier is at
most `b` is the run under the budget `b`. -/
theorem loop_some_of_none (lastPos : GV → Nat) (b : Nat) :
    ∀ (i : Nat) (pend : List (G × Nat)) (rest F : List GV) (S : List (List Nat)) (ops mx : Nat)
      {F' : List GV} {S' : List (List Nat)} {ops' mx' : Nat},
      pb.loop lastPos none i pend rest F S ops mx = .done F' S' ops' mx' → mx' ≤ b →
      pb.loop lastPos (some b) i pend rest F S ops mx = .done F' S' ops' mx'
  | _, _, [], F, S, ops, mx, F', S', ops', mx', h, _ => by simpa only [loop] using h
  | i, pend, v :: rest, F, S, ops, mx, F', S', ops', mx', h, hb => by
    simp only [loop] at h ⊢
    have hle := loop_none_mx_le pb lastPos _ _ rest _ _ _ _ h
    have hn : ¬ b < (pb.step (dueG i pend) ((dueNow i pend).length + 1) lastPos i v F S).2.1.length :=
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) hle) hb)
    rw [ite_eq_right hn]
    exact loop_some_of_none lastPos b _ _ rest _ _ _ _ h hb

/-- **Budget monotonicity**: a run that finishes under a budget finishes, with the same result, under
every larger budget. -/
theorem loop_mono (lastPos : GV → Nat) {b b' : Nat} (hbb : b ≤ b') :
    ∀ (i : Nat) (pend : List (G × Nat)) (rest F : List GV) (S : List (List Nat)) (ops mx : Nat)
      {F' : List GV} {S' : List (List Nat)} {ops' mx' : Nat},
      pb.loop lastPos (some b) i pend rest F S ops mx = .done F' S' ops' mx' →
      pb.loop lastPos (some b') i pend rest F S ops mx = .done F' S' ops' mx'
  | _, _, [], F, S, ops, mx, F', S', ops', mx', h => by simpa only [loop] using h
  | i, pend, v :: rest, F, S, ops, mx, F', S', ops', mx', h => by
    simp only [loop] at h ⊢
    split at h
    · cases h
    · rename_i hn
      rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_trans (Nat.not_lt.mp hn) hbb))]
      exact loop_mono lastPos hbb _ _ rest _ _ _ _ h

theorem run_some_of_none {pos lastPos : GV → Nat} {F : List GV} {S : List (List Nat)} {ops mx : Nat}
    (h : pb.run pos lastPos none = .done F S ops mx) {b : Nat} (hb : mx ≤ b) :
    pb.run pos lastPos (some b) = .done F S ops mx :=
  pb.loop_some_of_none lastPos b _ _ _ _ _ _ _ h hb

theorem run_mono {pos lastPos : GV → Nat} {b b' : Nat} (hbb : b ≤ b') {F : List GV}
    {S : List (List Nat)} {ops mx : Nat} (h : pb.run pos lastPos (some b) = .done F S ops mx) :
    pb.run pos lastPos (some b') = .done F S ops mx :=
  pb.loop_mono lastPos hbb _ _ _ _ _ _ _ h

end Frontier.Problem

namespace Supplied
open Reference

/-- Above the largest frontier of the unbudgeted run, a budgeted search ends as the unbudgeted one. -/
theorem finishRun_budget_enough (pb : Frontier.Problem) (pos lastPos : GV → Nat)
    (st : Nat → Nat → Reference.Stats) :
    ∃ B, ∀ b, B ≤ b → Reference.finishRun (some b) (pb.run pos lastPos (some b)) st =
      Reference.finishRun none (pb.run pos lastPos none) st := by
  obtain ⟨F, S, ops, mx, h⟩ := problem_run_none_done pb pos lastPos
  exact ⟨mx, fun b hb => by rw [pb.run_some_of_none h hb, h]; rfl⟩

theorem finishRun_mono (pb : Frontier.Problem) (pos lastPos : GV → Nat)
    (st : Nat → Nat → Reference.Stats) {b b' : Nat} (hbb : b ≤ b') {v : Verdict}
    (h : (Reference.finishRun (some b) (pb.run pos lastPos (some b)) st).1 = .verdict v) :
    (Reference.finishRun (some b') (pb.run pos lastPos (some b')) st).1 = .verdict v := by
  obtain ⟨F, S, ops, mx, hres, rfl⟩ := Reference.finishRun_fst_verdict h
  rw [pb.run_mono hbb hres]; rfl

theorem runPolar_budget_enough (I : InputA) (D : Decider) (q : Question) :
    ∃ B, ∀ b, B ≤ b → runPolar I D q (some b) = runPolar I D q none := by
  simp only [runPolar]
  split
  · exact finishRun_budget_enough _ _ _ _
  · exact finishRun_budget_enough _ _ _ _

theorem runPolar_mono (I : InputA) (D : Decider) (q : Question) {b b' : Nat} (hbb : b ≤ b')
    {v : Verdict} (h : (runPolar I D q (some b)).1 = .verdict v) :
    (runPolar I D q (some b')).1 = .verdict v := by
  simp only [runPolar] at h ⊢
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    exact finishRun_mono _ _ _ _ hbb h
  · rename_i hc
    rw [ite_eq_right hc]
    exact finishRun_mono _ _ _ _ hbb h

/-- **Budget sufficiency of the evaluator over a decider.** -/
theorem run_budget_enough (I : InputA) (D : Decider) (Q : Query) :
    ∃ B, ∀ b, B ≤ b → run I D Q (some b) = run I D Q none := by
  cases Q with
  | which κ p => exact ⟨0, fun _ _ => rfl⟩
  | polar q =>
    obtain ⟨B, hB⟩ := runPolar_budget_enough I D q
    refine ⟨B, fun b hb => ?_⟩
    simp only [run, runStats]
    split
    · split
      · rw [hB b hb]
      · rfl
    · rfl

/-- **Budget monotonicity of the evaluator over a decider.** -/
theorem run_mono (I : InputA) (D : Decider) (Q : Query) {b b' : Nat} (hbb : b ≤ b') {v : Verdict}
    (h : run I D Q (some b) = .verdict v) : run I D Q (some b') = .verdict v := by
  cases Q with
  | which κ p => exact h
  | polar q =>
    simp only [run, runStats] at h ⊢
    split at h
    · rename_i h1
      rw [ite_eq_left h1]
      split at h
      · rename_i h2
        rw [ite_eq_left h2]
        exact runPolar_mono I D q hbb h
      · rename_i h2
        rw [ite_eq_right h2]; exact h
    · rename_i h1
      rw [ite_eq_right h1]; exact h

theorem possMembers_budget_enough (I : InputA) (q : Question) :
    ∀ Ts : List AtomTable, ∃ B, ∀ b, B ≤ b → possMembers I q (some b) Ts = possMembers I q none Ts
  | [] => ⟨0, fun _ _ => rfl⟩
  | T :: Ts => by
    obtain ⟨B1, h1⟩ := run_budget_enough I T.decider (.polar q)
    obtain ⟨B2, h2⟩ := possMembers_budget_enough I q Ts
    refine ⟨max B1 B2, fun b hb => ?_⟩
    simp only [possMembers]
    rw [h1 b (Nat.le_trans (Nat.le_max_left _ _) hb), h2 b (Nat.le_trans (Nat.le_max_right _ _) hb)]

theorem possMembers_mono (I : InputA) (q : Question) {b b' : Nat} (hbb : b ≤ b') :
    ∀ (Ts : List AtomTable) (p : Poss), possMembers I q (some b) Ts = .ok p →
      possMembers I q (some b') Ts = .ok p
  | [], p, h => h
  | T :: Ts, p, h => by
    simp only [possMembers] at h ⊢
    split at h
    · rename_i v hv
      rw [run_mono I T.decider (.polar q) hbb hv]
      cases hrest : possMembers I q (some b) Ts with
      | error e => rw [hrest] at h; cases h
      | ok p' =>
        rw [hrest] at h
        simp only
        rw [possMembers_mono I q hbb Ts p' hrest]
        exact h
    · cases h

theorem joinMembers_budget_enough (I : InputA) (q : Question) (Ts : List AtomTable) :
    ∃ B, ∀ b, B ≤ b → joinMembers I q (some b) Ts = joinMembers I q none Ts := by
  obtain ⟨B, hB⟩ := possMembers_budget_enough I q Ts
  exact ⟨B, fun b hb => by simp only [joinMembers]; rw [hB b hb]⟩

theorem joinMembers_mono (I : InputA) (q : Question) (Ts : List AtomTable) {b b' : Nat}
    (hbb : b ≤ b') {v : Verdict} (h : joinMembers I q (some b) Ts = .verdict v) :
    joinMembers I q (some b') Ts = .verdict v := by
  unfold joinMembers at h ⊢
  split at h
  · rename_i p hp
    rw [possMembers_mono I q hbb Ts p hp]; exact h
  · rename_i o ho
    exact absurd h (possMembers_error_ne_verdict I q (some b) Ts o ho v)

theorem runAdmitted_budget_enough (I : InputA) (F : SupplierFamily) (q : Question) :
    ∃ B, ∀ b allowance, B ≤ b →
      runAdmitted I F q (some b) allowance = runAdmitted I F q none allowance := by
  cases F with
  | fixed T =>
    obtain ⟨B, hB⟩ := run_budget_enough I T.decider (.polar q)
    exact ⟨B, fun b k hb => by simp only [runAdmitted]; rw [hB b hb]⟩
  | listed w Ts =>
    obtain ⟨B, hB⟩ := joinMembers_budget_enough I q Ts
    exact ⟨B, fun b k hb => by simp only [runAdmitted]; rw [hB b hb]⟩
  | interval V =>
    obtain ⟨B, hB⟩ := joinMembers_budget_enough I q (V.members I q)
    exact ⟨B, fun b k hb => by simp only [runAdmitted]; rw [hB b hb]⟩

theorem runAdmitted_mono (I : InputA) (F : SupplierFamily) (q : Question) {b b' k k' : Nat}
    (hbb : b ≤ b') (hkk : k ≤ k') {v : Verdict}
    (h : runAdmitted I F q (some b) k = some (.verdict v)) :
    runAdmitted I F q (some b') k' = some (.verdict v) := by
  cases F with
  | fixed T =>
    simp only [runAdmitted, Option.some.injEq] at h ⊢
    exact run_mono I T.decider (.polar q) hbb h
  | listed w Ts =>
    simp only [runAdmitted, Option.some.injEq] at h ⊢
    exact joinMembers_mono I q Ts hbb h
  | interval V =>
    simp only [runAdmitted] at h ⊢
    split at h
    · rename_i hle
      rw [ite_eq_left (Nat.le_trans hle hkk)]
      simp only [Option.some.injEq] at h ⊢
      exact joinMembers_mono I q _ hbb h
    · cases h

/-- **Budget sufficiency of the evaluator over a declared family of suppliers.**  For every family and
question there is a state budget above which the budgeted evaluator is the unbudgeted one, under every
allowance on open entries. -/
theorem runFamily_budget_enough (I : InputA) (F : SupplierFamily) (Q : Query) :
    ∃ B, ∀ b allowance, B ≤ b →
      runFamily I F Q (some b) allowance = runFamily I F Q none allowance := by
  cases Q with
  | which κ p => exact ⟨0, fun _ _ _ => rfl⟩
  | polar q =>
    obtain ⟨B, hB⟩ := runAdmitted_budget_enough I F q
    exact ⟨B, fun b k hb => by simp only [runFamily]; rw [hB b k hb]⟩

/-- **Monotonicity of the evaluator over a declared family of suppliers**: a verdict returned under a
state budget and an allowance on open entries is returned under every larger budget and allowance. -/
theorem runFamily_mono (I : InputA) (F : SupplierFamily) (q : Question) {b b' k k' : Nat}
    (hbb : b ≤ b') (hkk : k ≤ k') {v : Verdict}
    (h : runFamily I F (.polar q) (some b) k = some (.verdict v)) :
    runFamily I F (.polar q) (some b') k' = some (.verdict v) := by
  simp only [runFamily] at h ⊢
  split at h
  · rename_i h1
    rw [ite_eq_left h1]
    split at h
    · rename_i h2
      rw [ite_eq_left h2]
      split at h
      · rename_i h3
        rw [ite_eq_left h3]
        exact runAdmitted_mono I F q hbb hkk h
      · cases h
    · cases h
  · cases h

end Supplied

namespace Answer
open Reference Supplied

/-- **A reference question over a declared family of suppliers.** -/
structure SuppliedAsk where
  input : InputA
  family : SupplierFamily
  q : Question

/-- Correct: the semantic verdict over the family's suppliers. -/
def SuppliedCorrect (a : SuppliedAsk) (v : Verdict) : Prop :=
  v = semanticAnswerOver a.family.denote a.input a.q

theorem suppliedCorrect_functional :
    ∀ a v w, SuppliedCorrect a v → SuppliedCorrect a w → v = w := by
  intro a v w h1 h2; rw [h1, h2]

/-- Every law the question calls is supplied. -/
def SuppliedAsk.callsOK (a : SuppliedAsk) : Bool :=
  callsSupplied a.input a.q.presup && callsSupplied a.input a.q.body

/-- **Validation of the setting.** -/
def validateSupplied (a : SuppliedAsk) : Option Decline :=
  if !a.family.problems.isEmpty then
    some (.malformed "supplier family not admitted: an entry outside the declared wholes, a \
      member declaring other wholes, or an entry known to hold but not possible")
  else if !checkWF a.input a.family.wholes then
    some (.malformed "input not well formed for the declared wholes: candidate table length, \
      report description out of range, or a constraint / law body out of scope")
  else if !a.callsOK then
    some (.missingMeaning "the question calls a law that is not supplied, or with another arity")
  else if !checkQ a.input a.family.wholes a.q then
    some (.outOfScope "the question mentions an undeclared description or whole, or an unbound \
      variable")
  else none

/-- Validation passes exactly on admitted families, well-formed inputs and in-scope questions. -/
theorem validateSupplied_eq_none_iff (a : SuppliedAsk) :
    validateSupplied a = none ↔
      a.family.Admitted ∧ checkWF a.input a.family.wholes = true ∧
        checkQ a.input a.family.wholes a.q = true := by
  unfold validateSupplied
  rw [← problems_isEmpty_iff]
  constructor
  · intro h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i h4
            simp only [Bool.not_eq_true', Bool.not_eq_false] at h1 h2 h4
            exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    have h3 : a.callsOK = true := by
      simp only [checkQ, Bool.and_eq_true] at h4
      simp only [SuppliedAsk.callsOK, Bool.and_eq_true]
      exact ⟨callsSupplied_of_fmlOK _ _ 0 _ h4.1, callsSupplied_of_fmlOK _ _ 0 _ h4.2⟩
    simp [h1, h2, h3, h4]

/-- A question that calls an unsupplied law, over an admitted family and a well-formed input, is
refused for a missing meaning. -/
theorem validateSupplied_missingMeaning (a : SuppliedAsk) (h1 : a.family.Admitted)
    (h2 : checkWF a.input a.family.wholes = true) (h3 : a.callsOK = false) :
    ∃ s, validateSupplied a = some (.missingMeaning s) := by
  have : a.family.problems.isEmpty = true := (problems_isEmpty_iff _).2 h1
  simp only [validateSupplied, this, h2, h3]; exact ⟨_, rfl⟩

/-- A family that fails admission is refused as malformed. -/
theorem validateSupplied_malformed (a : SuppliedAsk) (h : ¬ a.family.Admitted) :
    ∃ s, validateSupplied a = some (.malformed s) := by
  have : a.family.problems.isEmpty = false := by
    cases e : a.family.problems.isEmpty
    · rfl
    · exact absurd ((problems_isEmpty_iff _).1 e) h
  simp only [validateSupplied, this]; exact ⟨_, rfl⟩

/-- A question with supplied laws but an undeclared description or whole is refused as out of
scope. -/
theorem validateSupplied_outOfScope (a : SuppliedAsk) (h1 : a.family.Admitted)
    (h2 : checkWF a.input a.family.wholes = true) (h3 : a.callsOK = true)
    (h4 : checkQ a.input a.family.wholes a.q = false) :
    ∃ s, validateSupplied a = some (.outOfScope s) := by
  have : a.family.problems.isEmpty = true := (problems_isEmpty_iff _).2 h1
  simp only [validateSupplied, this, h2, h3, h4]; exact ⟨_, rfl⟩

/-! ## The route -/

/-- The route's procedure. -/
def suppliedExec (budget : Option Nat) (allowance : Nat) (a : SuppliedAsk) : RouteOut Verdict :=
  match runFamily a.input a.family (.polar a.q) budget allowance with
  | some (.verdict v) => .answer v
  | some (.exhausted k _) => .decline (.resource "frontier states" k)
  | some (.unsupported (.malformed s)) => .decline (.malformed s)
  | some (.unsupported (.outOfScope s)) => .decline (.outOfScope s)
  | some (.unsupported (.unsupportedQuestion s)) => .decline (.unsupported s)
  | none => .decline (.resource "relevant open entries" allowance)

theorem supplied_agree (budget : Option Nat) (allowance : Nat) (a : SuppliedAsk) (v : Verdict)
    (_ : True) (h : suppliedExec budget allowance a = .answer v) : SuppliedCorrect a v := by
  unfold suppliedExec at h
  cases hr : runFamily a.input a.family (.polar a.q) budget allowance with
  | none => rw [hr] at h; cases h
  | some o =>
    rw [hr] at h
    cases o with
    | verdict w =>
      simp only [RouteOut.answer.injEq] at h
      subst h
      exact runFamily_sound a.input a.family a.q budget allowance _ hr
    | exhausted k i => cases h
    | unsupported r => cases r <;> cases h

/-- The routes of the setting of supplied structural relations. -/
inductive SuppliedRoute where
  /-- the reference evaluator over the declared family of suppliers -/
  | evaluator
  deriving DecidableEq, Repr, Inhabited

/-- **The route** over declared suppliers, with a state budget for each search (`none`: unbudgeted)
and an allowance on the relevant open entries of an interval. -/
def suppliedRoute (budget : Option Nat) (openEntries : Nat) :
    Route SuppliedRoute SuppliedAsk Verdict SuppliedCorrect where
  id := .evaluator
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := suppliedExec budget openEntries
  agree := supplied_agree budget openEntries

/-- After validation, the route declines only at a resource allowance. -/
theorem supplied_declines_resource (budget : Option Nat) (allowance : Nat) (a : SuppliedAsk)
    (hv : validateSupplied a = none) {d : Decline} (hd : suppliedExec budget allowance a = .decline d) :
    d.isSupplyOrResource = true := by
  obtain ⟨h1, h2, h4⟩ := (validateSupplied_eq_none_iff a).1 hv
  unfold suppliedExec at hd
  rcases runFamily_cases a.input a.family a.q budget allowance h1 h2 h4 with h | ⟨k, i, h⟩ | ⟨h, -⟩
  · rw [h] at hd; cases hd
  · rw [h] at hd; cases hd; rfl
  · rw [h] at hd; cases hd; rfl

/-- After validation, without a state budget and within the allowance, the route answers. -/
theorem supplied_answers (allowance : Nat) (a : SuppliedAsk) (hv : validateSupplied a = none)
    (hal : ∀ V, a.family = .interval V → (V.relevantOpen a.input a.q).length ≤ allowance) :
    suppliedExec none allowance a = .answer (semanticAnswerOver a.family.denote a.input a.q) := by
  obtain ⟨h1, h2, h4⟩ := (validateSupplied_eq_none_iff a).1 hv
  unfold suppliedExec
  rw [runFamily_eq_semanticAnswerOver a.input a.family a.q allowance h1 h2 h4 hal]

/-- The relevant open entries of the question's interval of suppliers (none for one table or a listed
family). -/
def SuppliedAsk.openCount (a : SuppliedAsk) : Nat :=
  match a.family with
  | .interval V => (V.relevantOpen a.input a.q).length
  | _ => 0

theorem SuppliedAsk.openCount_le {a : SuppliedAsk} {k : Nat} (h : a.openCount ≤ k) :
    ∀ V, a.family = .interval V → (V.relevantOpen a.input a.q).length ≤ k := by
  intro V hV
  unfold SuppliedAsk.openCount at h
  rw [hV] at h
  exact h

/-- **Budget sufficiency of the route**: for every question there is a state budget above which the
procedure is the unbudgeted one, under every allowance on open entries. -/
theorem suppliedExec_budget_enough (a : SuppliedAsk) :
    ∃ B, ∀ b allowance, B ≤ b → suppliedExec (some b) allowance a = suppliedExec none allowance a := by
  obtain ⟨B, hB⟩ := runFamily_budget_enough a.input a.family (.polar a.q)
  exact ⟨B, fun b k hb => by unfold suppliedExec; rw [hB b k hb]⟩

/-- **The route answers above a large enough budget**: after validation there is a state budget such
that, under every state allowance at least that budget and every allowance on open entries at least the
relevant open entries of the question's interval, the route returns the semantic verdict. -/
theorem supplied_answers_above (a : SuppliedAsk) (hv : validateSupplied a = none) :
    ∃ B, ∀ b allowance, B ≤ b → a.openCount ≤ allowance →
      suppliedExec (some b) allowance a = .answer (semanticAnswerOver a.family.denote a.input a.q) := by
  obtain ⟨B, hB⟩ := suppliedExec_budget_enough a
  exact ⟨B, fun b k hb hk => by
    rw [hB b k hb]; exact supplied_answers k a hv (SuppliedAsk.openCount_le hk)⟩

/-- **Monotonicity of the route**: an answer given under a state allowance and an allowance on open
entries is given under every larger pair. -/
theorem supplied_mono {a : SuppliedAsk} {b b' k k' : Nat} (hbb : b ≤ b') (hkk : k ≤ k') {v : Verdict}
    (h : suppliedExec (some b) k a = .answer v) : suppliedExec (some b') k' a = .answer v := by
  unfold suppliedExec at h ⊢
  cases hr : runFamily a.input a.family (.polar a.q) (some b) k with
  | none => rw [hr] at h; cases h
  | some o =>
    rw [hr] at h
    cases o with
    | verdict w =>
      rw [runFamily_mono a.input a.family a.q hbb hkk hr]; exact h
    | exhausted _ _ => cases h
    | unsupported r => cases r <;> cases h

/-- **The dispatcher over this setting is sound**, for every registry of supplied routes. -/
theorem dispatch_supplied_sound {ι : Type} (rs : List (Route ι SuppliedAsk Verdict SuppliedCorrect))
    (a : SuppliedAsk) {v : Verdict} {n : ι} (h : dispatch validateSupplied rs a = .answered v n) :
    v = semanticAnswerOver a.family.denote a.input a.q :=
  dispatch_sound (C := SuppliedCorrect) h

/-! ## The setting -/

/-- The resource policy of the setting of supplied structural relations. -/
structure SuppliedPolicy where
  /-- the state allowance of each search -/
  states : Nat
  /-- the most relevant open entries of an interval whose member tables are enumerated -/
  openEntries : Nat
  deriving Repr, DecidableEq

/-- The default: 100000 states per search, at most 16 relevant open entries. -/
def SuppliedPolicy.default : SuppliedPolicy := ⟨100000, 16⟩

/-- `p'` allows at least what `p` allows: no fewer states per search and no fewer relevant open
entries. -/
def SuppliedPolicy.le (p p' : SuppliedPolicy) : Prop := p.states ≤ p'.states ∧ p.openEntries ≤ p'.openEntries

/-- What is documented of the route of the setting. -/
def SuppliedRoute.info : SuppliedRoute → RouteInfo
  | .evaluator =>
    { label := "supplied/evaluator"
      question := "polar reference question over a declared family of suppliers of the structural relations (one atom table, a listed family, or an interval of known and possible entries)"
      routeDecl := ``Cascade.Answer.suppliedRoute
      agreement := ``Cascade.Answer.supplied_agree
      classTest := "every validated question"
      procedure := "Cascade.Supplied.runFamily: one reference search per member table (state allowance each); for an interval, the member tables over its relevant open entries (open-entry allowance)"
      declines := "the state allowance of a search or the open-entry allowance only (supplied_declines_resource); never under a large enough state allowance and an open-entry allowance at least the relevant open entries (supplied_answers_above)" }

/-- The label of a route, as printed in replies and tables. -/
def SuppliedRoute.label (r : SuppliedRoute) : String := (SuppliedRoute.info r).label

/-- **The setting of supplied structural relations**: reference questions over a declared family of
suppliers. -/
@[reducible] def Setting.supplied : Setting where
  name := "supplied structural relations"
  Q := SuppliedAsk
  A := Verdict
  Correct := SuppliedCorrect
  Id := SuppliedRoute
  routes := [.evaluator]
  routes_complete := fun r => by cases r; decide
  info := SuppliedRoute.info
  Policy := SuppliedPolicy
  default := SuppliedPolicy.default
  validate := validateSupplied
  registry := fun p => [suppliedRoute (some p.states) p.openEntries]
  distinct := fun _ => ids_nodup_of_eq (l := [.evaluator]) rfl (by decide)

theorem supplied_functional : Setting.supplied.Functional := suppliedCorrect_functional

/-- **Every validated question of the setting is answered under every large enough policy**: there is
a policy such that every policy allowing at least as much answers it with the semantic verdict, by the
route `supplied/evaluator`. -/
theorem supplied_askWith_above (a : SuppliedAsk) (hv : validateSupplied a = none) :
    ∃ p₀ : SuppliedPolicy, ∀ p, p₀.le p →
      Setting.supplied.askWith p a = .answered (semanticAnswerOver a.family.denote a.input a.q) .evaluator := by
  obtain ⟨B, hB⟩ := supplied_answers_above a hv
  refine ⟨⟨B, a.openCount⟩, fun p hp => ?_⟩
  have he : suppliedExec (some p.states) p.openEntries a = _ := hB p.states p.openEntries hp.1 hp.2
  change dispatch validateSupplied [suppliedRoute (some p.states) p.openEntries] a = _
  simp only [dispatch, hv, tryRoutes, suppliedRoute, ite_true, he]

/-- The supplied route answers every validated question under every large enough policy, in the order
`SuppliedPolicy.le`. -/
def suppliedEvaluator_above :
    Setting.supplied.AnswersAbove (fun q => Setting.supplied.classifyValid (fun _ => ()) q = some ())
      .evaluator where
  le := SuppliedPolicy.le
  le_refl _ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  order := "states per search and relevant open entries, `SuppliedPolicy.le`"
  enough q hq := by
    have hv := (Setting.classifyValid_some hq).1
    obtain ⟨B, hB⟩ := supplied_answers_above q hv
    refine ⟨⟨B, q.openCount⟩, fun p hp => ⟨hv, suppliedRoute (some p.states) p.openEntries,
      List.mem_singleton_self _, rfl, rfl, fun d hd => ?_⟩⟩
    change suppliedExec _ _ q = _ at hd
    rw [hB p.states p.openEntries hp.1 hp.2] at hd
    cases hd

/-- **The account of the setting of supplied structural relations.** -/
def Setting.Account.supplied : Setting.supplied.Account where
  Class := Option Unit
  classes := [none, some ()]
  complete
    | none => by decide
    | some () => by decide
  classify := Setting.supplied.classifyValid fun _ => ()
  label
    | none => "supplied: refused by validation (family not admitted, input malformed, law missing, vocabulary out of scope)"
    | some () => "supplied structural relations"
  claim
    | none => .invalid fun _ h => Setting.classifyValid_none h
    | some () => .covers .evaluator (fun p q hq => by
      have hv := (Setting.classifyValid_some hq).1
      exact ⟨hv, suppliedRoute (some p.states) p.openEntries, List.mem_singleton_self _, rfl, rfl,
        fun d hd => supplied_declines_resource _ _ q hv hd⟩) (some suppliedEvaluator_above)

end Answer
end Cascade
