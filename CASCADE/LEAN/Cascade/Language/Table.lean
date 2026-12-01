import Cascade.Language.Polarity

/-!
# Cascade.Language.Table — finite tables, certified evaluation, and three exact procedures

A **table** presents an interpretation over natural-number elements by finite data: finite domain
lists, partial denotations, and finite lists of tuples.  Its extents are finite; its carrier is not
(elements outside the listed domains are carried but reached by no symbol), so a table is a finite
interpretation only on the elements its symbols reach.  Formulas are evaluated on a table by an executable
procedure proved equal to satisfaction (`Formula.eval_iff`), so a question's answer in one table is
computed (`Table.answer_eq`).

Families of tables are supplied in two ways, each with its own exact procedure:

* **listed families** (`Listed`): an explicit list of tables and a list of constraint sentences.
  The family is the set of listed tables satisfying every constraint; arbitrary correlations
  between tuples are expressible.  `Listed.verdict` evaluates the question on every admitted table
  and returns the semantic verdict over the family (`Listed.verdict_eq`).
* **interval supply** (`IntervalSpec`): one table of known tuples, a list of open tuples, and
  constraint sentences.  The family is every interpretation with the table's domains and
  denotations whose extents contain the known tuples, lie within known ∪ open, and satisfy the
  constraints.  Tuples outside known ∪ open are known not to hold: an upper bound is supplied, never
  assumed.
  - **Enumeration** (`IntervalSpec.enumVerdict`): every subset of the open tuples is one member;
    exact for every question and constraint list (`IntervalSpec.enumVerdict_eq`), at a cost of
    `2 ^ (number of open tuples)` table evaluations; it declines over a supplied allowance.
  - **Extremal evaluation** (`IntervalSpec.extremalVerdict`): without constraints, a question whose
    three answer conditions are polarity-consistent is decided by three evaluations at extreme
    tables, whatever the number of open tuples (`IntervalSpec.extremalVerdict_eq`, from
    `interval_verdict`); otherwise it declines.

A decline is never an answer: every `some v` returned is the semantic verdict of the declared family.
-/

namespace Cascade.Language

variable {σ : Signature}

/-- **A finite table**: finite domains, partial denotations and finite extents over `ℕ`. -/
structure Table (σ : Signature) where
  dom : σ.sort → List ℕ
  const : ℕ → Option ℕ
  holds : σ.rel → List (List ℕ)

/-- The interpretation a table denotes. -/
def Table.toInterp (T : Table σ) : Interp σ ℕ :=
  ⟨fun s => {e | e ∈ T.dom s}, T.const, fun r es => es ∈ T.holds r⟩

/-- **Evaluation of a formula on a table.** -/
def Formula.eval (T : Table σ) : Formula σ → Assign ℕ → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .not φ, ρ => !(φ.eval T ρ)
  | .and φ ψ, ρ => φ.eval T ρ && ψ.eval T ρ
  | .or φ ψ, ρ => φ.eval T ρ || ψ.eval T ρ
  | .rel r ts, ρ =>
    match Term.evalList T.toInterp ρ ts with
    | some es => (T.holds r).contains es
    | none => false
  | .eq t u, ρ =>
    match t.eval T.toInterp ρ, u.eval T.toInterp ρ with
    | some a, some b => a == b
    | _, _ => false
  | .ex x s φ, ρ => (T.dom s).any (fun e => φ.eval T (Function.update ρ x (some e)))
  | .all x s φ, ρ => (T.dom s).all (fun e => φ.eval T (Function.update ρ x (some e)))

/-- **Evaluation is satisfaction.** -/
theorem Formula.eval_iff (T : Table σ) : ∀ (φ : Formula σ) (ρ : Assign ℕ),
    φ.eval T ρ = true ↔ sat T.toInterp ρ φ
  | .tt, _ => by simp [Formula.eval, sat]
  | .ff, _ => by simp [Formula.eval, sat]
  | .not φ, ρ => by simp [Formula.eval, sat, ← Formula.eval_iff T φ ρ]
  | .and φ ψ, ρ => by simp [Formula.eval, sat, Formula.eval_iff T φ ρ, Formula.eval_iff T ψ ρ]
  | .or φ ψ, ρ => by simp [Formula.eval, sat, Formula.eval_iff T φ ρ, Formula.eval_iff T ψ ρ]
  | .rel r ts, ρ => by
    simp only [Formula.eval, sat]
    cases h : Term.evalList T.toInterp ρ ts with
    | none => simp
    | some es => simp [Table.toInterp]
  | .eq t u, ρ => by
    simp only [Formula.eval, sat]
    cases ht : t.eval T.toInterp ρ <;> cases hu : u.eval T.toInterp ρ <;> simp
    exact eq_comm
  | .ex x s φ, ρ => by
    show (List.any _ _) = true ↔ _
    rw [List.any_eq_true]
    exact exists_congr (fun e => and_congr Iff.rfl (Formula.eval_iff T φ _))
  | .all x s φ, ρ => by
    show (List.all _ _) = true ↔ _
    rw [List.all_eq_true]
    exact forall_congr' (fun e => imp_congr Iff.rfl (Formula.eval_iff T φ _))

/-- The answer of a question in a table, computed. -/
def Table.answer (T : Table σ) (q : Question σ) : Cascade.Ans :=
  if q.presup.eval T Assign.empty then (if q.body.eval T Assign.empty then .yes else .no)
  else .inapplicable

theorem Table.answer_eq (T : Table σ) (q : Question σ) : T.answer q = q.answer T.toInterp := by
  unfold Table.answer Question.answer
  have hp := Formula.eval_iff T q.presup Assign.empty
  have hb := Formula.eval_iff T q.body Assign.empty
  cases e1 : q.presup.eval T Assign.empty <;> cases e2 : q.body.eval T Assign.empty <;>
    simp only [e1, e2] at hp hb <;> simp_all

/-- Satisfaction of every constraint, computed. -/
def Table.admits (T : Table σ) (cs : List (Formula σ)) : Bool := cs.all (fun c => c.eval T Assign.empty)

theorem Table.admits_iff (T : Table σ) (cs : List (Formula σ)) :
    T.admits cs = true ↔ ∀ c ∈ cs, sat T.toInterp Assign.empty c := by
  simp [Table.admits, Formula.eval_iff]

/-! ## Possible answers from a list of tables -/

/-- The possible answers among the tables of a list that admit the constraints. -/
def possOf (ts : List (Table σ)) (cs : List (Formula σ)) (q : Question σ) : Cascade.Poss :=
  ⟨ts.any (fun T => T.admits cs && T.answer q == .yes),
   ts.any (fun T => T.admits cs && T.answer q == .no),
   ts.any (fun T => T.admits cs && T.answer q == .inapplicable)⟩

/-- The family a list of tables denotes under constraints. -/
def familyOf (ts : List (Table σ)) (cs : List (Formula σ)) : Set (Interp σ ℕ) :=
  {I | ∃ T ∈ ts, (∀ c ∈ cs, sat T.toInterp Assign.empty c) ∧ I = T.toInterp}

theorem possOf_has (ts : List (Table σ)) (cs : List (Formula σ)) (q : Question σ) (a : Cascade.Ans) :
    (possOf ts cs q).has a = true ↔ a ∈ q.field (familyOf ts cs) := by
  simp only [Question.field, Cascade.Answer.Field.mem_iff, familyOf]
  have key : (possOf ts cs q).has a = ts.any (fun T => T.admits cs && T.answer q == a) := by
    cases a <;> rfl
  rw [key, List.any_eq_true]
  constructor
  · rintro ⟨T, hT, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨T.toInterp, ⟨T, hT, (T.admits_iff cs).1 h.1, rfl⟩, by rw [← Table.answer_eq]; exact h.2⟩
  · rintro ⟨_, ⟨T, hT, hc, rfl⟩, ha⟩
    exact ⟨T, hT, by simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨(T.admits_iff cs).2 hc, by
      rw [Table.answer_eq]; exact ha⟩⟩

theorem verdict_familyOf (ts : List (Table σ)) (cs : List (Formula σ)) (q : Question σ) :
    q.verdict (familyOf ts cs) = Cascade.Verdict.ofPoss (possOf ts cs q) :=
  q.verdict_eq_ofPoss _ _ (possOf_has ts cs q)

/-! ## Listed families -/

/-- **A listed family of tables** with constraint sentences. -/
structure Listed (σ : Signature) where
  tables : List (Table σ)
  constraints : List (Formula σ)

/-- The family: the listed tables that satisfy every constraint. -/
def Listed.family (L : Listed σ) : Set (Interp σ ℕ) := familyOf L.tables L.constraints

/-- **The listed procedure.** -/
def Listed.verdict (L : Listed σ) (q : Question σ) : Cascade.Verdict :=
  Cascade.Verdict.ofPoss (possOf L.tables L.constraints q)

/-- **The listed procedure returns the semantic verdict of the listed family.** -/
theorem Listed.verdict_eq (L : Listed σ) (q : Question σ) : L.verdict q = q.verdict L.family :=
  (verdict_familyOf _ _ q).symm

/-! ## Interval supply -/

/-- All sublists of a list (each subset of positions once). -/
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (a :: ·)

theorem mem_subsets {α : Type} : ∀ {l S : List α}, S.Sublist l → S ∈ subsets l
  | [], S, h => by rw [List.sublist_nil.1 h]; simp [subsets]
  | a :: l, S, h => by
    cases h with
    | cons _ h => exact List.mem_append_left _ (mem_subsets h)
    | cons_cons _ h => exact List.mem_append_right _ (List.mem_map.2 ⟨_, mem_subsets h, rfl⟩)

theorem sublist_of_mem_subsets {α : Type} : ∀ {l S : List α}, S ∈ subsets l → S.Sublist l
  | [], S, h => by simp [subsets] at h; subst h; exact List.Sublist.slnil
  | a :: l, S, h => by
    rcases List.mem_append.1 h with h | h
    · exact (sublist_of_mem_subsets h).cons a
    · obtain ⟨S', hS', rfl⟩ := List.mem_map.1 h
      exact (sublist_of_mem_subsets hS').cons_cons a

theorem length_subsets {α : Type} : ∀ l : List α, (subsets l).length = 2 ^ l.length
  | [] => rfl
  | a :: l => by simp [subsets, length_subsets l, Nat.pow_succ]; omega

variable [DecidableEq σ.rel]

/-- **Interval supply**: a table of known tuples (with the domains and denotations), a list of open
tuples, and constraint sentences. -/
structure IntervalSpec (σ : Signature) where
  known : Table σ
  openTuples : List (σ.rel × List ℕ)
  constraints : List (Formula σ)

namespace IntervalSpec
variable (V : IntervalSpec σ)

/-- Tuples known to hold. -/
def lo (r : σ.rel) (es : List ℕ) : Prop := es ∈ V.known.holds r

/-- Tuples that may hold: known or open. -/
def up (r : σ.rel) (es : List ℕ) : Prop := es ∈ V.known.holds r ∨ (r, es) ∈ V.openTuples

/-- **The family** of interval supply. -/
def family : Set (Interp σ ℕ) :=
  {J | J ∈ interval V.known.toInterp V.lo V.up ∧ ∀ c ∈ V.constraints, sat J Assign.empty c}

/-- The table with the known tuples and the open tuples of `S`. -/
def withOpen (S : List (σ.rel × List ℕ)) : Table σ :=
  { V.known with holds := fun r => V.known.holds r ++ ((S.filter (fun p => p.1 == r)).map Prod.snd) }

theorem mem_withOpen_holds (S : List (σ.rel × List ℕ)) (r : σ.rel) (es : List ℕ) :
    es ∈ (V.withOpen S).holds r ↔ es ∈ V.known.holds r ∨ (r, es) ∈ S := by
  simp only [withOpen, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro (h | ⟨⟨r', es'⟩, ⟨h, rfl⟩, rfl⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨(r, es), ⟨h, rfl⟩, rfl⟩

/-- Every member of the interval is the interpretation of `withOpen S` for the open tuples `S`
that hold in it. -/
theorem interval_eq_withOpen {J : Interp σ ℕ} (hJ : J ∈ interval V.known.toInterp V.lo V.up) :
    ∃ S ∈ subsets V.openTuples, J = (V.withOpen S).toInterp := by
  classical
  refine ⟨V.openTuples.filter (fun p => decide (J.holds p.1 p.2)), mem_subsets (List.filter_sublist), ?_⟩
  obtain ⟨hd, hc, hlo, hup⟩ := hJ
  rcases J with ⟨d, c, h⟩
  simp only at hd hc
  subst hd hc
  simp only [Table.toInterp, Interp.mk.injEq]
  refine ⟨rfl, rfl, ?_⟩
  funext r es
  apply propext
  rw [mem_withOpen_holds]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · intro hh
    rcases hup r es hh with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, hh⟩
  · rintro (h1 | ⟨-, h1⟩)
    · exact hlo r es h1
    · exact h1

theorem withOpen_mem_interval {S : List (σ.rel × List ℕ)} (hS : S ∈ subsets V.openTuples) :
    (V.withOpen S).toInterp ∈ interval V.known.toInterp V.lo V.up := by
  refine ⟨rfl, rfl, fun r es h => ?_, fun r es h => ?_⟩
  · show es ∈ (V.withOpen S).holds r
    rw [mem_withOpen_holds]; exact Or.inl h
  · have : es ∈ (V.withOpen S).holds r := h
    rw [mem_withOpen_holds] at this
    rcases this with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ((sublist_of_mem_subsets hS).subset h1)

/-- The interval family is the family of the tables `withOpen S`, `S` ranging over the subsets of
the open tuples. -/
theorem family_eq : V.family = familyOf ((subsets V.openTuples).map V.withOpen) V.constraints := by
  ext J
  simp only [family, familyOf, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hJ, hc⟩
    obtain ⟨S, hS, rfl⟩ := V.interval_eq_withOpen hJ
    exact ⟨_, ⟨S, hS, rfl⟩, hc, rfl⟩
  · rintro ⟨_, ⟨S, hS, rfl⟩, hc, rfl⟩
    exact ⟨V.withOpen_mem_interval hS, hc⟩

/-- **The enumeration procedure**: over the allowance it declines (`none`). -/
def enumVerdict (allowance : ℕ) (q : Question σ) : Option Cascade.Verdict :=
  if V.openTuples.length ≤ allowance then
    some (Cascade.Verdict.ofPoss (possOf ((subsets V.openTuples).map V.withOpen) V.constraints q))
  else none

/-- **Enumeration returns the semantic verdict of the interval family.** -/
theorem enumVerdict_eq {allowance : ℕ} {q : Question σ} {v : Cascade.Verdict}
    (h : V.enumVerdict allowance q = some v) : v = q.verdict V.family := by
  unfold enumVerdict at h
  split at h
  · cases h; rw [family_eq, verdict_familyOf]
  · cases h

/-- Enumeration declines exactly over the allowance. -/
theorem enumVerdict_isSome_iff (allowance : ℕ) (q : Question σ) :
    (V.enumVerdict allowance q).isSome ↔ V.openTuples.length ≤ allowance := by
  unfold enumVerdict; split <;> simp_all

/-- The extreme table for an orientation `pol`: known and open tuples of symbols with
`pol = true`, known tuples only elsewhere. -/
def extremeTable (pol : σ.rel → Bool) : Table σ :=
  { V.known with holds := fun r => bif pol r then (V.withOpen V.openTuples).holds r else V.known.holds r }

theorem extremeTable_eq (pol : σ.rel → Bool) :
    (V.extremeTable pol).toInterp = extreme V.known.toInterp V.lo V.up pol := by
  simp only [Table.toInterp, extreme, extremeTable, Interp.mk.injEq, true_and]
  funext r es
  apply propext
  by_cases hp : pol r = true
  · simp only [hp, Bool.cond_true, ite_true]
    rw [V.mem_withOpen_holds]; rfl
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.cond_false, Bool.false_eq_true, ite_false]; rfl

omit [DecidableEq σ.rel] in
theorem lo_up : ∀ r es, V.lo r es → V.up r es := fun _ _ h => Or.inl h

/-- Whether a formula is polarity-consistent, computed. -/
def consistentB (φ : Formula σ) : Bool := (φ.occ true).all (fun r => !(φ.occ false).contains r)

theorem consistentB_iff (φ : Formula σ) : consistentB φ = true ↔ φ.PolarityConsistent := by
  simp [consistentB, Formula.PolarityConsistent]

/-- The class of the extremal procedure: no constraints, and each answer condition
polarity-consistent. -/
def extremalApplies (q : Question σ) : Bool :=
  V.constraints.isEmpty && consistentB q.yesCond && consistentB q.noCond && consistentB q.inapCond

/-- **The extremal procedure** (no constraints; three polarity-consistent answer conditions).
It declines (`none`) otherwise. -/
def extremalVerdict (q : Question σ) : Option Cascade.Verdict :=
  if V.extremalApplies q then
    some (Cascade.Verdict.ofPoss
      ⟨q.yesCond.eval (V.extremeTable q.yesCond.polOf) Assign.empty,
       q.noCond.eval (V.extremeTable q.noCond.polOf) Assign.empty,
       q.inapCond.eval (V.extremeTable q.inapCond.polOf) Assign.empty⟩)
  else none

/-- **The extremal procedure returns the semantic verdict of the interval family.** -/
theorem extremalVerdict_eq {q : Question σ} {v : Cascade.Verdict} (h : V.extremalVerdict q = some v) :
    v = q.verdict V.family := by
  unfold extremalVerdict at h
  split at h
  · rename_i hc
    simp only [extremalApplies, Bool.and_eq_true, List.isEmpty_iff] at hc
    obtain ⟨⟨⟨hnil, hy⟩, hn⟩, hi⟩ := hc
    cases h
    have hfam : V.family = interval V.known.toInterp V.lo V.up := by
      ext J; simp [family, hnil]
    rw [hfam, interval_verdict V.lo_up q (Formula.oriented_polOf ((consistentB_iff _).1 hy))
      (Formula.oriented_polOf ((consistentB_iff _).1 hn))
      (Formula.oriented_polOf ((consistentB_iff _).1 hi))]
    congr 1
    simp only [Cascade.Poss.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [← V.extremeTable_eq, ← Formula.eval_iff] <;> cases Formula.eval _ _ _ <;> simp
  · cases h

/-- In its class the extremal procedure always answers. -/
theorem extremalVerdict_isSome {q : Question σ} (h : V.extremalApplies q = true) :
    ∃ v, V.extremalVerdict q = some v := by
  unfold extremalVerdict; rw [if_pos h]; exact ⟨_, rfl⟩

end IntervalSpec

end Cascade.Language
