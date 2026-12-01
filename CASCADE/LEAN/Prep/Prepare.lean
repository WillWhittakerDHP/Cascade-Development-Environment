import Prep.Supply

/-!
# Prep.Prepare — preparing a question, and composing preparation with assessment

**Preparation** is the executable `prepare S I r`: from a catalogue `S` of supplied meanings, an
input `I` and a request `r` it returns either

* `ready q` — a concrete `Question` whose prerequisites for the evaluator have been
  *checked* (`I.checkWF`, `I.checkQ q`), or
* `blocked needs` — a non-empty list of precise unmet requirements (`PNeed`).

`prepare` never calls the evaluator and never inspects an answer; it does not change the input.

**Assessment** is the core evaluator `Cascade.Reference.run` (or the sound-and-complete
`Inquiry.localSolver`).

The theorems, in the order they compose:

| | statement | kind |
|---|---|---|
| `prepare_ready_iff` | `ready q` ⇔ the input validates, no slot or slot-argument need remains, `q` is the constructed question and it passes the evaluator's own scope check | characterization of the procedure |
| `prepare_fidelity_answer` / `prepare_fidelity` | if `ready q`, then for **every** slot interpretation `σ` extending the catalogue at `I`, `q` has the request's answer in every interpretation, hence the request's semantic answer | **preparation fidelity** (source request ↔ prepared question) |
| `Cascade.Reference.run_eq_semanticAnswer` | (core theorem) | evaluator correctness |
| `prepare_then_run` | `ready q` ⇒ `Reference.run I (.polar q) none = verdict (rSemanticAnswer σ I r)` | **composition**: the source request under the stated supply |
| `prepare_then_run_budget`, `prepare_then_local` | budgeted and local-slice forms | |
| `prepare_blocked_ne_nil`, `prepare_missing_meaning`, `prepare_blocked_or_ready` | blocked results are never empty; an unsupplied slot is reported as `meaning`; every result is `ready` or `blocked` | blocked side |
| `prepare_mono` | adding supplies never changes an already-prepared question | supplies compose |
| `prepare_alt_supplies` | two catalogues with the same meaning on this input give the same semantic answer (a congruence) | supplies with one meaning |
| `verdict_requires_prepared` | a verdict presupposes validation and scope (bookkeeping) | |

`ExtendsAt σ S I` quantifies over all completions of the catalogue (on the input at hand), so
the statements need no default meaning for unsupplied names: a `ready` result does not depend
on them.  `exists_extends` shows a completion always exists.
-/

namespace Prep
open Cascade Inquiry

/-- A catalogue of supplied meanings, keyed by slot name (first match wins). -/
abbrev Catalogue := List (Nat × Supply)

def lookup (S : Catalogue) (name : Nat) : Option Supply :=
  (S.find? (fun p => p.1 == name)).map Prod.snd

/-- `σ` interprets every *supplied* name by that supply's declarative meaning **on the input
`I`**.  Unsupplied names are unconstrained.  (Pointwise at `I`, so two supplies with different
data but the same meaning on this input are both extended by one `σ`.) -/
def ExtendsAt (σ : SlotInterp) (S : Catalogue) (I : Input) : Prop :=
  ∀ n s, lookup S n = some s → ∀ W args, σ n I W args ↔ s.Sem I W args

/-- The stronger, input-independent form: `σ n` *is* the supply's meaning. -/
def Extends (σ : SlotInterp) (S : Catalogue) : Prop :=
  ∀ n s, lookup S n = some s → σ n = s.Sem

theorem Extends.at {σ : SlotInterp} {S : Catalogue} (h : Extends σ S) (I : Input) :
    ExtendsAt σ S I := fun n s hs W args => by rw [h n s hs]

/-- Every catalogue has a completion (so the fidelity theorems are not vacuous). -/
theorem exists_extends (S : Catalogue) : ∃ σ, Extends σ S :=
  ⟨fun n => match lookup S n with
    | some s => s.Sem
    | none => fun _ _ _ => False, fun n s hs => by simp only [hs]⟩

/-- A precise unmet requirement of preparation. -/
inductive PNeed where
  /-- the input fails the evaluator's own well-formedness check. -/
  | inputMalformed
  /-- relation slot `name` (used with `arity` arguments) has **no supplied meaning**. -/
  | meaning (name arity : Nat)
  /-- slot `name` is used with `given` arguments but its supply is `expected`-ary. -/
  | arity (name got want : Nat)
  /-- the supply of `name` selects an edge `src → dst` the organization does not have: a
  participant or relation omitted from the organization, not a fact about the answer. -/
  | edgeNotInOrg (name src dst : Nat)
  /-- a gate in the supply of `name` mentions an undeclared description. -/
  | gateDesc (name d : Nat)
  /-- the descent rule of the link supplied for `name` does not admit the supplied edge
  `src → dst` (under `atomic`: one of its blobs is not atomic). -/
  | edgeNotAdmitted (name src dst : Nat)
  /-- the link supplied for `name` can relate nothing on this input: its step bound is 0 or its
  descent rule admits none of its edges.  (Its declared meaning is the empty relation,
  `Prep.not_linkSem_vacuous`; it is reported as a defective supply, not answered "no".) -/
  | vacuousLink (name : Nat)
  /-- an existing syntactic need of the constructed question (`Inquiry.questionNeeds`). -/
  | syn (n : Need)
  deriving Repr, DecidableEq, Inhabited

/-- Is `src → dst` one of the organization's blob edges? -/
def Org.hasEdge (O : Org) (src dst : Nat) : Bool :=
  O.H.edge.any (fun p => p.1.val == src && p.2.val == dst)

/-- Checkable problems of a supply relative to an input.  A link supply must *interpret edges
the organization has* (it selects and gates them; it does not introduce a parallel graph), and
its gates must speak about declared descriptions. -/
def Supply.problems (I : Input) (name : Nat) : Supply → List PNeed
  | .table _ => []
  | .link edges ℓ dm =>
    edges.flatMap (fun e =>
      (if Org.hasEdge I.org e.src e.dst then [] else [PNeed.edgeNotInOrg name e.src e.dst]) ++
        (if dm.edgeOK I.org e then [] else [PNeed.edgeNotAdmitted name e.src e.dst]) ++
        ((e.gate.descs.filter (fun d => !decide (d < I.nDesc))).map (PNeed.gateDesc name))) ++
      (if ℓ = 0 ∨ (dm.edgesOf I.org edges).isEmpty then [PNeed.vacuousLink name] else [])

/-- Needs of one slot occurrence. -/
def slotNeed (S : Catalogue) (I : Input) (name : Nat) (args : List Tm) : List PNeed :=
  match lookup S name with
  | none => [.meaning name args.length]
  | some s =>
    (if args.length = s.arity then [] else [PNeed.arity name args.length s.arity]) ++
      s.problems I name

/-- Needs of a request formula: one entry per unmet requirement of each slot occurrence. -/
def rNeeds (S : Catalogue) (I : Input) : RFml → List PNeed
  | .base _ => []
  | .slot n args => slotNeed S I n args
  | .not p => rNeeds S I p
  | .and p q => rNeeds S I p ++ rNeeds S I q
  | .or p q => rNeeds S I p ++ rNeeds S I q
  | .allQ κ p => rNeeds S I κ ++ rNeeds S I p
  | .someQ κ p => rNeeds S I κ ++ rNeeds S I p

/-- Scope needs of slot *arguments*, read off the request itself (before any construction):
an undeclared description or an unbound variable among a slot's arguments.  Without this check
a slot whose constructed formula happens not to mention its argument (an empty table, say) would
hide an ill-scoped request. -/
def argNeeds (I : Input) : Nat → RFml → List PNeed
  | _, .base _ => []
  | dep, .slot _ args => (args.flatMap (needsT I dep)).map PNeed.syn
  | dep, .not p => argNeeds I dep p
  | dep, .and p q => argNeeds I dep p ++ argNeeds I dep q
  | dep, .or p q => argNeeds I dep p ++ argNeeds I dep q
  | dep, .allQ κ p => argNeeds I (dep + 1) κ ++ argNeeds I (dep + 1) p
  | dep, .someQ κ p => argNeeds I (dep + 1) κ ++ argNeeds I (dep + 1) p

/-- All request-level needs: slot supplies, then slot-argument scope. -/
def allNeeds (S : Catalogue) (I : Input) (r : Request) : List PNeed :=
  (rNeeds S I r.presup ++ rNeeds S I r.body) ++ (argNeeds I 0 r.presup ++ argNeeds I 0 r.body)

/-- The compile function of a catalogue.  The `ff` branch is unreachable on a `ready` result
(an unsupplied slot is a `meaning` need). -/
def cOf (S : Catalogue) (I : Input) (n : Nat) (args : List Tm) : Fml :=
  match lookup S n with
  | some s => s.compile I args
  | none => .ff

/-- The question constructed from a request. -/
def elabQ (S : Catalogue) (I : Input) (r : Request) : Question :=
  ⟨elabR (cOf S I) r.presup, elabR (cOf S I) r.body⟩

/-- Result of preparation. -/
inductive Result where
  | ready (q : Question)
  | blocked (needs : List PNeed)
  deriving Repr, Inhabited

/-- **Prepare the question.**  Executable; calls no evaluator.  The last test is the
evaluator's *own* scope check on the constructed question (`Inquiry.questionNeeds` lists what
fails it, `questionNeeds_nil_iff`; duplicates are removed from the report). -/
def prepare (S : Catalogue) (I : Input) (r : Request) : Result :=
  if I.checkWF = true then
    if allNeeds S I r = [] then
      if I.checkQ (elabQ S I r) = true then .ready (elabQ S I r)
      else .blocked ((questionNeeds I (elabQ S I r)).dedup.map PNeed.syn)
    else .blocked (allNeeds S I r)
  else .blocked [.inputMalformed]

/-! ## Characterization of the procedure -/

/-- **`ready` characterized.** -/
theorem prepare_ready_iff (S : Catalogue) (I : Input) (r : Request) (q : Question) :
    prepare S I r = .ready q ↔
      I.checkWF = true ∧ rNeeds S I r.presup = [] ∧ rNeeds S I r.body = [] ∧
        allNeeds S I r = [] ∧ I.checkQ (elabQ S I r) = true ∧ q = elabQ S I r := by
  unfold prepare
  by_cases hwf : I.checkWF = true
  · rw [ite_eq_left hwf]
    by_cases hn : allNeeds S I r = []
    · rw [ite_eq_left hn]
      have hn' : rNeeds S I r.presup = [] ∧ rNeeds S I r.body = [] := by
        have := (List.append_eq_nil_iff.mp hn).1
        exact List.append_eq_nil_iff.mp this
      by_cases hq : I.checkQ (elabQ S I r) = true
      · rw [ite_eq_left hq]
        constructor
        · intro h
          have e : elabQ S I r = q := by injection h
          exact ⟨hwf, hn'.1, hn'.2, hn, hq, e.symm⟩
        · rintro ⟨_, _, _, _, _, e⟩; rw [e]
      · rw [ite_eq_right hq]
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, _, h, _⟩; exact absurd h hq
    · rw [ite_eq_right hn]
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, h, _⟩; exact absurd h hn
  · rw [ite_eq_right hwf]
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; exact absurd h hwf

/-- A `ready` question satisfies the evaluator's prerequisites. -/
theorem prepare_ready_checks {S : Catalogue} {I : Input} {r : Request} {q : Question}
    (h : prepare S I r = .ready q) : I.checkWF = true ∧ I.checkQ q = true := by
  obtain ⟨h1, _, _, _, h4, h5⟩ := (prepare_ready_iff S I r q).mp h
  exact ⟨h1, by rw [h5]; exact h4⟩

/-- A blocked result always names at least one need. -/
theorem prepare_blocked_ne_nil {S : Catalogue} {I : Input} {r : Request} {ns : List PNeed}
    (h : prepare S I r = .blocked ns) : ns ≠ [] := by
  unfold prepare at h
  by_cases hwf : I.checkWF = true
  · rw [ite_eq_left hwf] at h
    by_cases hn : allNeeds S I r = []
    · rw [ite_eq_left hn] at h
      by_cases hq : I.checkQ (elabQ S I r) = true
      · rw [ite_eq_left hq] at h; cases h
      · rw [ite_eq_right hq] at h
        have e : (questionNeeds I (elabQ S I r)).dedup.map PNeed.syn = ns := by injection h
        intro hm
        rw [hm] at e
        have e' : questionNeeds I (elabQ S I r) = [] := by simpa using e
        exact hq ((questionNeeds_nil_iff I _).mp e')
    · rw [ite_eq_right hn] at h
      have e : allNeeds S I r = ns := by injection h
      rw [← e]; exact hn
  · rw [ite_eq_right hwf] at h
    have e : [PNeed.inputMalformed] = ns := by injection h
    rw [← e]; simp

/-- Preparation always terminates in exactly one of the two results (it is a total function);
stated for the record: there is no third "silently answered" outcome. -/
theorem prepare_blocked_or_ready (S : Catalogue) (I : Input) (r : Request) :
    (∃ q, prepare S I r = .ready q) ∨ (∃ ns, prepare S I r = .blocked ns ∧ ns ≠ []) := by
  cases h : prepare S I r with
  | ready q => exact Or.inl ⟨q, rfl⟩
  | blocked ns => exact Or.inr ⟨ns, rfl, prepare_blocked_ne_nil h⟩

/-! ## Preparation fidelity -/

/-- With no slot need, elaboration is exact for every completion `σ` of the catalogue. -/
theorem elab_fidelity (S : Catalogue) (I : Input) (W : World) (L : List Law) (σ : SlotInterp)
    (hσ : ExtendsAt σ S I) (r : RFml) (hr : rNeeds S I r = []) (env : List Nat) :
    fsem I W L env (elabR (cOf S I) r) ↔ rsem σ I W L env r := by
  refine elabR_correct σ (cOf S I) I W L r ?_ env
  have key : ∀ (r : RFml), rNeeds S I r = [] → ∀ p ∈ r.slots, ∃ s, lookup S p.1 = some s := by
    intro r
    induction r with
    | base φ => intro _ p hp; simp [RFml.slots] at hp
    | slot n args =>
      intro h p hp
      simp only [RFml.slots, List.mem_singleton] at hp
      subst hp
      cases hl : lookup S n with
      | none => simp [rNeeds, slotNeed, hl] at h
      | some s => exact ⟨s, rfl⟩
    | not p ih => intro h; exact ih h
    | and p q ihp ihq =>
      intro h s hs
      simp only [rNeeds, List.append_eq_nil_iff] at h
      simp only [RFml.slots, List.mem_append] at hs
      rcases hs with hs | hs
      · exact ihp h.1 s hs
      · exact ihq h.2 s hs
    | or p q ihp ihq =>
      intro h s hs
      simp only [rNeeds, List.append_eq_nil_iff] at h
      simp only [RFml.slots, List.mem_append] at hs
      rcases hs with hs | hs
      · exact ihp h.1 s hs
      · exact ihq h.2 s hs
    | allQ κ p ihp ihq =>
      intro h s hs
      simp only [rNeeds, List.append_eq_nil_iff] at h
      simp only [RFml.slots, List.mem_append] at hs
      rcases hs with hs | hs
      · exact ihp h.1 s hs
      · exact ihq h.2 s hs
    | someQ κ p ihp ihq =>
      intro h s hs
      simp only [rNeeds, List.append_eq_nil_iff] at h
      simp only [RFml.slots, List.mem_append] at hs
      rcases hs with hs | hs
      · exact ihp h.1 s hs
      · exact ihq h.2 s hs
  intro p hp env'
  obtain ⟨s, hs⟩ := key r hr p hp
  have hc : cOf S I p.1 p.2 = s.compile I p.2 := by simp only [cOf, hs]
  rw [hc]
  exact (Supply.compile_correct I W L env' s p.2).trans (hσ p.1 s hs W _).symm

/-- **Preparation fidelity, per interpretation.**  The prepared question answers, in every
interpretation, exactly as the source request does under any completion of the supply. -/
theorem prepare_fidelity_answer {S : Catalogue} {I : Input} {r : Request} {q : Question}
    (h : prepare S I r = .ready q) (σ : SlotInterp) (hσ : ExtendsAt σ S I) (W : World) :
    answerOf I q W = rAnswerOf σ I r W := by
  obtain ⟨_, hp, hb, _, _, rfl⟩ := (prepare_ready_iff S I r q).mp h
  have e1 := elab_fidelity S I W I.laws σ hσ r.presup hp []
  have e2 := elab_fidelity S I W I.laws σ hσ r.body hb []
  unfold answerOf rAnswerOf elabQ
  by_cases a : rsem σ I W I.laws [] r.presup <;> by_cases b : rsem σ I W I.laws [] r.body <;>
    simp [a, b, e1, e2]

/-- **Preparation fidelity.**  The prepared question's declarative semantic answer is the
request's source-level semantic answer under the supplied interpretation. -/
theorem prepare_fidelity {S : Catalogue} {I : Input} {r : Request} {q : Question}
    (h : prepare S I r = .ready q) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    semanticAnswer I q = rSemanticAnswer σ I r := by
  have e : answerOf I q = rAnswerOf σ I r := funext (prepare_fidelity_answer h σ hσ)
  unfold semanticAnswer possSem rSemanticAnswer PossibleAns RPossible
  rw [e]

/-! ## Composition with the evaluator -/

/-- **Prepare, then assess.**  If preparation returns `ready q`, the public evaluator `Cascade.Reference.run`
on `q` returns the semantic answer of the *source request* under the supplied interpretation.
Composition of `prepare_fidelity` with `Cascade.Reference.run_eq_semanticAnswer`. -/
theorem prepare_then_run {S : Catalogue} {I : Input} {r : Request} {q : Question}
    (h : prepare S I r = .ready q) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    Reference.run I (.polar q) none = .verdict (rSemanticAnswer σ I r) := by
  obtain ⟨hwf, hq⟩ := prepare_ready_checks h
  rw [Reference.run_eq_semanticAnswer I q hwf hq, prepare_fidelity h σ hσ]

/-- Budgeted form: the request's semantic verdict, or `exhausted`; never a wrong verdict. -/
theorem prepare_then_run_budget {S : Catalogue} {I : Input} {r : Request} {q : Question}
    (h : prepare S I r = .ready q) (σ : SlotInterp) (hσ : ExtendsAt σ S I) (b : Option Nat) :
    Reference.run I (.polar q) b = .verdict (rSemanticAnswer σ I r) ∨
      ∃ k i, Reference.run I (.polar q) b = .exhausted k i := by
  obtain ⟨hwf, hq⟩ := prepare_ready_checks h
  rw [← prepare_fidelity h σ hσ]
  exact Reference.run_budget_cases I q hwf hq b

/-- The local-slice solver (guard + checked separation, else the full procedure) gives the same
result on a prepared question. -/
theorem prepare_then_local {S : Catalogue} {I : Input} {r : Request} {q : Question}
    (h : prepare S I r = .ready q) (σ : SlotInterp) (hσ : ExtendsAt σ S I) :
    localSolver I q none = .verdict (rSemanticAnswer σ I r) := by
  obtain ⟨hwf, hq⟩ := prepare_ready_checks h
  rw [localSolver_eq I q hwf hq, prepare_then_run h σ hσ]

/-- **Bookkeeping: a verdict presupposes validation.**  Whatever the budget, the evaluator
returns a verdict only for a validated input and an in-scope question.  This is the
contrapositive of the core theorems `Reference.run_malformed` / `Reference.run_outOfScope` and mentions neither
`prepare` nor supplies; it is stated because it is the *only* implication among "meaning
supplied / computed within budget / discriminable / resolved" that holds in general.  The
converse fails (a prepared question may be `underdetermined` or exhaust a budget). -/
theorem verdict_requires_prepared (I : Input) (q : Question) (b : Option Nat) (v : Verdict)
    (h : Reference.run I (.polar q) b = .verdict v) : I.checkWF = true ∧ I.checkQ q = true := by
  by_cases hwf : I.checkWF = true
  · by_cases hq : I.checkQ q = true
    · exact ⟨hwf, hq⟩
    · have hq' : I.checkQ q = false := by simpa using hq
      obtain ⟨r, hr⟩ := Reference.run_outOfScope I q b hq'
      rw [hr] at h; cases h
  · have hwf' : I.checkWF = false := by simpa using hwf
    obtain ⟨r, hr⟩ := Reference.run_malformed I q b hwf'
    rw [hr] at h; cases h

/-! ## The blocked side -/

theorem slots_needs_sub (S : Catalogue) (I : Input) :
    ∀ (r : RFml) (p : Nat × List Tm), p ∈ r.slots →
      ∀ x ∈ slotNeed S I p.1 p.2, x ∈ rNeeds S I r
  | .base _, p, hp => by simp [RFml.slots] at hp
  | .slot n args, p, hp => by
    simp only [RFml.slots, List.mem_singleton] at hp
    subst hp
    intro x hx; simpa [rNeeds] using hx
  | .not q, p, hp => by
    intro x hx; simpa [rNeeds] using slots_needs_sub S I q p hp x hx
  | .and q q', p, hp => by
    intro x hx
    simp only [RFml.slots, List.mem_append] at hp
    simp only [rNeeds, List.mem_append]
    rcases hp with hp | hp
    · exact Or.inl (slots_needs_sub S I q p hp x hx)
    · exact Or.inr (slots_needs_sub S I q' p hp x hx)
  | .or q q', p, hp => by
    intro x hx
    simp only [RFml.slots, List.mem_append] at hp
    simp only [rNeeds, List.mem_append]
    rcases hp with hp | hp
    · exact Or.inl (slots_needs_sub S I q p hp x hx)
    · exact Or.inr (slots_needs_sub S I q' p hp x hx)
  | .allQ q q', p, hp => by
    intro x hx
    simp only [RFml.slots, List.mem_append] at hp
    simp only [rNeeds, List.mem_append]
    rcases hp with hp | hp
    · exact Or.inl (slots_needs_sub S I q p hp x hx)
    · exact Or.inr (slots_needs_sub S I q' p hp x hx)
  | .someQ q q', p, hp => by
    intro x hx
    simp only [RFml.slots, List.mem_append] at hp
    simp only [rNeeds, List.mem_append]
    rcases hp with hp | hp
    · exact Or.inl (slots_needs_sub S I q p hp x hx)
    · exact Or.inr (slots_needs_sub S I q' p hp x hx)

/-- **A missing meaning is reported as such.**  If the input validates and the request uses a
slot whose name has no supply, preparation is blocked and the need list contains exactly that
missing meaning.  It is never `ready`, never `underdetermined`, never `false`. -/
theorem prepare_missing_meaning (S : Catalogue) (I : Input) (r : Request)
    (hwf : I.checkWF = true) {name : Nat} {args : List Tm} (hocc : (name, args) ∈ r.slots)
    (hmiss : lookup S name = none) :
    ∃ ns, prepare S I r = .blocked ns ∧ PNeed.meaning name args.length ∈ ns := by
  have hx : PNeed.meaning name args.length ∈ slotNeed S I name args := by
    simp [slotNeed, hmiss]
  have hin : PNeed.meaning name args.length ∈ allNeeds S I r := by
    simp only [Request.slots, List.mem_append] at hocc
    unfold allNeeds
    rw [List.mem_append, List.mem_append]
    rcases hocc with h | h
    · exact Or.inl (Or.inl (slots_needs_sub S I r.presup (name, args) h _ hx))
    · exact Or.inl (Or.inr (slots_needs_sub S I r.body (name, args) h _ hx))
  have hne : allNeeds S I r ≠ [] := fun h => by
    rw [h] at hin; cases hin
  unfold prepare
  rw [ite_eq_left hwf, ite_eq_right hne]
  exact ⟨_, rfl, hin⟩

/-- A malformed input is blocked as malformed whatever is supplied. -/
theorem prepare_malformed (S : Catalogue) (I : Input) (r : Request) (h : I.checkWF = false) :
    prepare S I r = .blocked [.inputMalformed] := by
  simp [prepare, h]

/-! ## Supplies compose; alternative supplies -/

/-- `S'` keeps every supply of `S`. -/
def Keeps (S S' : Catalogue) : Prop := ∀ n s, lookup S n = some s → lookup S' n = some s

theorem lookup_append_left (S T : Catalogue) {n : Nat} {s : Supply} (h : lookup S n = some s) :
    lookup (S ++ T) n = some s := by
  unfold lookup at h ⊢
  rw [List.find?_append]
  cases hf : S.find? (fun p => p.1 == n) with
  | none => simp [hf] at h
  | some p => simpa [hf] using h

/-- A second supply for an already supplied name changes **no** lookup at all. -/
theorem lookup_resupply (S : Catalogue) (n : Nat) (s s' : Supply) (h : lookup S n = some s')
    (m : Nat) : lookup (S ++ [(n, s)]) m = lookup S m := by
  unfold lookup at h ⊢
  rw [List.find?_append]
  cases hf : S.find? (fun p => p.1 == m) with
  | some p => simp
  | none =>
    by_cases hm : n = m
    · subst hm; simp [hf] at h
    · simp [hm]

/-- Appending supplies preserves every lookup of `S` (first match wins: the vocabulary of `S`
embeds). -/
theorem keeps_append (S T : Catalogue) : Keeps S (S ++ T) := fun _ _ h => lookup_append_left S T h

theorem rNeeds_elab_keeps {S S' : Catalogue} (hk : Keeps S S') (I : Input) :
    ∀ r : RFml, rNeeds S I r = [] →
      rNeeds S' I r = [] ∧ elabR (cOf S' I) r = elabR (cOf S I) r
  | .base _, _ => ⟨rfl, rfl⟩
  | .slot n args, h => by
    cases hl : lookup S n with
    | none => simp [rNeeds, slotNeed, hl] at h
    | some s =>
      have hl' := hk n s hl
      have h' : (if args.length = s.arity then [] else [PNeed.arity n args.length s.arity]) ++
          s.problems I n = [] := by simpa [rNeeds, slotNeed, hl] using h
      exact ⟨by simp only [rNeeds, slotNeed, hl']; exact h', by simp only [elabR, cOf, hl, hl']⟩
  | .not p, h => by
    obtain ⟨h1, h2⟩ := rNeeds_elab_keeps hk I p h
    exact ⟨h1, by simp only [elabR, h2]⟩
  | .and p q, h => by
    simp only [rNeeds, List.append_eq_nil_iff] at h
    obtain ⟨a1, a2⟩ := rNeeds_elab_keeps hk I p h.1
    obtain ⟨b1, b2⟩ := rNeeds_elab_keeps hk I q h.2
    exact ⟨by simp only [rNeeds, a1, b1, List.append_nil], by simp only [elabR, a2, b2]⟩
  | .or p q, h => by
    simp only [rNeeds, List.append_eq_nil_iff] at h
    obtain ⟨a1, a2⟩ := rNeeds_elab_keeps hk I p h.1
    obtain ⟨b1, b2⟩ := rNeeds_elab_keeps hk I q h.2
    exact ⟨by simp only [rNeeds, a1, b1, List.append_nil], by simp only [elabR, a2, b2]⟩
  | .allQ p q, h => by
    simp only [rNeeds, List.append_eq_nil_iff] at h
    obtain ⟨a1, a2⟩ := rNeeds_elab_keeps hk I p h.1
    obtain ⟨b1, b2⟩ := rNeeds_elab_keeps hk I q h.2
    exact ⟨by simp only [rNeeds, a1, b1, List.append_nil], by simp only [elabR, a2, b2]⟩
  | .someQ p q, h => by
    simp only [rNeeds, List.append_eq_nil_iff] at h
    obtain ⟨a1, a2⟩ := rNeeds_elab_keeps hk I p h.1
    obtain ⟨b1, b2⟩ := rNeeds_elab_keeps hk I q h.2
    exact ⟨by simp only [rNeeds, a1, b1, List.append_nil], by simp only [elabR, a2, b2]⟩

/-- **Supplying more never disturbs a prepared question.**  If `S` already prepares the request
and `S'` keeps the supplies of `S`, then `S'` prepares it to the *same* question. -/
theorem prepare_mono {S S' : Catalogue} (hk : Keeps S S') {I : Input} {r : Request}
    {q : Question} (h : prepare S I r = .ready q) : prepare S' I r = .ready q := by
  obtain ⟨hwf, hp, hb, hall, hq, rfl⟩ := (prepare_ready_iff S I r _).mp h
  obtain ⟨p1, p2⟩ := rNeeds_elab_keeps hk I r.presup hp
  obtain ⟨b1, b2⟩ := rNeeds_elab_keeps hk I r.body hb
  have e : elabQ S' I r = elabQ S I r := by simp only [elabQ, p2, b2]
  have hall' : allNeeds S' I r = [] := by
    unfold allNeeds at hall ⊢
    have h2 := (List.append_eq_nil_iff.mp hall).2
    rw [p1, b1, h2]; rfl
  exact (prepare_ready_iff S' I r _).mpr ⟨hwf, p1, b1, hall', by rw [e]; exact hq, e.symm⟩

/-- **Supplies with the same meaning on this input give the same answer.**  If one
interpretation `σ` is extended (at `I`) by two catalogues — whose data, and whose constructed
questions, may differ — the two prepared questions have the same semantic answer.  This is a
congruence: it says nothing about supplies whose meanings differ, and claims no minimality or
necessity of either supply. -/
theorem prepare_alt_supplies {S₁ S₂ : Catalogue} {I : Input} {r : Request} {q₁ q₂ : Question}
    (h₁ : prepare S₁ I r = .ready q₁) (h₂ : prepare S₂ I r = .ready q₂)
    (σ : SlotInterp) (e₁ : ExtendsAt σ S₁ I) (e₂ : ExtendsAt σ S₂ I) :
    semanticAnswer I q₁ = semanticAnswer I q₂ := by
  rw [prepare_fidelity h₁ σ e₁, prepare_fidelity h₂ σ e₂]

/-- A request without slots prepares to itself under any catalogue (ordinary questions embed). -/
theorem prepare_base (S : Catalogue) (I : Input) (q : Question) (hwf : I.checkWF = true)
    (hq : I.checkQ q = true) : prepare S I ⟨.base q.presup, .base q.body⟩ = .ready q := by
  refine (prepare_ready_iff S I _ q).mpr ⟨hwf, rfl, rfl, rfl, ?_, rfl⟩
  exact hq

end Prep
