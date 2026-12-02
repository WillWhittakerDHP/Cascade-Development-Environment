import Form.Ops

/-!
# Form.Types — requirement assessment and explanation viability, without encoding inability as
falsity

No domain standard is asserted here: requirements are *supplied* data.
The classification layer (type hypotheses, roles, classification evidence, and the four
explanations of a discrepancy) is `Form.Typed`, built on this module.

## Requirement assessment (`assessReq`)

A requirement is a bounded route question over declared referents (a list of acceptable targets
expresses a disjunction).  Its assessment keeps apart:

| outcome | meaning |
|---|---|
| `satisfied` / `mismatch` | every completion answers yes / no, and there is one (`assess_satisfied`, `assess_mismatch_represented`: a nonconforming instance stays represented) |
| `unresolved` | completions answer both ways (`assess_unresolved`) |
| `inconsistent` | the observations admit no completion (`assess_inconsistent`) |
| `inapplicable` | the requirement names a referent that is not declared in this candidate |
| `malformed` | the declarations are not well formed (nothing is assessed) |
| `unassessed why` | **inability to evaluate**, not inapplicability: an endpoint's existence is unsettled, or an alternative is outside the supported class |
| `refused` | the node budget or splitting fuel was exhausted (a resource refusal) |

## Viability of an explanation (`Viab`)

`viable` needs a **witness** (a completion), `excluded` needs a proof that no completion
qualifies, and anything not decided here is `unassessed` — never `excluded`.  An inconsistent
observation family is `emptyFamily`, never a viable alternative.  The evidence-policy outcomes
`established` and `ruledOut` are produced only by the classification layer (`Form.Typed`) and are
never read as structural statements.

* `viabJoint P reqs` — can all positive route requirements hold **jointly**?  Exact, with the top
  completion as the joint witness (`viabJoint_viable`, `viabJoint_excluded`): every completion maps
  into the top, so if any completion satisfies all requirements the top does.  An empty
  requirement list is viable only when the family is nonempty.
* `viabNo P r fuel budget` — can requirement `r` fail?  Decided through the budgeted exact
  alternatives (`viabNo_viable`, `viabNo_excluded`); a refusal or an unsupported alternative is
  `unassessed`.
-/

namespace Form

/-- A requirement of a supplied structural family, as a route question over declared referents.
A list of acceptable targets expresses a disjunction (e.g. a generic family whose subtypes
attach differently). -/
structure Req where
  label : String
  src : List Nat
  dst : List Nat
  bound : Nat
  deriving Repr, DecidableEq

inductive Assess where
  | satisfied
  | mismatch
  | unresolved
  | inconsistent
  | inapplicable (why : String)
  | malformed
  | unassessed (why : String)
  | refused
  deriving Repr, DecidableEq

/-- **The basis of an outcome of the classification evidence policy** (`Form.Typed`,
`clsPolicy`).  The policy is a specified decision table over supplied classification
facts and the evaluated status of a type's necessary criteria; it is not a completion-level
type-membership predicate (none exists in this development). -/
inductive ClsBasis where
  /-- supplied classification facts, read as conclusive by the policy (a negative fact for the
  type, or a positive fact for a type the interpretation declares incompatible); no reliability
  model and no weighing of testimony -/
  | facts
  /-- a necessary classification criterion of the type, under the supplied interpretation, is an
  established mismatch: it fails in every completion of the view -/
  | failedCriterion
  deriving Repr, DecidableEq

/-- Viability of an explanation.

Two kinds of outcome are distinguished.  `viable`, `excluded` and
`emptyFamily` are **structural**: statements about the admissible completions (a witness, a proof
that none qualifies, an empty family).  `established basis` and `ruledOut why` are **evidence-policy**
outcomes: they rest on supplied classification evidence read under the stated policy, and claim no
structural possibility or impossibility.  `unassessed` and `inapplicable` are not verdicts. -/
inductive Viab where
  /-- established **under the classification evidence policy**, on the recorded basis (supplied
  facts, or a necessary criterion failing in every completion); not a completion-level type fact -/
  | established (basis : ClsBasis)
  /-- witnessed by an admissible completion -/
  | viable
  /-- structural: no admissible completion qualifies (and there is one) -/
  | excluded
  /-- not decided here (resource refusal, unsupported alternative, missing evidence) -/
  | unassessed (why : String)
  /-- the observations admit no completion -/
  | emptyFamily
  /-- the explanation does not apply (e.g. conformance to a type the evidence refutes) -/
  | inapplicable (why : String)
  /-- rejected **under the classification evidence policy** (supplied evidence, alone or together
  with structural exclusions), not by the structure of the completions; the reason says which -/
  | ruledOut (why : String)
  deriving Repr, DecidableEq

/-- Whether a viability status is an evidence-policy rejection. -/
def Viab.isRuledOut : Viab → Bool
  | .ruledOut _ => true
  | _ => false

namespace Pres

/-- Every endpoint is a declared referent. -/
def declaredAll (P : Pres) (xs : List Nat) : Bool := xs.all (fun x => decide (x ∈ P.refs))

/-- Every endpoint is a declared referent whose existence is settled. -/
def settledAll (P : Pres) (xs : List Nat) : Bool := xs.all (fun x => !decide (x ∈ P.unsettled))

/-- **Assess one requirement**, keeping inapplicability, inability and refusal apart. -/
def assessReq (P : Pres) (fuel budget : Nat) (r : Req) : Assess :=
  if !P.wellDeclared then .malformed
  else if !P.declaredAll (r.src ++ r.dst) then
    .inapplicable "the requirement names a referent not declared in this candidate"
  else if !P.settledAll (r.src ++ r.dst) then
    .unassessed "the existence of an endpoint is unsettled: supply existence evidence (establish / normalize)"
  else match P.askAlts fuel budget r.src r.dst r.bound with
    | .determined true => .satisfied
    | .determined false => .mismatch
    | .underdetermined => .unresolved
    | .noAdmissible => .inconsistent
    | .unsupported why => .unassessed why
    | .refused _ => .refused

theorem assess_askAlts {P : Pres} {fuel budget : Nat} {r : Req} {a : Assess}
    (h : P.assessReq fuel budget r = a)
    (ha : a = .satisfied ∨ a = .mismatch ∨ a = .unresolved ∨ a = .inconsistent) :
    P.wellDeclared = true ∧ P.askAlts fuel budget r.src r.dst r.bound =
      (match a with
        | .satisfied => .determined true
        | .mismatch => .determined false
        | .unresolved => .underdetermined
        | _ => .noAdmissible) := by
  unfold assessReq at h
  split at h
  · rcases ha with rfl | rfl | rfl | rfl <;> cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  split at h
  · rcases ha with rfl | rfl | rfl | rfl <;> cases h
  split at h
  · rcases ha with rfl | rfl | rfl | rfl <;> cases h
  refine ⟨hw, ?_⟩
  split at h <;> subst h <;> rename_i heq <;>
    first | exact heq | (rcases ha with h' | h' | h' | h' <;> cases h')

theorem assess_satisfied {P : Pres} {fuel budget : Nat} {r : Req}
    (h : P.assessReq fuel budget r = .satisfied) :
    (∃ G, P.Completes G) ∧ ∀ G, P.Completes G → P.Ans G r.src r.dst r.bound := by
  obtain ⟨hw, ho⟩ := assess_askAlts h (Or.inl rfl)
  obtain ⟨hne, hall⟩ := askAlts_determined ho
  exact ⟨hne, fun G hG => (hall G hG).2 rfl⟩

/-- **A nonconforming instance stays represented**: a mismatch is a nonempty family all of whose
completions violate the requirement. -/
theorem assess_mismatch_represented {P : Pres} {fuel budget : Nat} {r : Req}
    (h : P.assessReq fuel budget r = .mismatch) :
    (∃ G, P.Completes G) ∧ ∀ G, P.Completes G → ¬ P.Ans G r.src r.dst r.bound := by
  obtain ⟨hw, ho⟩ := assess_askAlts h (Or.inr (Or.inl rfl))
  obtain ⟨hne, hall⟩ := askAlts_determined ho
  exact ⟨hne, fun G hG ha => by simpa using (hall G hG).1 ha⟩

theorem assess_unresolved {P : Pres} {fuel budget : Nat} {r : Req}
    (h : P.assessReq fuel budget r = .unresolved) :
    (∃ G, P.Completes G ∧ P.Ans G r.src r.dst r.bound) ∧
      (∃ G, P.Completes G ∧ ¬ P.Ans G r.src r.dst r.bound) := by
  obtain ⟨hw, ho⟩ := assess_askAlts h (Or.inr (Or.inr (Or.inl rfl)))
  exact askAlts_underdetermined ho

theorem assess_inconsistent {P : Pres} {fuel budget : Nat} {r : Req}
    (h : P.assessReq fuel budget r = .inconsistent) : ¬ ∃ G, P.Completes G := by
  obtain ⟨hw, ho⟩ := assess_askAlts h (Or.inr (Or.inr (Or.inr rfl)))
  exact askAlts_noAdmissible ho

/-! ## Joint possibility of positive requirements -/

/-- All requirements hold in the top completion. -/
def topAll (P : Pres) (reqs : List Req) : Bool :=
  reqs.all (fun r => routeB P.topE (P.topSet r.src) (P.topSet r.dst) r.bound)

/-- **Can all positive route requirements hold jointly?**  Exact, with the top as the joint
witness. -/
def viabJoint (P : Pres) (reqs : List Req) : Viab :=
  if !P.wellDeclared then .unassessed "malformed declarations"
  else if !P.declaredAll (reqs.flatMap (fun r => r.src ++ r.dst)) then
    .inapplicable "a requirement names a referent not declared in this candidate"
  else if !(P.presOK && P.knownOK) then .emptyFamily
  else if P.topAll reqs then .viable
  else .excluded

theorem topAll_iff (P : Pres) (reqs : List Req) :
    P.topAll reqs = true ↔ ∀ r ∈ reqs, P.Ans P.top r.src r.dst r.bound := by
  simp only [topAll, List.all_eq_true]
  exact forall₂_congr fun r _ => (P.ans_top_iff r.src r.dst r.bound).symm

theorem viabJoint_viable {P : Pres} {reqs : List Req} (h : P.viabJoint reqs = .viable) :
    ∃ G, P.Completes G ∧ ∀ r ∈ reqs, P.Ans G r.src r.dst r.bound := by
  unfold viabJoint at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hc
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hc
  split at h
  · rename_i ht
    exact ⟨_, P.top_completes hc.1 hc.2, (P.topAll_iff reqs).1 ht⟩
  · cases h

theorem viabJoint_excluded {P : Pres} {reqs : List Req} (h : P.viabJoint reqs = .excluded) :
    (∃ G, P.Completes G) ∧ ¬ ∃ G, P.Completes G ∧ ∀ r ∈ reqs, P.Ans G r.src r.dst r.bound := by
  unfold viabJoint at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hc
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hc
  split at h
  · cases h
  · rename_i ht
    refine ⟨⟨_, P.top_completes hc.1 hc.2⟩, fun ⟨G, hG, hall⟩ => ht ?_⟩
    exact (P.topAll_iff reqs).2 (fun r hr => P.ans_top hG (hall r hr))

theorem viabJoint_empty {P : Pres} {reqs : List Req} (h : P.viabJoint reqs = .emptyFamily) :
    ¬ ∃ G, P.Completes G := by
  unfold viabJoint at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hc
    rw [P.nonempty_iff]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hc
    rintro ⟨h1, h2⟩; rcases hc with hc | hc <;> simp_all
  · split at h <;> cases h

/-! ## Possible failure of a requirement -/

/-- **Can requirement `r` fail?**  Through the budgeted exact alternatives; inability is
`unassessed`, never `excluded`. -/
def viabNo (P : Pres) (fuel budget : Nat) (r : Req) : Viab :=
  if !P.wellDeclared then .unassessed "malformed declarations"
  else match P.askAlts fuel budget r.src r.dst r.bound with
    | .determined false => .viable
    | .underdetermined => .viable
    | .determined true => .excluded
    | .noAdmissible => .emptyFamily
    | .unsupported why => .unassessed why
    | .refused _ => .unassessed "node budget or splitting fuel exhausted (resource refusal)"

theorem viabNo_viable {P : Pres} {fuel budget : Nat} {r : Req} (h : P.viabNo fuel budget r = .viable) :
    ∃ G, P.Completes G ∧ ¬ P.Ans G r.src r.dst r.bound := by
  unfold viabNo at h
  split at h; · cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  have hs := P.wellDeclared_struct hw
  split at h
  · rename_i ho
    obtain ⟨⟨G, hG⟩, hall⟩ := askAlts_determined ho
    exact ⟨G, hG, fun ha => by simpa using (hall G hG).1 ha⟩
  · rename_i ho; exact (askAlts_underdetermined ho).2
  all_goals cases h

theorem viabNo_excluded {P : Pres} {fuel budget : Nat} {r : Req}
    (h : P.viabNo fuel budget r = .excluded) :
    (∃ G, P.Completes G) ∧ ∀ G, P.Completes G → P.Ans G r.src r.dst r.bound := by
  unfold viabNo at h
  split at h; · cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  have hs := P.wellDeclared_struct hw
  split at h
  all_goals try cases h
  rename_i ho
  obtain ⟨hne, hall⟩ := askAlts_determined ho
  exact ⟨hne, fun G hG => (hall G hG).2 rfl⟩

theorem viabNo_empty {P : Pres} {fuel budget : Nat} {r : Req}
    (h : P.viabNo fuel budget r = .emptyFamily) : ¬ ∃ G, P.Completes G := by
  unfold viabNo at h
  split at h; · cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  split at h
  all_goals try cases h
  rename_i ho
  exact askAlts_noAdmissible ho

/-- `viabNo` never reports `established`. -/
theorem viabNo_ne_established (P : Pres) (fuel budget : Nat) (r : Req) (b : ClsBasis) :
    P.viabNo fuel budget r ≠ .established b := by
  unfold viabNo; split
  · simp
  · split <;> simp

/-! ## Joint failure: one completion in which given requirements hold and another fails

`viabNo` decides whether a single requirement *can* fail — a **raw requirement-failure**
question.  A typed nonconformance explanation needs more: **one** completion in which the type's
necessary classification criteria `cs` all hold **and** the selected requirement `q` fails.  Two
separately possible marginal statements are not combined.

`viabNoGiven P fuel budget cs q` decides that joint question where the extremal completions can,
and says `unassessed` where they cannot:

* a **criterion that entails the requirement** (`entailsUp`: each of its sources and targets lies
  inside — is, or has as a declared ancestor — a source / target of the requirement, and its bound
  is no larger) makes the joint question impossible in every completion — `excluded`, with a proof
  (`ans_of_entailsUp`); this covers a criterion that is the requirement itself and its
  containment variant (a criterion on a part entailing the requirement on the whole);
* otherwise the **budgeted exact alternatives** are walked (`walkW`, the node-budgeted traversal of
  `walkB` with a supplied leaf evaluation).  On each resolved alternative, the bottom and the top
  completions are tried as joint witnesses; an alternative contributes **no** witness when `q`
  holds at its bottom (hence in all its completions, `bot_ans`) or some criterion fails at its top
  (hence in all its completions, `ans_top`); otherwise the alternative is undecided;
* `viable` needs a witness (`viabNoGiven_viable`); `excluded` needs every alternative to be
  witness-free (`viabNoGiven_excluded`); an undecided alternative, an unresolved one, or a
  resource refusal is `unassessed`, never `excluded`.

**Decision power, stated exactly** (`jointLeaf_y_certain`): on an alternative, a witness is found
only when every criterion already holds in **every** completion of that alternative, or the
requirement already fails in every completion.  A genuinely uncertain criterion together with a
genuinely uncertain requirement is therefore `unassessed` (unless entailment decides it), even
where a witness exists (`Form.TypedChecks`, `P3o`).  With no criteria (`cs = []`) every
resolved alternative is decided, so the procedure has the decision power of `viabNo`.  A universal
solver for mixed positive/negative route constraints is not claimed. -/

/-- Does requirement `r` hold at the top completion?  (Executable; `ans_top_iff`.) -/
def topHolds (P : Pres) (r : Req) : Bool := routeB P.topE (P.topSet r.src) (P.topSet r.dst) r.bound

/-- Does requirement `r` hold at the bottom completion?  (Executable; `ans_bot_iff`.) -/
def botHolds (P : Pres) (r : Req) : Bool := routeB P.botE (P.botSet r.src) (P.botSet r.dst) r.bound

/-- One alternative's contribution to the joint question "every `c ∈ cs` holds and `q` fails":
`y` — a witness (the bottom or the top completion); `n` — the alternative has a completion and
none is a witness; `u` — not decided by the extremal completions (or the alternative is not
resolved). -/
def jointLeaf (cs : List Req) (q : Req) (A : Pres) : Tally :=
  if !(A.presOK && A.knownOK) then Tally.empty
  else if !(A.struct && A.resolved) then ⟨false, false, true⟩
  else if cs.all A.botHolds && !A.botHolds q then ⟨true, false, false⟩
  else if cs.all A.topHolds && !A.topHolds q then ⟨true, false, false⟩
  else if A.botHolds q || !cs.all A.topHolds then ⟨false, true, false⟩
  else ⟨false, false, true⟩

/-- The joint predicate: `G` is a completion in which every `c ∈ cs` holds and `q` fails. -/
def JointNo (P : Pres) (cs : List Req) (q : Req) (G : Comp) : Prop :=
  P.Completes G ∧ (∀ c ∈ cs, P.Ans G c.src c.dst c.bound) ∧ ¬ P.Ans G q.src q.dst q.bound

theorem jointLeaf_y {cs : List Req} {q : Req} {A : Pres} (h : (jointLeaf cs q A).y = true) :
    ∃ G, A.JointNo cs q G := by
  unfold jointLeaf at h
  split at h; · simp [Tally.empty] at h
  rename_i h1
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h1
  split at h; · simp at h
  rename_i h2
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h2
  split at h
  · rename_i h3
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h3
    refine ⟨A.bot, A.bot_completes h2.2, fun c hc => (A.ans_bot_iff _ _ _).2 (h3.1 c hc), fun hb => ?_⟩
    have := (A.ans_bot_iff _ _ _).1 hb; simp only [botHolds] at h3; simp_all
  split at h
  · rename_i _ h4
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h4
    refine ⟨A.top, A.top_completes h1.1 h1.2, fun c hc => (A.ans_top_iff _ _ _).2 (h4.1 c hc), fun ht => ?_⟩
    have := (A.ans_top_iff _ _ _).1 ht; simp only [topHolds] at h4; simp_all
  split at h <;> simp at h

theorem jointLeaf_none {cs : List Req} {q : Req} {A : Pres} (hy : (jointLeaf cs q A).y = false)
    (hu : (jointLeaf cs q A).u = false) : ¬ ∃ G, A.JointNo cs q G := by
  rintro ⟨G, hG, hc, hq⟩
  have key : (jointLeaf cs q A).y = true ∨ (jointLeaf cs q A).u = true := by
    unfold jointLeaf
    split
    · rename_i h1
      have := (A.nonempty_iff).1 ⟨G, hG⟩
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h1
      rcases h1 with h1 | h1 <;> simp_all
    split
    · simp
    rename_i h2
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h2
    split
    · simp
    split
    · simp
    split
    · rename_i h5
      exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h5
      rcases h5 with h5 | h5
      · exact hq (A.bot_ans h2.1 h2.2 hG ((A.ans_bot_iff _ _ _).2 h5))
      · rw [List.all_eq_false] at h5
        obtain ⟨c, hcm, hct⟩ := h5
        exact absurd ((A.ans_top_iff _ _ _).1 (A.ans_top hG (hc c hcm))) (by simpa [topHolds] using hct)
    · simp
  rcases key with h | h <;> simp_all

/-- **The exact decision power of one alternative**: a witness is reported only when the criteria
hold in every completion of the alternative, or the requirement fails in every completion. -/
theorem jointLeaf_y_certain {cs : List Req} {q : Req} {A : Pres} (h : (jointLeaf cs q A).y = true) :
    (∀ G, A.Completes G → ∀ c ∈ cs, A.Ans G c.src c.dst c.bound) ∨
    (∀ G, A.Completes G → ¬ A.Ans G q.src q.dst q.bound) := by
  unfold jointLeaf at h
  split at h; · simp [Tally.empty] at h
  split at h; · simp at h
  rename_i h2
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h2
  split at h
  · rename_i h3
    simp only [Bool.and_eq_true, List.all_eq_true] at h3
    left; intro G hG c hc
    exact A.bot_ans h2.1 h2.2 hG ((A.ans_bot_iff _ _ _).2 (h3.1 c hc))
  · split at h
    · rename_i _ h4
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
      right; intro G hG hq
      have := (A.ans_top_iff _ _ _).1 (A.ans_top hG hq)
      simp only [topHolds] at h4; simp_all
    · split at h <;> simp at h

theorem jointLeaf_n {cs : List Req} {q : Req} {A : Pres} (h : (jointLeaf cs q A).n = true) :
    ∃ G, A.Completes G := by
  unfold jointLeaf at h
  split at h; · simp [Tally.empty] at h
  rename_i h1
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at h1
  exact ⟨_, A.top_completes h1.1 h1.2⟩

/-! ### The budgeted walk with a supplied leaf evaluation -/

/-- `walkB` with a supplied leaf evaluation: the same node budget, splitting fuel and refusal
behavior; only the per-alternative evaluation differs. -/
def walkW (leaf : Pres → Tally) : Nat → Nat → Pres → Option (Tally × Nat)
  | _, 0, _ => none
  | 0, b + 1, P => match P.splitStep with
    | none => some (leaf P, b)
    | some _ => none
  | k + 1, b + 1, P => match P.splitStep with
    | none => some (leaf P, b)
    | some L => L.foldl (stepW (walkW leaf k)) (some (Tally.empty, b))

/-- The reference tally of a list of alternatives under a leaf evaluation. -/
def tallyW (leaf : Pres → Tally) (L : List Pres) : Tally :=
  L.foldr (fun A t => (leaf A).join t) Tally.empty

theorem tallyW_append (leaf : Pres → Tally) (L₁ L₂ : List Pres) :
    tallyW leaf (L₁ ++ L₂) = (tallyW leaf L₁).join (tallyW leaf L₂) := by
  induction L₁ with
  | nil => rw [List.nil_append]; exact (Tally.empty_join _).symm
  | cons A L ih =>
    simp only [tallyW, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, Tally.join_assoc]

theorem walkW_zero (leaf : Pres → Tally) (k : Nat) (P : Pres) : walkW leaf k 0 P = none := by
  cases k <;> rfl

/-- **Completion parity** for `walkW` (as `walkB_spec`). -/
theorem walkW_spec (leaf : Pres → Tally) :
    ∀ k b P t b', walkW leaf k b P = some (t, b') → t = tallyW leaf (alts k P) := by
  intro k
  induction k with
  | zero =>
    intro b P t b' h
    cases b with
    | zero => cases h
    | succ b =>
      simp only [walkW] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [alts, tallyW, Tally.join_empty]
      · cases h
  | succ k ih =>
    intro b P t b' h
    cases b with
    | zero => cases h
    | succ b =>
      simp only [walkW] at h
      split at h
      · rename_i hL
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp [alts, hL, tallyW, Tally.join_empty]
      · rename_i L hL
        simp only [alts, hL]
        have key : ∀ (L : List Pres) (t0 : Tally) (b0 : Nat) t b',
            L.foldl (stepW (walkW leaf k)) (some (t0, b0)) = some (t, b') →
            t = t0.join (tallyW leaf (L.flatMap (alts k))) := by
          intro L
          induction L with
          | nil =>
            intro t0 b0 t b' h
            simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp [tallyW, Tally.join_empty]
          | cons A L ihL =>
            intro t0 b0 t b' h
            simp only [List.foldl_cons] at h
            cases hA : walkW leaf k b0 A with
            | none =>
              simp only [stepW, hA, Option.map_none] at h
              rw [foldl_stepW_none] at h; cases h
            | some p =>
              obtain ⟨tA, b1⟩ := p
              simp only [stepW, hA, Option.map_some] at h
              have h1 := ihL _ _ _ _ h
              have h2 := ih b0 A tA b1 hA
              rw [h1, h2, List.flatMap_cons, tallyW_append, Tally.join_assoc]
        rw [key L Tally.empty b t b' h, Tally.empty_join]

theorem tallyW_y (leaf : Pres → Tally) (L : List Pres) :
    (tallyW leaf L).y = true ↔ ∃ A ∈ L, (leaf A).y = true := by
  induction L with
  | nil => simp [tallyW, Tally.empty]
  | cons A L ih =>
    simp only [tallyW, List.foldr_cons, Tally.join, Bool.or_eq_true, List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (h | ⟨B, hB, h⟩); exact ⟨A, Or.inl rfl, h⟩; exact ⟨B, Or.inr hB, h⟩
    · rintro ⟨B, rfl | hB, h⟩; exact Or.inl h; exact Or.inr ⟨B, hB, h⟩

theorem tallyW_n (leaf : Pres → Tally) (L : List Pres) :
    (tallyW leaf L).n = true ↔ ∃ A ∈ L, (leaf A).n = true := by
  induction L with
  | nil => simp [tallyW, Tally.empty]
  | cons A L ih =>
    simp only [tallyW, List.foldr_cons, Tally.join, Bool.or_eq_true, List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (h | ⟨B, hB, h⟩); exact ⟨A, Or.inl rfl, h⟩; exact ⟨B, Or.inr hB, h⟩
    · rintro ⟨B, rfl | hB, h⟩; exact Or.inl h; exact Or.inr ⟨B, hB, h⟩

theorem tallyW_false (leaf : Pres → Tally) (L : List Pres) :
    (tallyW leaf L).y = false ∧ (tallyW leaf L).u = false ↔
      ∀ A ∈ L, (leaf A).y = false ∧ (leaf A).u = false := by
  induction L with
  | nil => simp [tallyW, Tally.empty]
  | cons A L ih =>
    simp only [tallyW, List.foldr_cons, Tally.join, Bool.or_eq_false_iff, List.mem_cons] at ih ⊢
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩ B (rfl | hB)
      · exact ⟨h1, h3⟩
      · exact (ih.1 ⟨h2, h4⟩) B hB
    · intro h
      have hA := h A (Or.inl rfl)
      have hL := ih.2 (fun B hB => h B (Or.inr hB))
      exact ⟨⟨hA.1, hL.1⟩, hA.2, hL.2⟩

/-- The joint predicate transfers between a presentation and an alternative of it. -/
theorem jointNo_alt {P A : Pres} (hf : SameFrame P A) {cs : List Req} {q : Req} {G : Comp} :
    (A.Completes G ∧ (∀ c ∈ cs, A.Ans G c.src c.dst c.bound) ∧ ¬ A.Ans G q.src q.dst q.bound) ↔
      (A.Completes G ∧ (∀ c ∈ cs, P.Ans G c.src c.dst c.bound) ∧ ¬ P.Ans G q.src q.dst q.bound) := by
  have hA : ∀ S T ℓ, A.Ans G S T ℓ ↔ P.Ans G S T ℓ := by
    intro S T ℓ; simp only [Ans, hf.den]
  simp only [hA]

/-! ### Entailment between route requirements -/

/-- `c` entails `q` syntactically: every source of `c` is a source of `q`, every target of `c` a
target of `q`, and `c`'s bound is no larger. -/
def entailsReq (c q : Req) : Bool :=
  c.src.all (fun x => decide (x ∈ q.src)) && c.dst.all (fun x => decide (x ∈ q.dst)) &&
    decide (c.bound ≤ q.bound)

theorem ans_of_entailsReq {P : Pres} {G : Comp} {c q : Req} (he : entailsReq c q = true)
    (h : P.Ans G c.src c.dst c.bound) : P.Ans G q.src q.dst q.bound := by
  simp only [entailsReq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨hs, ht⟩, hb⟩ := he
  unfold Ans at h ⊢
  exact RouteP.mono_bound hb (RouteP.map id (fun e he => by simpa using he)
    (fun a ⟨x, hx, hd⟩ => ⟨x, hs x hx, hd⟩) (fun c ⟨y, hy, hd⟩ => ⟨y, ht y hy, hd⟩) h)

/-- `c` entails `q` **along declared containment**: every source of `c` lies inside (is, or has as a
declared ancestor) some source of `q`, likewise every target, and `c`'s bound is no larger. -/
def entailsUp (P : Pres) (c q : Req) : Bool :=
  c.src.all (fun x => q.src.any (fun y => decide (y ∈ P.ups x))) &&
  c.dst.all (fun x => q.dst.any (fun y => decide (y ∈ P.ups x))) && decide (c.bound ≤ q.bound)

theorem ans_of_entailsUp {P : Pres} (hs : P.struct = true) {G : Comp} (hG : P.Completes G) {c q : Req}
    (he : P.entailsUp c q = true) (h : P.Ans G c.src c.dst c.bound) : P.Ans G q.src q.dst q.bound := by
  simp only [entailsUp, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨hsrc, hdst⟩, hb⟩ := he
  unfold Ans at h ⊢
  rw [P.RouteP_leaves hG] at h
  refine RouteP.mono_bound hb (RouteP.map id (fun e he => by simpa using he) ?_ ?_ h)
  · rintro a ⟨⟨x, hx, o, ho, hxo⟩, ha⟩
    obtain ⟨y, hy, hyx⟩ := hsrc x hx
    have hoR : o ∈ P.refs := P.mem_refs_of_isHolder (hG.own a ha o ho).1
    exact ⟨y, hy, o, ho, (P.struct_up hs hoR hxo).2.1 y hyx⟩
  · rintro a ⟨⟨x, hx, o, ho, hxo⟩, ha⟩
    obtain ⟨y, hy, hyx⟩ := hdst x hx
    have hoR : o ∈ P.refs := P.mem_refs_of_isHolder (hG.own a ha o ho).1
    exact ⟨y, hy, o, ho, (P.struct_up hs hoR hxo).2.1 y hyx⟩

/-! ### The joint procedure -/

def msgJointUnsup : String :=
  "the joint question (criteria hold and the requirement fails in one completion) is not decided \
  by the extremal completions of some alternative: outside the supported procedure"

def msgJointRefused : String :=
  "node budget or splitting fuel exhausted while deciding the joint question (resource refusal)"

/-- **Can `q` fail in a completion in which every `c ∈ cs` holds?**  Exact where decided;
otherwise `unassessed` (see the section header). -/
def viabNoGiven (P : Pres) (fuel budget : Nat) (cs : List Req) (q : Req) : Viab :=
  if !P.wellDeclared then .unassessed "malformed declarations"
  else if !P.declaredAll ((q :: cs).flatMap (fun r => r.src ++ r.dst)) then
    .inapplicable "a requirement names a referent not declared in this candidate"
  else if !P.settledAll ((q :: cs).flatMap (fun r => r.src ++ r.dst)) then
    .unassessed "the existence of an endpoint is unsettled: supply existence evidence (establish / normalize)"
  else if !(P.presOK && P.knownOK) then .emptyFamily
  else if cs.any (fun c => P.entailsUp c q) then .excluded
  else match walkW (jointLeaf cs q) fuel budget P with
    | none => .unassessed msgJointRefused
    | some (t, _) =>
      if t.y then .viable
      else if t.u then .unassessed msgJointUnsup
      else if t.n then .excluded
      else .emptyFamily

/-- **A viable joint failure has one witness**: a completion in which every criterion holds and
the requirement fails. -/
theorem viabNoGiven_viable {P : Pres} {fuel budget : Nat} {cs : List Req} {q : Req}
    (h : P.viabNoGiven fuel budget cs q = .viable) : ∃ G, P.JointNo cs q G := by
  unfold viabNoGiven at h
  split at h; · cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  have hs := P.wellDeclared_struct hw
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i t b' hwk
  split at h
  · rename_i hy
    have ht := walkW_spec (jointLeaf cs q) fuel budget P t b' hwk
    rw [ht, tallyW_y] at hy
    obtain ⟨A, hA, hy⟩ := hy
    obtain ⟨G, hG, hc, hq⟩ := jointLeaf_y hy
    have hfr := alts_frame P fuel A hA
    have hj := (jointNo_alt hfr).1 ⟨hG, hc, hq⟩
    exact ⟨G, (alts_exact P hs fuel G).2 ⟨A, hA, hj.1⟩, hj.2.1, hj.2.2⟩
  · split at h; · cases h
    split at h <;> cases h

/-- **An excluded joint failure has no witness**, and the family is nonempty. -/
theorem viabNoGiven_excluded {P : Pres} {fuel budget : Nat} {cs : List Req} {q : Req}
    (h : P.viabNoGiven fuel budget cs q = .excluded) :
    (∃ G, P.Completes G) ∧ ¬ ∃ G, P.JointNo cs q G := by
  unfold viabNoGiven at h
  split at h; · cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  have hs := P.wellDeclared_struct hw
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  rename_i hne
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hne
  have hne' : ∃ G, P.Completes G := ⟨_, P.top_completes hne.1 hne.2⟩
  split at h
  · rename_i hent
    rw [List.any_eq_true] at hent
    obtain ⟨c, hcm, hce⟩ := hent
    exact ⟨hne', fun ⟨G, hG, hc, hq⟩ => hq (ans_of_entailsUp hs hG hce (hc c hcm))⟩
  split at h; · cases h
  rename_i t b' hwk
  split at h; · cases h
  rename_i hy
  split at h; · cases h
  rename_i hu
  split at h
  · refine ⟨hne', ?_⟩
    rintro ⟨G, hG, hc, hq⟩
    have ht := walkW_spec (jointLeaf cs q) fuel budget P t b' hwk
    simp only [Bool.not_eq_true] at hy hu
    rw [ht] at hy hu
    have hall := (tallyW_false (jointLeaf cs q) (alts fuel P)).1 ⟨hy, hu⟩
    obtain ⟨A, hA, hAG⟩ := (alts_exact P hs fuel G).1 hG
    have hfr := alts_frame P fuel A hA
    exact jointLeaf_none (hall A hA).1 (hall A hA).2 ⟨G, (jointNo_alt hfr).2 ⟨hAG, hc, hq⟩⟩
  · cases h

theorem viabNoGiven_empty {P : Pres} {fuel budget : Nat} {cs : List Req} {q : Req}
    (h : P.viabNoGiven fuel budget cs q = .emptyFamily) : ¬ ∃ G, P.Completes G := by
  unfold viabNoGiven at h
  split at h; · cases h
  rename_i hw
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hw
  have hs := P.wellDeclared_struct hw
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hc
    rw [P.nonempty_iff]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at hc
    rintro ⟨h1, h2⟩; rcases hc with hc | hc <;> simp_all
  rename_i hne
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hne
  split at h; · cases h
  split at h; · cases h
  rename_i t b' hwk
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  -- every alternative is empty, but the top completes: contradiction
  rename_i hy hu hn
  exfalso
  have ht := walkW_spec (jointLeaf cs q) fuel budget P t b' hwk
  obtain ⟨A, hA, hAG⟩ := (alts_exact P hs fuel P.top).1 (P.top_completes hne.1 hne.2)
  simp only [Bool.not_eq_true] at hy hu hn
  rw [ht] at hy hu hn
  have hall := (tallyW_false (jointLeaf cs q) (alts fuel P)).1 ⟨hy, hu⟩
  have hnA : (jointLeaf cs q A).n = false := by
    cases hx : (jointLeaf cs q A).n
    · rfl
    · have := (tallyW_n (jointLeaf cs q) (alts fuel P)).2 ⟨A, hA, hx⟩; simp_all
  -- an alternative with a completion has a tally with `y`, `n` or `u`
  unfold jointLeaf at hnA hall
  have hAne := (A.nonempty_iff).1 ⟨_, hAG⟩
  have h3 := hall A hA
  simp only [hAne, Bool.and_self, Bool.not_true, Bool.false_eq_true, ite_false] at hnA h3
  split at h3 <;> (try split at h3) <;> (try split at h3) <;> (try split at h3) <;> simp_all

/-- With budget zero the procedure never reports `viable`. -/
theorem viabNoGiven_zero_ne_viable (P : Pres) (fuel : Nat) (cs : List Req) (q : Req) :
    P.viabNoGiven fuel 0 cs q ≠ .viable := by
  unfold viabNoGiven
  simp only [walkW_zero]
  split; · simp
  split; · simp
  split; · simp
  split; · simp
  split <;> simp

end Pres
end Form
