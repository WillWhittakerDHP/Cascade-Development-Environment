import Form.Member

/-!
# Form.Variant — legitimate variation relative to the disputed requirement

## The semantic target

The conforming-alternative row of `Form.explain` asks whether the bearer may be of another
type conforming to *that* type's own requirements; it does not read the requirement in doubt
(`Form.explain_conformingAlt_indep`).  This module answers the stronger, requirement-specific
question: **why may this particular requirement be departed from?**

A supplied **variation structure** (`Variation`) is attached to a type `t` **and to one of its
requirements, by label**.  Each clause states one way the departure can be legitimate, with an
explicit meaning:

* `notApplicable cond` — the requirement applies only where `cond` holds: in a situation where the
  bearer's `cond` fails, the requirement does not bind;
* `replacedBy v q'` — for members of the declared variant type `v` (a supplied specialization of
  `t`: `genStar v t`), the requirement is replaced by the corresponding requirement `q'`;
* `permits cond q'` — where `cond` holds, the requirement is relaxed to `q'`.

`LegitimateDeparture J V s d t r` (declarative) holds in a joint situation `s` when the referent of
`d` is a member of `t`, **the disputed requirement `r` fails** for it, and some clause supplied for
`(t, r.label)` holds, with the variant's membership read in the same situation.  The bearer, its
classification, the proposed variant, the disputed requirement and the applicable conditions are
therefore connected in one situation.  `legitJF` is its formula (`legit_iff`).

## Explanations (exact, possibly coexisting)

`varExplain` decides, each over the joint family and each with an admissible witness when viable:

| row | question |
|---|---|
| `legitimate` | some situation is a legitimate departure from `r` |
| `unexcused` | some member departs from `r` with no supplied clause holding (actual nonconformity) |
| `misclassified` | some situation departs from `r` with the referent not a member of `t` (the focal classification is false there; no classification claim is read) |
| `conformingElsewhere v` | the referent may be a member of another type `v` conforming to `v`'s own requirements — the requirement-independent question of `Form.explain`, included for contrast |

The rows need not exclude one another.  A legitimacy result depends on the disputed requirement:
with no clause supplied for `r` no departure from `r` is legitimate (`legit_needs_clause`), and a
legitimate departure is a departure (`legit_departs`).  The table is refused, not decided — with
every reason named at once, the declarations' and the legitimacy question's (`whyMalformed`) — when
the declarations are malformed, when the disputed requirement is not a requirement of `t` with a
unique label (`reqOK`), or when the records are ill-formed (`varOK`: a record naming an
uninterpreted type or a requirement label that is not exactly one of the type's requirements, or a
replacing type that is not a declared specialization); and — row by row, as `blocked` with the
missing items named (`XStat.blocked`) — when a role reading of the requirement or of a clause
cannot be instantiated (an unbound role slot is a missing supply, never a failure).

**Scope of the checks.**  The requirement and record checks bind to the legitimacy questions built
by `legitJF` and `unexcusedJF`, which carry the marker `JF.disputes t r V` naming the records the
formula was built from.  A formula written by hand with the same body and no marker is an ordinary
joint formula: it is answered exactly, but it is not certified as a legitimacy question.  Requiring
a replacing type to be a declared specialization of the record's type is a deliberate restriction
(a `replacedBy` clause then reads as "this kind of `t`"); a cross-cutting alternative can be stated
with `permits` and a membership condition.
-/

namespace Form
namespace Joint

-- `VarClause` and `Variation` are defined in `Form.Joint` (the legitimacy marker `JF.disputes`
-- carries them, so that `qOK` checks them on every route).

/-- The clauses supplied for requirement label `rl` of type `t`. -/
def clausesFor (V : List Variation) (t rl : String) : List VarClause :=
  (V.filter (fun x => x.type == t && x.req == rl)).flatMap Variation.clauses

def JF.disj : List JF → JF
  | [] => .ff
  | p :: ps => .or p (JF.disj ps)

namespace JInput
variable (J : JInput)

theorem jholds_disj (s : JSit) : ∀ ps : List JF, J.jholds s (JF.disj ps) ↔ ∃ p ∈ ps, J.jholds s p
  | [] => by simp [JF.disj, jholds, jholdsS]
  | p :: ps => by
    have := jholds_disj s ps
    simp only [jholds] at this ⊢
    simp [JF.disj, jholdsS, this]

/-! ## Semantics, stated declaratively -/

/-- `d`'s referent is a member of `t` in `s`. -/
def MemberOf (s : JSit) (d : Nat) (t : String) : Prop := ∃ b, s.ref d = some b ∧ s.v.mem b t = true

/-- The role-level condition `φ` holds of `d`'s referent read as a `t` in `s`. -/
def RoleHolds (s : JSit) (d : Nat) (t : String) (φ : SF Term) : Prop :=
  ∃ b, s.ref d = some b ∧ ∃ ψ, J.roleLf b t φ = some ψ ∧ ψ.holds J.pres s.G s.v

/-- What a clause says in one situation. -/
def ClauseHolds (s : JSit) (d : Nat) (t : String) : VarClause → Prop
  | .notApplicable c => ¬ J.RoleHolds s d t c
  | .replacedBy v q' => MemberOf s d v ∧ J.RoleHolds s d v q'
  | .permits c q' => J.RoleHolds s d t c ∧ J.RoleHolds s d t q'

/-- **A legitimate departure from the disputed requirement `r`** of a member of `t`. -/
def LegitimateDeparture (V : List Variation) (s : JSit) (d : Nat) (t : String) (r : RReq) : Prop :=
  MemberOf s d t ∧ ¬ J.RoleHolds s d t (rreqSF r) ∧
    ∃ c ∈ clausesFor V t r.label, J.ClauseHolds s d t c

/-- **An unexcused departure**: a member fails `r` and no supplied clause for `r` holds. -/
def UnexcusedDeparture (V : List Variation) (s : JSit) (d : Nat) (t : String) (r : RReq) : Prop :=
  MemberOf s d t ∧ ¬ J.RoleHolds s d t (rreqSF r) ∧
    ∀ c ∈ clausesFor V t r.label, ¬ J.ClauseHolds s d t c

/-! ## Formulas -/

def clauseJF (d : Nat) (t : String) : VarClause → JF
  | .notApplicable c => .not (.role d t c)
  | .replacedBy v q' => .and (.member d v) (.role d v q')
  | .permits c q' => .and (.role d t c) (.role d t q')

/-- The legitimacy formula.  It carries the marker `JF.disputes t r V`, which holds everywhere and
lets `qOK` check, on every route (`jointAsk`, `progress`, `varExplain`), that `r` is a requirement
of `t` and that the records `V` are well formed. -/
def legitJF (V : List Variation) (d : Nat) (t : String) (r : RReq) : JF :=
  .and (.disputes t r V) (.and (.member d t) (.and (.not (.role d t (rreqSF r)))
    (JF.disj ((clausesFor V t r.label).map (clauseJF d t)))))

def unexcusedJF (V : List Variation) (d : Nat) (t : String) (r : RReq) : JF :=
  .and (.disputes t r V) (.and (.member d t) (.and (.not (.role d t (rreqSF r)))
    (.not (JF.disj ((clausesFor V t r.label).map (clauseJF d t))))))

theorem clause_iff (s : JSit) (d : Nat) (t : String) (c : VarClause) :
    J.jholds s (clauseJF d t c) ↔ J.ClauseHolds s d t c := by
  cases c <;> simp [clauseJF, ClauseHolds, jholds, jholdsS, RoleHolds, MemberOf]

/-- **The formula is the semantic target.** -/
theorem legit_iff (V : List Variation) (s : JSit) (d : Nat) (t : String) (r : RReq) :
    J.jholds s (legitJF V d t r) ↔ J.LegitimateDeparture V s d t r := by
  have hd := J.jholds_disj s ((clausesFor V t r.label).map (clauseJF d t))
  simp only [jholds] at hd
  simp only [legitJF, LegitimateDeparture, jholds, jholdsS, hd, List.mem_map, true_and]
  constructor
  · rintro ⟨hm, hr, _, ⟨c, hc, rfl⟩, hh⟩
    exact ⟨hm, hr, c, hc, (J.clause_iff s d t c).1 hh⟩
  · rintro ⟨hm, hr, c, hc, hh⟩
    exact ⟨hm, hr, _, ⟨c, hc, rfl⟩, (J.clause_iff s d t c).2 hh⟩

theorem unexcused_iff (V : List Variation) (s : JSit) (d : Nat) (t : String) (r : RReq) :
    J.jholds s (unexcusedJF V d t r) ↔ J.UnexcusedDeparture V s d t r := by
  have hd := J.jholds_disj s ((clausesFor V t r.label).map (clauseJF d t))
  simp only [jholds] at hd
  simp only [unexcusedJF, UnexcusedDeparture, jholds, jholdsS, hd, List.mem_map, true_and]
  constructor
  · rintro ⟨hm, hr, hn⟩
    exact ⟨hm, hr, fun c hc hh => hn ⟨_, ⟨c, hc, rfl⟩, (J.clause_iff s d t c).2 hh⟩⟩
  · rintro ⟨hm, hr, hn⟩
    exact ⟨hm, hr, fun ⟨_, ⟨c, hc, rfl⟩, hh⟩ => hn c hc ((J.clause_iff s d t c).1 hh)⟩

/-- **A legitimate departure is a departure**: in it, the disputed requirement fails. -/
theorem legit_departs {V : List Variation} {s : JSit} {d : Nat} {t : String} {r : RReq}
    (h : J.LegitimateDeparture V s d t r) : ¬ J.RoleHolds s d t (rreqSF r) := h.2.1

/-- **Legitimacy reads the disputed requirement's own clauses**: with none supplied for `r`, no
departure from `r` is legitimate. -/
theorem legit_needs_clause {V : List Variation} {t : String} {r : RReq} (h : clausesFor V t r.label = [])
    (s : JSit) (d : Nat) : ¬ J.LegitimateDeparture V s d t r := by
  rintro ⟨-, -, c, hc, -⟩; rw [h] at hc; exact List.not_mem_nil hc

/-- A legitimate and an unexcused departure never occur in the same situation. -/
theorem legit_not_unexcused {V : List Variation} {s : JSit} {d : Nat} {t : String} {r : RReq}
    (h : J.LegitimateDeparture V s d t r) : ¬ J.UnexcusedDeparture V s d t r := by
  obtain ⟨-, -, c, hc, hh⟩ := h
  exact fun ⟨_, _, hn⟩ => hn c hc hh

/-! ## The explanation table -/

/-- Outcome of one explanation row. -/
inductive XStat where
  /-- some admissible situation witnesses it -/
  | viable
  /-- no admissible situation witnesses it (the family is nonempty) -/
  | excluded
  /-- no admissible situation at all -/
  | emptyFamily
  /-- missing supply, named -/
  | blocked (ns : List JNeed)
  /-- malformed declarations or question, with the reasons; or a refused table -/
  | notDecided (why : String)
  deriving DecidableEq, Repr

inductive XRow where
  | legitimate
  | unexcused
  | misclassified
  | conformingElsewhere (v : String)
  deriving DecidableEq, Repr


/-- Some admissible situation? (`exists_ tt`) -/
def familyNonempty : Option Bool := J.exists_ .tt

def xstat (φ : JF) : XStat :=
  match J.exists_ φ, J.familyNonempty with
  | some true, _ => .viable
  | some false, some true => .excluded
  | some false, some false => .emptyFamily
  | _, _ => match J.jointAsk ⟨φ, .tt⟩ with
    | .blocked ns => .blocked ns
    | .malformed why => .notDecided why
    | _ => match J.jointAsk ⟨.tt, .tt⟩ with
      | .blocked ns => .blocked ns
      | .malformed why => .notDecided why
      | _ => .notDecided "the admissible family could not be decided"

/-- The requirements of `v`, as role conditions (`v`'s own, from the interpretation). -/
def ownReqs (v : String) : SF Term :=
  SF.conj (((J.interp.spec v).map (fun T => T.reqs.map rreqSF)).getD [])

/-- **The variation explanation table** for description `d` read as a `t`, disputed requirement
`r`, and supplied other types `others` (for the contrast row). -/
def varExplain (V : List Variation) (d : Nat) (t : String) (r : RReq) (others : List String) :
    List (XRow × XStat) :=
  if !(J.wf && J.qOK ⟨.tt, legitJF V d t r⟩) then
    [(.legitimate, .notDecided (J.whyMalformed ⟨.tt, legitJF V d t r⟩))]
  else
    [(.legitimate, J.xstat (legitJF V d t r)),
     (.unexcused, J.xstat (unexcusedJF V d t r)),
     (.misclassified, J.xstat (JInput.nonMemberViolates d t (rreqSF r)))] ++
    others.map (fun v => (.conformingElsewhere v,
      J.xstat (.and (.member d v) (.role d v (J.ownReqs v)))))

theorem xstat_viable {φ : JF} (h : J.xstat φ = .viable) : ∃ s, J.JAdm s ∧ J.jholds s φ := by
  unfold xstat at h
  split at h
  · rename_i h1; exact J.exists_true_sound h1
  all_goals (repeat' split at h) <;> cases h

theorem xstat_excluded {φ : JF} (h : J.xstat φ = .excluded) :
    (∃ s, J.JAdm s) ∧ ¬ ∃ s, J.JAdm s ∧ J.jholds s φ := by
  unfold xstat at h
  split at h
  · cases h
  · rename_i h1 h2
    refine ⟨?_, J.exists_false_sound h1⟩
    obtain ⟨s, hs, -⟩ := J.exists_true_sound h2
    exact ⟨s, hs⟩
  all_goals (repeat' split at h) <;> cases h

theorem xstat_empty {φ : JF} (h : J.xstat φ = .emptyFamily) : ¬ ∃ s, J.JAdm s := by
  unfold xstat at h
  split at h
  · cases h
  · cases h
  · rename_i h2
    rintro ⟨s, hs⟩
    exact J.exists_false_sound h2 ⟨s, hs, by simp [jholds, jholdsS]⟩
  all_goals (repeat' split at h) <;> cases h

/-- **A viable legitimacy row has one witness situation** in which the member departs from the
disputed requirement and a supplied clause for it holds. -/
theorem legitimate_viable {V : List Variation} {d : Nat} {t : String} {r : RReq}
    (h : J.xstat (legitJF V d t r) = .viable) : ∃ s, J.JAdm s ∧ J.LegitimateDeparture V s d t r := by
  obtain ⟨s, hs, hl⟩ := J.xstat_viable h
  exact ⟨s, hs, (J.legit_iff V s d t r).1 hl⟩

theorem legitimate_excluded {V : List Variation} {d : Nat} {t : String} {r : RReq}
    (h : J.xstat (legitJF V d t r) = .excluded) :
    (∃ s, J.JAdm s) ∧ ∀ s, J.JAdm s → ¬ J.LegitimateDeparture V s d t r := by
  obtain ⟨hne, hn⟩ := J.xstat_excluded h
  exact ⟨hne, fun s hs hl => hn ⟨s, hs, (J.legit_iff V s d t r).2 hl⟩⟩

theorem unexcused_viable {V : List Variation} {d : Nat} {t : String} {r : RReq}
    (h : J.xstat (unexcusedJF V d t r) = .viable) : ∃ s, J.JAdm s ∧ J.UnexcusedDeparture V s d t r := by
  obtain ⟨s, hs, hl⟩ := J.xstat_viable h
  exact ⟨s, hs, (J.unexcused_iff V s d t r).1 hl⟩

/-- **Every member's departure is legitimate** when the unexcused row is excluded. -/
theorem every_departure_legitimate {V : List Variation} {d : Nat} {t : String} {r : RReq}
    (h : J.xstat (unexcusedJF V d t r) = .excluded) :
    ∀ s, J.JAdm s → MemberOf s d t → ¬ J.RoleHolds s d t (rreqSF r) →
      ∃ c ∈ clausesFor V t r.label, J.ClauseHolds s d t c := by
  obtain ⟨-, hn⟩ := J.xstat_excluded h
  intro s hs hm hr
  by_contra hc
  exact hn ⟨s, hs, (J.unexcused_iff V s d t r).2 ⟨hm, hr, fun c hc' hh => hc ⟨c, hc', hh⟩⟩⟩

end JInput
end Joint
end Form
