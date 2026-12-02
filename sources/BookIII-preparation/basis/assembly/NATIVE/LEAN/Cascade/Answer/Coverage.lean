import Cascade.Ask

/-!
# Cascade.Answer.Coverage — which questions the certified routes of `Cascade.ask` cover

**The universe.**  `QClass` enumerates the classes of the public question language: every `Ask`
belongs to exactly one class (`classify`, total; `classify_setting`), and `QClass.all` lists every
class (`QClass.mem_all`).  Validation refusals have their own classes (`polarInvalid`, …), and the
residual polar shape `quantOther` is characterized by a theorem (`fmlOK_qf`: a validated question
outside the mention fragment with no law and no `exists_` has a quantifier), so no class is an
amorphous remainder.  Questions the language does not express, and procedures that are not
settings of the entry, are recorded separately (`Reserved`, `procedures`).

**The live registries.**  `live` is the registry set `Cascade.ask` executes
(`Registries.ofPolicy AskPolicy.default`); `liveIds`, `liveTest` and `liveDecline` read routes from
it by their `RouteId`.  A route that is not in `live` has no class test (`liveTest` is `false`), so
no coverage claim about it can be proved.

**Claims** (`Claim`, one per class, `coverage`):

* **full** (`Full c r`) — `r` is registered in the live registry of the class's setting; *every*
  question of the class passes `r`'s live class test (a universal theorem, not a sample); and on those questions `r` declines only at an allowance or for a missing or defective supplied meaning (an unfaithful or unresolved meaning counts as defective supply).  Every question of the class reaches `r` unless an earlier route answers it, and every answer `r` returns is certified by its own agreement theorem.
* **conditional** — `r` is registered, but its applicability is decided at run time (a test
  inside the route); the remainder of the class is the named gap.
* **gap** — no question-directed route: a missing route, unfinished mathematics, or out of scope
  (`Gap`, `GapKind`).

A full claim is not a cost claim.  Several full routes search: `polar/mentioned-descriptions` on
the mention view, `which/status` and `orgs/listed` once per description or alternative, and
`polar/relevance-closure` on the question's relevance closure and, separately, on the rest of the
input; when the closure is the whole reduced problem, that route's first search is a frontier
search of all of it.  No theorem bounds the cost of any route as a function of the input.

A reference fallback (`fallbackFor`) may still answer a gap class under its allowance; that is
**not** question-directed coverage and no claim counts it as such.

**Checks**, decided in the kernel: every live registry has distinct identifiers of its own setting
(`registries_consistent`); every gap is used by some class (`gaps_used`); every fallback named is
live (`fallbacks_live`).  The build fails if a full claim loses its registered route (its `Full`
proof no longer exists), if a class or a setting is added without a claim or a classification (the
definitions stop being exhaustive), if a gap is left behind after its classes gain routes, or if a
cited Lean name does not exist.
-/

namespace Cascade.Answer
open Cascade

/-! ## Syntactic features -/

def hasQ : Fml → Bool
  | .not p => hasQ p
  | .and p q => hasQ p || hasQ q
  | .or p q => hasQ p || hasQ q
  | .allQ _ _ => true
  | .someQ _ _ => true
  | _ => false

def hasL : Fml → Bool
  | .not p => hasL p
  | .and p q => hasL p || hasL q
  | .or p q => hasL p || hasL q
  | .allQ κ p => hasL κ || hasL p
  | .someQ κ p => hasL κ || hasL p
  | .law _ _ => true
  | _ => false

def hasE : Fml → Bool
  | .not p => hasE p
  | .and p q => hasE p || hasE q
  | .or p q => hasE p || hasE q
  | .allQ κ p => hasE κ || hasE p
  | .someQ κ p => hasE κ || hasE p
  | .exists_ _ => true
  | _ => false

/-- **No hidden remainder.**  A scope-checked formula with no quantifier, law or `exists_` is in
the mention fragment. -/
theorem fmlOK_qf (I : Input) (nL : Nat) :
    ∀ φ : Fml, I.fmlOK nL 0 φ = true → hasQ φ = false → hasL φ = false → hasE φ = false →
      qf φ = true
  | .tt, _, _, _, _ => rfl
  | .ff, _, _, _, _ => rfl
  | .not p, h, h1, h2, h3 => by
    simp only [Input.fmlOK, hasQ, hasL, hasE, qf] at *; exact fmlOK_qf I nL p h h1 h2 h3
  | .and p q, h, h1, h2, h3 => by
    simp only [Input.fmlOK, hasQ, hasL, hasE, qf, Bool.and_eq_true, Bool.or_eq_false_iff] at *
    exact ⟨fmlOK_qf I nL p h.1 h1.1 h2.1 h3.1, fmlOK_qf I nL q h.2 h1.2 h2.2 h3.2⟩
  | .or p q, h, h1, h2, h3 => by
    simp only [Input.fmlOK, hasQ, hasL, hasE, qf, Bool.and_eq_true, Bool.or_eq_false_iff] at *
    exact ⟨fmlOK_qf I nL p h.1 h1.1 h2.1 h3.1, fmlOK_qf I nL q h.2 h1.2 h2.2 h3.2⟩
  | .denotes t, h, _, _, _ => by
    cases t <;> simp_all [Input.fmlOK, Input.tmOK, qf, tmLit]
  | .refIs t _, h, _, _, _ => by cases t <;> simp_all [Input.fmlOK, Input.tmOK, qf, tmLit]
  | .coref t u, h, _, _, _ => by
    cases t <;> cases u <;> simp_all [Input.fmlOK, Input.tmOK, qf, tmLit]
  | .attrIs _ t _, h, _, _, _ => by cases t <;> simp_all [Input.fmlOK, Input.tmOK, qf, tmLit]
  | .constituent _ t, h, _, _, _ => by cases t <;> simp_all [Input.fmlOK, Input.tmOK, qf, tmLit]
  | .member _ t, h, _, _, _ => by cases t <;> simp_all [Input.fmlOK, Input.tmOK, qf, tmLit]
  | .inComponent _ _ t, h, _, _, _ => by cases t <;> simp_all [Input.fmlOK, Input.tmOK, qf, tmLit]
  | .reaches t _ _, h, _, _, _ => by cases t <;> simp_all [Input.fmlOK, Input.tmOK, qf, tmLit]
  | .exists_ _, _, _, _, h3 => by simp [hasE] at h3
  | .law _ _, _, _, h2, _ => by simp [hasL] at h2
  | .allQ _ _, _, h1, _, _ => by simp [hasQ] at h1
  | .someQ _ _, _, h1, _, _ => by simp [hasQ] at h1

/-! ## The universe -/

/-- Shapes of a validated polar question (assigned in this order). -/
inductive PolarShape where
  /-- `⟨tt, inst d φ⟩`: one description, a unary reference formula (`unaryForm`) -/
  | single
  /-- in the mention fragment `qfQ`, otherwise -/
  | fragment
  /-- calls a definitional law -/
  | withLaw
  /-- mentions `exists_` (and no law) -/
  | withExists
  /-- exactly `⟨tt, someQ tt φ⟩` or `⟨tt, allQ tt φ⟩` with `φ` in the unary reference fragment -/
  | quantUnaryTop
  /-- exactly `⟨tt, someQ κ φ⟩` or `⟨tt, allQ κ φ⟩`, `κ ≠ tt`, both unary reference formulas -/
  | quantUnaryQualified
  /-- every other validated question: has a quantifier (`fmlOK_qf`) — nested, inside a
  connective, or with a body outside the unary reference fragment -/
  | quantOther
  deriving DecidableEq, Repr


/-! ## Classification of asks -/

def qualShape : Question → Option (Fml × Fml)
  | ⟨.tt, .someQ κ φ⟩ => some (κ, φ)
  | ⟨.tt, .allQ κ φ⟩ => some (κ, φ)
  | _ => none

/-- The quantified shapes (after the fragment, law and `exists_` tests). -/
def quantClass (q : Question) : PolarShape :=
  match quantShape q with
  | some (_, φ) => if uf φ then .quantUnaryTop else .quantOther
  | none => match qualShape q with
    | some (κ, φ) => if uf κ && uf φ then .quantUnaryQualified else .quantOther
    | none => .quantOther

def polarShape (q : Question) : PolarShape :=
  if (q.presup matches .tt) && (unaryForm q.body).isSome then .single
  else if qfQ q then .fragment
  else if hasL q.presup || hasL q.body then .withLaw
  else if hasE q.presup || hasE q.body then .withExists
  else quantClass q

theorem quantClass_ne_fragment (q : Question) : quantClass q ≠ .fragment := by
  unfold quantClass
  split
  · split <;> simp
  · split
    · split <;> simp
    · simp

theorem polarShape_fragment {q : Question} (h : polarShape q = .fragment) : qfQ q = true := by
  unfold polarShape at h
  by_cases h0 : ((q.presup matches .tt) && (unaryForm q.body).isSome) = true
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  by_cases h1 : qfQ q = true
  · exact h1
  · exfalso
    rw [if_neg h1] at h
    by_cases h2 : (hasL q.presup || hasL q.body) = true
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      by_cases h3 : (hasE q.presup || hasE q.body) = true
      · rw [if_pos h3] at h; cases h
      · rw [if_neg h3] at h; exact quantClass_ne_fragment q h

theorem polarShape_single {q : Question} (h : polarShape q = .single) :
    ((q.presup matches .tt) && (unaryForm q.body).isSome) = true := by
  unfold polarShape at h
  by_cases h0 : ((q.presup matches .tt) && (unaryForm q.body).isSome) = true
  · exact h0
  · exfalso
    rw [if_neg h0] at h
    by_cases h1 : qfQ q = true
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      by_cases h2 : (hasL q.presup || hasL q.body) = true
      · rw [if_pos h2] at h; cases h
      · rw [if_neg h2] at h
        by_cases h3 : (hasE q.presup || hasE q.body) = true
        · rw [if_pos h3] at h; cases h
        · rw [if_neg h3] at h
          unfold quantClass at h
          split at h
          · split at h <;> cases h
          · split at h
            · split at h <;> cases h
            · cases h

/-- A single-description question is in the mention fragment. -/
theorem single_qfQ {q : Question} (h : ((q.presup matches .tt) && (unaryForm q.body).isSome) = true) :
    qfQ q = true := by
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨hp, ⟨d, φ⟩, hf⟩ := h
  obtain ⟨hu, hinst⟩ := unaryForm_spec hf
  have hpt : q.presup = .tt := by revert hp; cases q.presup <;> simp
  simp only [qfQ, hpt, qf, Bool.true_and, ← hinst]
  exact qf_inst d φ hu

theorem polarShape_quantUnaryTop {q : Question} (h : polarShape q = .quantUnaryTop) :
    ∃ s φ, quantShape q = some (s, φ) ∧ uf φ = true := by
  unfold polarShape at h
  by_cases h0 : ((q.presup matches .tt) && (unaryForm q.body).isSome) = true
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  by_cases h1 : qfQ q = true
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    by_cases h2 : (hasL q.presup || hasL q.body) = true
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      by_cases h3 : (hasE q.presup || hasE q.body) = true
      · rw [if_pos h3] at h; cases h
      · rw [if_neg h3] at h
        unfold quantClass at h
        split at h
        · rename_i s φ heq
          by_cases hu : uf φ = true
          · exact ⟨s, φ, heq, hu⟩
          · rw [if_neg hu] at h; cases h
        · split at h
          · rename_i κ φ _
            by_cases hu : (uf κ && uf φ) = true
            · rw [if_pos hu] at h; cases h
            · rw [if_neg hu] at h; cases h
          · cases h


theorem qualKind_of_qualShape {q : Question} {κ φ : Fml} (h : qualShape q = some (κ, φ)) :
    ∃ s, qualKind q = some (s, κ, φ) := by
  rcases q with ⟨presup, body⟩
  cases presup <;> simp [qualShape] at h
  cases body <;> simp [qualShape] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem polarShape_quantUnaryQualified {q : Question} (h : polarShape q = .quantUnaryQualified) :
    ∃ s κ φ, qualKind q = some (s, κ, φ) ∧ (uf κ && uf φ) = true := by
  unfold polarShape at h
  by_cases h0 : ((q.presup matches .tt) && (unaryForm q.body).isSome) = true
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  by_cases h1 : qfQ q = true
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    by_cases h2 : (hasL q.presup || hasL q.body) = true
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      by_cases h3 : (hasE q.presup || hasE q.body) = true
      · rw [if_pos h3] at h; cases h
      · rw [if_neg h3] at h
        unfold quantClass at h
        split at h
        · split at h <;> cases h
        · split at h
          · rename_i κ φ heq
            by_cases hu : (uf κ && uf φ) = true
            · obtain ⟨s, hs⟩ := qualKind_of_qualShape heq
              exact ⟨s, κ, φ, hs, hu⟩
            · rw [if_neg hu] at h; cases h
          · cases h

/-! ## The question classes of the public language -/

/-- The kind of a validated relational question: a listed family; interval supply in the class of
extremal evaluation; any other interval supply. -/
inductive RelationalKind where
  | listed
  | extremal
  | general
  deriving DecidableEq, Repr

/-- The kind of a relational question. -/
def relationalKind (a : RelationalAsk) : RelationalKind :=
  match a.family with
  | .listed _ => .listed
  | .interval V => if V.extremalApplies a.q then .extremal else .general

/-- The classes of the public question language. -/
inductive QClass where
  | polarInvalid
  | polar (free : Bool) (shape : PolarShape)
  | whichInvalid
  | which (free : Bool) (unaryRef : Bool)
  | requestInvalid
  /-- a validated request; `direct` = the shape of the direct route (`Ops.shapeOf`) -/
  | request (direct : Bool)
  | standinsInvalid
  /-- a validated stand-in question; `supported` = the class of `Cascade.Standin.askUngated`
  (`standinSupported`: endpoints known present, edges ungated) -/
  | standins (supported : Bool)
  | standinCandidatesInvalid
  /-- a validated stand-in question over candidate endpoints -/
  | standinCandidates
  | orgsInvalid
  | orgs
  | presentationInvalid
  | presentation
  | jointInvalid
  /-- a validated joint question; `slotFree` = the joint constraints use no domain slots -/
  | joint (slotFree : Bool)
  | relationalInvalid
  /-- a validated relational question of the given kind -/
  | relational (kind : RelationalKind)
  deriving DecidableEq, Repr

def QClass.setting : QClass → Setting
  | .polarInvalid | .polar _ _ => .polar
  | .whichInvalid | .which _ _ => .which
  | .requestInvalid | .request _ => .request
  | .standinsInvalid | .standins _ => .standins
  | .standinCandidatesInvalid | .standinCandidates => .standinCandidates
  | .orgsInvalid | .orgs => .orgs
  | .presentationInvalid | .presentation => .presentation
  | .jointInvalid | .joint _ => .joint
  | .relationalInvalid | .relational _ => .relational

def PolarShape.all : List PolarShape :=
  [.single, .fragment, .withLaw, .withExists, .quantUnaryTop, .quantUnaryQualified, .quantOther]

def QClass.all : List QClass :=
  [.polarInvalid] ++ ([true, false].flatMap fun f => PolarShape.all.map (QClass.polar f)) ++
  [.whichInvalid] ++ ([true, false].flatMap fun f => [true, false].map (QClass.which f)) ++
  [.requestInvalid, .request true, .request false, .standinsInvalid, .standins true, .standins false,
   .standinCandidatesInvalid, .standinCandidates, .orgsInvalid, .orgs,
   .presentationInvalid, .presentation, .jointInvalid, .joint true, .joint false,
   .relationalInvalid, .relational .listed, .relational .extremal, .relational .general]

theorem QClass.mem_all (c : QClass) : c ∈ QClass.all := by
  cases c with
  | polar f s => cases f <;> cases s <;> decide
  | which f u => cases f <;> cases u <;> decide
  | request d => cases d <;> decide
  | standins s => cases s <;> decide
  | joint s => cases s <;> decide
  | relational k => cases k <;> decide
  | _ => decide

theorem QClass.all_nodup : QClass.all.Nodup := by decide

/-- **Classification** of every question of the public language. -/
def classify : Ask → QClass
  | .polar a => if (validatePolar a).isSome then .polarInvalid
      else .polar (freeFamily a.I) (polarShape a.q)
  | .which a => if (validateWhich a).isSome then .whichInvalid
      else .which (freeFamily a.I) (a.qual matches .tt && uf a.body)
  | .request a => if (validateRequest a).isSome then .requestInvalid
      else .request (Ops.shapeOf a.S a.r).isSome
  | .standins _ a => if (validateStandins a).isSome then .standinsInvalid
      else .standins (standinSupported a)
  | .standinCandidates _ a => if (validateStandins a).isSome then .standinCandidatesInvalid
      else .standinCandidates
  | .orgs a => if (validateOrgs a).isSome then .orgsInvalid else .orgs
  | .presentation a => if (validatePresentation a).isSome then .presentationInvalid
      else .presentation
  | .joint a => if (validateJoint a).isSome then .jointInvalid else .joint (jointSlotFree a)
  | .relational a => if (validateRelational a).isSome then .relationalInvalid
      else .relational (relationalKind a)

theorem classify_setting (q : Ask) : (classify q).setting = q.setting := by
  cases q <;> simp only [classify] <;> (try split) <;> rfl

/-! ## The live default registries -/

/-- The registries `Cascade.ask` executes. -/
def live : Registries := Registries.ofPolicy AskPolicy.default

/-- The identifiers registered for a setting, in order. -/
def liveIds : Setting → List RouteId
  | .polar => live.polar.map (·.id)
  | .which => live.which.map (·.id)
  | .request => live.request.map (·.id)
  | .standins => (live.standins 0).map (·.id)
  | .standinCandidates => (live.standinCandidates 0).map (·.id)
  | .orgs => live.orgs.map (·.id)
  | .presentation => live.presentation.map (·.id)
  | .joint => live.joint.map (·.id)
  | .relational => live.relational.map (·.id)

/-- The stand-in registry has the same identifiers at every size. -/
theorem liveIds_standins (n : Nat) : (live.standins n).map (·.id) = liveIds .standins := rfl

/-- The candidate-endpoint registry has the same identifiers at every size. -/
theorem liveIds_standinCandidates (n : Nat) :
    (live.standinCandidates n).map (·.id) = liveIds .standinCandidates := rfl

/-- The live class test of route `r` on a question (false off its setting or when unregistered). -/
def liveTest (r : RouteId) : Ask → Bool
  | .polar a => match live.polar.find? (·.id == r) with | some rt => rt.cls a | none => false
  | .which a => match live.which.find? (·.id == r) with | some rt => rt.cls a | none => false
  | .request a => match live.request.find? (·.id == r) with | some rt => rt.cls a | none => false
  | .standins n a => match (live.standins n).find? (·.id == r) with
      | some rt => rt.cls a | none => false
  | .standinCandidates n a => match (live.standinCandidates n).find? (·.id == r) with
      | some rt => rt.cls a | none => false
  | .orgs a => match live.orgs.find? (·.id == r) with | some rt => rt.cls a | none => false
  | .presentation a => match live.presentation.find? (·.id == r) with
      | some rt => rt.cls a | none => false
  | .joint a => match live.joint.find? (·.id == r) with | some rt => rt.cls a | none => false
  | .relational a => match live.relational.find? (·.id == r) with | some rt => rt.cls a | none => false

/-- How the live route `r` declines on a question, if it does (unregistered: declines). -/
def liveDecline (r : RouteId) : Ask → Option Decline
  | .polar a => match live.polar.find? (·.id == r) with
      | some rt => (match rt.exec a with | .decline d => some d | .answer _ => none)
      | none => some (.outsideClass "not registered")
  | .which a => match live.which.find? (·.id == r) with
      | some rt => (match rt.exec a with | .decline d => some d | .answer _ => none)
      | none => some (.outsideClass "not registered")
  | .request a => match live.request.find? (·.id == r) with
      | some rt => (match rt.exec a with | .decline d => some d | .answer _ => none)
      | none => some (.outsideClass "not registered")
  | .standins n a => match (live.standins n).find? (·.id == r) with
      | some rt => (match rt.exec a with | .decline d => some d | .answer _ => none)
      | none => some (.outsideClass "not registered")
  | .standinCandidates n a => match (live.standinCandidates n).find? (·.id == r) with
      | some rt => (match rt.exec a with | .decline d => some d | .answer _ => none)
      | none => some (.outsideClass "not registered")
  | .orgs a => match live.orgs.find? (·.id == r) with
      | some rt => (match rt.exec a with | .decline d => some d | .answer _ => none)
      | none => some (.outsideClass "not registered")
  | .presentation a => match live.presentation.find? (·.id == r) with
      | some rt => (match rt.exec a with | .decline d => some d | .answer _ => none)
      | none => some (.outsideClass "not registered")
  | .joint a => match live.joint.find? (·.id == r) with
      | some rt => (match rt.exec a with | .decline d => some d | .answer _ => none)
      | none => some (.outsideClass "not registered")
  | .relational a => match live.relational.find? (·.id == r) with
      | some rt => (match rt.exec a with | .decline d => some d | .answer _ => none)
      | none => some (.outsideClass "not registered")

/-! ## Gaps -/

inductive GapKind where
  /-- the mathematics is clear; the route is not written -/
  | missingRoute
  /-- the mathematics is not done -/
  | unfinished
  /-- not a question the route language decides -/
  | outOfScope
  deriving DecidableEq, Repr

/-- The named gaps of the public language. -/
inductive Gap where
  | invalid
  deriving DecidableEq, Repr

def Gap.all : List Gap :=
  [.invalid]

theorem Gap.mem_all (g : Gap) : g ∈ Gap.all := by cases g <;> decide

def Gap.kind : Gap → GapKind
  | .invalid => .outOfScope

def Gap.label : Gap → String
  | .invalid => "invalid"

def Gap.why : Gap → String
  | .invalid => "not a question of the language: malformed input or vocabulary out of scope; refused by validation with its reason"

/-- The library's declarations a gap rests on; each name is resolved when this
module is elaborated. -/
def Gap.leads : Gap → List Lean.Name
  | .invalid => [``Cascade.Reference.run_malformed_reason, ``Cascade.Reference.run_outOfScope_reason,
      ``Cascade.Answer.dispatch_invalid]

/-! ## Claims -/

/-- **Full coverage** of class `c` by the live route `r`. -/
structure Full (c : QClass) (r : RouteId) : Prop where
  registered : r ∈ liveIds c.setting
  passes : ∀ q, classify q = c → liveTest r q = true
  declines : ∀ q, classify q = c → ∀ d, liveDecline r q = some d → d.isSupplyOrResource = true

/-- What is claimed for a class. -/
inductive Claim (c : QClass) where
  | full (r : RouteId) (h : Full c r)
  | conditional (r : RouteId) (registered : r ∈ liveIds c.setting) (rest : Gap)
  | gap (g : Gap)

def Claim.gap? {c : QClass} : Claim c → Option Gap
  | .full _ _ => none
  | .conditional _ _ g => some g
  | .gap g => some g

def Claim.route? {c : QClass} : Claim c → Option RouteId
  | .full r _ => some r
  | .conditional r _ _ => some r
  | .gap _ => none

/-! ### Reading questions of one setting -/

theorem eq_polar_of_classify {q : Ask} {c : QClass} (h : classify q = c) (hs : c.setting = .polar) :
    ∃ a, q = .polar a := by
  have hset := classify_setting q; rw [h, hs] at hset
  cases q <;> first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | cases hset

theorem eq_which_of_classify {q : Ask} {c : QClass} (h : classify q = c) (hs : c.setting = .which) :
    ∃ a, q = .which a := by
  have hset := classify_setting q; rw [h, hs] at hset
  cases q <;> first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | cases hset

theorem eq_request_of_classify {q : Ask} {c : QClass} (h : classify q = c) (hs : c.setting = .request) :
    ∃ a, q = .request a := by
  have hset := classify_setting q; rw [h, hs] at hset
  cases q <;> first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | cases hset

theorem eq_standins_of_classify {q : Ask} {c : QClass} (h : classify q = c) (hs : c.setting = .standins) :
    ∃ n a, q = .standins n a := by
  have hset := classify_setting q; rw [h, hs] at hset
  cases q <;> first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | cases hset

theorem eq_standinCandidates_of_classify {q : Ask} {c : QClass} (h : classify q = c)
    (hs : c.setting = .standinCandidates) : ∃ n a, q = .standinCandidates n a := by
  have hset := classify_setting q; rw [h, hs] at hset
  cases q <;> first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | cases hset

theorem eq_orgs_of_classify {q : Ask} {c : QClass} (h : classify q = c) (hs : c.setting = .orgs) :
    ∃ a, q = .orgs a := by
  have hset := classify_setting q; rw [h, hs] at hset
  cases q <;> first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | cases hset

theorem eq_presentation_of_classify {q : Ask} {c : QClass} (h : classify q = c)
    (hs : c.setting = .presentation) : ∃ a, q = .presentation a := by
  have hset := classify_setting q; rw [h, hs] at hset
  cases q <;> first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | cases hset

theorem eq_joint_of_classify {q : Ask} {c : QClass} (h : classify q = c) (hs : c.setting = .joint) :
    ∃ a, q = .joint a := by
  have hset := classify_setting q; rw [h, hs] at hset
  cases q <;> first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | cases hset

theorem eq_relational_of_classify {q : Ask} {c : QClass} (h : classify q = c)
    (hs : c.setting = .relational) : ∃ a, q = .relational a := by
  have hset := classify_setting q; rw [h, hs] at hset
  cases q <;> first | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | cases hset

theorem classify_relational {a : RelationalAsk} {k : RelationalKind}
    (h : classify (.relational a) = .relational k) : relationalKind a = k := by
  simp only [classify] at h
  split at h
  · cases h
  · simp only [QClass.relational.injEq] at h; exact h

theorem classify_polar {a : PolarAsk} {f : Bool} {s : PolarShape}
    (h : classify (.polar a) = .polar f s) :
    a.I.checkWF = true ∧ a.I.checkQ a.q = true ∧ freeFamily a.I = f ∧ polarShape a.q = s := by
  simp only [classify] at h
  split at h
  · cases h
  · rename_i hv
    simp only [QClass.polar.injEq] at h
    have hv' : validatePolar a = none := by simpa using hv
    have hwf : a.I.checkWF = true := by
      by_contra hne; simp [validatePolar, hne] at hv'
    have hq : a.I.checkQ a.q = true := by
      by_contra hne; simp [validatePolar, hwf, hne] at hv'
    exact ⟨hwf, hq, h.1, h.2⟩

theorem classify_which {a : WhichAsk} {f u : Bool} (h : classify (.which a) = .which f u) :
    a.I.checkWF = true ∧ Inquiry.whichOK a.I a.qual a.body = true := by
  simp only [classify] at h
  split at h
  · cases h
  · rename_i hv
    have hv' : validateWhich a = none := by simpa using hv
    have hwf : a.I.checkWF = true := by
      by_contra hne; simp [validateWhich, hne] at hv'
    have hw : Inquiry.whichOK a.I a.qual a.body = true := by
      by_contra hne; simp [validateWhich, hwf, hne] at hv'
    exact ⟨hwf, hw⟩

/-! ### The full claims, proved for every question of the class -/

theorem full_polar_single : Full (.polar true .single) .polarOneDescription where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_polar_of_classify hq rfl
    obtain ⟨hwf, -, hf, hs⟩ := classify_polar hq
    show oneDescriptionCls a = true
    simp only [oneDescriptionCls, hf, checkWF_acyclic hwf, Bool.true_and]
    exact polarShape_single hs
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_polar_of_classify hq rfl
    obtain ⟨hwf, -, hf, hs⟩ := classify_polar hq
    have hc : oneDescriptionCls a = true := by
      simp only [oneDescriptionCls, hf, checkWF_acyclic hwf, Bool.true_and]
      exact polarShape_single hs
    obtain ⟨v, hv⟩ := oneDescription_answers a hc
    change (match oneDescriptionExec a with | .decline d => some d | .answer _ => none) = some d at hd
    rw [hv] at hd; cases hd

theorem full_polar_fragment : Full (.polar true .fragment) .polarMentioned where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_polar_of_classify hq rfl
    obtain ⟨-, -, hf, hs⟩ := classify_polar hq
    show mentionedCls a = true
    simp [mentionedCls, hf, polarShape_fragment hs]
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_polar_of_classify hq rfl
    obtain ⟨hwf, hqk, hf, hs⟩ := classify_polar hq
    change (match mentionedExec AskPolicy.default.states a with
      | .decline d => some d | .answer _ => none) = some d at hd
    split at hd
    · rename_i d' he
      cases hd
      exact mentioned_declines_resource _ a (by simp [validatePolar, hwf, hqk])
        (by simp [mentionedCls, hf, polarShape_fragment hs]) he
    · cases hd

theorem full_polar_quant : Full (.polar true .quantUnaryTop) .polarUnaryQuantifier where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_polar_of_classify hq rfl
    obtain ⟨hwf, -, hf, hs⟩ := classify_polar hq
    obtain ⟨s, φ, hsh, hu⟩ := polarShape_quantUnaryTop hs
    show unaryQuantifierCls a = true
    simp [unaryQuantifierCls, hf, checkWF_acyclic hwf, hsh, hu]
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_polar_of_classify hq rfl
    obtain ⟨hwf, -, hf, hs⟩ := classify_polar hq
    obtain ⟨s, φ, hsh, hu⟩ := polarShape_quantUnaryTop hs
    have hc : unaryQuantifierCls a = true := by
      simp [unaryQuantifierCls, hf, checkWF_acyclic hwf, hsh, hu]
    obtain ⟨v, hv⟩ := unaryQuantifier_answers a hc
    change (match unaryQuantifierExec a with | .decline d => some d | .answer _ => none) = some d at hd
    rw [hv] at hd; cases hd

theorem full_which (f u : Bool) : Full (.which f u) .whichStatus where
  registered := show RouteId.whichStatus ∈ liveIds .which by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_which_of_classify hq rfl
    obtain ⟨hwf, hw⟩ := classify_which hq
    show (a.I.checkWF && Inquiry.whichOK a.I a.qual a.body) = true
    simp [hwf, hw]
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_which_of_classify hq rfl
    change (match whichExec AskPolicy.default.states a with
      | .decline d => some d | .answer _ => none) = some d at hd
    split at hd
    · rename_i d' he; cases hd; exact whichStatus_declines_resource _ a he
    · cases hd

theorem classify_standins {n : Nat} {a : StandinAsk n} {s : Bool}
    (h : classify (.standins n a) = .standins s) : worldsWF a.worlds = true := by
  simp only [classify] at h
  split at h
  · cases h
  · rename_i hv
    have hv' : validateStandins a = none := by simpa using hv
    by_contra hne
    simp only [Bool.not_eq_true] at hne
    unfold validateStandins at hv'
    split at hv'
    · cases hv'
    · rw [hne] at hv'; simp at hv'

/-- **The stand-in route covers every validated stand-in question**: endpoints known present or
not, edges ungated or gated. -/
theorem full_standins (s : Bool) : Full (.standins s) .standinUnion where
  registered := show RouteId.standinUnion ∈ liveIds .standins by decide
  passes := by
    intro q hq
    obtain ⟨n, a, rfl⟩ := eq_standins_of_classify hq rfl
    exact classify_standins hq
  declines := by
    intro q hq d hd
    obtain ⟨n, a, rfl⟩ := eq_standins_of_classify hq rfl
    change (match standinExec AskPolicy.default.alternatives AskPolicy.default.states a with
      | .decline d => some d | .answer _ => none) = some d at hd
    split at hd
    · rename_i d' he; cases hd; exact standinUnion_declines_supply _ _ a he
    · cases hd

theorem classify_standinCandidates {n : Nat} {a : StandinAsk n}
    (h : classify (.standinCandidates n a) = .standinCandidates) : worldsWF a.worlds = true := by
  simp only [classify] at h
  split at h
  · cases h
  · rename_i hv
    have hv' : validateStandins a = none := by simpa using hv
    by_contra hne
    simp only [Bool.not_eq_true] at hne
    unfold validateStandins at hv'
    split at hv'
    · cases hv'
    · rw [hne] at hv'; simp at hv'

/-- **The candidate-endpoint route covers every validated candidate-endpoint question.** -/
theorem full_standinCandidates : Full .standinCandidates .standinCandidates where
  registered := show RouteId.standinCandidates ∈ liveIds .standinCandidates by decide
  passes := by
    intro q hq
    obtain ⟨n, a, rfl⟩ := eq_standinCandidates_of_classify hq rfl
    exact classify_standinCandidates hq
  declines := by
    intro q hq d hd
    obtain ⟨n, a, rfl⟩ := eq_standinCandidates_of_classify hq rfl
    change (match standinCandidatesExec AskPolicy.default.alternatives AskPolicy.default.states a with
      | .decline d => some d | .answer _ => none) = some d at hd
    split at hd
    · rename_i d' he; cases hd; exact standinCandidates_declines_supply _ _ a he
    · cases hd

theorem classify_orgs {a : OrgsAsk} (h : classify (.orgs a) = .orgs) : orgsCls a = true := by
  simp only [classify] at h
  split at h
  · cases h
  · rename_i hv
    have hv' : validateOrgs a = none := by simpa using hv
    by_contra hne; simp [validateOrgs, hne] at hv'

theorem full_orgs : Full .orgs .listedOrganizations where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_orgs_of_classify hq rfl
    exact classify_orgs hq
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_orgs_of_classify hq rfl
    change (match orgsExec AskPolicy.default.states a with
      | .decline d => some d | .answer _ => none) = some d at hd
    split at hd
    · rename_i d' he; cases hd; exact listedOrganizations_declines_resource _ a (classify_orgs hq) he
    · cases hd

theorem classify_presentation {a : PresentationAsk} (h : classify (.presentation a) = .presentation) :
    presentationOK a = true := by
  simp only [classify] at h
  split at h
  · cases h
  · rename_i hv
    have hv' : validatePresentation a = none := by simpa using hv
    by_contra hne; simp [validatePresentation, hne] at hv'

theorem full_presentation : Full .presentation .presentationBoolean where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_presentation_of_classify hq rfl
    exact classify_presentation hq
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_presentation_of_classify hq rfl
    obtain ⟨v, hv⟩ := presentationBoolean_answers a (classify_presentation hq)
    change (match presentationExec a with | .decline d => some d | .answer _ => none) = some d at hd
    rw [hv] at hd; cases hd

theorem classify_joint {a : JointAsk} (h : classify (.joint a) = .joint true) :
    (a.J.wf && a.J.qOK a.q) = true ∧ jointSlotFree a = true := by
  simp only [classify] at h
  split at h
  · cases h
  · rename_i hv
    simp only [QClass.joint.injEq] at h
    have hv' : validateJoint a = none := by simpa using hv
    refine ⟨?_, h⟩
    by_contra hne; simp [validateJoint, hne] at hv'

theorem full_joint : Full (.joint true) .jointInquiry where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_joint_of_classify hq rfl
    exact (classify_joint hq).2
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_joint_of_classify hq rfl
    obtain ⟨hv, hs⟩ := classify_joint hq
    change (match jointExec a with | .decline d => some d | .answer _ => none) = some d at hd
    split at hd
    · rename_i d' he; cases hd; exact jointInquiry_declines_supply a hv hs he
    · cases hd

theorem classify_joint_slots {a : JointAsk} (h : classify (.joint a) = .joint false) :
    (a.J.wf && a.J.qOK a.q) = true ∧ jointSlotFree a = false := by
  simp only [classify] at h
  split at h
  · cases h
  · rename_i hv
    simp only [QClass.joint.injEq] at h
    have hv' : validateJoint a = none := by simpa using hv
    refine ⟨?_, h⟩
    by_contra hne; simp [validateJoint, hne] at hv'

/-- **The completion-relative joint route covers every validated joint question whose
constraints use domain slots.**  Its declines are missing, unusable, unfaithful or unresolved
supplied meaning: a full claim is not a claim that every such question is adequate. -/
theorem full_joint_slots : Full (.joint false) .jointCompletionRelative where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_joint_of_classify hq rfl
    rfl
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_joint_of_classify hq rfl
    obtain ⟨hv, -⟩ := classify_joint_slots hq
    change (match jointSlotsExec a with | .decline d => some d | .answer _ => none) = some d at hd
    split at hd
    · rename_i d' he; cases hd; exact jointCompletionRelative_declines_supply a hv he
    · cases hd

theorem full_polar_qualified : Full (.polar true .quantUnaryQualified) .polarQualified where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_polar_of_classify hq rfl
    obtain ⟨hwf, -, hf, hs⟩ := classify_polar hq
    obtain ⟨s', κ, φ, hk, hu⟩ := polarShape_quantUnaryQualified hs
    show qualifiedCls a = true
    simp only [qualifiedCls, hf, checkWF_acyclic hwf, hk, hu, Bool.true_and]
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_polar_of_classify hq rfl
    obtain ⟨hwf, -, hf, hs⟩ := classify_polar hq
    obtain ⟨s', κ, φ, hk, hu⟩ := polarShape_quantUnaryQualified hs
    have hc : qualifiedCls a = true := by
      simp only [qualifiedCls, hf, checkWF_acyclic hwf, hk, hu, Bool.true_and]
    obtain ⟨v, hv⟩ := qualified_answers a hc
    change (match qualifiedExec a with | .decline d => some d | .answer _ => none) = some d at hd
    rw [hv] at hd; cases hd

/-- **The relevance-closure route covers every validated polar class.** -/
theorem full_polar_closure (f : Bool) (s : PolarShape) : Full (.polar f s) .polarClosure where
  registered := show RouteId.polarClosure ∈ liveIds .polar by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_polar_of_classify hq rfl
    obtain ⟨hwf, -, -, -⟩ := classify_polar hq
    show closureCls a = true
    exact checkWF_acyclic hwf
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_polar_of_classify hq rfl
    obtain ⟨hwf, -, -, -⟩ := classify_polar hq
    change (match closureExec AskPolicy.default.states AskPolicy.default.work a with
      | .decline d => some d | .answer _ => none) = some d at hd
    split at hd
    · rename_i d' he; cases hd; exact closure_declines_resource _ _ a he
    · cases hd

/-- **The prepared-closure route covers every validated request**, of the direct shape or not.
(On direct-shaped requests the counted direct route is tried first.) -/
theorem full_request (d : Bool) : Full (.request d) .requestPreparedClosure where
  registered := show RouteId.requestPreparedClosure ∈ liveIds .request by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_request_of_classify hq rfl
    rfl
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_request_of_classify hq rfl
    change (match preparedClosureExec AskPolicy.default.states a with
      | .decline d => some d | .answer _ => none) = some d at hd
    split at hd
    · rename_i d' he; cases hd; exact preparedClosure_declines_supply _ a he
    · cases hd

/-! ### Relational questions -/

theorem relationalKind_cls (a : RelationalAsk) :
    (relationalKind a = .listed → relationalListedCls a = true) ∧
    (relationalKind a = .extremal → relationalExtremalCls a = true) ∧
    (relationalKind a = .general → relationalEnumeratedCls a = true) := by
  rcases a with ⟨ar, cs, fam, q⟩
  cases fam with
  | listed L => simp [relationalKind, relationalListedCls]
  | interval V =>
    by_cases h : V.extremalApplies q = true <;>
      simp [relationalKind, relationalExtremalCls, relationalEnumeratedCls, h]

theorem full_relational_listed : Full (.relational .listed) .relationalListed where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_relational_of_classify hq rfl
    exact (relationalKind_cls a).1 (classify_relational hq)
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_relational_of_classify hq rfl
    obtain ⟨v, hv⟩ := relationalListed_answers a ((relationalKind_cls a).1 (classify_relational hq))
    change (match relationalListedExec a with | .decline d => some d | .answer _ => none) = some d at hd
    rw [hv] at hd; cases hd

theorem full_relational_extremal : Full (.relational .extremal) .relationalExtremal where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_relational_of_classify hq rfl
    exact (relationalKind_cls a).2.1 (classify_relational hq)
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_relational_of_classify hq rfl
    obtain ⟨v, hv⟩ := relationalExtremal_answers a ((relationalKind_cls a).2.1 (classify_relational hq))
    change (match relationalExtremalExec a with | .decline d => some d | .answer _ => none) = some d at hd
    rw [hv] at hd; cases hd

/-- **The enumeration route covers the remaining interval supply**; it declines only at the
open-tuple allowance. -/
theorem full_relational_general : Full (.relational .general) .relationalEnumerated where
  registered := by decide
  passes := by
    intro q hq
    obtain ⟨a, rfl⟩ := eq_relational_of_classify hq rfl
    exact (relationalKind_cls a).2.2 (classify_relational hq)
  declines := by
    intro q hq d hd
    obtain ⟨a, rfl⟩ := eq_relational_of_classify hq rfl
    have hc := (relationalKind_cls a).2.2 (classify_relational hq)
    change (match relationalEnumeratedExec AskPolicy.default.openTuples a with
      | .decline d => some d | .answer _ => none) = some d at hd
    split at hd
    · rename_i d' he; cases hd; exact relationalEnumerated_declines_resource _ a hc he
    · cases hd

/-! ## The coverage account -/

/-- **The coverage of every class of the public language.** -/
def coverage : (c : QClass) → Claim c
  | .polarInvalid => .gap .invalid
  | .polar true .single => .full .polarOneDescription full_polar_single
  | .polar true .fragment => .full .polarMentioned full_polar_fragment
  | .polar true .quantUnaryTop => .full .polarUnaryQuantifier full_polar_quant
  | .polar true .withLaw => .full .polarClosure (full_polar_closure true .withLaw)
  | .polar true .withExists => .full .polarClosure (full_polar_closure true .withExists)
  | .polar true .quantUnaryQualified => .full .polarQualified full_polar_qualified
  | .polar true .quantOther => .full .polarClosure (full_polar_closure true .quantOther)
  | .polar false s => .full .polarClosure (full_polar_closure false s)
  | .whichInvalid => .gap .invalid
  | .which f u => .full .whichStatus (full_which f u)
  | .requestInvalid => .gap .invalid
  | .request d => .full .requestPreparedClosure (full_request d)
  | .standinsInvalid => .gap .invalid
  | .standins s => .full .standinUnion (full_standins s)
  | .standinCandidatesInvalid => .gap .invalid
  | .standinCandidates => .full .standinCandidates full_standinCandidates
  | .orgsInvalid => .gap .invalid
  | .orgs => .full .listedOrganizations full_orgs
  | .presentationInvalid => .gap .invalid
  | .presentation => .full .presentationBoolean full_presentation
  | .jointInvalid => .gap .invalid
  | .joint true => .full .jointInquiry full_joint
  | .joint false => .full .jointCompletionRelative full_joint_slots
  | .relationalInvalid => .gap .invalid
  | .relational .listed => .full .relationalListed full_relational_listed
  | .relational .extremal => .full .relationalExtremal full_relational_extremal
  | .relational .general => .full .relationalEnumerated full_relational_general

/-- The reference fallback of the live registry that may answer a class under its allowance.
Not coverage. -/
def fallbackFor : QClass → Option RouteId
  | .polar _ _ => some .polarReference
  | .which _ _ => some .whichReference
  | .request _ => some .requestPrepared
  | _ => none

/-! ## Checks, decided in the kernel -/

def Setting.all : List Setting :=
  [.polar, .which, .request, .standins, .standinCandidates, .orgs, .presentation, .joint, .relational]

/-- Every live registry has distinct identifiers, each of its own setting. -/
theorem registries_consistent :
    Setting.all.all (fun s => decide ((liveIds s).Nodup) && (liveIds s).all (·.setting == s)) = true := by
  decide

/-- Every gap is the claim, or the remainder, of some class. -/
theorem gaps_used : Gap.all.all (fun g => QClass.all.any fun c => (coverage c).gap? == some g) = true := by
  decide

/-- Every fallback named is registered in the live registry of its class. -/
theorem fallbacks_live :
    QClass.all.all (fun c => match fallbackFor c with
      | some r => (liveIds c.setting).contains r && r.isFallback | none => true) = true := by
  decide

/-- The strict policy's request registry holds the direct route and the prepared closure. -/
theorem strict_request_routes :
    ((Registries.ofPolicy AskPolicy.strict).request.map (·.id)) =
      [.requestDirect, .requestPreparedClosure] := by
  decide

/-- The default request registry: the direct route, the prepared closure, then the fallback. -/
theorem default_request_routes :
    liveIds .request = [.requestDirect, .requestPreparedClosure, .requestPrepared] := by
  decide

/-- The strict policy's polar registry holds the question-directed routes only. -/
theorem strict_polar_routes :
    ((Registries.ofPolicy AskPolicy.strict).polar.map (·.id)) =
      [.polarOneDescription, .polarUnaryQuantifier, .polarQualified, .polarMentioned, .polarClosure] := by
  decide

/-! ## Counts, for the record -/

def isFullB {c : QClass} : Claim c → Bool | .full _ _ => true | _ => false
def isConditionalB {c : QClass} : Claim c → Bool | .conditional _ _ _ => true | _ => false
def isInvalidClass : QClass → Bool
  | .polarInvalid | .whichInvalid | .requestInvalid | .standinsInvalid | .standinCandidatesInvalid
  | .orgsInvalid | .presentationInvalid | .jointInvalid | .relationalInvalid => true
  | _ => false

/-- 39 classes; 30 of them are questions (9 are validation refusals); all 30 are fully covered
by question-directed routes, none conditionally, and none is a named gap.  A full claim is not a
cost claim, and for the joint classes it includes declines for unresolved supplied meaning. -/
theorem coverage_counts :
    QClass.all.length = 39 ∧
    (QClass.all.filter (fun c => !isInvalidClass c)).length = 30 ∧
    (QClass.all.filter (fun c => isFullB (coverage c))).length = 30 ∧
    (QClass.all.filter (fun c => isConditionalB (coverage c))).length = 0 ∧
    (QClass.all.filter (fun c => !isInvalidClass c && !isFullB (coverage c) &&
      !isConditionalB (coverage c))).length = 0 := by
  decide

end Cascade.Answer
