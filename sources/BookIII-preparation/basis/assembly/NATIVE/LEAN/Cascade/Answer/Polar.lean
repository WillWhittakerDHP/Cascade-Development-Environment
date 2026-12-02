import Cascade.Answer.Contract
import Cascade.Answer.RouteId
import Cascade.Answer.View
import Cascade.Answer.Unary
import Cascade.DescriptionCount
import Inquiry.Locality
import Inquiry.Closure

/-!
# Cascade.Answer.Polar — certified routes for polar questions about one interpreted organization

A polar question `⟨presup, body⟩` about an input `I` has one correct answer, the declarative
verdict `Cascade.semanticAnswer I q` (`PolarCorrect`, functional: `polarCorrect_functional`).
Each route below is a `Cascade.Answer.Route` whose agreement theorem targets that verdict; no
agreement theorem uses another.

| route | class test (executable) | procedure | agreement |
|---|---|---|---|
| `oneDescriptionRoute` | free family, acyclic organization, presupposition `tt`, body a unary reference formula about one literal description | global guard, then one evaluation per candidate of that description | `oneDescription_agree` (`semanticAnswer_oneDescription`) |
| `unaryQuantifierRoute` | free family, acyclic organization, exactly `⟨tt, someQ tt φ⟩` or `⟨tt, allQ tt φ⟩`, `φ` unary reference | global guard, then the description-count interval | `unaryQuantifier_agree` (`Cascade.DescriptionCount.possibleCount_interval`) |
| `qualifiedRoute` | free family, acyclic organization, exactly `⟨tt, someQ κ φ⟩` or `⟨tt, allQ κ φ⟩`, `κ` and `φ` unary reference | global guard, then the description-count interval of `κ ∧ φ` (some) or `¬κ ∨ φ` (every) | `qualified_agree` (`semanticAnswer_someQ`, `semanticAnswer_allQ`, `unaryQuantifierPoss_eq`) |
| `mentionedRoute n` | free family, question in the mention fragment | global guard, then `Cascade.Reference.run` on `mentionView` with state allowance `n` | `mentioned_agree` (`semanticAnswer_mentionView`) |
| `closureRoute n w` | acyclic organization (every validated question) | `Inquiry.closureRunW`: apparent couplings eliminated under the polarity certificate, then one frontier search on the answer variable's component and one on the rest (the separated guard), each with state allowance `n`, both together with counted-work allowance `w` | `closure_agree` (`Inquiry.closureRunW_sound`) |
| `separatedRoute n` | well formed, and the separation check `Inquiry.sepOK` passes on the computed component | `Inquiry.localVerdict` (a full guard search, then the reference search on the component), allowance `n` | `separated_agree` (`Inquiry.local_eq_semanticAnswer`) |
| `referenceRoute n w` | every question | `Cascade.Reference.run` with state allowance `n`, its search with counted-work allowance `w` (`Cascade.Reference.runWStats`) | `reference_agree` (`Cascade.Reference.run_sound`, `Cascade.Reference.runWStats_verdict`) |

The routes `oneDescriptionRoute`, `unaryQuantifierRoute` and `qualifiedRoute` never decline once
their class test passes (`oneDescription_answers`, `unaryQuantifier_answers`, `qualified_answers`);
`mentionedRoute` declines only at its state allowance and `closureRoute` only at its state or
counted-work allowance (`mentioned_declines_resource`, `closure_declines_resource`); a stop names
the allowance that caused it.  The separated route's guard is a full search of
the input, measured to cost as much as the reference or more; it is therefore not in the default
registry (`Cascade.Answer.Registries`).

Validation (`validatePolar`) refuses malformed input and out-of-scope vocabulary before any route
runs, with the reasons of `Cascade.Reference.run`.
-/

namespace Cascade.Answer
open Cascade

/-- A polar question about one interpreted organization. -/
structure PolarAsk where
  I : Input
  q : Question

/-- Correctness for the polar setting: the declarative verdict. -/
def PolarCorrect (a : PolarAsk) (v : Verdict) : Prop := v = semanticAnswer a.I a.q

theorem polarCorrect_functional : ∀ a v w, PolarCorrect a v → PolarCorrect a w → v = w := by
  intro a v w h1 h2; rw [h1, h2]

/-- Validation, with the reasons of `Cascade.Reference.run`. -/
def validatePolar (a : PolarAsk) : Option Decline :=
  if a.I.checkWF then
    if a.I.checkQ a.q then none
    else some (.outOfScope "unbound variable, undeclared description, blob out of range, or law call out of range")
  else some (.malformed "input not well formed (Cascade.Input.checkWF)")

/-- Reading a reference outcome as a route outcome; `stage` names the search that ran.  An
`exhausted` outcome carries the allowance the search was given. -/
def ofOutcome (stage : String) : Outcome → RouteOut Verdict
  | .verdict v => .answer v
  | .exhausted k _ => .decline (.resource stage k)
  | .unsupported (.malformed s) => .decline (.malformed s)
  | .unsupported (.outOfScope s) => .decline (.outOfScope s)
  | .unsupported (.unsupportedQuestion s) => .decline (.unsupported s)

theorem ofOutcome_answer {stage : String} {o : Outcome} {v : Verdict}
    (h : ofOutcome stage o = .answer v) : o = .verdict v := by
  cases o with
  | verdict v' => simp only [ofOutcome, RouteOut.answer.injEq] at h; rw [h]
  | exhausted k i => simp [ofOutcome] at h
  | unsupported r => cases r <;> simp [ofOutcome] at h

/-! ## A question about one description -/

/-- The possible answers of the region view. -/
def regionPoss (I : Input) (d : Nat) (φ : Fml) : Poss :=
  ⟨(I.candOf d).any (uev I.org · φ), (I.candOf d).any (fun c => !uev I.org c φ), false⟩

theorem semanticAnswer_oneDescription {I : Input} {d : Nat} {φ : Fml} (hf : freeFamily I = true)
    (hg : globalGuard I = true) (hc : I.org.H.acyclicCheck = true) (hu : uf φ = true) :
    semanticAnswer I ⟨.tt, inst d φ⟩ = Verdict.ofPoss (regionPoss I d φ) := by
  have hans : ∀ W, answerOf I ⟨.tt, inst d φ⟩ W = if uev I.org (W.ref d) φ then .yes else .no := by
    intro W
    unfold answerOf
    have h1 : fsem I W I.laws [] Fml.tt := by rw [fsem]; trivial
    have h2 := (fsem_inst I W I.laws [] d φ hu).trans (uev_iff I.org hc _ φ hu).symm
    by_cases hb : uev I.org (W.ref d) φ = true
    · simp [h1, h2.mpr hb, hb]
    · simp only [Bool.not_eq_true] at hb
      have : ¬ fsem I W I.laws [] (inst d φ) := fun h => by rw [h2.mp h] at hb; cases hb
      simp [h1, this, hb]
  -- a world realizing any candidate of `d`
  classical
  let realize (c : Option Nat) : World :=
    ⟨fun x => if x = d then c else pick I x, fun _ => true, fun _ _ => false⟩
  have hreal : ∀ c ∈ I.candOf d, Admissible I (realize c) ∧ (realize c).ref d = c := by
    intro c hc'
    refine ⟨(admissible_freeFamily_iff hf _).mpr ⟨fun x => ?_, fun _ _ _ _ => rfl⟩, by simp [realize]⟩
    by_cases hx : x = d
    · subst hx; simp [realize, hc']
    · simp only [realize, hx, ↓reduceIte]; exact pick_mem hg x
  rw [semanticAnswer]
  congr 1
  unfold possSem regionPoss
  congr 1
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true]
    constructor
    · rintro ⟨W, hW, he⟩
      rw [hans] at he
      refine ⟨W.ref d, hW.dom d, ?_⟩
      split at he
      · assumption
      · cases he
    · rintro ⟨c, hc', hb⟩
      obtain ⟨hadm, href⟩ := hreal c hc'
      exact ⟨_, hadm, by rw [hans, href, hb]; rfl⟩
  · rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true]
    constructor
    · rintro ⟨W, hW, he⟩
      rw [hans] at he
      refine ⟨W.ref d, hW.dom d, ?_⟩
      split at he
      · cases he
      · rename_i hb; simpa using hb
    · rintro ⟨c, hc', hb⟩
      obtain ⟨hadm, href⟩ := hreal c hc'
      exact ⟨_, hadm, by rw [hans, href]; simp at hb; simp [hb]⟩
  · apply @decide_eq_false _ (Classical.propDecidable _)
    rintro ⟨W, _, he⟩
    rw [hans] at he
    split at he <;> cases he

def oneDescriptionCls (a : PolarAsk) : Bool :=
  freeFamily a.I && a.I.org.H.acyclicCheck && (a.q.presup matches .tt) && (unaryForm a.q.body).isSome

def oneDescriptionExec (a : PolarAsk) : RouteOut Verdict :=
  match unaryForm a.q.body with
  | none => .decline (.outsideClass "body is not a unary formula about one description")
  | some (d, φ) =>
    if globalGuardFast a.I then .answer (Verdict.ofPoss (regionPoss a.I d φ)) else .answer .noAdmissible

theorem oneDescription_agree (a : PolarAsk) (v : Verdict) (hp : oneDescriptionCls a = true)
    (h : oneDescriptionExec a = .answer v) : PolarCorrect a v := by
  unfold oneDescriptionCls at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hf, hc⟩, hpre⟩, -⟩ := hp
  have hq : a.q.presup = .tt := by
    revert hpre; cases a.q.presup <;> simp
  unfold oneDescriptionExec at h
  simp only [globalGuardFast_eq] at h
  unfold PolarCorrect
  split at h
  · cases h
  · rename_i d φ hform
    obtain ⟨hu, hinst⟩ := unaryForm_spec hform
    have hqe : a.q = ⟨.tt, inst d φ⟩ := by
      rcases hqa : a.q with ⟨p, b⟩
      rw [hqa] at hq hinst; simp only at hq hinst; rw [hq, hinst]
    cases hg : globalGuard a.I with
    | false =>
      simp only [hg, Bool.false_eq_true, ↓reduceIte, RouteOut.answer.injEq] at h
      rw [← h, semanticAnswer_guard_false hg]
    | true =>
      simp only [hg, ↓reduceIte, RouteOut.answer.injEq] at h
      rw [← h, hqe, semanticAnswer_oneDescription hf hg hc hu]

/-- On its class the route always answers. -/
theorem oneDescription_answers (a : PolarAsk) (hp : oneDescriptionCls a = true) :
    ∃ v, oneDescriptionExec a = .answer v := by
  unfold oneDescriptionCls at hp
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hp
  obtain ⟨-, ⟨d, φ⟩, hform⟩ := hp
  unfold oneDescriptionExec
  rw [hform]
  dsimp only
  split <;> exact ⟨_, rfl⟩

/-- **The one-description route.** -/
def oneDescriptionRoute : Route RouteId PolarAsk Verdict PolarCorrect where
  id := .polarOneDescription
  Pre := fun a => oneDescriptionCls a = true
  cls := oneDescriptionCls
  cls_sound := fun _ h => h
  exec := oneDescriptionExec
  agree := oneDescription_agree

/-! ## "Does some / every description satisfy φ?" -/

section
open Cascade.DescriptionCount
/-- The quantified shape: `⟨tt, someQ tt φ⟩` (`some? = true`) or `⟨tt, allQ tt φ⟩`. -/
def quantShape : Question → Option (Bool × Fml)
  | ⟨.tt, .someQ .tt φ⟩ => some (true, φ)
  | ⟨.tt, .allQ .tt φ⟩ => some (false, φ)
  | _ => none

def unaryQuantifierCls (a : PolarAsk) : Bool :=
  freeFamily a.I && a.I.org.H.acyclicCheck &&
    match quantShape a.q with
    | some (_, φ) => uf φ
    | none => false

/-- The possible answers computed from the interval. -/
def unaryQuantifierPoss (I : Input) (some? : Bool) (φ : Fml) : Poss :=
  if some? then ⟨decide (1 ≤ countHi I φ), decide (countLo I φ = 0), false⟩
  else ⟨decide (countHi I φ = I.nDesc), decide (countLo I φ < I.nDesc), false⟩

def unaryQuantifierExec (a : PolarAsk) : RouteOut Verdict :=
  match quantShape a.q with
  | none => .decline (.outsideClass "not ⟨tt, someQ tt φ⟩ or ⟨tt, allQ tt φ⟩")
  | some (s, φ) =>
    if globalGuardFast a.I then .answer (Verdict.ofPoss (unaryQuantifierPoss a.I s φ)) else .answer .noAdmissible

theorem quantShape_spec {q : Question} {s : Bool} {φ : Fml} (h : quantShape q = some (s, φ)) :
    q = (if s then ⟨.tt, .someQ .tt φ⟩ else ⟨.tt, .allQ .tt φ⟩) := by
  rcases q with ⟨presup, body⟩
  unfold quantShape at h
  split at h <;> simp_all

theorem fsem_tt (I : Input) (W : World) (L : List Law) (env : List Nat) : fsem I W L env .tt := by
  rw [fsem]; trivial

/-- **The interval answers a top-level quantifier** over a free, guarded family: the possible
answers read off the description-count interval of `φ` are those of the question. -/
theorem unaryQuantifierPoss_eq {I : Input} {q : Question} {s : Bool} {φ : Fml}
    (hf : freeFamily I = true) (hc : I.org.H.acyclicCheck = true) (hs : uf φ = true)
    (hg : globalGuard I = true)
    (hq : q = (if s then ⟨.tt, .someQ .tt φ⟩ else ⟨.tt, .allQ .tt φ⟩)) :
    Verdict.ofPoss (unaryQuantifierPoss I s φ) = semanticAnswer I q := by
  rw [semanticAnswer]
  congr 1
  symm
  have hint := possibleCount_interval hf hg hc hs
  have hle : countLo I φ ≤ countHi I φ := by
    obtain ⟨W, hW⟩ := freeFamily_admissible_of_guard hf hg
    exact le_trans ((hint _).mp ⟨W, hW, rfl⟩).1 ((hint _).mp ⟨W, hW, rfl⟩).2
  have hhi : countHi I φ ≤ I.nDesc := cntR_le _ _
  -- possible answers of the polar question in terms of possible counts
  have ans : ∀ W, answerOf I q W =
      (if (if s then 1 ≤ countOf I φ W else countOf I φ W = I.nDesc) then .yes else .no) := by
    intro W
    unfold answerOf
    rw [hq]
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, fsem_tt, allQ_iff_count]
    · simp only [↓reduceIte, fsem_tt, someQ_iff_count]
  have poss_iff : ∀ ans0 : Ans, PossibleAns I q ans0 ↔
      ∃ k, PossibleCount I φ k ∧
        ans0 = (if (if s then 1 ≤ k else k = I.nDesc) then .yes else .no) := by
    intro ans0
    constructor
    · rintro ⟨W, hW, rfl⟩; exact ⟨_, ⟨W, hW, rfl⟩, ans W⟩
    · rintro ⟨k, ⟨W, hW, rfl⟩, rfl⟩; exact ⟨W, hW, ans W⟩
  unfold possSem unaryQuantifierPoss
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte] at poss_iff ⊢
    congr 1
    · apply decide_eq_decide.mpr
      rw [poss_iff]
      constructor
      · rintro ⟨k, hk, he⟩
        by_cases hk' : k = I.nDesc <;> simp [hk'] at he
        have := (hint k).mp hk; omega
      · intro h; exact ⟨I.nDesc, (hint _).mpr ⟨by omega, by omega⟩, by simp⟩
    · apply decide_eq_decide.mpr
      rw [poss_iff]
      constructor
      · rintro ⟨k, hk, he⟩
        by_cases hk' : k = I.nDesc <;> simp [hk'] at he
        have := (hint k).mp hk; omega
      · intro h
        exact ⟨countLo I φ, (hint _).mpr ⟨le_rfl, hle⟩, by simp; omega⟩
    · apply @decide_eq_false _ (Classical.propDecidable _)
      rw [poss_iff]
      rintro ⟨k, _, he⟩
      by_cases hk' : k = I.nDesc <;> simp [hk'] at he
  · simp only [↓reduceIte] at poss_iff ⊢
    congr 1
    · apply decide_eq_decide.mpr
      rw [poss_iff]
      constructor
      · rintro ⟨k, hk, he⟩
        by_cases hk' : 1 ≤ k <;> simp [hk'] at he
        have := (hint k).mp hk; omega
      · intro h; exact ⟨countHi I φ, (hint _).mpr ⟨hle, le_rfl⟩, by simp; omega⟩
    · apply decide_eq_decide.mpr
      rw [poss_iff]
      constructor
      · rintro ⟨k, hk, he⟩
        by_cases hk' : 1 ≤ k <;> simp [hk'] at he
        have := (hint k).mp hk; omega
      · intro h; exact ⟨0, (hint _).mpr ⟨by omega, by omega⟩, by simp⟩
    · apply @decide_eq_false _ (Classical.propDecidable _)
      rw [poss_iff]
      rintro ⟨k, _, he⟩
      by_cases hk' : 1 ≤ k <;> simp [hk'] at he

theorem unaryQuantifier_agree (a : PolarAsk) (v : Verdict) (hp : unaryQuantifierCls a = true)
    (h : unaryQuantifierExec a = .answer v) : PolarCorrect a v := by
  unfold unaryQuantifierCls at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨hf, hc⟩, hs⟩ := hp
  unfold unaryQuantifierExec at h
  simp only [globalGuardFast_eq] at h
  unfold PolarCorrect
  split at h
  · cases h
  · rename_i s φ hsh
    rw [hsh] at hs
    simp only at hs
    cases hg : globalGuard a.I with
    | false =>
      simp only [hg, Bool.false_eq_true, ↓reduceIte, RouteOut.answer.injEq] at h
      rw [← h, semanticAnswer_guard_false hg]
    | true =>
      simp only [hg, ↓reduceIte, RouteOut.answer.injEq] at h
      rw [← h]
      exact unaryQuantifierPoss_eq hf hc hs hg (quantShape_spec hsh)

end

/-- On its class the route always answers. -/
theorem unaryQuantifier_answers (a : PolarAsk) (hp : unaryQuantifierCls a = true) :
    ∃ v, unaryQuantifierExec a = .answer v := by
  unfold unaryQuantifierCls at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨-, hs⟩ := hp
  unfold unaryQuantifierExec
  split
  · rename_i hn; rw [hn] at hs; simp at hs
  · split <;> exact ⟨_, rfl⟩

/-- **The unary-quantifier route.** -/
def unaryQuantifierRoute : Route RouteId PolarAsk Verdict PolarCorrect where
  id := .polarUnaryQuantifier
  Pre := fun a => unaryQuantifierCls a = true
  cls := unaryQuantifierCls
  cls_sound := fun _ h => h
  exec := unaryQuantifierExec
  agree := unaryQuantifier_agree

/-! ## A qualified top-level quantifier -/

/-- `⟨tt, someQ κ φ⟩` (`true`) or `⟨tt, allQ κ φ⟩` (`false`). -/
def qualKind : Question → Option (Bool × Fml × Fml)
  | ⟨.tt, .someQ κ φ⟩ => some (true, κ, φ)
  | ⟨.tt, .allQ κ φ⟩ => some (false, κ, φ)
  | _ => none

/-- The unary predicate a qualified quantifier counts: `κ ∧ φ` for `some`, `¬κ ∨ φ` for `every`. -/
def qualPred : Bool → Fml → Fml → Fml
  | true, κ, φ => .and κ φ
  | false, κ, φ => .or (.not κ) φ

theorem qualKind_spec {q : Question} {s : Bool} {κ φ : Fml} (h : qualKind q = some (s, κ, φ)) :
    q = (if s then ⟨.tt, .someQ κ φ⟩ else ⟨.tt, .allQ κ φ⟩) := by
  rcases q with ⟨presup, body⟩
  unfold qualKind at h
  split at h <;> simp_all

/-- Equal answers in every interpretation give equal semantic answers. -/
theorem semanticAnswer_congr (I : Input) {q q' : Question} (h : ∀ W, answerOf I q W = answerOf I q' W) :
    semanticAnswer I q = semanticAnswer I q' := by
  have : ∀ a, PossibleAns I q a ↔ PossibleAns I q' a := fun a =>
    ⟨fun ⟨W, hW, e⟩ => ⟨W, hW, (h W).symm.trans e⟩, fun ⟨W, hW, e⟩ => ⟨W, hW, (h W).trans e⟩⟩
  unfold semanticAnswer possSem
  congr 1
  congr 1 <;> exact decide_eq_decide.mpr (this _)

/-- Bodies equivalent in every interpretation give equal semantic answers. -/
theorem semanticAnswer_body_congr (I : Input) (pre p p' : Fml)
    (e : ∀ W, fsem I W I.laws [] p ↔ fsem I W I.laws [] p') :
    semanticAnswer I ⟨pre, p⟩ = semanticAnswer I ⟨pre, p'⟩ := by
  apply semanticAnswer_congr
  intro W
  unfold answerOf
  by_cases h0 : fsem I W I.laws [] pre
  · by_cases h1 : fsem I W I.laws [] p
    · have h2 := (e W).mp h1; simp [h0, h1, h2]
    · have h2 : ¬ fsem I W I.laws [] p' := fun h => h1 ((e W).mpr h); simp [h0, h1, h2]
  · simp [h0]

/-- **A qualified `some` is the unqualified `some` of `κ ∧ φ`.** -/
theorem semanticAnswer_someQ (I : Input) (κ φ : Fml) :
    semanticAnswer I ⟨.tt, .someQ κ φ⟩ = semanticAnswer I ⟨.tt, .someQ .tt (.and κ φ)⟩ := by
  apply semanticAnswer_body_congr
  intro W
  rw [fsem, fsem]
  constructor
  · rintro ⟨x, hx, h1, h2⟩; exact ⟨x, hx, by rw [fsem]; trivial, by rw [fsem]; exact ⟨h1, h2⟩⟩
  · rintro ⟨x, hx, -, h⟩; rw [fsem] at h; exact ⟨x, hx, h.1, h.2⟩

/-- **A qualified `every` is the unqualified `every` of `¬κ ∨ φ`**; an empty qualification makes
it vacuously true. -/
theorem semanticAnswer_allQ (I : Input) (κ φ : Fml) :
    semanticAnswer I ⟨.tt, .allQ κ φ⟩ = semanticAnswer I ⟨.tt, .allQ .tt (.or (.not κ) φ)⟩ := by
  apply semanticAnswer_body_congr
  intro W
  rw [fsem, fsem]
  constructor
  · intro h x hx _
    rw [fsem]
    by_cases hk : fsem I W I.laws [x] κ
    · exact Or.inr (h x hx hk)
    · left; rw [fsem]; exact hk
  · intro h x hx hk
    have := h x hx (by rw [fsem]; trivial)
    rw [fsem] at this
    rcases this with h1 | h1
    · rw [fsem] at h1; exact absurd hk h1
    · exact h1

def qualifiedCls (a : PolarAsk) : Bool :=
  freeFamily a.I && a.I.org.H.acyclicCheck &&
    match qualKind a.q with
    | some (_, κ, φ) => uf κ && uf φ
    | none => false

def qualifiedExec (a : PolarAsk) : RouteOut Verdict :=
  match qualKind a.q with
  | none => .decline (.outsideClass "not ⟨tt, someQ κ φ⟩ or ⟨tt, allQ κ φ⟩")
  | some (s, κ, φ) =>
    if globalGuardFast a.I then .answer (Verdict.ofPoss (unaryQuantifierPoss a.I s (qualPred s κ φ)))
    else .answer .noAdmissible

theorem uf_qualPred (s : Bool) {κ φ : Fml} (h1 : uf κ = true) (h2 : uf φ = true) :
    uf (qualPred s κ φ) = true := by
  cases s <;> simp [qualPred, uf, h1, h2]

theorem qualified_agree (a : PolarAsk) (v : Verdict) (hp : qualifiedCls a = true)
    (h : qualifiedExec a = .answer v) : PolarCorrect a v := by
  unfold qualifiedCls at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨⟨hf, hc⟩, hk⟩ := hp
  unfold qualifiedExec at h
  simp only [globalGuardFast_eq] at h
  unfold PolarCorrect
  split at h
  · cases h
  · rename_i s κ φ hq
    rw [hq] at hk
    simp only [Bool.and_eq_true] at hk
    have hu := uf_qualPred s hk.1 hk.2
    have hsem : semanticAnswer a.I a.q = semanticAnswer a.I (if s then ⟨.tt, .someQ .tt (qualPred s κ φ)⟩
        else ⟨.tt, .allQ .tt (qualPred s κ φ)⟩) := by
      rw [qualKind_spec hq]
      cases s
      · exact semanticAnswer_allQ a.I κ φ
      · exact semanticAnswer_someQ a.I κ φ
    rw [hsem]
    cases hg : globalGuard a.I with
    | false =>
      simp only [hg, Bool.false_eq_true, ↓reduceIte, RouteOut.answer.injEq] at h
      rw [← h, semanticAnswer_guard_false hg]
    | true =>
      simp only [hg, ↓reduceIte, RouteOut.answer.injEq] at h
      rw [← h]
      exact unaryQuantifierPoss_eq hf hc hu hg rfl

/-- On its class the route always answers. -/
theorem qualified_answers (a : PolarAsk) (hp : qualifiedCls a = true) :
    ∃ v, qualifiedExec a = .answer v := by
  unfold qualifiedCls at hp
  simp only [Bool.and_eq_true] at hp
  unfold qualifiedExec
  split
  · rename_i hn; rw [hn] at hp; simp at hp
  · split <;> exact ⟨_, rfl⟩

/-- **The qualified-quantifier route.** -/
def qualifiedRoute : Route RouteId PolarAsk Verdict PolarCorrect where
  id := .polarQualified
  Pre := fun a => qualifiedCls a = true
  cls := qualifiedCls
  cls_sound := fun _ h => h
  exec := qualifiedExec
  agree := qualified_agree

/-! ## A question about the mentioned descriptions -/

/-- The mentioned-descriptions procedure, with state allowance `n` for the search on the view. -/
def mentionedExec (n : Nat) (a : PolarAsk) : RouteOut Verdict :=
  if globalGuardFast a.I then
    ofOutcome "reference search on the mention view" (Reference.run (mentionView a.I a.q) (.polar a.q) (some n))
  else .answer .noAdmissible

def mentionedCls (a : PolarAsk) : Bool := freeFamily a.I && qfQ a.q

theorem mentioned_cls_sound (a : PolarAsk) (h : mentionedCls a = true) :
    freeFamily a.I = true ∧ qfQ a.q = true := by
  simpa [mentionedCls] using h

theorem mentioned_agree (n : Nat) (a : PolarAsk) (v : Verdict)
    (hp : freeFamily a.I = true ∧ qfQ a.q = true) (h : mentionedExec n a = .answer v) :
    PolarCorrect a v := by
  unfold mentionedExec at h
  rw [globalGuardFast_eq] at h
  unfold PolarCorrect
  cases hg : globalGuard a.I with
  | true =>
    rw [hg, if_pos rfl] at h
    rw [Reference.run_sound _ _ _ v (ofOutcome_answer h), semanticAnswer_mentionView hp.1 hg hp.2]
  | false =>
    rw [hg] at h
    simp only [Bool.false_eq_true, ↓reduceIte, RouteOut.answer.injEq] at h
    rw [← h, semanticAnswer_guard_false hg]

/-- On a validated question of its class, the route declines only at its state allowance. -/
theorem mentioned_declines_resource (n : Nat) (a : PolarAsk) (hv : validatePolar a = none)
    (hc : mentionedCls a = true) {d : Decline} (h : mentionedExec n a = .decline d) :
    d.isSupplyOrResource = true := by
  have hwf : a.I.checkWF = true := by
    by_contra hne
    simp [validatePolar, hne] at hv
  have hq : a.I.checkQ a.q = true := by
    by_contra hne
    simp [validatePolar, hwf, hne] at hv
  obtain ⟨-, hqf⟩ := mentioned_cls_sound a hc
  unfold mentionedExec at h
  split at h
  · rcases Reference.run_budget_cases (mentionView a.I a.q) a.q (mentionView_checkWF hwf a.q)
      (mentionView_checkQ hq hqf) (some n) with e | ⟨k, i, e⟩
    · rw [e] at h; cases h
    · rw [e] at h; simp only [ofOutcome, RouteOut.decline.injEq] at h; subst h; rfl
  · cases h

/-- **The mentioned-descriptions route** (state allowance `n`). -/
def mentionedRoute (n : Nat) : Route RouteId PolarAsk Verdict PolarCorrect where
  id := .polarMentioned
  Pre := fun a => freeFamily a.I = true ∧ qfQ a.q = true
  cls := mentionedCls
  cls_sound := mentioned_cls_sound
  exec := mentionedExec n
  agree := mentioned_agree n

/-! ## Any polar question, by its relevance closure -/

/-- The closure route applies to every input with an acyclic organization. -/
def closureCls (a : PolarAsk) : Bool := a.I.org.H.acyclicCheck

/-- A stop of a work-bounded search, named by the allowance that stopped it. -/
def ofWorkOutcome (stage : String) (n w : Nat) : Outcome × Nat → RouteOut Verdict
  | (.exhausted _ _, ops) =>
      if w < ops then .decline (.resource s!"{stage}: counted work" w) else .decline (.resource stage n)
  | (o, _) => ofOutcome stage o

theorem ofWorkOutcome_answer {stage : String} {n w : Nat} {r : Outcome × Nat} {v : Verdict}
    (h : ofWorkOutcome stage n w r = .answer v) : r.1 = .verdict v := by
  obtain ⟨o, ops⟩ := r
  cases o with
  | exhausted k i => simp only [ofWorkOutcome] at h; split at h <;> cases h
  | verdict v' => exact ofOutcome_answer (stage := stage) h
  | unsupported r => exact ofOutcome_answer (stage := stage) h

def closureExec (n w : Nat) (a : PolarAsk) : RouteOut Verdict :=
  ofWorkOutcome "closure search (answer block or separated guard)" n w
    (Inquiry.closureRunW a.I a.q (some n) (some w))

theorem closure_agree (n w : Nat) (a : PolarAsk) (v : Verdict) (hp : closureCls a = true)
    (h : closureExec n w a = .answer v) : PolarCorrect a v :=
  Inquiry.closureRunW_sound a.I a.q (some n) (some w) hp (ofWorkOutcome_answer h)

/-- On its class the route answers, or declines at its state or work allowance. -/
theorem closure_declines_resource (n w : Nat) (a : PolarAsk) {d : Decline}
    (h : closureExec n w a = .decline d) : d.isSupplyOrResource = true := by
  unfold closureExec at h
  generalize e : Inquiry.closureRunW a.I a.q (some n) (some w) = r at h
  obtain ⟨o, ops⟩ := r
  cases o with
  | verdict v => simp [ofWorkOutcome, ofOutcome] at h
  | exhausted k i =>
    simp only [ofWorkOutcome] at h
    split at h <;> (simp only [RouteOut.decline.injEq] at h; subst h; rfl)
  | unsupported r =>
    exfalso
    have : (Inquiry.closureRunW a.I a.q (some n) (some w)).1 = .unsupported r := by rw [e]
    unfold Inquiry.closureRunW at this
    exact Inquiry.closureCoreW_ne_unsupported _ _ _ _ _ _ _ r this

/-- **The relevance-closure route** (state allowance `n` for each of its two searches, counted-work
allowance `w` for both together). -/
def closureRoute (n w : Nat) : Route RouteId PolarAsk Verdict PolarCorrect where
  id := .polarClosure
  Pre := fun a => closureCls a = true
  cls := closureCls
  cls_sound := fun _ h => h
  exec := closureExec n w
  agree := closure_agree n w

/-! ## A question answered on a separated component (certified locality) -/

/-- The separation check on the computed component. -/
def separatedCls (a : PolarAsk) : Bool :=
  a.I.checkWF && Inquiry.sepOK a.I a.q (Inquiry.memP (Inquiry.relevanceSet a.I a.q))

def separatedExec (n : Nat) (a : PolarAsk) : RouteOut Verdict :=
  match Inquiry.localVerdict a.I a.q (Inquiry.memP (Inquiry.relevanceSet a.I a.q)) (some n) with
  | some o => ofOutcome "local search (guard or component)" o
  | none => .decline (.outsideClass "separation check Inquiry.sepOK failed")

theorem separated_agree (n : Nat) (a : PolarAsk) (v : Verdict) (hwf : a.I.checkWF = true)
    (h : separatedExec n a = .answer v) : PolarCorrect a v := by
  unfold separatedExec at h
  split at h
  · rename_i o ho
    rw [ofOutcome_answer h] at ho
    exact Inquiry.local_eq_semanticAnswer a.I a.q _ (some n) hwf ho
  · cases h

/-- **The separated-component route** (state allowance `n`; expert registry only). -/
def separatedRoute (n : Nat) : Route RouteId PolarAsk Verdict PolarCorrect where
  id := .polarSeparated
  Pre := fun a => a.I.checkWF = true
  cls := separatedCls
  cls_sound := fun _ h => by simp only [separatedCls, Bool.and_eq_true] at h; exact h.1
  exec := separatedExec n
  agree := separated_agree n

/-! ## The reference, as an explicit fallback -/

/-- The reference search under the state allowance `n` and the counted-work allowance `w`. -/
def referenceExec (n w : Nat) (a : PolarAsk) : RouteOut Verdict :=
  let r := Reference.runWStats a.I (.polar a.q) (some n) (some w)
  ofWorkOutcome "reference search" n w (r.1, r.2.ops)

theorem reference_agree (n w : Nat) (a : PolarAsk) (v : Verdict) (_ : True)
    (h : referenceExec n w a = .answer v) : PolarCorrect a v :=
  Reference.run_sound a.I a.q (some n) v (Reference.runWStats_verdict (ofWorkOutcome_answer h))

/-- **The reference route**: `Cascade.Reference.run` under the state allowance `n`, its search under
the counted-work allowance `w` as well. -/
def referenceRoute (n w : Nat) : Route RouteId PolarAsk Verdict PolarCorrect where
  id := .polarReference
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := referenceExec n w
  agree := reference_agree n w

end Cascade.Answer
