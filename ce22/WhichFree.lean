import Cascade.Answer.Which
import Cascade.Answer.Polar

/-!
# CE-22 — a question-directed `which` route for free families and unary bodies

`Setting.Account.which` already classifies a validated `which` question by whether its family is
free and whether its qualification is `tt` and its body a unary reference formula, but every class is
covered by the same route, `which/status`: one relevance-closure search per declared description.
On the free/unary class each per-description status question is a one-description polar question,
which `polar/one-description` answers by one evaluation per candidate and never declines.

* `whichHolds_iff_inst`, `statusSem_eq_semanticAnswer` — the status of description `x` is the
  polar verdict of `inst x (κ ∧ p)` (κ and p unary).
* `statusSem_free` — on a free, acyclic family with `κ`, `p` unary, the status is read off the
  candidates of `x` (or `noAdmissible` when some description has no candidate).
* `whichFreeExec`, `whichFree_agree`, `whichFree_answers` — the route: correct, never declines.
* `Setting.whichFree` — a setting value registering it before the library's two routes; `askIn`
  of it is sound by the library's generic theorem, with no change to the library.

This imports `Cascade.Answer.Polar` (for `regionPoss` and `semanticAnswer_oneDescription`); the
import cost is discussed in the account.
-/

namespace CE22
open Cascade Cascade.Answer

theorem whichHolds_iff_inst (I : Input) (κ p : Fml) (hk : uf κ = true) (hp : uf p = true)
    {x : Nat} (hx : x < I.nDesc) (W : World) :
    Inquiry.WhichHolds I κ p W x ↔ fsem I W I.laws [] (inst x (.and κ p)) := by
  rw [fsem_inst I W I.laws [] x (.and κ p) (by simp [uf, hk, hp])]
  simp only [Inquiry.WhichHolds, usem, hx, true_and]
  rw [fsem_usem I W I.laws x [] κ hk, fsem_usem I W I.laws x [] p hp]

theorem answerOf_inst_cases (I : Input) (κ p : Fml) (hk : uf κ = true) (hp : uf p = true)
    {x : Nat} (hx : x < I.nDesc) (W : World) :
    (Inquiry.WhichHolds I κ p W x → answerOf I ⟨.tt, inst x (.and κ p)⟩ W = Ans.yes) ∧
    (¬ Inquiry.WhichHolds I κ p W x → answerOf I ⟨.tt, inst x (.and κ p)⟩ W = Ans.no) := by
  have h1 : fsem I W I.laws [] Fml.tt := by rw [fsem]; trivial
  have hb := whichHolds_iff_inst I κ p hk hp hx W
  unfold answerOf
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [h1, hb.mp h]
  · have : ¬ fsem I W I.laws [] (inst x (.and κ p)) := fun h' => h (hb.mpr h')
    simp [h1, this]

/-- **The status of `x` is a one-description polar verdict.** -/
theorem statusSem_eq_semanticAnswer (I : Input) (κ p : Fml) (hk : uf κ = true) (hp : uf p = true)
    {x : Nat} (hx : x < I.nDesc) :
    statusSem I κ p x = semanticAnswer I ⟨.tt, inst x (.and κ p)⟩ := by
  have hans := answerOf_inst_cases I κ p hk hp hx
  have hy : ∀ W, answerOf I ⟨.tt, inst x (.and κ p)⟩ W = Ans.yes ↔ Inquiry.WhichHolds I κ p W x := by
    intro W
    by_cases h : Inquiry.WhichHolds I κ p W x
    · exact ⟨fun _ => h, fun _ => (hans W).1 h⟩
    · rw [(hans W).2 h]; exact Iff.intro (fun e => (nomatch e)) (fun e => absurd e h)
  have hn : ∀ W, answerOf I ⟨.tt, inst x (.and κ p)⟩ W = Ans.no ↔ ¬ Inquiry.WhichHolds I κ p W x := by
    intro W
    by_cases h : Inquiry.WhichHolds I κ p W x
    · rw [(hans W).1 h]; exact Iff.intro (fun e => (nomatch e)) (fun e => absurd h e)
    · exact ⟨fun _ => h, fun _ => (hans W).2 h⟩
  have hi : ∀ W, answerOf I ⟨.tt, inst x (.and κ p)⟩ W ≠ Ans.inapplicable := by
    intro W
    by_cases h : Inquiry.WhichHolds I κ p W x
    · rw [(hans W).1 h]; intro e; cases e
    · rw [(hans W).2 h]; intro e; cases e
  rw [statusSem, semanticAnswer, possSem]
  congr 1
  congr 1
  · apply decide_eq_decide.mpr
    simp only [PossibleAns, hy]
  · apply decide_eq_decide.mpr
    simp only [PossibleAns, hn]
  · symm
    apply @decide_eq_false _ (Classical.propDecidable _)
    rintro ⟨W, -, h⟩
    exact hi W h

/-- **On a free acyclic family with unary qualification and body, the status is read off the
candidates of the description.** -/
theorem statusSem_free (I : Input) (κ p : Fml) (hf : freeFamily I = true)
    (hc : I.org.H.acyclicCheck = true) (hk : uf κ = true) (hp : uf p = true)
    {x : Nat} (hx : x < I.nDesc) :
    statusSem I κ p x =
      if globalGuard I then Verdict.ofPoss (regionPoss I x (.and κ p)) else .noAdmissible := by
  rw [statusSem_eq_semanticAnswer I κ p hk hp hx]
  cases hg : globalGuard I with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact semanticAnswer_guard_false hg
  | true =>
    simp only [↓reduceIte]
    exact semanticAnswer_oneDescription hf hg hc (by simp [uf, hk, hp])

/-- The class test of the free route. -/
def whichFreeCls (a : WhichAsk) : Bool :=
  a.I.checkWF && freeFamily a.I && uf a.qual && uf a.body

/-- **The free route**: one guard, then one evaluation per candidate of each description. -/
def whichFreeExec (a : WhichAsk) : RouteOut WhichStatus :=
  let g := globalGuardFast a.I
  .answer ((List.range a.I.nDesc).map fun x =>
    (x, if g then Verdict.ofPoss (regionPoss a.I x (.and a.qual a.body)) else .noAdmissible))

theorem whichFree_agree (a : WhichAsk) (st : WhichStatus) (hp : whichFreeCls a = true)
    (h : whichFreeExec a = .answer st) : WhichCorrect a st := by
  simp only [whichFreeCls, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hwf, hf⟩, hk⟩, hb⟩ := hp
  have hc : a.I.org.H.acyclicCheck = true := checkWF_acyclic hwf
  simp only [whichFreeExec, globalGuardFast_eq, RouteOut.answer.injEq] at h
  subst h
  unfold WhichCorrect
  apply List.map_congr_left
  intro x hx
  rw [statusSem_free a.I a.qual a.body hf hc hk hb (List.mem_range.mp hx)]

theorem whichFree_answers (a : WhichAsk) : ∃ st, whichFreeExec a = .answer st := ⟨_, rfl⟩

/-- Route identifiers of the extended setting. -/
inductive FreeWhichRoute where
  | free
  | status
  | reference
  deriving DecidableEq, Repr, Inhabited

def whichFreeRoute : Route FreeWhichRoute WhichAsk WhichStatus WhichCorrect where
  id := .free
  Pre := fun a => whichFreeCls a = true
  cls := whichFreeCls
  cls_sound := fun _ h => h
  exec := whichFreeExec
  agree := whichFree_agree

/-- A library route under another identifier type. -/
def relabel {ι ι' Q α : Type} {C : Q → α → Prop} (i : ι') (r : Route ι Q α C) : Route ι' Q α C :=
  { r with id := i }

def FreeWhichRoute.info : FreeWhichRoute → RouteInfo
  | .free =>
    { label := "which/free-unary"
      question := "which, free family, unary qualification and body"
      routeDecl := ``CE22.whichFreeRoute
      agreement := ``CE22.whichFree_agree
      classTest := "well formed; free family; uf qualification; uf body"
      procedure := "CE22.whichFreeExec: one guard, then one evaluation per candidate per description"
      declines := "never (whichFree_answers)" }
  | .status => WhichRoute.info .status
  | .reference => WhichRoute.info .reference

def whichFreeRoutes (p : SearchPolicy) : List (Route FreeWhichRoute WhichAsk WhichStatus WhichCorrect) :=
  [whichFreeRoute, relabel .status (whichStatusRoute p.states)] ++
    (if p.fallback then [relabel .reference (whichReferenceRoute p.states)] else [])

/-- **The `which` setting with the free route registered first** — a value of the library's
`Setting` type, built outside the library. -/
@[reducible] def Setting.whichFree : Setting where
  name := "which (with free-unary route)"
  Q := WhichAsk
  A := WhichStatus
  Correct := WhichCorrect
  Id := FreeWhichRoute
  routes := [.free, .status, .reference]
  routes_complete := fun r => by cases r <;> decide
  info := FreeWhichRoute.info
  Policy := SearchPolicy
  default := SearchPolicy.default
  validate := validateWhich
  registry := whichFreeRoutes
  distinct := fun p => by
    cases hp : p.fallback <;> simp [whichFreeRoutes, hp, whichFreeRoute, relabel]

theorem whichFree_sound {a : WhichAsk} {st : WhichStatus} {r : FreeWhichRoute}
    (h : askIn Setting.whichFree a = .answered st r) : WhichCorrect a st :=
  askIn_sound h

/-- Both settings answer alike where both answer (the relation is functional). -/
theorem whichFree_agrees_with_library {a : WhichAsk} {s t : WhichStatus} {r : FreeWhichRoute}
    {r' : WhichRoute} (h : askIn Setting.whichFree a = .answered s r)
    (h' : askIn Setting.which a = .answered t r') : s = t :=
  whichCorrect_functional a s t (askIn_sound h) (askIn_sound h')

end CE22
