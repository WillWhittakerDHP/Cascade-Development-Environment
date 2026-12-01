import Cascade.AskScoped

/-!
# What a reply rests on — adverse cases for the scope report

Run with `lake env lean tests/ReplyScope.lean`.  Every check is a `#guard` on the reply of
`Cascade.askScoped` (or of `Setting.askScoped` for a toy setting) and fails the run if it does not hold.

Three listed situations of a relational question, with one unary symbol `R` (`0`) and one `S` (`1`):
`Ta` has `R(0)`, `Tb` has `S(0)`, `Tc` has neither.  The question is "`R(0)`?": *yes* at `Ta`, *no* at
`Tb` and `Tc`.  The premises are constraint sentences, tagged by status.

* **duplicates (alternative supports)** — two hypothetical copies of `¬S(0)` with the recorded
  `R(0) ∨ S(0)`: determined *yes*, resting on added supply, each copy dispensable alone;
* **synergy** — two hypotheses `R(0) ∨ S(0)` and `R(0) ∨ ¬S(0)`: determined *yes*, each needed;
* **warranted** — recorded `R(0)` with an idle hypothesis: the answer is warranted, the hypothesis
  dispensable;
* **only warranted** — every premise recorded;
* **emptied by added supply** — recorded `R(0)`, hypothetical `¬R(0)`: *no admissible situation*, and
  without the hypothesis the answer would be *yes*: the emptiness rests on added supply;
* **unclassified** — an untagged `R(0)`: the warranted premises alone leave the question open, with
  the untagged premise it is *yes*: the dependence turns on a status that was not supplied;
* **unclassified, added still needed** — an untagged `R(0) ∨ S(0)` and a hypothetical `¬S(0)`;
* **missing tags** read as unknown;
* **not analysed** — a toy setting whose route refuses short questions: the warranted-only run is
  refused, the reply is kept and no dependence is claimed;
* **another setting** — a presentation question is returned with `notOffered`.
-/

open Cascade Cascade.Answer Cascade.Language

namespace ReplyScopeTests

def ar : ℕ → List ℕ := fun _ => [0]

def R (c : ℕ) : Formula (codedSig ar) := .rel (0 : ℕ) [.const c]
def S (c : ℕ) : Formula (codedSig ar) := .rel (1 : ℕ) [.const c]

def hold (r s : List (List ℕ)) : ℕ → List (List ℕ) := fun x => if x = 0 then r else s

def tbl (r s : List (List ℕ)) : Table (codedSig ar) :=
  ⟨fun _ => [0], fun c => if c = 0 then some 0 else none, hold r s⟩

def Ta := tbl [[0]] []
def Tb := tbl [] [[0]]
def Tc := tbl [] []

def ask3 (cs : List (Formula (codedSig ar))) : Ask :=
  .relational ⟨ar, fun c => if c = 0 then some 0 else none, .listed ⟨[Ta, Tb, Tc], cs⟩, ⟨.tt, R 0⟩⟩

def yes : Verdict := .determined .yes
def open2 : Verdict := .underdetermined ⟨true, true, false⟩

/-- The scope and the single removals of a relational scoped reply. -/
def scopeAbl (q : Ask) (tags : List Status) :
    Option (Verdict × Scope RelationalRoute Verdict × List (ℕ × Ablation RelationalRoute Verdict)) :=
  match askScoped q tags with
  | .relational r => match r.reply with
    | .answered v _ => some (v, r.scope, r.ablations)
    | .refused _ => none
  | _ => none

/- Duplicates: alternative supports.  Each copy dispensable alone; together needed. -/
#guard scopeAbl (ask3 [.not (S 0), .not (S 0), .or (R 0) (S 0)]) [.hypothetical, .hypothetical, .recorded] ==
  some (yes, .restsOnAdded open2, [(0, .dispensable), (1, .dispensable)])

/- Synergy: both hypotheses needed. -/
#guard scopeAbl (ask3 [.or (R 0) (S 0), .or (R 0) (.not (S 0))]) [.hypothetical, .hypothetical] ==
  some (yes, .restsOnAdded open2, [(0, .needed open2), (1, .needed open2)])

/- Warranted: the recorded premise determines the answer; the hypothesis is idle. -/
#guard scopeAbl (ask3 [R 0, .or (R 0) (S 0)]) [.recorded, .hypothetical] ==
  some (yes, .warranted, [(1, .dispensable)])

/- Only warranted premises. -/
#guard scopeAbl (ask3 [R 0, .or (R 0) (S 0)]) [.recorded, .justified] ==
  some (yes, .onlyWarranted, [])

/- Emptied by added supply: the reply is no admissible situation; the warranted premises give yes. -/
#guard scopeAbl (ask3 [R 0, .not (R 0)]) [.recorded, .hypothetical] ==
  some (.noAdmissible, .restsOnAdded yes, [(1, .needed yes)])

/- Unclassified: warranted alone open; with the untagged premise, yes.  The untagged premise is
removed alone too, and is needed. -/
#guard scopeAbl (ask3 [R 0, .tt]) [.unknown, .recorded] ==
  some (yes, .dependsOnUnclassified open2, [(0, .needed open2)])

/- Unclassified, and the added premise still needed.  The scope says `restsOnAdded` (decided first);
the single removals show that the untagged premise is needed as well. -/
#guard scopeAbl (ask3 [.or (R 0) (S 0), .not (S 0)]) [.unknown, .convention] ==
  some (yes, .restsOnAdded open2, [(0, .needed open2), (1, .needed open2)])

/- Missing tags are unknown: the same report as an explicit `unknown`. -/
#guard scopeAbl (ask3 [.tt, R 0]) [.recorded] ==
  some (yes, .dependsOnUnclassified open2, [(1, .needed open2)])

/- The reply of the scoped entry is the reply of `Cascade.ask` (a theorem, for every question and tags). -/
example : (askScoped (ask3 [.not (S 0), .or (R 0) (S 0)]) [.hypothetical, .recorded]).reply =
    ask (ask3 [.not (S 0), .or (R 0) (S 0)]) := askScoped_reply _ _

/-! ## Not analysed: a refused comparison run keeps the reply and claims nothing -/

/-- Correct: the answer is the sum of the premises. -/
def SumCorrect (l : List ℕ) (n : ℕ) : Prop := n = l.sum

inductive SumRoute where
  | onlyLong
  deriving DecidableEq, Repr

/-- A route that refuses questions with fewer than two premises (as at an allowance). -/
def onlyLongRoute : Route SumRoute (List ℕ) ℕ SumCorrect where
  id := .onlyLong
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun l => if 2 ≤ l.length then .answer l.sum else .decline (.resource "premises" 2)
  agree := fun l n _ h => by
    split at h
    · simp only [RouteOut.answer.injEq] at h; exact h.symm
    · cases h

def sumSetting : Setting where
  name := "sum"
  Q := List ℕ
  A := ℕ
  Correct := SumCorrect
  Id := SumRoute
  routes := [.onlyLong]
  routes_complete := fun r => by cases r; decide
  info := fun _ => ⟨"only-long", "sum", `ReplyScopeTests.onlyLongRoute, `ReplyScopeTests.onlyLongRoute,
    "true", "sum", "fewer than two premises", false⟩
  Policy := Unit
  default := ()
  validate := fun _ => none
  registry := fun _ => [onlyLongRoute]
  distinct := fun _ => by decide

instance : DecidableEq sumSetting.A := inferInstanceAs (DecidableEq ℕ)

def sumCatalogue : Catalogue sumSetting where
  size l := List.length (α := ℕ) l
  keep l K := keepFrom K 0 (α := ℕ) l
  keep_all l := keepFrom_all 0 l
  keep_congr l K K' h := keepFrom_congr 0 l (fun i _ hi => h i (by simpa using hi))

#guard (Setting.askScoped sumCatalogue () ([1, 2] : List ℕ) [.recorded, .hypothetical]) ==
  ⟨.answered (3 : ℕ) .onlyLong, .notAnalysed (.allDeclined [(.onlyLong, .resource "premises" 2)]),
    [(1, .notRun (.allDeclined [(.onlyLong, .resource "premises" 2)]))]⟩

/-! ## Settings without a catalogue -/

#guard match askScoped (.presentation ⟨⟨[], [], [], [], [], [], [], []⟩, .tt, .tt⟩) [] with
  | .notOffered _ => true
  | _ => false

end ReplyScopeTests
