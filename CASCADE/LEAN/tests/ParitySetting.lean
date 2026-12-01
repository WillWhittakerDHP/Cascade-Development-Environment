import Cascade.Answer.Coverage
import Mathlib.Data.Finset.Card

/-!
# A third setting, defined outside both books: the parity of a finite set

Run with `lake env lean tests/ParitySetting.lean`.  A setting is a value, so a new setting needs no edit
of any module of either book: this file builds one — its questions, answers, correctness relation, route
identifiers, routes with their own proofs, policy, registries and account — and asks it through the
generic entry `Cascade.askIn`.  Its soundness is `Cascade.askIn_sound`, its coverage
`Setting.Account.supported_reply` and `Setting.Account.answered_reply`; neither is reproved here.

A question is a list of natural numbers; the answer is whether the finite set of its elements has an even
number of elements.  Two routes are registered: `sorted` (class: the list is strictly increasing, so it
has no repetition; answers by its length) and `dedup` (every list; removes repetitions, under an
allowance on the length).  A third identifier, `counted`, is declared and documented but registered by no
policy.  The adverse controls at the end are theorems: an unregistered route is never reported; two
routes sharing an identifier cannot form a registry; a class test true outside the route's preconditions
cannot be certified; a false certificate cannot be given; a route that always stops at an allowance
answers nothing, so its class can be claimed covered but never answered.  The same controls, attempted
as definitions, fail to elaborate in `controls/`.
-/

namespace ParitySetting
open Cascade Cascade.Answer

/-- Correct: the answer says whether the set of elements has even cardinality. -/
def EvenCard (l : List Nat) (b : Bool) : Prop := b = (l.toFinset.card % 2 == 0)

theorem evenCard_functional : ∀ l a b, EvenCard l a → EvenCard l b → a = b := by
  intro l a b h1 h2; rw [h1, h2]

/-- The identifiers of the parity setting. -/
inductive ParityRoute where
  | sorted
  | dedup
  /-- declared and documented, registered by no policy -/
  | counted
  deriving DecidableEq, Repr

/-- A strictly increasing list: its length is the cardinality of its set. -/
def sortedRoute : Route ParityRoute (List Nat) Bool EvenCard where
  id := .sorted
  Pre := fun l => l.Nodup
  cls := fun l => decide (l.Pairwise (· < ·))
  cls_sound := fun l h => (of_decide_eq_true h).imp (fun h => Nat.ne_of_lt h)
  exec := fun l => .answer (l.length % 2 == 0)
  agree := fun l b hn h => by
    simp only [RouteOut.answer.injEq] at h
    rw [EvenCard, List.toFinset_card_of_nodup hn, ← h]

/-- Any list, repetitions removed, under an allowance on its length. -/
def dedupRoute (k : Nat) : Route ParityRoute (List Nat) Bool EvenCard where
  id := .dedup
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun l => if l.length ≤ k then .answer (l.dedup.length % 2 == 0) else .decline (.resource "elements" k)
  agree := fun l b _ h => by
    split at h
    · simp only [RouteOut.answer.injEq] at h
      rw [EvenCard, List.card_toFinset, ← h]
    · cases h

def ParityRoute.info : ParityRoute → RouteInfo
  | .sorted => { label := "parity/sorted", question := "parity of a strictly increasing list"
                 routeDecl := ``ParitySetting.sortedRoute, agreement := ``ParitySetting.sortedRoute
                 classTest := "strictly increasing", procedure := "the length", declines := "never" }
  | .dedup => { label := "parity/dedup", question := "parity of any list"
                routeDecl := ``ParitySetting.dedupRoute, agreement := ``ParitySetting.dedupRoute
                classTest := "every list", procedure := "List.dedup, under the length allowance"
                declines := "the length allowance only" }
  | .counted => { label := "parity/counted", question := "(not registered)"
                  routeDecl := ``ParitySetting.dedupRoute, agreement := ``ParitySetting.dedupRoute
                  classTest := "—", procedure := "—", declines := "—" }

/-- **The parity setting.**  Its policy is the length allowance of `dedup`. -/
@[reducible] def parity : Setting where
  name := "parity of a finite set"
  Q := List Nat
  A := Bool
  Correct := EvenCard
  Id := ParityRoute
  routes := [.sorted, .dedup, .counted]
  routes_complete := fun r => by cases r <;> decide
  info := ParityRoute.info
  Policy := Nat
  default := 64
  validate := fun _ => none
  registry := fun k => [sortedRoute, dedupRoute k]
  distinct := fun _ => ids_nodup_of_eq (l := [.sorted, .dedup]) rfl (by decide)

/-- `dedup` answers every list under every allowance at least its length. -/
def dedupAbove : parity.AnswersAbove (fun l => decide (l.Pairwise (· < ·)) = false) .dedup where
  le := (· ≤ ·)
  le_refl := Nat.le_refl
  order := "the length allowance"
  enough l _ := ⟨l.length, fun k hk => ⟨rfl, dedupRoute k, List.mem_cons_of_mem _ (List.mem_singleton_self _),
    rfl, rfl, fun d hd => by
      simp only [dedupRoute, show l.length ≤ k from hk, ite_true] at hd
      cases hd⟩⟩

/-- Its account: strictly increasing lists (answered by `sorted`, which never declines) and the others
(covered by `dedup`, which declines only at its allowance, and answers above the list's length). -/
def account : parity.Account where
  Class := Bool
  classes := [true, false]
  complete := fun c => by cases c <;> decide
  classify := fun l => decide (l.Pairwise (· < ·))
  label c := if c then "parity, strictly increasing" else "parity, other lists"
  claim
    | true => .answers .sorted fun _ l h => ⟨rfl, sortedRoute, List.mem_cons_self .., rfl, h, fun d hd => by cases hd⟩
    | false => .covers .dedup (fun k l _ => ⟨rfl, dedupRoute k, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl,
        rfl, fun d hd => by
          simp only [dedupRoute] at hd
          split at hd
          · cases hd
          · simp only [RouteOut.decline.injEq] at hd; subst hd; rfl⟩) (some dedupAbove)

/-! ## Asked through the generic entry -/

#guard askIn parity [3, 1, 3] == .answered true .dedup
#guard askIn parity [1, 2, 5] == .answered false .sorted
#guard askIn parity [] == .answered true .sorted
#guard parity.askWith 2 [5, 4, 5] ==
  .refused (.allDeclined [(.sorted, .outsideClass "class test failed"), (.dedup, .resource "elements" 2)])

/-- **Soundness, by the generic theorem.** -/
theorem parity_sound {l : List Nat} {b : Bool} {r : ParityRoute} (h : askIn parity l = .answered b r) :
    b = (l.toFinset.card % 2 == 0) :=
  askIn_sound h

/-- **Coverage, by the generic theorem**: every question, under every allowance, is answered or refused
with its covering route's reason an allowance. -/
theorem parity_covered (k : Nat) (l : List Nat) : ∃ r, (parity.askWith k l).CoveredBy r :=
  account.supported_reply (by unfold Setting.Account.Supported; cases account.classify l <;> rfl) k

/-- Order is policy: two allowances that both answer agree. -/
theorem parity_agree {k k' : Nat} {l : List Nat} {a b : Bool} {r r' : ParityRoute}
    (h : parity.askWith k l = .answered a r) (h' : parity.askWith k' l = .answered b r') : a = b :=
  Setting.answers_agree (S := parity) evenCard_functional h h'

/-- The integration's report machinery reads the new setting without any edit: its coverage rows. -/
def entry : AskSetting := ⟨parity, fun _ => 64, rfl, account⟩
#guard entry.rows.map (·.kind) == [.answers, .covers]
#guard entry.rows.map (·.route) == [some "parity/sorted", some "parity/dedup"]
#guard entry.rows.map (·.above) == [none, some "the length allowance"]

/-- **Strictly increasing lists are answered**, under every allowance. -/
theorem parity_sorted_answered (k : Nat) {l : List Nat} (h : decide (l.Pairwise (· < ·)) = true) :
    ∃ b r, parity.askWith k l = .answered b r :=
  account.answered_reply (q := l) (by unfold Setting.Account.Answered; rw [show account.classify l = true from h]; rfl) k

/-! ## Adverse controls -/

/-- **An unregistered route is never reported**: under every allowance, an answer never names
`counted`, and a refusal lists exactly the registered routes. -/
theorem counted_never_answers {k : Nat} {l : List Nat} {b : Bool} {r : ParityRoute}
    (h : parity.askWith k l = .answered b r) : r ≠ .counted := by
  have hm := Setting.askWith_registered h
  intro e; subst e
  simp [parity, sortedRoute, dedupRoute] at hm

theorem counted_never_refuses {k : Nat} {l : List Nat} {t : List (ParityRoute × Decline)}
    (h : parity.askWith k l = .refused (.allDeclined t)) : ParityRoute.counted ∉ t.map Prod.fst := by
  rw [Setting.askWith_refused_tried h]
  simp [parity, sortedRoute, dedupRoute]

/-- **A conflicting identifier**: two routes sharing an identifier cannot form a registry, so no
setting has them (its field `distinct` cannot be supplied). -/
theorem conflicting_identifier :
    ¬ ∀ k : Nat, ([sortedRoute, { dedupRoute k with id := .sorted }].map (·.id)).Nodup := by
  intro h
  have := h 0
  simp [sortedRoute] at this

/-- **An invalid eligibility**: no route has a class test true on every list and the precondition
"no repetition"; `Route.cls_sound` would assert `[0, 0]` has none. -/
theorem no_eligibility_outside_pre :
    ¬ ∃ r : Route ParityRoute (List Nat) Bool EvenCard, r.cls = (fun _ => true) ∧ r.Pre = fun l => l.Nodup := by
  rintro ⟨r, hc, hp⟩
  have h := r.cls_sound [0, 0] (by rw [hc])
  rw [hp] at h
  simp at h

/-- **A false certificate**: no route answers by the length of every list, repetitions included;
`Route.agree` would assert that `[0, 0]` has an even number of elements. -/
theorem no_false_certificate :
    ¬ ∃ r : Route ParityRoute (List Nat) Bool EvenCard,
      r.Pre = (fun _ => True) ∧ r.exec = fun l => .answer (l.length % 2 == 0) := by
  rintro ⟨r, hp, he⟩
  have h := r.agree [0, 0] true (by rw [hp]; trivial) (by rw [he]; rfl)
  simp [EvenCard] at h

/-! ## A route that never answers -/

/-- The identifier of a route that always stops at an allowance. -/
inductive NeverRoute where
  | never
  deriving DecidableEq, Repr

/-- It declines every question at its (empty) allowance; its certificate is vacuous. -/
def neverRoute : Route NeverRoute (List Nat) Bool EvenCard where
  id := .never
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun _ => .decline (.resource "nothing" 0)
  agree := fun _ _ _ h => by cases h

@[reducible] def parityNever : Setting where
  name := "parity, never answered"
  Q := List Nat
  A := Bool
  Correct := EvenCard
  Id := NeverRoute
  routes := [.never]
  routes_complete := fun r => by cases r; decide
  info := fun _ =>
    { label := "never/stop", question := "parity of any list", routeDecl := ``ParitySetting.neverRoute
      agreement := ``ParitySetting.neverRoute, classTest := "every list", procedure := "none"
      declines := "always, at its allowance" }
  Policy := Unit
  default := ()
  validate := fun _ => none
  registry := fun _ => [neverRoute]
  distinct := fun _ => ids_nodup_of_eq (l := [.never]) rfl (by decide)

/-- Its one class can be claimed covered: the route declines only at an allowance. -/
def neverAccount : parityNever.Account where
  Class := Unit
  classes := [()]
  complete := fun u => by cases u; decide
  classify := fun _ => ()
  label := fun _ => "every list"
  claim := fun _ => .covers .never (fun _ _ _ => ⟨rfl, neverRoute, List.mem_singleton_self _, rfl, rfl,
    fun d hd => by cases hd; rfl⟩) none

/-- **A route that always stops at an allowance answers nothing** ... -/
theorem never_answersAt (p : Unit) (l : List Nat) : ¬ parityNever.AnswersAt p .never l := by
  rintro ⟨-, rt, hm, -, -, hd⟩
  simp only [parityNever, List.mem_singleton] at hm
  subst hm
  exact hd _ rfl

/-- ... so no claim of its class is of kind `answers` ... -/
theorem never_not_answered (cl : parityNever.Claim (fun _ => True)) : cl.kind ≠ .answers := by
  cases cl with
  | answers r h => cases r; exact absurd (h () [] trivial) (never_answersAt () [])
  | covers _ _ _ => intro h; cases h
  | invalid _ => intro h; cases h
  | gap _ => intro h; cases h

/-- ... no answer under a large enough allowance can be claimed ... -/
theorem never_not_above : IsEmpty (parityNever.AnswersAbove (fun _ => True) .never) :=
  ⟨fun ab => by
    obtain ⟨p₀, h⟩ := ab.enough [] trivial
    exact never_answersAt p₀ [] (h p₀ (ab.le_refl p₀))⟩

/-- ... and the dispatcher answers no question. -/
theorem never_asked (l : List Nat) (b : Bool) (r : NeverRoute) : askIn parityNever l ≠ .answered b r := by
  intro h
  obtain ⟨rt, hm, -, -, he⟩ := Setting.askWith_inherits h
  simp only [parityNever, List.mem_singleton] at hm
  subst hm
  cases he

def neverEntry : AskSetting := ⟨parityNever, fun _ => (), rfl, neverAccount⟩
#guard neverEntry.rows.map (·.kind) == [.covers]

end ParitySetting
