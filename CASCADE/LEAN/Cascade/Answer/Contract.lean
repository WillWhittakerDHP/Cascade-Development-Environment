/-!
# Cascade.Answer.Contract — certified routes and the dispatcher

A **route** is a value that carries its own executable class test, its own procedure and its own
proofs (`Cascade.Answer.Route`):

* `cls_sound` — *class-test soundness*: when the executable test passes, the mathematical
  preconditions `Pre` of the route hold;
* `agree` — *route agreement*: under `Pre`, every answer the procedure returns is correct for the
  setting's correctness relation.

A route may **decline** (`RouteOut.decline`) with a reason (`Decline`).  A decline is a different
constructor from an answer and is never read as one; in particular "no admissible situation" and
"underdetermined" are *answers* (verdicts about the family), never declines.

The dispatcher (`dispatch`) first runs a setting-level validation (malformed input, vocabulary
out of scope), then tries the registered routes in the order given, falling through a route whose
class test fails or which declines and recording why.  Its theorems are proved once, for every
registry and every order, from the fields of the route that answered:

* **inheritance** — every returned answer is the answer of one registered route whose class test
  passed, and inherits that route's proof (`dispatch_inherits`, `dispatch_sound`);
* **refusal is not an answer** — `Out.refused_ne_answered`; a validation refusal is reported before
  any route runs (`dispatch_invalid`), and an exhausted registry lists every route it tried
  (`dispatch_refused_tried`);
* **priority stability** — appending routes never changes an answer already given
  (`dispatch_append`);
* **order is policy, not correctness** — when the correctness relation admits one answer per
  question, any two registries in any orders that both answer give the same answer
  (`answers_agree`).  Precedence then changes only *which* route answers, *whether* the dispatcher
  refuses, and the cost.  Where the relation is not functional (witness lists, for instance), no
  equality of answers is claimed.

Routes are identified by a value of an identifier type `ι`, never by a string; each setting of questions
has its own identifier type (`Cascade.Answer.Setting`).  When the dispatcher refuses after validation, the
refusal records every registered route with its own reason, in order (`dispatch_refused_reasons`): the
reason of a route whose class test passed is the decline of its procedure (`dispatch_refused_decline`).
-/

namespace Cascade.Answer

/-- Why a route or a validation stage did not answer.  None of these is a verdict. -/
inductive Decline where
  /-- the input is not well formed for this setting -/
  | malformed (what : String)
  /-- the question uses vocabulary the input does not declare -/
  | outOfScope (what : String)
  /-- a kind of question this route or setting does not decide -/
  | unsupported (what : String)
  /-- a meaning the question needs was not supplied, or was refused at admission -/
  | missingMeaning (what : String)
  /-- the route's own class test, or a run-time applicability test, did not pass -/
  | outsideClass (why : String)
  /-- the route stopped at a resource allowance: `stage` names the stage that stopped,
  `allowance` the allowance it was given -/
  | resource (stage : String) (allowance : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A decline that says nothing about the question's class: the route applied, but its allowance
or the supplied meanings were insufficient. -/
def Decline.isSupplyOrResource : Decline → Bool
  | .resource _ _ => true
  | .missingMeaning _ => true
  | _ => false

/-- What one route returns. -/
inductive RouteOut (α : Type) where
  | answer (a : α)
  | decline (d : Decline)
  deriving Repr, DecidableEq

/-- Why the dispatcher refused.  Never a verdict. -/
inductive Refusal (ι : Type) where
  /-- setting-level validation failed before any route was tried -/
  | invalid (d : Decline)
  /-- every registered route was tried and none answered: route identifiers with their reasons,
  in trial order -/
  | allDeclined (tried : List (ι × Decline))
  deriving Repr, DecidableEq

/-- What the dispatcher returns: an answer together with the identifier of the route that
produced it, or a refusal. -/
inductive Out (ι α : Type) where
  | answered (a : α) (route : ι)
  | refused (r : Refusal ι)
  deriving Repr, DecidableEq

theorem Out.refused_ne_answered {ι α : Type} (r : Refusal ι) (a : α) (n : ι) :
    Out.refused r ≠ Out.answered a n := fun h => by cases h

/-- A certified route for questions `Q` with answers `α`, correct for the relation `Correct`. -/
structure Route (ι Q α : Type) (Correct : Q → α → Prop) where
  /-- the route's identifier -/
  id : ι
  /-- the mathematical preconditions of the route's agreement theorem -/
  Pre : Q → Prop
  /-- the executable class test -/
  cls : Q → Bool
  /-- class-test soundness -/
  cls_sound : ∀ q, cls q = true → Pre q
  /-- the route's procedure -/
  exec : Q → RouteOut α
  /-- route agreement -/
  agree : ∀ q a, Pre q → exec q = .answer a → Correct q a

variable {ι Q α : Type} {C : Q → α → Prop}

/-- A route's answers, read through its class test, are correct. -/
theorem Route.sound (r : Route ι Q α C) {q : Q} {a : α} (hc : r.cls q = true)
    (h : r.exec q = .answer a) : C q a :=
  r.agree q a (r.cls_sound q hc) h

/-- Try the routes in order; fall through a route whose class test fails or which declines. -/
def tryRoutes (q : Q) : List (Route ι Q α C) → List (ι × Decline) → Out ι α
  | [], tried => .refused (.allDeclined tried.reverse)
  | r :: rs, tried =>
    if r.cls q then
      match r.exec q with
      | .answer a => .answered a r.id
      | .decline d => tryRoutes q rs ((r.id, d) :: tried)
    else tryRoutes q rs ((r.id, .outsideClass "class test failed") :: tried)

/-- The dispatcher: validation, then the routes in the given order. -/
def dispatch (validate : Q → Option Decline) (rs : List (Route ι Q α C)) (q : Q) : Out ι α :=
  match validate q with
  | some d => .refused (.invalid d)
  | none => tryRoutes q rs []

/-- **Dispatch inheritance** (route-list form). -/
theorem tryRoutes_inherits {q : Q} :
    ∀ (rs : List (Route ι Q α C)) (t : List (ι × Decline)) {a : α} {n : ι},
      tryRoutes q rs t = .answered a n →
        ∃ r ∈ rs, r.id = n ∧ r.cls q = true ∧ r.exec q = .answer a
  | [], t, a, n, h => by simp [tryRoutes] at h
  | r :: rs, t, a, n, h => by
    unfold tryRoutes at h
    by_cases hc : r.cls q = true
    · simp only [hc, ↓reduceIte] at h
      cases he : r.exec q with
      | answer a' =>
        rw [he] at h
        simp only [Out.answered.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨r, List.mem_cons_self .., rfl, hc, he⟩
      | decline d =>
        rw [he] at h
        obtain ⟨r', hr', h1, h2, h3⟩ := tryRoutes_inherits rs _ h
        exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2, h3⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨r', hr', h1, h2, h3⟩ := tryRoutes_inherits rs _ h
      exact ⟨r', List.mem_cons_of_mem _ hr', h1, h2, h3⟩

/-- **Dispatch inheritance.**  An answer comes from a registered route whose class test passed
and whose procedure returned exactly that answer. -/
theorem dispatch_inherits {validate : Q → Option Decline} {rs : List (Route ι Q α C)} {q : Q}
    {a : α} {n : ι} (h : dispatch validate rs q = .answered a n) :
    ∃ r ∈ rs, r.id = n ∧ r.cls q = true ∧ r.exec q = .answer a := by
  unfold dispatch at h
  split at h
  · cases h
  · exact tryRoutes_inherits rs [] h

/-- **Dispatcher soundness**, for every registry and every order. -/
theorem dispatch_sound {validate : Q → Option Decline} {rs : List (Route ι Q α C)} {q : Q}
    {a : α} {n : ι} (h : dispatch validate rs q = .answered a n) : C q a := by
  obtain ⟨r, -, -, hc, he⟩ := dispatch_inherits h
  exact r.sound hc he

/-- A validation refusal is reported before any route is tried. -/
theorem dispatch_invalid {validate : Q → Option Decline} {rs : List (Route ι Q α C)} {q : Q}
    {d : Decline} (h : validate q = some d) : dispatch validate rs q = .refused (.invalid d) := by
  simp [dispatch, h]

theorem tryRoutes_refused_tried {q : Q} :
    ∀ (rs : List (Route ι Q α C)) (t : List (ι × Decline)) {tried : List (ι × Decline)},
      tryRoutes q rs t = .refused (.allDeclined tried) → tried.map Prod.fst = (t.map Prod.fst).reverse ++ rs.map (·.id)
  | [], t, tried, h => by
    simp only [tryRoutes, Out.refused.injEq, Refusal.allDeclined.injEq] at h
    subst h; simp
  | r :: rs, t, tried, h => by
    unfold tryRoutes at h
    by_cases hc : r.cls q = true
    · simp only [hc, ↓reduceIte] at h
      cases he : r.exec q with
      | answer a => rw [he] at h; cases h
      | decline d =>
        rw [he] at h
        rw [tryRoutes_refused_tried rs _ h]; simp
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      rw [tryRoutes_refused_tried rs _ h]; simp

/-- **A refusal after validation lists every registered route, in order.** -/
theorem dispatch_refused_tried {validate : Q → Option Decline} {rs : List (Route ι Q α C)} {q : Q}
    {tried : List (ι × Decline)} (h : dispatch validate rs q = .refused (.allDeclined tried)) :
    tried.map Prod.fst = rs.map (·.id) := by
  unfold dispatch at h
  split at h
  · cases h
  · simpa using tryRoutes_refused_tried rs [] h

/-- **Order is policy, not correctness.**  If the correctness relation admits one answer per
question, any two registries (any routes, any order, any validation) that both answer agree. -/
theorem answers_agree (hfun : ∀ q a b, C q a → C q b → a = b)
    {v v' : Q → Option Decline} {rs rs' : List (Route ι Q α C)} {q : Q} {a b : α} {n m : ι}
    (h : dispatch v rs q = .answered a n) (h' : dispatch v' rs' q = .answered b m) : a = b :=
  hfun q a b (dispatch_sound h) (dispatch_sound h')

theorem tryRoutes_append {q : Q} :
    ∀ (rs : List (Route ι Q α C)) (t : List (ι × Decline)) (extra : List (Route ι Q α C))
      {a : α} {n : ι},
      tryRoutes q rs t = .answered a n → tryRoutes q (rs ++ extra) t = .answered a n
  | [], t, extra, a, n, h => by simp [tryRoutes] at h
  | r :: rs, t, extra, a, n, h => by
    simp only [List.cons_append]
    unfold tryRoutes at h ⊢
    by_cases hc : r.cls q = true
    · simp only [hc, ↓reduceIte] at h ⊢
      cases he : r.exec q with
      | answer a' => rw [he] at h; exact h
      | decline d => rw [he] at h; exact tryRoutes_append rs _ extra h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact tryRoutes_append rs _ extra h

/-- **Priority stability.**  Appending routes never changes an answer already given. -/
theorem dispatch_append {validate : Q → Option Decline} {rs extra : List (Route ι Q α C)} {q : Q}
    {a : α} {n : ι} (h : dispatch validate rs q = .answered a n) :
    dispatch validate (rs ++ extra) q = .answered a n := by
  cases hv : validate q with
  | some d => simp [dispatch, hv] at h
  | none =>
    simp only [dispatch, hv] at h ⊢
    exact tryRoutes_append rs [] extra h

/-- The reason a route gives on a question when it does not answer: its decline when its class test
passes, `outsideClass` otherwise. -/
def Route.reason (r : Route ι Q α C) (q : Q) : Decline :=
  if r.cls q then
    match r.exec q with
    | .decline d => d
    | .answer _ => .outsideClass "answered"
  else .outsideClass "class test failed"

theorem tryRoutes_refused_reasons {q : Q} :
    ∀ (rs : List (Route ι Q α C)) (t : List (ι × Decline)) {tried : List (ι × Decline)},
      tryRoutes q rs t = .refused (.allDeclined tried) →
        tried = t.reverse ++ rs.map (fun r => (r.id, r.reason q)) ∧
        ∀ r ∈ rs, r.cls q = true → ∃ d, r.exec q = .decline d
  | [], t, tried, h => by
    simp only [tryRoutes, Out.refused.injEq, Refusal.allDeclined.injEq] at h
    subst h; simp
  | r :: rs, t, tried, h => by
    unfold tryRoutes at h
    by_cases hc : r.cls q = true
    · simp only [hc, ↓reduceIte] at h
      cases he : r.exec q with
      | answer a => rw [he] at h; cases h
      | decline d =>
        rw [he] at h
        obtain ⟨h1, h2⟩ := tryRoutes_refused_reasons rs _ h
        refine ⟨?_, ?_⟩
        · rw [h1]; simp [Route.reason, hc, he]
        · intro r' hr' hc'
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨d, he⟩
          · exact h2 r' hr' hc'
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2⟩ := tryRoutes_refused_reasons rs _ h
      refine ⟨?_, ?_⟩
      · rw [h1]; simp [Route.reason, hc]
      · intro r' hr' hc'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact absurd hc' hc
        · exact h2 r' hr' hc'

/-- **A refusal after validation records every registered route with its own reason, in order.** -/
theorem dispatch_refused_reasons {validate : Q → Option Decline} {rs : List (Route ι Q α C)} {q : Q}
    {tried : List (ι × Decline)} (h : dispatch validate rs q = .refused (.allDeclined tried)) :
    tried = rs.map (fun r => (r.id, r.reason q)) := by
  unfold dispatch at h
  split at h
  · cases h
  · simpa using (tryRoutes_refused_reasons rs [] h).1

/-- **In a refusal after validation, a route whose class test passed declined**, and the refusal
records its decline. -/
theorem dispatch_refused_decline {validate : Q → Option Decline} {rs : List (Route ι Q α C)} {q : Q}
    {tried : List (ι × Decline)} (h : dispatch validate rs q = .refused (.allDeclined tried))
    {r : Route ι Q α C} (hr : r ∈ rs) (hc : r.cls q = true) :
    ∃ d, r.exec q = .decline d ∧ (r.id, d) ∈ tried := by
  have hv : validate q = none := by
    unfold dispatch at h; split at h
    · cases h
    · assumption
  have ht : tryRoutes q rs [] = .refused (.allDeclined tried) := by
    unfold dispatch at h; rw [hv] at h; exact h
  obtain ⟨d, hd⟩ := (tryRoutes_refused_reasons rs [] ht).2 r hr hc
  refine ⟨d, hd, ?_⟩
  rw [dispatch_refused_reasons h]
  exact List.mem_map.mpr ⟨r, hr, by simp [Route.reason, hc, hd]⟩

end Cascade.Answer
