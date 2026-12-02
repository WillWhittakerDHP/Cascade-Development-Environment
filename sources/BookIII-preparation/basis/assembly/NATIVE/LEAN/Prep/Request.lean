import Inquiry.Basic
import Inquiry.Schema
import Inquiry.Which
import Inquiry.Locality
import Inquiry.Apparent
import Inquiry.Closure
import Inquiry.Supply
import Inquiry.Revision
import Inquiry.Issue
import Inquiry.Inspect
import Inquiry.Resolution

/-!
# Prep.Request — an inquiry *before* its relations have a supplied meaning

A `Request` is the object that exists **before preparation**. It is the core formula syntax plus
*open relation slots* `slot name args`. A slot carries a **name and argument descriptions only**: it
has no formula, no table and no meaning inside the request. ("Is the tub in *direct solid contact*
with the ceiling below?" names a relation; it does not say what the relation is.)

The declarative meaning of a request is therefore a **function of a slot interpretation**
`σ : SlotInterp` (`rsem`, `rAnswerOf`, `rSemanticAnswer`).  Nothing here gives an unsupplied slot
a default meaning: there is no `rsem` without `σ`.  `Prep.Examples.missing_meaning_not_a_value`
shows two interpretations of one slot under which the same request, on the same input, has two
different *determined* answers — a request with a missing meaning has no answer to be uncertain
about, which is a different situation from `underdetermined`.

`elabR c r` replaces every slot by the formula a compile function `c` returns. `elabR_correct` is
the generic correctness statement: if `c` is exact for every slot that occurs in `r` (a hypothesis
discharged in `Prep.Prepare` from the *constructed* compilations of `Prep.Supply`, never assumed
there), the elaborated formula means what the request means.
-/

namespace Prep
open Cascade Inquiry

/-- Request formulas: core formulas plus open relation slots. -/
inductive RFml where
  | base (φ : Fml)
  /-- an open relation slot: a name and argument description terms; no meaning attached. -/
  | slot (name : Nat) (args : List Tm)
  | not (p : RFml)
  | and (p q : RFml)
  | or (p q : RFml)
  | allQ (κ p : RFml)
  | someQ (κ p : RFml)
  deriving Repr, Inhabited

/-- A polar request with presupposition (the pre-preparation counterpart of `Question`). -/
structure Request where
  presup : RFml
  body : RFml
  deriving Repr, Inhabited

/-- What a relation means: a property of an input, an interpretation and argument descriptions. -/
abbrev SlotSem := Input → World → List Nat → Prop

/-- An interpretation of every slot name. -/
abbrev SlotInterp := Nat → SlotSem

/-- Declarative meaning of a request formula **relative to a slot interpretation**. -/
def rsem (σ : SlotInterp) (I : Input) (W : World) (L : List Law) : List Nat → RFml → Prop
  | env, .base φ => fsem I W L env φ
  | env, .slot n args => σ n I W (args.map (Tm.eval env))
  | env, .not p => ¬ rsem σ I W L env p
  | env, .and p q => rsem σ I W L env p ∧ rsem σ I W L env q
  | env, .or p q => rsem σ I W L env p ∨ rsem σ I W L env q
  | env, .allQ κ p => ∀ x < I.nDesc, rsem σ I W L (x :: env) κ → rsem σ I W L (x :: env) p
  | env, .someQ κ p => ∃ x < I.nDesc, rsem σ I W L (x :: env) κ ∧ rsem σ I W L (x :: env) p

open Classical in
/-- The answer of a request in one interpretation, relative to `σ`. -/
noncomputable def rAnswerOf (σ : SlotInterp) (I : Input) (r : Request) (W : World) : Ans :=
  if rsem σ I W I.laws [] r.presup then
    (if rsem σ I W I.laws [] r.body then .yes else .no)
  else .inapplicable

/-- `a` is a possible answer of the request under `σ`. -/
def RPossible (σ : SlotInterp) (I : Input) (r : Request) (a : Ans) : Prop :=
  ∃ W, Admissible I W ∧ rAnswerOf σ I r W = a

open Classical in
/-- **The source-level semantic answer of a request under a slot interpretation.**  Defined from
admissible interpretations and `rsem` only; it mentions neither `prepare`, nor any compiled
formula, nor the evaluator. -/
noncomputable def rSemanticAnswer (σ : SlotInterp) (I : Input) (r : Request) : Verdict :=
  Verdict.ofPoss ⟨decide (RPossible σ I r .yes), decide (RPossible σ I r .no),
    decide (RPossible σ I r .inapplicable)⟩

/-- The slot occurrences of a request formula (name, argument terms). -/
def RFml.slots : RFml → List (Nat × List Tm)
  | .base _ => []
  | .slot n args => [(n, args)]
  | .not p => p.slots
  | .and p q => p.slots ++ q.slots
  | .or p q => p.slots ++ q.slots
  | .allQ κ p => κ.slots ++ p.slots
  | .someQ κ p => κ.slots ++ p.slots

def Request.slots (r : Request) : List (Nat × List Tm) := r.presup.slots ++ r.body.slots


/-- Replace every slot by the formula `c name args`. -/
def elabR (c : Nat → List Tm → Fml) : RFml → Fml
  | .base φ => φ
  | .slot n args => c n args
  | .not p => .not (elabR c p)
  | .and p q => .and (elabR c p) (elabR c q)
  | .or p q => .or (elabR c p) (elabR c q)
  | .allQ κ p => .allQ (elabR c κ) (elabR c p)
  | .someQ κ p => .someQ (elabR c κ) (elabR c p)

/-- **Generic elaboration correctness.** If the compile function is exact on every slot occurring in
`r`, the elaborated formula has exactly the request's meaning under `σ`. -/
theorem elabR_correct (σ : SlotInterp) (c : Nat → List Tm → Fml) (I : Input) (W : World)
    (L : List Law) :
    ∀ (r : RFml),
      (∀ p ∈ r.slots, ∀ env, fsem I W L env (c p.1 p.2) ↔ σ p.1 I W (p.2.map (Tm.eval env))) →
      ∀ env, fsem I W L env (elabR c r) ↔ rsem σ I W L env r
  | .base φ, _, env => by simp only [elabR, rsem]
  | .slot n args, h, env => by
    simp only [elabR, rsem]
    exact h (n, args) (by simp [RFml.slots]) env
  | .not p, h, env => by
    rw [elabR, fsem_not, elabR_correct σ c I W L p h env, rsem]
  | .and p q, h, env => by
    have hp := elabR_correct σ c I W L p (fun s hs => h s (by simp [RFml.slots, hs])) env
    have hq := elabR_correct σ c I W L q (fun s hs => h s (by simp [RFml.slots, hs])) env
    rw [elabR, fsem_and, hp, hq, rsem]
  | .or p q, h, env => by
    have hp := elabR_correct σ c I W L p (fun s hs => h s (by simp [RFml.slots, hs])) env
    have hq := elabR_correct σ c I W L q (fun s hs => h s (by simp [RFml.slots, hs])) env
    rw [elabR, fsem_or, hp, hq, rsem]
  | .allQ κ p, h, env => by
    have hk := elabR_correct σ c I W L κ (fun s hs => h s (by simp [RFml.slots, hs]))
    have hp := elabR_correct σ c I W L p (fun s hs => h s (by simp [RFml.slots, hs]))
    rw [elabR, fsem_allQ, rsem]
    exact forall_congr' (fun x => imp_congr_right (fun _ => imp_congr (hk _) (hp _)))
  | .someQ κ p, h, env => by
    have hk := elabR_correct σ c I W L κ (fun s hs => h s (by simp [RFml.slots, hs]))
    have hp := elabR_correct σ c I W L p (fun s hs => h s (by simp [RFml.slots, hs]))
    rw [elabR, fsem_someQ, rsem]
    exact exists_congr (fun x => and_congr_right (fun _ => and_congr (hk _) (hp _)))

/-- A request with no slots is an ordinary question: its meaning does not depend on any
slot interpretation, and elaboration is the identity on `base`. -/
theorem rsem_base (σ : SlotInterp) (I : Input) (W : World) (L : List Law) (env : List Nat)
    (φ : Fml) : rsem σ I W L env (.base φ) ↔ fsem I W L env φ := by
  simp only [rsem]

theorem elabR_base (c : Nat → List Tm → Fml) (φ : Fml) : elabR c (.base φ) = φ := rfl

end Prep
