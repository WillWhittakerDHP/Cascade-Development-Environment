import Cascade.Answer.Contract
import Cascade.Language.Table

/-!
# Cascade.Answer.RelationalQuestion — a polar question over a declared family of finite relational structures

A question of the relational setting gives a signature by its arities (sorts and relation symbols are
numbered), the sorts of its constant names, a family of interpretations and a polar question in the
general language of `Cascade.Language`.  The family is either **listed** (explicit tables with
constraint sentences) or given by **interval supply** (known tuples, open tuples, constraint
sentences).  The answer is correct when it is the semantic verdict of the question over the family
the input denotes (`RelationalCorrect`, functional: `relationalCorrect_functional`).

The identifiers of the setting's routes (`RelationalRoute`) are declared here, so that each route can
be stated in a module of its own; the routes, their registry and the setting value are
`Cascade.Answer.Relational`.
-/

namespace Cascade.Answer
open Cascade Cascade.Language

/-- The signature with numbered sorts and relation symbols and the given arities. -/
def codedSig (arity : ℕ → List ℕ) : Signature := ⟨ℕ, ℕ, arity⟩

instance (arity : ℕ → List ℕ) : DecidableEq (codedSig arity).rel := inferInstanceAs (DecidableEq ℕ)
instance (arity : ℕ → List ℕ) : DecidableEq (codedSig arity).sort := inferInstanceAs (DecidableEq ℕ)
instance (arity : ℕ → List ℕ) (n : ℕ) : OfNat (codedSig arity).rel n := ⟨(n : ℕ)⟩
instance (arity : ℕ → List ℕ) (n : ℕ) : OfNat (codedSig arity).sort n := ⟨(n : ℕ)⟩
instance (arity : ℕ → List ℕ) : Repr (codedSig arity).rel := inferInstanceAs (Repr ℕ)

/-- How the family of a relational question is supplied. -/
inductive RelationalFamily (arity : ℕ → List ℕ) where
  | listed (L : Language.Listed (codedSig arity))
  | interval (V : IntervalSpec (codedSig arity))

/-- The family an input denotes. -/
def RelationalFamily.denote {arity : ℕ → List ℕ} : RelationalFamily arity → Set (Interp (codedSig arity) ℕ)
  | .listed L => L.family
  | .interval V => V.family

/-- The constraint sentences of an input. -/
def RelationalFamily.constraints {arity : ℕ → List ℕ} : RelationalFamily arity → List (Formula (codedSig arity))
  | .listed L => L.constraints
  | .interval V => V.constraints

/-- **A relational question.** -/
structure RelationalAsk where
  arity : ℕ → List ℕ
  constSort : ℕ → Option ℕ
  family : RelationalFamily arity
  q : Language.Question (codedSig arity)

/-- Correct: the semantic verdict over the family the input denotes. -/
def RelationalCorrect (a : RelationalAsk) (v : Verdict) : Prop := v = a.q.verdict a.family.denote

theorem relationalCorrect_functional :
    ∀ a v w, RelationalCorrect a v → RelationalCorrect a w → v = w := by
  intro a v w h1 h2; rw [h1, h2]

/-- The routes of the relational setting. -/
inductive RelationalRoute where
  /-- evaluation on every listed table that satisfies the constraints -/
  | listed
  /-- three evaluations at extreme tables, for polarity-consistent questions over interval supply -/
  | extremal
  /-- three evaluations at constructed upper tables, for interval supply whose constraints are
  implications between ground atoms crossing no answer condition's orientation -/
  | implication
  /-- one evaluation per subset of the open tuples, under an allowance -/
  | enumerated
  deriving DecidableEq, Repr, Inhabited

end Cascade.Answer
