import CascadeMemory.Inquiry.Closure.Supplied
import CascadeMemory.Inquiry.Wanted
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Set.Card

/-!
# The cost of the relevance closure

Three statements about the searches of the relevance closure, as `Wanted`: a bound by the size of the components of the
reduced constraints (`component_bound`), polynomial time for the whole ground procedure (`whole_procedure_polytime`),
and a state allowance at which the reference search answers and the closure stops
(`reference_answers_where_closure_stops`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Closure

open Cascade _root_.Inquiry

def component_bound : Wanted := ⟨∃ c : ℕ, ∀ (I : Input) (q : Question) (s d : ℕ),
  I.checkWF = true → I.checkQ q = true →
  let cs := reduceG (certifiedFixing (I.constraintsG2 q)).1 (I.constraintsG2 q)
  (∀ u, {v | Relation.ReflTransGen (Shares cs) u v}.encard ≤ s) → (∀ u ∈ varsOf I cs, (I.gdom u).length ≤ d) →
  (closureRunW I q none none).2 ≤ ((varsOf I cs).length + (cs.map G.size).sum + 1) ^ c * d ^ (s + 1)⟩

/-- A ground variable as a list of numbers. -/
def gvCode : GV → List ℕ
  | .ref d => [0, d]
  | .ex b => [1, b]
  | .val a b => [2, a, b]
  | .ans => [3]
  | .aux k => [4, k]

/-- A ground formula as a list of numbers, in prefix form. -/
def gCode : G → List ℕ
  | .tt => [0]
  | .ff => [1]
  | .not g => 2 :: gCode g
  | .and g h => 3 :: (gCode g ++ gCode h)
  | .or g h => 4 :: (gCode g ++ gCode h)
  | .inSet v ks => 5 :: (gvCode v ++ ks.length :: ks)
  | .bit v => 6 :: gvCode v

/-- Ground constraints, the domain of each declared reference variable, and a counted-work allowance. -/
structure GroundInstance where
  cs : List G
  refDoms : List (List ℕ)
  work : ℕ

/-- The instance as a word, numbers in unary. -/
def GroundInstance.bits (x : GroundInstance) : List Bool :=
  (x.work :: x.cs.length :: (x.cs.flatMap gCode ++ x.refDoms.flatMap fun l => l.length :: l)).flatMap
    fun n => List.replicate n true ++ [false]

/-- The domains of the ground variables, as in `Cascade.Supplied.gdom`. -/
def GroundInstance.dom (x : GroundInstance) : GV → List ℕ
  | .ref d => x.refDoms.getD d [0]
  | .ans => [0, 1, 2]
  | _ => [0, 1]

/-- `groundRunW` covers fixing the apparent couplings, finding and checking the part, ordering, and both searches, the
guard included; grounding is not included.  The allowance is written in unary. -/
def whole_procedure_polytime : Wanted := ⟨∀ v : Verdict, Nonempty (Turing.TM2ComputableInPolyTime
  GroundInstance.bits (fun b => [b]) fun x =>
    decide ((groundRunW x.cs ((List.range x.refDoms.length).map .ref) x.dom none (some x.work)).1 = .verdict v))⟩

def reference_answers_where_closure_stops : Wanted := ⟨∃ (I : Input) (q : Question) (b k i : ℕ) (v : Verdict),
  I.org.H.acyclicCheck = true ∧ Reference.run I (.polar q) (some b) = .verdict v ∧
    closureRun I q (some b) = .exhausted k i⟩

/-- Three descriptions with two constraints, the second of which holds in no world.  Evaluated with an allowance of
three states, the reference search returns a verdict and the closure stops. -/
def stopped : Input :=
  ⟨3, [[some 0, some 1, some 2], [some 1, some 2, none], [some 0, some 1, some 2]],
    ⟨0, ⟨(·.elim0), (·.elim0), []⟩, (·.elim0)⟩, [], [],
    [.or (.attrIs 0 (.d 1) true) (.not (.coref (.d 2) (.d 0))),
      .or (.refIs (.d 1) 0) (.not (.coref (.d 0) (.d 0)))], []⟩

#guard Reference.run stopped (.polar ⟨.tt, .coref (.d 2) (.d 2)⟩) (some 3) == .verdict .noAdmissible
#guard closureRun stopped ⟨.tt, .coref (.d 2) (.d 2)⟩ (some 3) == .exhausted 3 2

end Cascade.Inquiry.Closure
