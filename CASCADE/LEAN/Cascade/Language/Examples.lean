import Cascade.Language.Table
import Cascade.Language.Explain

/-!
# Cascade.Language.Examples — inquiry over incidences, ternary relations and correlated relations

Every statement here is checked by evaluation of the certified procedures of
`Cascade.Language.Table` (`decide`), and so is a statement about the semantic verdict of the
declared family (`Listed.verdict_eq`, `IntervalSpec.enumVerdict_eq`, `IntervalSpec.extremalVerdict_eq`).

* **Incidence** (`Incidence`): participants and wholes with one incidence relation.  "Do the two
  wholes overlap?" is positive existential and is decided by extremal evaluation, however many
  tuples are open; "is every participant of one whole a participant of the other?" reads incidence
  both positively and negatively, so extremal evaluation declines and enumeration answers.  A
  constraint ("participant 2 is in exactly one of the wholes") correlates two open tuples; extremal
  evaluation then declines (constraints are outside its class) and enumeration finds the overlap
  determined false although each open tuple is still individually possible.  Moving a tuple from
  open to known, or removing it from the open list (known not to hold), changes the verdict:
  supply is not evidence about the other tuples.
* **A ternary relation** (`Ternary`): two tables, one with the even-parity triples and one with all
  triples, have the same answers to every pairwise projection question and different answers to a
  ternary one; projections do not determine a relation of higher arity.
* **Correlation** (`Correlation`): two families in which each tuple of a binary relation is
  possible and none is necessary, but `R(a,b) ↔ R(b,a)` is determined true in one and false in the
  other.  A family of interpretations is not determined by the fields of its atomic questions, and
  reading a varying relation as one fixed extent — the union of its possible tuples, or their
  intersection — gives answers the family does not have.
-/

namespace Cascade.Language.Examples
open Cascade

/-! ## Incidence -/

namespace Incidence

inductive Srt where
  | participant
  | whole
  deriving DecidableEq, Repr

inductive Sym where
  | inc
  deriving DecidableEq, Repr

/-- The incidence signature: `inc` relates a participant and a whole. -/
def sig : Signature := ⟨Srt, Sym, fun _ => [.participant, .whole]⟩

instance : DecidableEq sig.rel := inferInstanceAs (DecidableEq Sym)

/-- Participants `0, 1, 2`, wholes `10, 11`; every constant names the element with its number.
Known: `0 ∈ 10`, `1 ∈ 11`.  Open: `2 ∈ 10`, `2 ∈ 11`.  Every other incidence is known not to hold. -/
def known : Table sig :=
  ⟨fun | .participant => [0, 1, 2] | .whole => [10, 11], fun c => some c,
   fun _ => [[0, 10], [1, 11]]⟩

def openTuples : List (sig.rel × List ℕ) := [(Sym.inc, [2, 10]), (Sym.inc, [2, 11])]

def spec : IntervalSpec sig := ⟨known, openTuples, []⟩

def inc (p w : Term) : Formula sig := .rel Sym.inc [p, w]

/-- "Do wholes `10` and `11` overlap?" -/
def overlap : Question sig :=
  ⟨.tt, .ex 0 Srt.participant (.and (inc (.var 0) (.const 10)) (inc (.var 0) (.const 11)))⟩

/-- "Is every participant of `10` a participant of `11`?" -/
def included : Question sig :=
  ⟨.tt, .all 0 Srt.participant (.or (.not (inc (.var 0) (.const 10))) (inc (.var 0) (.const 11)))⟩

/-- "Participant `2` is in exactly one of the two wholes." -/
def exactlyOne : Formula sig :=
  .and (.or (inc (.const 2) (.const 10)) (inc (.const 2) (.const 11)))
    (.not (.and (inc (.const 2) (.const 10)) (inc (.const 2) (.const 11))))

/-- **Overlap is decided by extremal evaluation**: possible (both open tuples hold in one member),
not necessary. -/
theorem overlap_extremal :
    spec.extremalVerdict overlap = some (.underdetermined ⟨true, true, false⟩) := by decide

/-- Enumeration agrees. -/
theorem overlap_enumerated :
    spec.enumVerdict 8 overlap = some (.underdetermined ⟨true, true, false⟩) := by decide

/-- **Inclusion has mixed polarity**: extremal evaluation declines, enumeration answers — `0` is in
`10` and known not to be in `11`, so inclusion is determined false. -/
theorem included_refused_then_enumerated :
    spec.extremalVerdict included = none ∧ spec.enumVerdict 8 included = some (.determined .no) := by
  decide

/-- **A constraint correlates open tuples**: under "exactly one", extremal evaluation declines and
enumeration finds overlap determined false, while each open tuple remains possible. -/
theorem constrained_overlap :
    let V : IntervalSpec sig := ⟨known, openTuples, [exactlyOne]⟩
    V.extremalVerdict overlap = none ∧
      V.enumVerdict 8 overlap = some (.determined .no) ∧
      V.enumVerdict 8 ⟨.tt, inc (.const 2) (.const 10)⟩ = some (.underdetermined ⟨true, true, false⟩) ∧
      V.enumVerdict 8 ⟨.tt, inc (.const 2) (.const 11)⟩ = some (.underdetermined ⟨true, true, false⟩) := by
  decide

/-- **Supply changes the family, not the other facts**: with both tuples known the overlap is
determined true; with both removed from the open list (known not to hold) it is determined false. -/
theorem supply_variation :
    (IntervalSpec.mk (σ := sig) { known with holds := fun _ => [[0, 10], [1, 11], [2, 10], [2, 11]] } []
        []).extremalVerdict overlap = some (.determined .yes) ∧
      (IntervalSpec.mk (σ := sig) known [] []).extremalVerdict overlap = some (.determined .no) := by
  decide

/-- **An allowance is a refusal, not an answer**: with an allowance of one open tuple, fewer than the
question's family has, enumeration declines. -/
theorem over_allowance : spec.enumVerdict 1 included = none := by decide

end Incidence

/-! ## A ternary relation and its projections -/

namespace Ternary

inductive Sym where
  | T
  deriving DecidableEq, Repr

def sig : Signature := ⟨Unit, Sym, fun _ => [(), (), ()]⟩

instance : DecidableEq sig.rel := inferInstanceAs (DecidableEq Sym)

def tbl (ts : List (List ℕ)) : Table sig := ⟨fun _ => [0, 1], fun c => some c, fun _ => ts⟩

/-- Even-parity triples over `{0, 1}`. -/
def even : Table sig := tbl [[0, 0, 0], [0, 1, 1], [1, 0, 1], [1, 1, 0]]

/-- All triples over `{0, 1}`. -/
def full : Table sig := tbl [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0], [1, 0, 1], [1, 1, 0], [1, 1, 1]]

def L : Listed sig := ⟨[even, full], []⟩

/-- Pairwise projection questions: some completion of the pair `(x, y)` at positions `(i, j)`. -/
def proj01 (x y : ℕ) : Question sig := ⟨.tt, .ex 0 () (.rel Sym.T [.const x, .const y, .var 0])⟩
def proj02 (x z : ℕ) : Question sig := ⟨.tt, .ex 0 () (.rel Sym.T [.const x, .var 0, .const z])⟩
def proj12 (y z : ℕ) : Question sig := ⟨.tt, .ex 0 () (.rel Sym.T [.var 0, .const y, .const z])⟩

/-- **Same projections, different ternary relation**: every pairwise projection question is
determined true over the family, while "`T(1,1,1)`?" is underdetermined. -/
theorem projections_do_not_determine :
    (∀ x ∈ [0, 1], ∀ y ∈ [0, 1],
      L.verdict (proj01 x y) = .determined .yes ∧ L.verdict (proj02 x y) = .determined .yes ∧
        L.verdict (proj12 x y) = .determined .yes) ∧
      L.verdict ⟨.tt, .rel Sym.T [.const 1, .const 1, .const 1]⟩ = .underdetermined ⟨true, true, false⟩ := by
  decide

end Ternary

/-! ## Correlation: a family is not its atomic fields -/

namespace Correlation

inductive Sym where
  | R
  deriving DecidableEq, Repr

def sig : Signature := ⟨Unit, Sym, fun _ => [(), ()]⟩

instance : DecidableEq sig.rel := inferInstanceAs (DecidableEq Sym)

def tbl (ts : List (List ℕ)) : Table sig := ⟨fun _ => [0, 1], fun c => some c, fun _ => ts⟩

/-- Both tuples or neither. -/
def together : Listed sig := ⟨[tbl [[0, 1], [1, 0]], tbl []], []⟩
/-- Exactly one of the two tuples. -/
def apart : Listed sig := ⟨[tbl [[0, 1]], tbl [[1, 0]]], []⟩

def Rab : Formula sig := .rel Sym.R [.const 0, .const 1]
def Rba : Formula sig := .rel Sym.R [.const 1, .const 0]

def same : Question sig := ⟨.tt, .or (.and Rab Rba) (.and (.not Rab) (.not Rba))⟩

/-- **Equal atomic fields, opposite joint answers.** -/
theorem atomic_fields_equal_joint_differs :
    together.verdict ⟨.tt, Rab⟩ = apart.verdict ⟨.tt, Rab⟩ ∧
      together.verdict ⟨.tt, Rba⟩ = apart.verdict ⟨.tt, Rba⟩ ∧
      together.verdict same = .determined .yes ∧ apart.verdict same = .determined .no := by
  decide

/-- **A varying relation is not a fixed extent**: the union of the possible tuples answers "both?"
yes and the intersection answers "either?" no, while over `apart` the first is determined no and
the second determined yes. -/
theorem fixed_readings_fail :
    (Listed.mk [tbl [[0, 1], [1, 0]]] []).verdict ⟨.tt, .and Rab Rba⟩ = .determined .yes ∧
      apart.verdict ⟨.tt, .and Rab Rba⟩ = .determined .no ∧
      (Listed.mk [tbl []] []).verdict ⟨.tt, .or Rab Rba⟩ = .determined .no ∧
      apart.verdict ⟨.tt, .or Rab Rba⟩ = .determined .yes := by
  decide

/-! ### What a verdict rests on

Three tables, with the presupposition `R(0,1)` and the body `R(1,0)`: the first answers *yes*, the second
*no*, the third *inapplicable*.  Without constraints the verdict is underdetermined among all three and
rests on nothing; under the constraint `R(0,1)` it is underdetermined between *yes* and *no*, and the
exclusion of *inapplicable* rests on that constraint.  With the explanation carrying only two witnesses,
the two families could not be told apart. -/

def threeTables : List (Table sig) := [tbl [[0, 1], [1, 0]], tbl [[0, 1]], tbl []]
def unconstrained : Listed sig := ⟨threeTables, []⟩
def constrained : Listed sig := ⟨threeTables, [Rab]⟩
def given : Question sig := ⟨Rab, Rba⟩

/-- The answers witnessed, and the constraints the rest rests on. -/
def witnessedAnswers : Listed.Explanation sig → List Cascade.Ans
  | .underdetermined ws _ => ws.map (·.1)
  | .determined a _ _ => [a]
  | .noAdmissible _ => []

def restsOn : Listed.Explanation sig → List ℕ
  | .underdetermined _ s => s
  | .determined _ s _ => s
  | .noAdmissible c => c

theorem explained :
    witnessedAnswers (unconstrained.explain given) = [.yes, .no, .inapplicable] ∧
      restsOn (unconstrained.explain given) = [] ∧
      witnessedAnswers (constrained.explain given) = [.yes, .no] ∧
      restsOn (constrained.explain given) = [0] := by
  decide

end Correlation

end Cascade.Language.Examples
