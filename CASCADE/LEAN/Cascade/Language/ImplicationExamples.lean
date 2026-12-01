import Cascade.Language.ImplicationTable

/-!
# Cascade.Language.ImplicationExamples — correlated open tuples, decided exactly

Every statement is checked by evaluating the certified procedures (`decide`), so it is a statement
about the semantic verdict of the declared family (`IntervalSpec.implicationVerdict_eq`,
`IntervalSpec.enumVerdict_eq`, `IntervalSpec.extremalVerdict_eq`).  One sort with elements
`0, 1, 2`, each named by its number; two unary symbols `R` and `S`.

* **A correlation among open tuples is invisible to the class** (`Invisible`): with `R(0) ↔ R(1)`
  (two implications) and both tuples open, polarity-consistent questions have the verdicts they
  have with no constraint, while the mixed question `R(0) ↔ R(1)` — refused by the implication
  procedure — is determined *yes* by enumeration and underdetermined without the constraint.
* **A correlation carries an exclusion** (`Excluded`): adding `R(1) → S(2)` with `S(2)` impossible
  excludes `R(1)`, and the correlation excludes `R(0)` with it: "`R(0)`?" is determined *no*, where
  the independent (product) reading answers underdetermined; without the correlation it stays
  underdetermined.
* **A correlation carries a known fact** (`Forced`): with `S(2)` known and `S(2) → R(1)`, "`R(0)`?"
  is determined *yes*.
* **The guard** (`Guard`): `R(0)` known, `R(0) → R(1)`, `R(1)` impossible — *no admissible
  situation*, also by enumeration.
* **One-sided class** (`OneSided`): `R(0) → S(1)` with the question "given `¬R(0)`, `S(1)`?" is in the
  class (each answer condition has an orientation along which the implication rises) although the
  yes condition reads `R` negatively and `S` positively.
* **Crossing is refused, and must be** (`Crossing`): with `R(0) → S(1)`, "`R(0) ∧ ¬S(1)`?" is refused;
  evaluating its yes condition at the table the procedure would use reports *yes possible*, while the
  verdict is determined *no*.
* **Agreement with enumeration** on a list of questions over each family, computed.
* **Counted work** (`chain_work`, `chain_work_formula`): on a chain of implications listed from its
  end the counter is `n² + 6n + 1` for `n = 1, …, 12` links (checked at these lengths only).  The
  counter does not see the open tuples (`wide_counter`): it is the same for two and for six open
  tuples, while the upper table evaluated holds all of them.
-/

namespace Cascade.Language.Examples.Implication
open Cascade Cascade.Language

/-- One sort; `R` (`true`) and `S` (`false`), unary. -/
abbrev sig : Signature := ⟨Unit, Bool, fun _ => [()]⟩

def R (c : ℕ) : Formula sig := .rel true [.const c]
def S (c : ℕ) : Formula sig := .rel false [.const c]
/-- `a → b`, written `¬a ∨ b`. -/
def imp (a b : Formula sig) : Formula sig := .or (.not a) b

/-- Elements `0, 1, 2`, each named by its number, with the given known tuples. -/
def tbl (known : Bool → List (List ℕ)) : Table sig := ⟨fun _ => [0, 1, 2], fun c => some c, known⟩

def spec (known : Bool → List (List ℕ)) (opn : List (Bool × List ℕ)) (cs : List (Formula sig)) :
    IntervalSpec sig :=
  ⟨tbl known, opn, cs⟩

def nothing : Bool → List (List ℕ) := fun _ => []

def ask (b : Formula sig) : Question sig := ⟨.tt, b⟩

/-- "`R(0) ↔ R(1)`?" -/
def same : Question sig := ask (.or (.and (R 0) (R 1)) (.and (.not (R 0)) (.not (R 1))))

/-- Questions for the agreement checks; each answer condition is polarity-consistent except the no
condition of "given `R(0)`, `R(1)`?". -/
def consistentQuestions : List (Question sig) :=
  [ask (R 0), ask (R 1), ask (.and (R 0) (R 1)), ask (.or (R 0) (R 1)), ask (.not (R 0)),
   ⟨R 0, R 1⟩, ⟨.not (S 2), R 0⟩, ask (.ex 0 () (R 0)), ask (.all 0 () (.not (.rel true [.var 0])))]

/-- Wherever the implication procedure answers, enumeration answers the same. -/
def agreesOn (V : IntervalSpec sig) (qs : List (Question sig)) : Bool :=
  qs.all fun q =>
    match V.implicationVerdict q, V.enumVerdict 8 q with
    | .ok v, some w => v == w
    | .ok _, none => false
    | .error _, _ => true

/-- How many of the questions the implication procedure answers. -/
def answered (V : IntervalSpec sig) (qs : List (Question sig)) : ℕ :=
  (qs.filter V.implicationApplies).length

namespace Invisible

/-- `R(0)`, `R(1)` open, `R(0) ↔ R(1)`. -/
def V : IntervalSpec sig := spec nothing [(true, [0]), (true, [1])] [imp (R 0) (R 1), imp (R 1) (R 0)]

/-- The same supply without the constraints. -/
def P : IntervalSpec sig := { V with constraints := [] }

/-- **Polarity-consistent questions do not see the correlation.** -/
theorem consistent_unchanged :
    V.implicationVerdict (ask (R 0)) = .ok (.underdetermined ⟨true, true, false⟩) ∧
      P.extremalVerdict (ask (R 0)) = some (.underdetermined ⟨true, true, false⟩) ∧
      V.implicationVerdict (ask (.and (R 0) (R 1))) = .ok (.underdetermined ⟨true, true, false⟩) ∧
      P.extremalVerdict (ask (.and (R 0) (R 1))) = some (.underdetermined ⟨true, true, false⟩) := by
  decide

/-- **The mixed question sees it**: refused by the implication procedure, determined *yes* by
enumeration, underdetermined without the constraint. -/
theorem mixed_sees :
    V.implicationVerdict same = .error (.crossing .yes) ∧
      V.enumVerdict 8 same = some (.determined .yes) ∧
      P.enumVerdict 8 same = some (.underdetermined ⟨true, true, false⟩) := by
  decide

/-- Computed agreement: eight of the nine questions are in the class, all agree with enumeration. -/
theorem agrees : agreesOn V consistentQuestions = true ∧ answered V consistentQuestions = 8 := by
  decide

end Invisible

namespace Excluded

/-- `R(0)`, `R(1)` open, `S(2)` impossible; `R(0) ↔ R(1)` and `R(1) → S(2)`. -/
def V : IntervalSpec sig :=
  spec nothing [(true, [0]), (true, [1])] [imp (R 0) (R 1), imp (R 1) (R 0), imp (R 1) (S 2)]

/-- The independent (product) reading: the same open tuples, no constraint. -/
def P : IntervalSpec sig := { V with constraints := [] }

/-- Without the correlation: only `R(1) → S(2)`. -/
def U : IntervalSpec sig := { V with constraints := [imp (R 1) (S 2)] }

/-- **The correlation carries the exclusion**: "`R(0)`?" is determined *no* (as enumeration
confirms), the product reading answers underdetermined, and without the correlation the question
stays underdetermined. -/
theorem carries_exclusion :
    V.implicationVerdict (ask (R 0)) = .ok (.determined .no) ∧
      V.enumVerdict 8 (ask (R 0)) = some (.determined .no) ∧
      P.extremalVerdict (ask (R 0)) = some (.underdetermined ⟨true, true, false⟩) ∧
      U.implicationVerdict (ask (R 0)) = .ok (.underdetermined ⟨true, true, false⟩) := by
  decide

/-- The excluded tuples are constructed: `S(2)` (impossible), then `R(1)`, then `R(0)`. -/
theorem excluded_tuples :
    V.implications.map V.excluded = some [(false, [2]), (true, [1]), (true, [0])] := by decide

/-- Computed agreement: seven of the nine questions are in the class, all agree with enumeration. -/
theorem agrees : agreesOn V consistentQuestions = true ∧ answered V consistentQuestions = 7 := by
  decide

end Excluded

namespace Forced

/-- `S(2)` known; `R(0)`, `R(1)` open; `S(2) → R(1)` and `R(0) ↔ R(1)`. -/
def V : IntervalSpec sig :=
  spec (fun b => if b then [] else [[2]]) [(true, [0]), (true, [1])]
    [imp (S 2) (R 1), imp (R 1) (R 0), imp (R 0) (R 1)]

/-- **The correlation carries a known fact**: "`R(0)`?" is determined *yes*; the product reading
answers underdetermined. -/
theorem carries_fact :
    V.implicationVerdict (ask (R 0)) = .ok (.determined .yes) ∧
      V.enumVerdict 8 (ask (R 0)) = some (.determined .yes) ∧
      ({ V with constraints := [] } : IntervalSpec sig).extremalVerdict (ask (R 0)) =
        some (.underdetermined ⟨true, true, false⟩) := by
  decide

/-- Computed agreement: eight of the nine questions are in the class, all agree with enumeration. -/
theorem agrees : agreesOn V consistentQuestions = true ∧ answered V consistentQuestions = 8 := by
  decide

end Forced

namespace Guard

/-- `R(0)` known, `R(1)` impossible, `R(0) → R(1)`. -/
def V : IntervalSpec sig := spec (fun b => if b then [[0]] else []) [] [imp (R 0) (R 1)]

/-- **No admissible situation**, also by enumeration. -/
theorem no_admissible :
    V.implicationVerdict (ask .tt) = .ok .noAdmissible ∧ V.enumVerdict 8 (ask .tt) = some .noAdmissible ∧
      V.implicationVerdict (ask (R 0)) = .ok .noAdmissible := by
  decide

end Guard

namespace OneSided

/-- `R(0)`, `S(1)` open; `R(0) → S(1)`. -/
def V : IntervalSpec sig := spec nothing [(true, [0]), (false, [1])] [imp (R 0) (S 1)]

/-- "Given `¬R(0)`, `S(1)`?" -/
def q : Question sig := ⟨.not (R 0), S 1⟩

/-- **In the class although its yes condition reads `R` negatively and `S` positively**: each
answer condition has an orientation along which the implication does not lead downward. -/
theorem answered :
    V.implicationApplies q = true ∧
      V.implicationVerdict q = .ok (.underdetermined ⟨true, true, true⟩) ∧
      V.enumVerdict 8 q = some (.underdetermined ⟨true, true, true⟩) := by
  decide

end OneSided

namespace Crossing

/-- `R(0)`, `S(1)` open; `R(0) → S(1)`. -/
def V : IntervalSpec sig := spec nothing [(true, [0]), (false, [1])] [imp (R 0) (S 1)]

/-- "`R(0)` and not `S(1)`?" -/
def q : Question sig := ask (.and (R 0) (.not (S 1)))

/-- **Refused, and rightly**: the yes condition holds at the upper table of its own orientation
(`R` positive, `S` negative), so three evaluations would report *yes possible*; the verdict is
determined *no*. -/
theorem refused_rightly :
    V.implicationVerdict q = .error (.crossing .yes) ∧
      (V.implications.map fun K => q.yesCond.eval (V.upperTable K q.yesCond.polOf) Assign.empty) =
        some true ∧
      V.enumVerdict 8 q = some (.determined .no) := by
  decide

/-- A constraint that is not an implication between ground atoms is refused with its position. -/
theorem not_implication :
    (spec nothing [(true, [0]), (true, [1])] [imp (R 0) (R 1), .or (R 0) (R 1)]).implicationVerdict
      (ask (R 0)) = .error (.notImplication 1) := by
  decide

end Crossing

/-! ## Counted work on a chain -/

/-- `R(0)` known; `R(i) → R(i+1)` for `i < n`, listed from the end of the chain; `R(1) … R(n)` open. -/
def chain (n : ℕ) : IntervalSpec sig :=
  ⟨⟨fun _ => List.range (n + 1), fun c => some c, fun b => if b then [[0]] else []⟩,
   (List.range n).map (fun i => (true, [i + 1])),
   ((List.range n).reverse).map (fun i => imp (R i) (R (i + 1)))⟩

/-- **The adversarial order**: on a chain of four implications listed from its end, the forced
tuples need one pass per link and a final pass; the counted work stays within the bound
`5·k·(k + 1) + 2·k`. -/
theorem chain_work :
    (chain 4).implicationVerdict (ask (R 4)) = .ok (.determined .yes) ∧
      (chain 4).implicationWork (ask (R 4)) = 41 ∧
      (chain 4).implications.map (fun K => Reach.passes (IntervalSpec.links K) ((chain 4).knownPremises K)) =
        some 5 := by
  decide

/-- **The counted work on the chain, for one to twelve links**: exactly `n² + 6n + 1`.  This is
checked for these lengths only; no formula is proved for every length (the proved bound is
`IntervalSpec.implicationWork_le`). -/
theorem chain_work_formula :
    ∀ n ∈ List.range' 1 12, (chain n).implicationWork (ask (R n)) = n * n + 6 * n + 1 := by
  decide

/-! ## What the counter does not count -/

/-- `R(0)` known; `R(1) … R(n)` open; one implication `R(0) → R(1)`. -/
def wide (n : ℕ) : IntervalSpec sig :=
  ⟨⟨fun _ => List.range (n + 1), fun c => some c, fun b => if b then [[0]] else []⟩,
   (List.range n).map (fun i => (true, [i + 1])),
   [imp (R 0) (R 1)]⟩

/-- **The counter does not see the open tuples**: it is `8` for two and for six open tuples, while
the upper table on which the answer conditions are evaluated holds every open tuple (and each
possibility test `IntervalSpec.upB` searches the list of open tuples). -/
theorem wide_counter :
    (wide 2).implicationWork (ask (R 1)) = 8 ∧ (wide 6).implicationWork (ask (R 1)) = 8 ∧
      (wide 2).implications.map (fun K => (((wide 2).upperTable K (fun _ => true)).holds true).length) =
        some 3 ∧
      (wide 6).implications.map (fun K => (((wide 6).upperTable K (fun _ => true)).holds true).length) =
        some 7 := by
  decide

end Cascade.Language.Examples.Implication
