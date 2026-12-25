import Ops.Direct
import Cascade.Language.Polarity

/-!
# Unate compiled gates are polarity-consistent formulas

Read mask bit `i` as the nullary relation symbol `i` (`bitSig`, `toFormula`).  A variable occurs in a compiled gate with
a polarity exactly when its symbol occurs in the formula with that polarity (`mem_cgOcc_iff`), so the occurrences of the
compiled gates of a request are unate exactly when the conjunction of their formulas is polarity-consistent
(`unate_occ_iff`): `Ops.Unate` is `Cascade.Language.Formula.PolarityConsistent` under this translation.
-/

set_option autoImplicit false

namespace Cascade.Ops.GatePolarity

open _root_.Ops Cascade.Language

/-- One sort, and a nullary relation symbol for each mask bit. -/
abbrev bitSig : Signature := ⟨Unit, Nat, fun _ => []⟩

/-- A compiled gate as a formula: mask bit `i` is the nullary symbol `i`. -/
def toFormula : CGate → Formula bitSig
  | .const b => if b then .tt else .ff
  | .var i => .rel i []
  | .not g => .not (toFormula g)
  | .and g h => .and (toFormula g) (toFormula h)
  | .or g h => .or (toFormula g) (toFormula h)

/-- The conjunction of the formulas of a list of compiled gates. -/
def conj (gs : List CGate) : Formula bitSig := gs.foldr (fun g φ => .and (toFormula g) φ) .tt

theorem mem_cgOcc_iff (i : Nat) (p : Bool) : ∀ (pol : Bool) (g : CGate),
    (i, p) ∈ cgOcc pol g ↔ i ∈ (toFormula g).occ (p == pol)
  | pol, .const b => by cases b <;> simp [cgOcc, toFormula, Formula.occ]
  | pol, .var j => by cases p <;> cases pol <;> simp [cgOcc, toFormula, Formula.occ, eq_comm]
  | pol, .not g => by
    rw [cgOcc, toFormula, Formula.occ, mem_cgOcc_iff i p (!pol) g]
    cases p <;> cases pol <;> rfl
  | pol, .and g h => by simp [cgOcc, toFormula, Formula.occ, mem_cgOcc_iff i p pol g, mem_cgOcc_iff i p pol h]
  | pol, .or g h => by simp [cgOcc, toFormula, Formula.occ, mem_cgOcc_iff i p pol g, mem_cgOcc_iff i p pol h]

theorem unate_occ_iff (I : Input) (sh : Shape) :
    Unate (occ I sh) ↔ (conj ((ces I sh).map Prod.snd)).PolarityConsistent := by
  have key : ∀ (gs : List CGate) (i : Nat) (p : Bool), (i, p) ∈ gs.flatMap (cgOcc true) ↔ i ∈ (conj gs).occ p := by
    intro gs i p
    induction gs with
    | nil => simp [conj, Formula.occ]
    | cons g gs ih =>
      rw [List.flatMap_cons, List.mem_append, ih, mem_cgOcc_iff, beq_true]
      simp [conj, Formula.occ]
  have e : occ I sh = ((ces I sh).map Prod.snd).flatMap (cgOcc true) := by rw [List.flatMap_map]; rfl
  simp only [Unate, Formula.PolarityConsistent, e, key]
  tauto

end Cascade.Ops.GatePolarity
