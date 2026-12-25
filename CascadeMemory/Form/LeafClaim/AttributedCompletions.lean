import Organization.Language.RivalTranslation
import CascadeMemory.Form.LeafClaim.PortionFormulas

/-!
# Portion formulas as sentences about attributed completions

A completion with a supplied valuation of its leaves by features is an interpretation of the attribute signature, and
the claims about portions translate into sentences about it: truth agrees at each completion and valuation
(`sat_toFormula`), so exactly the same claims are realizable over all completions and valuations (`realizable_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.AttributedCompletions

open Cascade.Language Cascade.Language.Completions _root_.Form PortionFormulas
open _root_.Organization.Language.RivalTranslation

/-- A one-portion formula, read at the leaf that variable 0 names. -/
def localFormula : LF → Formula attrSig
  | .tt => .tt
  | .ff => .ff
  | .feat a => .rel (ARel.attr a) [.var 0]
  | .under y => .rel (ARel.base (.den y)) [.var 0]
  | .inFrom s => .ex 1 CSort.leaf (.and (.rel (ARel.base .edge) [.var 1, .var 0]) (.rel (ARel.base (.den s)) [.var 1]))
  | .not p => .not (localFormula p)
  | .and p q => .and (localFormula p) (localFormula q)
  | .or p q => .or (localFormula p) (localFormula q)

def toFormula : QF → Formula attrSig
  | .tt => .tt
  | .ff => .ff
  | .route S T ℓ => lift (routeFml S T ℓ)
  | .ex x => .ex 0 CSort.leaf (.rel (ARel.base (.den x)) [.var 0])
  | .exs x ψ => .ex 0 CSort.leaf (.and (.rel (ARel.base (.den x)) [.var 0]) (localFormula ψ))
  | .alls x ψ => .all 0 CSort.leaf (.or (.not (.rel (ARel.base (.den x)) [.var 0])) (localFormula ψ))
  | .not p => .not (toFormula p)
  | .and p q => .and (toFormula p) (toFormula q)
  | .or p q => .or (toFormula p) (toFormula q)

variable {P : Pres} {G : Comp}

theorem sat_localFormula (hG : P.Completes G) (w : LVal) {ρ : Assign ℕ} {l : ℕ} (hl : l ∈ G.leaves)
    (hρ : ρ 0 = some l) (ψ : LF) :
    sat (attrInterp P G fun a l => w a l = true) ρ (localFormula ψ) ↔ ψ.holds P G w l := by
  induction ψ with
  | tt | ff => exact Iff.rfl
  | feat a => simp [localFormula, sat, Term.evalList, Term.eval, hρ, attrInterp, attrHolds, LF.holds, hl]
  | under y => simp [localFormula, sat, Term.evalList, Term.eval, hρ, attrInterp, attrHolds, compHolds, LF.holds, hl]
  | inFrom s =>
    simp only [localFormula, sat, Term.evalList, Term.eval, attrInterp, LF.holds]
    simp [hρ, attrHolds, compHolds]
    exact ⟨fun ⟨a, _, he, _, hd⟩ => ⟨a, he, hd⟩, fun ⟨a, he, hd⟩ => ⟨a, (hG.edges _ he).1, he, (hG.edges _ he).1, hd⟩⟩
  | not p ih => exact not_congr ih
  | and p q ih ih' => exact and_congr ih ih'
  | or p q ih ih' => exact or_congr ih ih'

theorem sat_toFormula (hG : P.Completes G) (w : LVal) (φ : QF) :
    sat (attrInterp P G fun a l => w a l = true) Assign.empty (toFormula φ) ↔ φ.holds P G w := by
  have hden (x l : ℕ) (hl : l ∈ G.leaves) : sat (attrInterp P G fun a l => w a l = true)
      (Function.update Assign.empty 0 (some l)) (.rel (ARel.base (.den x)) [.var 0]) ↔ P.den G x l :=
    sat_localFormula hG w hl (Function.update_self ..) (.under x)
  induction φ with
  | tt | ff => exact Iff.rfl
  | route S T ℓ => exact (sat_lift ..).trans (ans_iff_sat hG S T ℓ).symm
  | ex x => exact exists_congr fun l => and_congr_right (hden x l)
  | exs x ψ => exact exists_congr fun l => and_congr_right fun hl =>
      and_congr (hden x l hl) (sat_localFormula hG w hl (Function.update_self ..) ψ)
  | alls x ψ =>
    refine forall_congr' fun l => imp_congr_right fun hl => Iff.trans ?_ imp_iff_not_or.symm
    exact or_congr (not_congr (hden x l hl)) (sat_localFormula hG w hl (Function.update_self ..) ψ)
  | not p ih => exact not_congr ih
  | and p q ih ih' => exact and_congr ih ih'
  | or p q ih ih' => exact or_congr ih ih'

theorem realizable_iff (P : Pres) (φ : QF) : (∃ G w, P.Completes G ∧ φ.holds P G w) ↔
    ∃ G α, P.Completes G ∧ sat (attrInterp P G α) Assign.empty (toFormula φ) := by
  classical
  constructor
  · rintro ⟨G, w, hG, h⟩
    exact ⟨G, _, hG, (sat_toFormula hG w φ).2 h⟩
  · rintro ⟨G, α, hG, h⟩
    refine ⟨G, fun a l => decide (α a l), hG, (sat_toFormula hG _ φ).1 ?_⟩
    simpa only [decide_eq_true_eq] using h

end Cascade.Form.LeafClaim.AttributedCompletions
