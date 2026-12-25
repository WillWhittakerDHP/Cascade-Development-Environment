import Organization.Language.Incidence
import CascadeMemory.Language.Preservation.HomomorphicInvariance
import CascadeMemory.Organization.Lift.MatchingUndefinable

/-!
# Which lifts are positive existential

A homomorphism of incidences-with-relation is a homomorphism of their interpretations.  The some-pair lift is defined by
a positive existential formula (`exLift_iff_sat`).  The every-pair, coverage and matching lifts are defined by no such
formula and by no Boolean combination of such formulas, already on three participants and two wholes: each of them
differs between two structures with homomorphisms both ways that fix the wholes.
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.PositiveExistentialLifts

open Cascade.Language Visibility MatchingUndefinable
open _root_.Organization.Language (wholes mapAssign_wholes)

def toHom {P W P' W' : Type} {S : IncRel P W} {T : IncRel P' W'} (h : Visibility.Hom S T) :
    Cascade.Language.Hom (interp S) (interp T) where
  toFun := Sum.map h.fp h.fw
  dom s e he := by
    cases s <;> obtain ⟨x, rfl⟩ := he
    exacts [⟨h.fp x, rfl⟩, ⟨h.fw x, rfl⟩]
  const _ _ he := by cases he
  holds r es he := by
    match r, es, he with
    | .inc, [.inl p, .inr w], he => exact h.inc p w he
    | .rel, [.inl p, .inl q], he => exact h.rel p q he

/-- Some participant of the whole `0` is related to some participant of the whole `1`. -/
def exFml : Formula sig :=
  .ex 2 Srt.part (.ex 3 Srt.part (.and (.rel Sym.inc [.var 2, .var 0])
    (.and (.rel Sym.inc [.var 3, .var 1]) (.rel Sym.rel [.var 2, .var 3]))))

theorem exFml_posEx : exFml.PosEx := by simp [exFml, Formula.PosEx]

theorem exLift_iff_sat {P W : Type} (S : IncRel P W) (w w' : W) :
    S.exLift w w' ↔ sat (interp S) (wholes w w') exFml := by
  simp [exFml, sat, Term.evalList, Term.eval, interp, wholes, Function.update, IncRel.exLift, IncRel.contents,
    _root_.Organization.Lift.Ex]

theorem boolPosEx_of_posEx {σ : Signature} : ∀ φ : Formula σ, φ.PosEx → φ.BoolPosEx
  | .tt, _ | .ff, _ | .rel _ _, _ | .eq _ _, _ => trivial
  | .and φ ψ, h | .or φ ψ, h => ⟨boolPosEx_of_posEx φ h.1, boolPosEx_of_posEx ψ h.2⟩
  | .ex _ _ _, h => h

theorem not_definable {φ : Formula sig} (hφ : φ.BoolPosEx) :
    (¬ ∀ S : IncRel (Fin 3) (Fin 2), sat (interp S) (wholes 0 1) φ ↔ S.allLift 0 1) ∧
    (¬ ∀ S : IncRel (Fin 3) (Fin 2), sat (interp S) (wholes 0 1) φ ↔ S.covLift 0 1) ∧
    ¬ ∀ S : IncRel (Fin 3) (Fin 2), sat (interp S) (wholes 0 1) φ ↔ S.matchLift 0 1 := by
  have key {S T : IncRel (Fin 3) (Fin 2)} (f : Visibility.Hom S T) (g : Visibility.Hom T S) (hf : f.fw = id)
      (hg : g.fw = id) : sat (interp S) (wholes 0 1) φ ↔ sat (interp T) (wholes 0 1) φ :=
    sat_iff_of_homs (toHom f) (toHom g) ((mapAssign_wholes _ _ _ _).trans (by rw [hf]; rfl))
      ((mapAssign_wholes _ _ _ _).trans (by rw [hg]; rfl)) φ hφ
  have weak := key Examples.WeakWholes.toBig Examples.WeakWholes.toSmall rfl rfl
  have twin := key Examples.TwinWholes.fromSmall Examples.TwinWholes.toSmall rfl rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact Examples.WeakWholes.big_not_all ((h _).1 (weak.1 ((h _).2 Examples.WeakWholes.small_all)))
  · exact Examples.WeakWholes.big_not_cov ((h _).1 (weak.1 ((h _).2 Examples.WeakWholes.small_cov)))
  · exact Examples.TwinWholes.twin_not_match ((h _).1 (twin.1 ((h _).2 Examples.TwinWholes.small_match)))

end Cascade.Organization.Lift.PositiveExistentialLifts
