import Cascade.Language.Preservation

/-!
# Existential formulas are carried forward by embeddings

A homomorphism that is injective and reflects names and relations preserves and reflects the truth of quantifier-free
formulas (`Hom.sat_iff_of_quantifierFree`) and carries existential formulas forward (`Hom.sat_of_existential`).
Negation is allowed in both classes; positive existential formulas are existential (`Formula.PosEx.existential`).
-/

set_option autoImplicit false

namespace Cascade.Language

variable {σ : Signature} {E E' : Type}

/-- No quantifier. -/
def Formula.QuantifierFree : Formula σ → Prop
  | .not φ => QuantifierFree φ
  | .and φ ψ | .or φ ψ => QuantifierFree φ ∧ QuantifierFree ψ
  | .ex .. | .all .. => False
  | _ => True

/-- No universal quantifier, and negation only of quantifier-free formulas.  Existential quantifiers in front of a
quantifier-free formula are the prenex case. -/
def Formula.Existential : Formula σ → Prop
  | .not φ => φ.QuantifierFree
  | .and φ ψ | .or φ ψ => Existential φ ∧ Existential ψ
  | .ex _ _ φ => Existential φ
  | .all .. => False
  | _ => True

theorem Formula.PosEx.existential {φ : Formula σ} (h : φ.PosEx) : φ.Existential := by
  induction φ with
  | and p q hp hq | or p q hp hq => exact ⟨hp h.1, hq h.2⟩
  | ex x s p hp => exact hp h
  | not | all => exact h.elim
  | _ => trivial

namespace Hom

variable {I : Interp σ E} {J : Interp σ E'} (f : Hom I J) (hf : Function.Injective f.toFun)
  (hc : ∀ c, I.const c = none → J.const c = none) (hr : ∀ r es, J.holds r (es.map f.toFun) → I.holds r es)
include hf hc hr

theorem sat_iff_of_quantifierFree {φ : Formula σ} (h : φ.QuantifierFree) (ρ : Assign E) :
    sat I ρ φ ↔ sat J (mapAssign f.toFun ρ) φ := by
  have ev (t : Term) : t.eval J (mapAssign f.toFun ρ) = (t.eval I ρ).map f.toFun := by
    cases e : t.eval I ρ with
    | some a => exact f.eval_some e
    | none => cases t with
      | var x => simp only [Term.eval] at e; simp [Term.eval, mapAssign, e]
      | const c => exact hc c e
  have evl (ts : List Term) :
      Term.evalList J (mapAssign f.toFun ρ) ts = (Term.evalList I ρ ts).map (List.map f.toFun) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [Term.evalList, ev, ih]; cases t.eval I ρ <;> cases Term.evalList I ρ ts <;> rfl
  induction φ with
  | tt | ff => rfl
  | not p ih => exact not_congr (ih h)
  | and p q i j => exact and_congr (i h.1) (j h.2)
  | or p q i j => exact or_congr (i h.1) (j h.2)
  | rel r ts =>
    refine ⟨f.sat_of_posEx _ ρ trivial, ?_⟩
    simp only [sat_rel_iff, evl, Option.map_eq_some_iff]
    rintro ⟨_, ⟨es, h1, rfl⟩, h2⟩; exact ⟨es, h1, hr r es h2⟩
  | eq t u =>
    refine ⟨f.sat_of_posEx _ ρ trivial, ?_⟩
    simp only [sat_eq_iff, ev, Option.map_eq_some_iff]
    rintro ⟨_, ⟨x, h1, rfl⟩, y, h2, h3⟩; exact ⟨x, h1, hf h3 ▸ h2⟩
  | ex | all => exact h.elim

theorem sat_of_existential {φ : Formula σ} (h : φ.Existential) (ρ : Assign E) :
    sat I ρ φ → sat J (mapAssign f.toFun ρ) φ := by
  induction φ generalizing ρ with
  | not p => exact (f.sat_iff_of_quantifierFree hf hc hr (φ := .not p) h ρ).1
  | and p q i j => exact And.imp (i h.1 ρ) (j h.2 ρ)
  | or p q i j => exact Or.imp (i h.1 ρ) (j h.2 ρ)
  | ex x s p ih =>
    rintro ⟨a, h1, h2⟩
    exact ⟨f.toFun a, f.dom s a h1, by rw [← mapAssign_update]; exact ih h _ h2⟩
  | all => exact h.elim
  | _ => exact f.sat_of_posEx _ ρ trivial

end Hom

end Cascade.Language
