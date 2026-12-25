import Mathlib.ModelTheory.Types

/-!
# Sourced first-order claims about designated subjects

A case is a model of a theory `T`, the organizations admitted, with the subject each handle designates in it.  A
source's claim is a first-order formula whose free variables are handles.

* A record rewritten along a renaming of handles and a map of vocabularies admits exactly the cases whose reduct the
  old record admits (`fam_translate`).  If the map of vocabularies is injective, its answers to the old questions are
  the old answers in the cases where handles given one name have one subject (`image_fam_translate`).
* The complete types of `T` realized by the cases of a record are those containing every accepted claim (`fam_types`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.FirstOrderClaims

open FirstOrder FirstOrder.Language

universe u v w x

variable {L L' : Language.{u, v}} {T : L.Theory} {S : Type*} {H H' : Type w} {A : Type*}

/-- An organized subject matter satisfying `T`, and what each handle designates in it. -/
abbrev Case (T : L.Theory) (H : Type w) := Σ M : Theory.ModelType.{u, v, x} T, H → M

/-- The cases in which every claim of an accepted source holds. -/
def fam (T : L.Theory) (Q : Set (S × L.Formula H)) (acc : Set S) : Set (Case.{u, v, w, x} T H) :=
  {c | ∀ e ∈ Q, e.1 ∈ acc → e.2.Realize c.2}

/-- Rename the handles of a record by `ρ` and its vocabulary by `φ`. -/
def translate (φ : L →ᴸ L') (ρ : H → H') (Q : Set (S × L.Formula H)) : Set (S × L'.Formula H') :=
  Prod.map id (fun κ => φ.onFormula (κ.relabel ρ)) '' Q

/-- Read a case through the old vocabulary and the old handles. -/
def reduct (φ : L →ᴸ L') (ρ : H → H') (c : Case.{u, v, w, x} (φ.onTheory T) H') : Case.{u, v, w, x} T H :=
  ⟨c.1.reduct φ, c.2 ∘ ρ⟩

theorem fam_translate (φ : L →ᴸ L') (ρ : H → H') (Q : Set (S × L.Formula H)) (acc : Set S) :
    fam.{u, v, w, x} (φ.onTheory T) (translate φ ρ Q) acc = reduct φ ρ ⁻¹' fam T Q acc := by
  ext c
  simp only [fam, translate, Set.forall_mem_image, Set.mem_preimage]
  refine forall₂_congr fun e _ => imp_congr_right fun _ => ?_
  exact (@LHom.realize_onFormula _ _ _ (φ.reduct c.1) _ _ φ (φ.isExpansionOn_reduct _) _ _).trans
    (@Formula.realize_relabel _ _ (φ.reduct c.1) _ _ _ _ _)

theorem mem_range_reduct_iff {φ : L →ᴸ L'} (hφ : φ.Injective) (ρ : H → H') (c : Case.{u, v, w, x} T H) :
    c ∈ Set.range (reduct φ ρ) ↔ ∀ h h', ρ h = ρ h' → c.2 h = c.2 h' := by
  classical
  constructor
  · rintro ⟨c, rfl⟩ h h' e
    exact congrArg c.2 e
  · obtain ⟨M, σ⟩ := c
    intro h
    let : Inhabited M := Classical.inhabited_of_nonempty M.nonempty'
    have hM : (Theory.ModelType.defaultExpansion hφ M).reduct φ = M := by
      obtain ⟨M, _, _, _⟩ := M
      have := hφ.isExpansionOn_default M
      simp only [Theory.ModelType.reduct, Theory.ModelType.defaultExpansion]
      congr 1
      · exact Structure.ext (funext₃ fun _ f x => this.map_onFunction f x)
          (funext₃ fun _ r x => this.map_onRelation r x)
      · exact proof_irrel_heq _ _
    refine ⟨⟨Theory.ModelType.defaultExpansion hφ M, Function.extend ρ σ fun _ => (default : M)⟩, ?_⟩
    refine Sigma.ext hM (heq_of_eq (funext fun x => ?_))
    change Function.extend ρ σ (fun _ => (default : M)) (ρ x) = σ x
    exact Function.FactorsThrough.extend_apply (f := ρ) (g := σ) (fun a b e => h a b e) _ x

theorem image_fam_translate {φ : L →ᴸ L'} (hφ : φ.Injective) (ρ : H → H') (Q : Set (S × L.Formula H)) (acc : Set S)
    (q : Case.{u, v, w, x} T H → A) :
    (q ∘ reduct φ ρ) '' fam (φ.onTheory T) (translate φ ρ Q) acc =
      q '' (fam T Q acc ∩ {c : Case.{u, v, w, x} T H | ∀ h h', ρ h = ρ h' → c.2 h = c.2 h'}) := by
  rw [Set.image_comp, fam_translate, Set.image_preimage_eq_inter_range]
  congr 2
  exact Set.ext (mem_range_reduct_iff hφ ρ)

theorem fam_types (Q : Set (S × L.Formula H)) (acc : Set S) :
    (fun c : Case.{u, v, w, max u v w} T H => T.typeOf c.2) '' fam T Q acc =
      {p | ∀ e ∈ Q, e.1 ∈ acc → Formula.equivSentence e.2 ∈ p} := by
  ext p
  constructor
  · rintro ⟨c, hc, rfl⟩ e he hs
    exact Theory.CompleteType.formula_mem_typeOf.2 (hc e he hs)
  · intro hp
    obtain ⟨M, σ, rfl⟩ := T.exists_modelType_is_realized_in p
    exact ⟨⟨M, σ⟩, fun e he hs => Theory.CompleteType.formula_mem_typeOf.1 (hp e he hs), rfl⟩

end Cascade.Reference.Identity.FirstOrderClaims
