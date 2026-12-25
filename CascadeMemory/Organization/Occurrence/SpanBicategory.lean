import CascadeMemory.Organization.Occurrence.SpanMultiplicity
import Mathlib.CategoryTheory.Bicategory.Span.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Occurrence structures in the bicategory of spans

An occurrence structure over `A` and `B` is a 1-cell from `A` to `B` in Mathlib's bicategory of spans of types, and
`spanEnds` is its composition.  Images preserve identities and composition, and every matrix of natural numbers over
finite types is the multiplicity of a finite structure.  Each lift of the image relation holds
iff there is a 2-cell into the structure from a structure on the selections: for `All` the one with all pairs, for `Cov`
and `CovR` the graph of a function, for `Matching` the graph of a bijection, and for `Ex` a single pair (`lifts_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.SpanBicategory

open CategoryTheory Span _root_.Organization.Occurrence _root_.Organization.Lift SpanMultiplicity

/-- Types and spans between them. -/
abbrev Spans := SpanBicat Type ⊤ ⊤

variable {O O' O₁ O₂ O₃ A B C D : Type}

/-- An occurrence structure as a 1-cell.  An incidence `R` is the structure `Subtype.val : {p // R p.1 p.2} → A × B`,
whose image is `R`. -/
def cell (ends : O → A × B) : (⟨A⟩ : Spans) ⟶ ⟨B⟩ :=
  SpanBicat.mkHom (↾fun o => (ends o).1) (↾fun o => (ends o).2) trivial trivial

theorem ends_hom {e : O → A × B} {e' : O' → A × B} (i : cell e ⟶ cell e') (o : O) : e' (i.hom o) = e o :=
  Prod.ext (show (i.hom ≫ (cell e').l) o = (cell e).l o by rw [i.hom_l])
    (show (i.hom ≫ (cell e').r) o = (cell e).r o by rw [i.hom_r])

/-- A map of occurrences that keeps the endpoints, as a 2-cell. -/
def mapCell {e : O → A × B} {e' : O' → A × B} (f : O → O') (h : ∀ o, e' (f o) = e o) : cell e ⟶ cell e' :=
  SpanBicat.mkHom₂ (↾f) (by ext o; exact congrArg Prod.fst (h o)) (by ext o; exact congrArg Prod.snd (h o))

theorem nonempty_iso_iff {e : O → A × B} {e' : O' → A × B} : Nonempty (cell e ≅ cell e') ↔ IsoOver e e' :=
  ⟨fun ⟨i⟩ => ⟨(SpanBicat.apexIso i).toEquiv, ends_hom i.hom⟩, fun ⟨f, h⟩ =>
    ⟨⟨mapCell f h, mapCell f.symm fun o => by rw [← h, f.apply_symm_apply], by
      ext o; exact f.symm_apply_apply o, by ext o; exact f.apply_symm_apply o⟩⟩⟩

theorem nonempty_hom_iff {s : O → A × B} {e : O' → A × B} :
    Nonempty (cell s ⟶ cell e) ↔ ∀ o, img e (s o).1 (s o).2 :=
  ⟨fun ⟨i⟩ o => ⟨i.hom o, ends_hom i o⟩, fun h => ⟨mapCell _ fun o => (h o).choose_spec⟩⟩

/-- The occurrences of an identity: one for each element. -/
noncomputable def idIso : cell (fun a : A => (a, a)) ≅ 𝟙 (⟨A⟩ : Spans) := SpanBicat.mkIso₂ (Iso.refl _)

open Limits.PullbackCone.IsLimit in
noncomputable def compIso (e₁ : O₁ → A × B) (e₂ : O₂ → B × C) : cell (spanEnds e₁ e₂) ≅ cell e₁ ≫ cell e₂ :=
  let h := SpanBicat.isLimitCompPullbackCone (cell e₁) (cell e₂)
  SpanBicat.mkIso₂ (equivPullbackObj h).symm.toIso
    (by ext p; exact congrArg (fun o => (e₁ o).1) (equivPullbackObj_symm_apply_fst h p))
    (by ext p; exact congrArg (fun o => (e₂ o).2) (equivPullbackObj_symm_apply_snd h p))

open Bicategory in
theorem spanEnds_laws (e₁ : O₁ → A × B) (e₂ : O₂ → B × C) (e₃ : O₃ → C × D) :
    IsoOver (spanEnds (fun a : A => (a, a)) e₁) e₁ ∧ IsoOver (spanEnds e₁ fun b : B => (b, b)) e₁ ∧
      IsoOver (spanEnds (spanEnds e₁ e₂) e₃) (spanEnds e₁ (spanEnds e₂ e₃)) := by
  simp only [← nonempty_iso_iff]
  exact ⟨⟨compIso _ _ ≪≫ whiskerRightIso idIso _ ≪≫ λ_ _⟩, ⟨compIso _ _ ≪≫ whiskerLeftIso _ idIso ≪≫ ρ_ _⟩,
    ⟨compIso _ _ ≪≫ whiskerRightIso (compIso _ _) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (compIso _ _).symm ≪≫
      (compIso _ _).symm⟩⟩

theorem img_diag : img (fun a : A => (a, a)) = Eq := by
  funext a b; simp [img]

theorem mult_diag [Fintype A] [DecidableEq A] : mult (fun a : A => (a, a)) = 1 := by
  funext a b
  rw [mult_apply, Matrix.one_apply, Fintype.card_subtype]
  split_ifs with h
  · simp [h, Finset.filter_eq']
  · simp [Finset.filter_eq_empty_iff]; grind

theorem exists_mult_eq [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (M : Matrix A B ℕ) :
    mult (fun x : Σ p : A × B, Fin (M p.1 p.2) => x.1) = M := by
  funext a b
  rw [mult_apply, Fintype.card_congr (Equiv.sigmaSubtype (a, b)), Fintype.card_fin]

theorem lifts_iff (e : O → A × B) (U : Set A) (V : Set B) :
    (All (img e) U V ↔ Nonempty (cell (fun p : U × V => (p.1.1, p.2.1)) ⟶ cell e)) ∧
    (Cov (img e) U V ↔ ∃ f : U → V, Nonempty (cell (fun a : U => (a.1, (f a).1)) ⟶ cell e)) ∧
    (CovR (img e) U V ↔ ∃ f : V → U, Nonempty (cell (fun b : V => ((f b).1, b.1)) ⟶ cell e)) ∧
    (Matching (img e) U V ↔ ∃ f : U ≃ V, Nonempty (cell (fun a : U => (a.1, (f a).1)) ⟶ cell e)) ∧
    (Ex (img e) U V ↔ ∃ p : U × V, Nonempty (cell (fun _ : Unit => (p.1.1, p.2.1)) ⟶ cell e)) := by
  simp only [nonempty_hom_iff]
  refine ⟨by simp [All], ?_, ?_, ?_, by simp [Ex]⟩
  · exact ⟨fun h => ⟨fun a => ⟨_, (h a a.2).choose_spec.1⟩, fun a => (h a a.2).choose_spec.2⟩,
      fun ⟨f, h⟩ a ha => ⟨_, (f ⟨a, ha⟩).2, h ⟨a, ha⟩⟩⟩
  · exact ⟨fun h => ⟨fun b => ⟨_, (h b b.2).choose_spec.1⟩, fun b => (h b b.2).choose_spec.2⟩,
      fun ⟨f, h⟩ b hb => ⟨_, (f ⟨b, hb⟩).2, h ⟨b, hb⟩⟩⟩
  · exact ⟨fun ⟨f, hf, h⟩ => ⟨.ofBijective f hf, h⟩, fun ⟨f, h⟩ => ⟨f, f.bijective, h⟩⟩

end Cascade.Organization.Occurrence.SpanBicategory
