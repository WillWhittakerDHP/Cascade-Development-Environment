import CascadeMemory.Withdrawal.Ledgers.FutureFixedPoint
import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement

/-!
# When two repertoires can be judged separately

The greatest fixed point of the meet of two monotone operators is the meet of their greatest fixed points exactly when
that meet is a post-fixed point of both (`gfp_inf_eq_iff`).  Future equivalence for a union of repertoires is the
greatest fixed point of such a meet (`fut_eq_gfp`, `refineStep_union`), which gives
`Cascade.Observation.Retention.fut_union_iff`. So is bisimilarity for relational operations (`bisimilar_sum_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

theorem gfp_inf_eq_iff {α : Type*} [CompleteLattice α] (f g : α →o α) :
    (f ⊓ g).gfp = f.gfp ⊓ g.gfp ↔ f.gfp ⊓ g.gfp ≤ f (f.gfp ⊓ g.gfp) ⊓ g (f.gfp ⊓ g.gfp) := by
  refine ⟨fun h => h ▸ (f ⊓ g).map_gfp.ge, fun h => le_antisymm (le_inf ?_ ?_) ((f ⊓ g).le_gfp h)⟩
  exacts [OrderHom.gfp.monotone inf_le_left, OrderHom.gfp.monotone inf_le_right]

open Withdrawal.Ledgers.EntryLedger (refineStep) in
theorem refineStep_union {S Op O : Type*} (act : S → Op → S) (obs : S → O) (Ω₁ Ω₂ : Set Op) :
    refineStep act obs (Ω₁ ∪ Ω₂) = refineStep act obs Ω₁ ⊓ refineStep act obs Ω₂ := by
  ext R s t
  change (_ ∧ ∀ o ∈ Ω₁ ∪ Ω₂, _) ↔ (_ ∧ _) ∧ _ ∧ _
  simp only [Set.mem_union, or_imp, forall_and]
  tauto

open Dynamics.Bisimulation

variable {S L L₁ L₂ : Type*}

/-- One step of refinement for relational operations: the states are alike under `p`, and every step of either is
matched by a step of the other with the same label to an `R`-related state. -/
def bisimStep (T : LTS S L) (p : Setoid S) : (S → S → Prop) →o (S → S → Prop) where
  toFun R x y := p x y ∧ ∀ a, (∀ x', T.step a x x' → ∃ y', T.step a y y' ∧ R x' y') ∧
    ∀ y', T.step a y y' → ∃ x', T.step a x x' ∧ R x' y'
  monotone' _ _ h _ _ k := ⟨k.1, fun a => ⟨fun x' hx => ((k.2 a).1 x' hx).imp fun _ => .imp_right (h _ _),
    fun y' hy => ((k.2 a).2 y' hy).imp fun _ => .imp_right (h _ _)⟩⟩

theorem bisimilar_eq_gfp (T : LTS S L) (p : Setoid S) : Bisimilar T p = (bisimStep T p).gfp := by
  apply le_antisymm
  · rintro x y ⟨R, hR, h⟩
    exact (bisimStep T p).le_gfp (a := R) (fun x y h => ⟨hR.2 x y h, hR.1 x y h⟩) x y h
  · intro x y h
    have hfix := (bisimStep T p).map_gfp.ge
    exact ⟨_, ⟨fun x y h => (hfix x y h).2, fun x y h => (hfix x y h).1⟩, h⟩

theorem bisimilar_sum_iff (T₁ : LTS S L₁) (T₂ : LTS S L₂) (p : Setoid S) :
    Bisimilar ⟨Sum.elim T₁.step T₂.step⟩ p = Bisimilar T₁ p ⊓ Bisimilar T₂ p ↔
      IsBisim T₁ (Bisimilar T₁ p ⊓ Bisimilar T₂ p) ∧ IsBisim T₂ (Bisimilar T₁ p ⊓ Bisimilar T₂ p) := by
  have e : bisimStep ⟨Sum.elim T₁.step T₂.step⟩ p = bisimStep T₁ p ⊓ bisimStep T₂ p := by
    ext R x y
    change (_ ∧ ∀ a : L₁ ⊕ L₂, _) ↔ (_ ∧ _) ∧ _ ∧ _
    rw [Sum.forall]
    exact and_and_left
  have hp : ∀ x y, (Bisimilar T₁ p ⊓ Bisimilar T₂ p) x y → p x y := fun x y h => h.1.elim fun R h => h.1.2 x y h.2
  rw [bisimilar_eq_gfp, e, bisimilar_eq_gfp, bisimilar_eq_gfp, gfp_inf_eq_iff, ← bisimilar_eq_gfp, ← bisimilar_eq_gfp]
  exact ⟨fun h => ⟨fun x y k => (h x y k).1.2, fun x y k => (h x y k).2.2⟩,
    fun h x y k => ⟨⟨hp x y k, h.1 x y k⟩, hp x y k, h.2 x y k⟩⟩

end Cascade.Observation.Retention
