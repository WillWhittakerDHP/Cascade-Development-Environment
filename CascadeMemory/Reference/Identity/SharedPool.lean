import Cascade.Reference.Consequences
import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Tokens for an unlisted bearer, shared by several descriptions

Without constraints and reports, a pool of tokens offered to every description leaves every pattern of sameness among
the descriptions possible, with all of them referring into the pool, exactly when it has at least as many tokens as
there are descriptions (`every_pattern_iff`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.SharedPool

theorem every_pattern_iff (A : Atoms) (I : InputA) (T : Finset ℕ) (hT : ∀ d < I.nDesc, ∀ b ∈ T, some b ∈ I.candOf d)
    (hc : I.constraints = []) (hr : I.reports = []) :
    (∀ r : Setoid (Fin I.nDesc), ∃ W, AdmissibleA A I W ∧ (∀ i : Fin I.nDesc, ∃ b ∈ T, W.ref i = some b) ∧
      ∀ i j : Fin I.nDesc, corefA W i j ↔ r i j) ↔ I.nDesc ≤ T.card := by
  constructor
  · intro h
    obtain ⟨W, -, href, hco⟩ := h ⊥
    choose g hg hW using href
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := T) g (fun i _ => hg i) fun i _ j _ hij =>
      (hco i j).1 ⟨g i, hW i, hij ▸ hW j⟩
    simpa using this
  · intro h r
    obtain ⟨e⟩ : Nonempty (Fin I.nDesc ↪ T) := Function.Embedding.nonempty_of_card_le (by simpa using h)
    let g : Fin I.nDesc → T := fun i => e (Quotient.mk r i).out
    have hW : ∀ i : Fin I.nDesc, (if h : (i : ℕ) < I.nDesc then some (g ⟨i, h⟩ : ℕ) else none) = some (g i : ℕ) :=
      fun i => dif_pos i.2
    refine ⟨⟨fun d => if h : d < I.nDesc then some (g ⟨d, h⟩ : ℕ) else none, fun _ => true, fun _ _ => false⟩,
      ⟨fun d => ?_, fun _ _ _ _ => rfl, by simp [hc], by simp [hr]⟩, fun i => ⟨g i, (g i).2, hW i⟩, fun i j => ?_⟩
    · by_cases hd : d < I.nDesc
      · simpa [hd] using hT d hd _ (g ⟨d, hd⟩).2
      · simp [hd, InputA.candOf]
    · simp only [corefA, hW, Option.some.injEq, exists_eq_left', Subtype.val_inj, g, e.injective.eq_iff,
        Quotient.out_inj]
      exact eq_comm.trans Quotient.eq

end Cascade.Reference.Identity.SharedPool
