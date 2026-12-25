import CascadeMemory.Matching.InfiniteSelections
import CascadeMemory.Matching.MiddleRecord

/-!
# Hall's condition for a composite, stated on its factors

With the second factor fixed, the first factor enters only through how many sources each set `T` of middle points
confines.  A composite assignment exists exactly when no `T` confines more sources than it has targets, provided each
source has finitely many targets through the middle region (`assignment_compVia_iff_confined`).  So the middle points
in use have at least as many targets as there are sources.  The sizes alone obey only `k ≤ u ≤ w`, for `u` sources
using `k` middle points and `w` targets, with `k` positive when `u` is (`exists_middle_sizes_iff`).
-/

set_option autoImplicit false

namespace Cascade.Matching
open _root_.Organization.Lift

variable {A B C : Type} {R : A → B → Prop} {S : B → C → Prop} {U : Set A} {V : Set B} {W : Set C}

theorem cov_of_compVia (h : Cov (compVia R S V) U W) : Cov R U V :=
  fun a ha => let ⟨_, _, b, hb, r, _⟩ := h a ha; ⟨b, hb, r⟩

theorem covR_of_compVia (h : CovR (compVia R S V) U W) : CovR S V W :=
  fun c hc => let ⟨_, _, b, hb, _, s⟩ := h c hc; ⟨b, hb, s⟩

theorem assignment_of_cov (hU : U.Subsingleton) (h : Cov R U V) : Assignment R U V := by
  choose f hf hR using h
  exact ⟨fun a => ⟨f a a.2, hf a a.2⟩, fun a b _ => Subtype.ext (hU a.2 b.2), fun a => hR a a.2⟩

theorem assignment_compVia_iff_confined (hf : ∀ a ∈ U, {c ∈ W | compVia R S V a c}.Finite) :
    Assignment (compVia R S V) U W ↔
      ∀ T ⊆ V, {a ∈ U | ∀ b ∈ V, R a b → b ∈ T}.encard ≤ {c ∈ W | ∃ b ∈ T, S b c}.encard := by
  constructor
  · rintro ⟨g, hg, h⟩ T -
    let i : {a ∈ U | ∀ b ∈ V, R a b → b ∈ T} → {c ∈ W | ∃ b ∈ T, S b c} := fun a =>
      ⟨g ⟨a, a.2.1⟩, (g _).2, let ⟨b, hb, r, s⟩ := h ⟨a, a.2.1⟩; ⟨b, a.2.2 b hb r, s⟩⟩
    refine Function.Embedding.encard_le ⟨i, fun a b e => Subtype.ext ?_⟩
    have e : (i a).1 = (i b).1 := congrArg _ e
    exact congrArg (fun x : U => x.1) (hg (Subtype.ext e))
  · refine fun h => (assignment_iff_hall_of_finite_targets hf).2 fun s => ?_
    rw [← Set.encard_coe_eq_coe_finsetCard, ← Subtype.val_injective.encard_image]
    refine (Set.encard_le_encard ?_).trans ((h {b ∈ V | ∃ a ∈ s, R a.1 b} fun _ hb => hb.1).trans
      (Set.encard_le_encard ?_))
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨a.2, fun b hb r => ⟨hb, a, ha, r⟩⟩
    · rintro c ⟨hc, b, ⟨hb, a, ha, r⟩, hs⟩
      exact ⟨hc, a, ha, b, hb, r, hs⟩

theorem exists_middle_sizes_iff {u k w : ℕ} :
    (∃ (f : Fin u → Fin k) (S : Fin k → Fin w → Prop), f.Surjective ∧ Continues f S) ↔
      k ≤ u ∧ u ≤ w ∧ (0 < u → 0 < k) := by
  constructor
  · rintro ⟨f, S, hf, g, hg, -⟩
    exact ⟨by simpa using Fintype.card_le_of_surjective f hf, by simpa using Fintype.card_le_of_injective g hg,
      fun h => (f ⟨0, h⟩).pos⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun a => if h : a.1 < k then ⟨a, h⟩ else ⟨0, h₃ a.pos⟩, fun _ _ => True,
      fun b => ⟨⟨b, b.2.trans_le h₁⟩, by simp⟩, Fin.castLE h₂, Fin.castLE_injective h₂, fun _ => trivial⟩

end Cascade.Matching
