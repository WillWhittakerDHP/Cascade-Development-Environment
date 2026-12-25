import CascadeMemory.Withdrawal.FollowUps.CompleteCatalogues

/-!
# Interchangeable replies under other edits

Let `𝒮` be a collection of finite sets of premises, closed under withdrawal.  Two replies have the same verdicts at
every set in `𝒮` exactly when the supports in `𝒮` agree, for the follow-up and for its negation
(`allowed_interch_iff_supports`).  Corrections of content or of a law take this form when the premises are all versions
of every entry and `𝒮` allows only some sets of versions, for instance those with at most one version of each entry.

If edits give families `Γ i` inside the base, among them each single situation of the base, two follow-ups have the same
verdicts after every edit exactly when they agree at each situation of the base (`interch_iff_pointwise`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.FollowUps.Referent

open Cascade.Support

variable {M A P : Type}

theorem allowed_interch_iff_supports {base : Set M} {prem : P → M → Prop} {Q : A → M → Prop}
    {𝒮 : Set (Set P)} (h𝒮 : IsLowerSet 𝒮) (hf : ∀ S ∈ 𝒮, S.Finite) (a b : A) :
    (∀ S ∈ 𝒮, verdict (Q a) (fam base prem S) = verdict (Q b) (fam base prem S)) ↔
      ∀ S ∈ 𝒮, (IsSupport base prem (Q a) {False} S S ↔ IsSupport base prem (Q b) {False} S S) ∧
        (IsSupport base prem (fun m => ¬ Q a m) {False} S S ↔
          IsSupport base prem (fun m => ¬ Q b m) {False} S S) := by
  have key (C : Set P) (hC : C ∈ 𝒮) := interch_iff_supports_of_minComplete (base := base) (prem := prem)
    (Q := Q) (a := a) (b := b) (minComplete_of_finite _ (hf C hC)) (minComplete_of_finite _ (hf C hC))
    (minComplete_of_finite _ (hf C hC)) (minComplete_of_finite _ (hf C hC))
  have cut (q : M → Prop) (C S : Set P) :
      IsSupport base prem q {False} C S ↔ S ⊆ C ∧ IsSupport base prem q {False} S S :=
    ⟨fun h => ⟨h.1, subset_rfl, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  constructor
  · intro h S hS
    have := (key S hS).1 fun T hT => h T (h𝒮 hT hS)
    exact ⟨this.1 S, this.2 S⟩
  · intro h S hS
    refine (key S hS).2 ⟨fun T => ?_, fun T => ?_⟩ S subset_rfl <;> rw [cut, cut _ S] <;>
      refine and_congr_right fun hT => ?_
    exacts [(h T (h𝒮 hT hS)).1, (h T (h𝒮 hT hS)).2]

theorem interch_iff_pointwise {ι : Type} {base : Set M} {Γ : ι → Set M} (hΓ : ∀ i, Γ i ⊆ base)
    (hs : ∀ m ∈ base, ∃ i, Γ i = {m}) (φ ψ : M → Prop) :
    (∀ i, verdict φ (Γ i) = verdict ψ (Γ i)) ↔ ∀ m ∈ base, φ m ↔ ψ m := by
  refine ⟨fun h m hm => ?_, fun h i => ?_⟩
  · obtain ⟨i, hi⟩ := hs m hm
    simpa [verdict, hi] using congrArg Prod.fst (h i)
  · have (m) (hm : m ∈ Γ i) := h m (hΓ i hm)
    simp +contextual only [verdict, this]

end Cascade.Withdrawal.FollowUps.Referent
