import CascadeMemory.Inquiry.RestrictionFutures.Compression

/-!
# Restriction futures when the demand or the description changes

Under arbitrary evidence restriction, an image of the family determines the futures of a question that is not
constant on the domain only if it is injective there; and pairing two questions gives the meet of their future
equivalences and the union of their sets of separated pairs.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures.DemandChange

open _root_.Inquiry.Resolution Compression
open Cascade.Withdrawal (SameFuture)

variable {W A B : Type}

theorem image_determines_future_iff_injOn (q : W → B) (a : W → A) {D : Set W}
    (hq : ∃ x ∈ D, ∃ y ∈ D, q x ≠ q y) :
    (∀ Γ ⊆ D, ∀ Γ' ⊆ D, a '' Γ = a '' Γ' → SameFuture (partIssue q) Γ Γ') ↔ Set.InjOn a D := by
  refine ⟨fun h m hm m' hm' ha => ?_, fun h Γ hΓ Γ' hΓ' e => ?_⟩
  · obtain ⟨x, hx, hne⟩ : ∃ x ∈ D, q x ≠ q m := by
      by_contra! hc
      obtain ⟨x, hx, y, hy, hxy⟩ := hq
      exact hxy ((hc x hx).trans (hc y hy).symm)
    have hun : ∀ Γ : Set W, m ∈ Γ → x ∈ Γ → Γ ∉ partIssue q := fun Γ h1 h2 ⟨b, hb⟩ =>
      hne ((hb x h2).trans (hb m h1).symm)
    -- `{m, x}` and `{m, m', x}` have one image, and the first is unresolved
    have := (rfut_partIssue_iff_eq_or_resolved q _ _).1 (h {m, x} (Set.pair_subset hm hx) {m', m, x}
      (Set.insert_subset hm' (Set.pair_subset hm hx)) (by simp [Set.image_insert_eq, ha]))
    have e := this.resolve_right fun h => hun _ (by simp) (by simp) h.1
    have hxm : m' ∈ ({m, x} : Set W) := e ▸ Set.mem_insert _ _
    obtain rfl | rfl := hxm
    · rfl
    · have := (rfut_partIssue_iff_eq_or_resolved q _ _).1 (h {m} (by simpa) {m, m'}
        (Set.pair_subset hm hm') (by simp [Set.image_insert_eq, ha]))
      obtain e | h2 := this
      · exact ((e ▸ Set.mem_insert_of_mem _ rfl : m' ∈ ({m} : Set W)) : m' = m).symm
      · exact (hun _ (by simp) (by simp) h2.2).elim
  · rw [(h.image_eq_image_iff hΓ hΓ').1 e]
    exact (Cascade.Withdrawal.sameFuture_equivalence _).refl _

theorem rfut_partIssue_prod_iff (q₁ : W → A) (q₂ : W → B) (Γ Γ' : Set W) :
    SameFuture (partIssue fun w => (q₁ w, q₂ w)) Γ Γ' ↔
      SameFuture (partIssue q₁) Γ Γ' ∧ SameFuture (partIssue q₂) Γ Γ' := by
  have key : ∀ Γ : Set W, Γ ∈ partIssue (fun w => (q₁ w, q₂ w)) ↔ Γ ∈ partIssue q₁ ∧ Γ ∈ partIssue q₂ :=
    fun Γ => ⟨fun ⟨b, hb⟩ => ⟨⟨b.1, fun w hw => congrArg Prod.fst (hb w hw)⟩,
      ⟨b.2, fun w hw => congrArg Prod.snd (hb w hw)⟩⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨(a, b), fun w hw => Prod.ext (ha w hw) (hb w hw)⟩⟩
  constructor
  · simp only [rfut_partIssue_iff_eq_or_resolved, key]; tauto
  · exact fun ⟨h₁, h₂⟩ E => by rw [key, key, h₁ E, h₂ E]

theorem Delta_prod (q₁ : W → A) (q₂ : W → B) (Γ : Set W) :
    Delta (fun w => (q₁ w, q₂ w)) Γ = Delta q₁ Γ ∪ Delta q₂ Γ := by
  ext p; simp [Delta]; tauto

end Cascade.Inquiry.RestrictionFutures.DemandChange
