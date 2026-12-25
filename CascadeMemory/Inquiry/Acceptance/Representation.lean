import CascadeMemory.Inquiry.Acceptance.Revocation

/-!
# What a representation of a grant must distinguish

`r` is what a rule reads of a case and `B` the readings it forbids.  A change of the permitted readings gives the duty
that a grant leaves exactly when the grant treats alike the breaches that the rule reads alike
(`grant_through_reading_iff`).  With cases (work, signer, in force) and a grant for one work, under one signer, while in
force, no reading that forgets one of the three gives that duty (`grant_needs_work_signer_date`).

Let the record read `eR` after a revocation and `eL` after the evidence of the grant is lost, and be observed along with
the work.  The two then give the same pairs of observation and duty exactly when no case is open, or the entries are
equal and no pair disappears on revocation (`record_separates_revocation_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

open Set Revocation

variable {α ρ ε : Type*} (r : α → ρ) (J D K : Set α)

theorem grant_through_reading_iff (B : Set ρ) :
    (∃ C : Set ρ, ∀ c, owed (r ⁻¹' B) K c ↔ r c ∉ C) ↔
      ∀ c c', r c = r c' → r c ∈ B → c ∈ K → c' ∈ K := by
  constructor
  · rintro ⟨C, h⟩ c c' e hB hK
    by_contra hK'
    exact ((h c).2 (e ▸ (h c').1 ⟨show r c' ∈ B from e ▸ hB, hK'⟩)).2 hK
  · refine fun h => ⟨(r '' {c | owed (r ⁻¹' B) K c})ᶜ, fun c => ?_⟩
    rw [notMem_compl_iff]
    exact ⟨fun hc => ⟨c, hc, rfl⟩, fun ⟨c', ⟨hB, hK⟩, e⟩ =>
      ⟨show r c ∈ B from e ▸ hB, fun hc => hK (h c c' e.symm (e ▸ hB) hc)⟩⟩

theorem grant_needs_work_signer_date :
    ∀ r ∈ [fun c : Bool × Bool × Bool => c.2, fun c => (c.1, c.2.2), fun c => (c.1, c.2.1)],
      ¬ ∃ C : Set (Bool × Bool), ∀ c, owed (r ⁻¹' univ) {(true, true, true)} c ↔ r c ∉ C := by
  simp only [grant_through_reading_iff]
  simp

theorem record_separates_revocation_iff (eR eL : ε) :
    pairs (fun c => (r c, eR)) J (owed D ∅) =
        pairs (fun cg : α × Bool => (r cg.1, eL)) (J ×ˢ univ) (owedG D K) ↔
      J = ∅ ∨ eL = eR ∧ ¬ Disappears (P1 r J D K) (P0 r J D) := by
  have key : ∀ {β : Type _} (s : β → ρ) (e : ε) (I : Set β) (d : β → Prop),
      pairs (fun c => (s c, e)) I d = (fun p : ρ × Prop => ((p.1, e), p.2)) '' pairs s I d :=
    fun s e I d => by simp only [pairs, image_image]
  rcases J.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · simp [pairs]
  · rw [or_iff_right (nonempty_iff_ne_empty.1 ⟨c, hc⟩), ← revocation_as_growth_iff, P0_eq_owed_empty]
    constructor
    · intro h
      have he : eL = eR := by
        have : ((r c, eR), owed D ∅ c) ∈ pairs (fun c => (r c, eR)) J (owed D ∅) := ⟨c, hc, rfl⟩
        rw [h] at this
        obtain ⟨_, _, e⟩ := this
        exact congrArg (·.1.2) e
      subst he
      rw [key r, key fun cg : α × Bool => r cg.1] at h
      exact ⟨rfl, (image_injective.2 (fun p q e => by simpa [Prod.ext_iff] using e) h).symm⟩
    · rintro ⟨rfl, h⟩
      rw [key r, key fun cg : α × Bool => r cg.1, h]

end Cascade.Inquiry.Acceptance
