import CascadeMemory.Inquiry.Menus.Preservation

/-!
# Menus of bounded size

Preservation of one-question menus is inclusion of the unions of the guaranteed sets (`preserves_encard_one_iff`).
Preservation of menus with at most as many questions as the replacement has procedures is preservation of all menus
(`preserves_univ_iff_encard_le`).  If each question of `SC` is missed by at most one procedure of `SD`, a minimal menu
lost has as many questions as `SD` has procedures (`encard_eq_of_minimal_lost`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Menus.Preservation

variable {P R Q : Type*} {SC : P → Set Q} {SD : R → Set Q}

theorem preserves_encard_one_iff :
    Preserves {M | M.encard = 1} SC SD ↔ ⋃ p, SC p ⊆ ⋃ r, SD r := by
  simp only [Preserves, Offers, Set.mem_setOf_eq, Set.encard_eq_one, Set.iUnion_subset_iff]
  constructor
  · intro h p q hq
    simpa using h {q} ⟨q, rfl⟩ ⟨p, by simpa using hq⟩
  · rintro h _ ⟨q, rfl⟩ ⟨p, hp⟩
    simpa using h p (hp rfl)

theorem preserves_univ_iff_encard_le :
    Preserves Set.univ SC SD ↔ Preserves {M | M.encard ≤ ENat.card R} SC SD := by
  refine ⟨Preserves.mono (Set.subset_univ _), fun h => (preserves_univ_iff _ _).2 fun p => ?_⟩
  by_contra! hne
  choose q hq hr using fun r => Set.not_subset.1 (hne r)
  obtain ⟨r, h⟩ := h (Set.range q)
    (by simpa [Set.image_univ, Set.encard_univ] using Set.encard_image_le q Set.univ)
    ⟨p, Set.range_subset_iff.2 hq⟩
  exact hr r (h ⟨r, rfl⟩)

theorem encard_eq_of_minimal_lost {M : Set Q}
    (h : ∀ p, ∀ q ∈ SC p, {r | q ∉ SD r}.Subsingleton)
    (hM : Minimal (fun M => Offers SC M ∧ ¬ Offers SD M) M) : M.encard = ENat.card R := by
  obtain ⟨⟨p, hp⟩, hn⟩ := hM.1
  choose q hq hr using fun r => Set.not_subset.1 fun hs => hn ⟨r, hs⟩
  have hsub : Set.range q ⊆ M := Set.range_subset_iff.2 hq
  have hinj : q.Injective := fun r s hrs => h p _ (hp (hq r)) (hr r) (by simpa [hrs] using hr s)
  rw [(hM.2 ⟨⟨p, hsub.trans hp⟩, fun ⟨r, h⟩ => hr r (h ⟨r, rfl⟩)⟩ hsub).antisymm hsub,
    ← Set.image_univ, hinj.encard_image, Set.encard_univ]

end Cascade.Inquiry.Menus.Preservation
