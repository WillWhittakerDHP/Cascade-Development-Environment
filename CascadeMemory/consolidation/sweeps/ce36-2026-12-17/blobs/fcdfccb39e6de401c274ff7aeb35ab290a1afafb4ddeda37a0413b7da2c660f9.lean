import Cascade.Support

/-! CE-22 V4: the missing general bridge from "removing premises changes the answer field" to
exclusion and essentiality (no finiteness, no decidability). -/

namespace CE22
open Cascade.Support Cascade.Answer

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}

/-- Fewer premises give the same answer field iff they exclude every answer the full catalogue
excludes. -/
theorem field_eq_iff_excludes {T C : Set P} (hTC : T ⊆ C) :
    Field (fam base prem T) q = Field (fam base prem C) q ↔
      Excludes base prem q (Field (fam base prem C) q)ᶜ T := by
  rw [excludes_iff_field]
  constructor
  · intro h; rw [h]; exact disjoint_compl_right
  · intro h
    exact Set.Subset.antisymm (Set.disjoint_compl_right_iff_subset.1 h) (field_anti hTC)

/-- **Single-premise ablation that changes the field is essentiality** for the exclusion of the
answers the catalogue excludes. -/
theorem essential_compl_field_iff {C : Set P} {p : P} :
    Essential base prem q (Field (fam base prem C) q)ᶜ C p ↔
      p ∈ C ∧ Field (fam base prem (C \ {p})) q ≠ Field (fam base prem C) q := by
  have hC : Excludes base prem q (Field (fam base prem C) q)ᶜ C := by
    rw [excludes_iff_field]; exact disjoint_compl_right
  rw [ne_eq, field_eq_iff_excludes Set.sdiff_subset]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hC, h3⟩⟩

end CE22
