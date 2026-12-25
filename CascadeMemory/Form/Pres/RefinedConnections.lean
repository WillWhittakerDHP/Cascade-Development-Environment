import Form.Ops.Attach

/-!
# Making a known connection more specific

Replace a known connection `e` of a presentation by `e'` (`refineKnown`).  If `e'` implies `e` in every candidate whose
owners hold leaves, the completions of the result are the completions in which `e'` is realized (`refineKnown_iff`).

A leaf of a part is a leaf of the whole (`den_of_part`).  So a known connection between two wholes may be moved to a
part at both ends at once (`refineKnown_parts_iff`).  With one end moved this is attachment of the target or of the
source.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

/-- `P` with the known connection `e` replaced by `e'`. -/
def refineKnown (P : Pres) (e e' : Edge) : Pres := { P with known := P.known.erase e ++ [e'] }

theorem refineKnown_iff {P : Pres} {e e' : Edge} (he : e ∈ P.known)
    (imp : ∀ G : Comp, (∀ a ∈ G.leaves, ∀ o, G.owner a = some o → P.isHolder o = true) →
      (∀ f ∈ G.E, f.1 ∈ G.leaves ∧ f.2 ∈ G.leaves) → P.Realizes G e' → P.Realizes G e)
    {G : Comp} : (refineKnown P e e').Completes G ↔ P.Completes G ∧ P.Realizes G e' := by
  have hf : SameFrame P (refineKnown P e e') := ⟨rfl, rfl, rfl, rfl⟩
  have hl : ∀ oa oc, (refineKnown P e e').lic oa oc = P.lic oa oc := lic_congr hf.tree rfl rfl rfl
  constructor
  · intro hG
    have hr : P.Realizes G e' := by
      obtain ⟨f, hf', h1, h2⟩ := hG.kn e' (by simp [refineKnown])
      exact ⟨f, hf', (hf.den G _ _).1 h1, (hf.den G _ _).1 h2⟩
    refine ⟨sub_of_frame hf (fun oa oc _ _ h => (hl oa oc) ▸ h) (fun G' hG' d hd => ?_) hG, hr⟩
    by_cases hde : d = e
    · subst hde
      have h' : P.Realizes G' e' := by
        obtain ⟨f, hf', h1, h2⟩ := hG'.kn e' (by simp [refineKnown])
        exact ⟨f, hf', (hf.den G' _ _).1 h1, (hf.den G' _ _).1 h2⟩
      exact imp G' (fun a ha o ho => hf.isHolder o ▸ (hG'.own a ha o ho).1) hG'.edges h'
    · obtain ⟨f, hf', h1, h2⟩ := hG'.kn d (by simp [refineKnown, List.mem_erase_of_ne hde, hd])
      exact ⟨f, hf', (hf.den G' _ _).1 h1, (hf.den G' _ _).1 h2⟩
  · rintro ⟨hG, hr⟩
    refine completes_of_scope hf hl hG (fun d hd => ?_)
    simp only [refineKnown, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact hG.kn d (List.mem_of_mem_erase hd)
    · exact hr

theorem den_of_part {P : Pres} {w c : ℕ} (hs : P.struct = true) (hc : c ∈ P.refs)
    (hpc : P.parentOf c = some w) {G : Comp} (own : ∀ a ∈ G.leaves, ∀ o, G.owner a = some o → P.isHolder o = true)
    {a : ℕ} (ha : a ∈ G.leaves) (h : P.den G c a) : P.den G w a := by
  obtain ⟨o, ho, hco⟩ := h
  have hwc : w ∈ P.ups c := P.mem_ups_parent (List.length_pos_of_mem hc) hpc
  exact ⟨o, ho, (P.struct_up hs (mem_refs_of_isHolder _ (own a ha o ho)) hco).2.1 w hwc⟩

theorem refineKnown_parts_iff {P : Pres} {v w c d : ℕ} (hs : P.struct = true) (hc : c ∈ P.refs)
    (hd : d ∈ P.refs) (hpc : P.parentOf c = some v) (hpd : P.parentOf d = some w)
    (hk : (v, w) ∈ P.known) {G : Comp} :
    (refineKnown P (v, w) (c, d)).Completes G ↔ P.Completes G ∧ P.Realizes G (c, d) :=
  refineKnown_iff hk fun _ own ed ⟨f, hf, h1, h2⟩ =>
    ⟨f, hf, den_of_part hs hc hpc own (ed f hf).1 h1, den_of_part hs hd hpd own (ed f hf).2 h2⟩

end Cascade.Form.Pres
