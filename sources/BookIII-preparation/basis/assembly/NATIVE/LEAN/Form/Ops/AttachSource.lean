import Form.Ops.Revise

/-!
# Form.Ops.AttachSource — source-side attachment

`attachS`, the mirror of `attach` for a connection whose source is a closed whole: an exact
intersection (`attachS_iff`), a restriction (`attachS_sub`), and exact alternatives over the parts
(`attachS_split`).

Part of the operations on presentations; `Form.Ops` imports all of them.
-/

namespace Form
namespace Pres

/-! ## Source-side attachment (the mirror of `attach`) -/

/-- Resolve the known connection `(w, y)` as leaving from the part `c` of `w` (evidence only). -/
def attachS (P : Pres) (w y c : Nat) : Pres :=
  { P with known := P.known.erase (w, y) ++ [(c, y)] }

theorem frame_attachS (P : Pres) (w y c : Nat) : SameFrame P (P.attachS w y c) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Source-side attachment is exactly evidence. -/
theorem attachS_iff {P : Pres} {w y c : Nat} (hs : P.struct = true) (hc : c ∈ P.refs)
    (hpc : P.parentOf c = some w) (hk : (w, y) ∈ P.known) {G : Comp} :
    (P.attachS w y c).Completes G ↔ P.Completes G ∧ P.Realizes G (c, y) := by
  have hf := frame_attachS P w y c
  have hl : ∀ oa oc, (P.attachS w y c).lic oa oc = P.lic oa oc := lic_congr hf.tree rfl rfl rfl
  have hn : 0 < P.refs.length := List.length_pos_of_mem hc
  have hwc : w ∈ P.ups c := P.mem_ups_parent hn hpc
  constructor
  · intro hG
    have hr : P.Realizes G (c, y) := by
      obtain ⟨f, hf', h1, h2⟩ := hG.kn (c, y) (by simp [attachS])
      exact ⟨f, hf', (hf.den G _ _).1 h1, (hf.den G _ _).1 h2⟩
    refine ⟨sub_of_frame hf (fun oa oc _ _ h => (hl oa oc) ▸ h) (fun G' hG' e he => ?_) hG, hr⟩
    by_cases hew : e = (w, y)
    · subst hew
      obtain ⟨f, hf', h1, h2⟩ := hG'.kn (c, y) (by simp [attachS])
      have h1 := (hf.den G' _ _).1 h1
      have h2 := (hf.den G' _ _).1 h2
      have hf1 := (hG'.edges f hf').1
      obtain ⟨o, ho, hco⟩ := h1
      have hor : o ∈ P.refs := mem_refs_of_isHolder _ (hf.isHolder o ▸ (hG'.own _ hf1 o ho).1)
      exact ⟨f, hf', ⟨o, ho, (P.struct_up hs hor hco).2.1 w hwc⟩, h2⟩
    · obtain ⟨f, hf', h1, h2⟩ := hG'.kn e (by simp [attachS, List.mem_erase_of_ne hew, he])
      exact ⟨f, hf', (hf.den G' _ _).1 h1, (hf.den G' _ _).1 h2⟩
  · rintro ⟨hG, hr⟩
    refine completes_of_scope hf hl hG (fun e he => ?_)
    simp only [attachS, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hG.kn e (List.mem_of_mem_erase he)
    · exact hr

theorem attachS_sub {P : Pres} {w y c : Nat} (hs : P.struct = true) (hc : c ∈ P.refs)
    (hpc : P.parentOf c = some w) (hk : (w, y) ∈ P.known) {G : Comp}
    (hG : (P.attachS w y c).Completes G) : P.Completes G := ((attachS_iff hs hc hpc hk).1 hG).1

/-- Exact alternatives for a known connection **out of** a closed whole. -/
theorem attachS_split {P : Pres} {w y : Nat} (hs : P.struct = true) (hk : (w, y) ∈ P.known)
    (hw : P.isHolder w = false) {G : Comp} (hG : P.Completes G) :
    ∃ c, c ∈ P.refs ∧ P.parentOf c = some w ∧ (P.attachS w y c).Completes G := by
  obtain ⟨f, hf, h1, h2⟩ := hG.kn _ hk
  obtain ⟨l1, l2⟩ := hG.edges f hf
  obtain ⟨o, ho, hwo⟩ := h1
  have hH := (hG.own _ l1 o ho).1
  have hor := mem_refs_of_isHolder _ hH
  rcases (P.struct_up hs hor hwo).2.2 with rfl | ⟨c, hco, hpc⟩
  · simp [hH] at hw
  · have hcr := (P.struct_up hs hor hco).1
    exact ⟨c, hcr, hpc, (attachS_iff hs hcr hpc hk).2 ⟨hG, f, hf, ⟨o, ho, hco⟩, h2⟩⟩

end Pres
end Form
