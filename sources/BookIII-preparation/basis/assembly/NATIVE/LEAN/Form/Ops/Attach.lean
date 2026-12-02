import Form.Ops.Revise

/-!
# Form.Ops.Attach — resolving where a whole-level connection lands

`attach` records that a known connection to a closed whole lands at one of its parts: an exact intersection of the family (`attach_iff`); over the parts of the whole the alternatives cover the family exactly (`attach_split`).

Part of the operations on presentations; `Form.Ops` imports all of them.
-/

namespace Form
namespace Pres

/-! ## Attachment of a whole-level connection to a part (evidence) -/

/-- Resolve the known connection `(x, w)` as landing on the part `c` of `w`.  Evidence only: the
declared scope is unchanged (whether further connections from `x` into `w` may exist is a scope
matter, untouched here). -/
def attach (P : Pres) (x w c : Nat) : Pres :=
  { P with known := P.known.erase (x, w) ++ [(x, c)] }

theorem frame_attach (P : Pres) (x w c : Nat) : SameFrame P (P.attach x w c) := ⟨rfl, rfl, rfl, rfl⟩

/-- **Attachment is exactly evidence**: the new family is the old family intersected with "the
connection lands on `c`". -/
theorem attach_iff {P : Pres} {x w c : Nat} (hs : P.struct = true) (hc : c ∈ P.refs)
    (hpc : P.parentOf c = some w) (hk : (x, w) ∈ P.known) {G : Comp} :
    (P.attach x w c).Completes G ↔ P.Completes G ∧ P.Realizes G (x, c) := by
  have hf := frame_attach P x w c
  have hl : ∀ oa oc, (P.attach x w c).lic oa oc = P.lic oa oc := lic_congr hf.tree rfl rfl rfl
  have hn : 0 < P.refs.length := List.length_pos_of_mem hc
  have hwc : w ∈ P.ups c := P.mem_ups_parent hn hpc
  constructor
  · intro hG
    have hr : P.Realizes G (x, c) := by
      obtain ⟨f, hf', h1, h2⟩ := hG.kn (x, c) (by simp [attach])
      exact ⟨f, hf', (hf.den G _ _).1 h1, (hf.den G _ _).1 h2⟩
    refine ⟨sub_of_frame hf (fun oa oc _ _ h => (hl oa oc) ▸ h) (fun G' hG' e he => ?_) hG, hr⟩
    by_cases hew : e = (x, w)
    · subst hew
      obtain ⟨f, hf', h1, h2⟩ := hG'.kn (x, c) (by simp [attach])
      have h1 := (hf.den G' _ _).1 h1
      have h2 := (hf.den G' _ _).1 h2
      have hf2 := (hG'.edges f hf').2
      obtain ⟨o, ho, hco⟩ := h2
      refine ⟨f, hf', h1, o, ho, ?_⟩
      have hor : o ∈ P.refs := mem_refs_of_isHolder _ (hf.isHolder o ▸ (hG'.own _ hf2 o ho).1)
      exact (P.struct_up hs hor hco).2.1 w hwc
    · obtain ⟨f, hf', h1, h2⟩ := hG'.kn e (by simp [attach, List.mem_erase_of_ne hew, he])
      exact ⟨f, hf', (hf.den G' _ _).1 h1, (hf.den G' _ _).1 h2⟩
  · rintro ⟨hG, hr⟩
    refine completes_of_scope hf hl hG (fun e he => ?_)
    simp only [attach, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact hG.kn e (List.mem_of_mem_erase he)
    · exact hr

theorem attach_sub {P : Pres} {x w c : Nat} (hs : P.struct = true) (hc : c ∈ P.refs)
    (hpc : P.parentOf c = some w) (hk : (x, w) ∈ P.known) {G : Comp}
    (hG : (P.attach x w c).Completes G) : P.Completes G := ((attach_iff hs hc hpc hk).1 hG).1

/-- **Exact alternatives** for a known connection into a *closed* whole: every completion
resolves the attachment to some declared part (none is attached to "every part"). -/
theorem attach_split {P : Pres} {x w : Nat} (hs : P.struct = true) (hk : (x, w) ∈ P.known)
    (hw : P.isHolder w = false) {G : Comp} (hG : P.Completes G) :
    ∃ c, c ∈ P.refs ∧ P.parentOf c = some w ∧ (P.attach x w c).Completes G := by
  obtain ⟨f, hf, h1, h2⟩ := hG.kn _ hk
  obtain ⟨l1, l2⟩ := hG.edges f hf
  obtain ⟨o, ho, hwo⟩ := h2
  have hH := (hG.own _ l2 o ho).1
  have hor := mem_refs_of_isHolder _ hH
  rcases (P.struct_up hs hor hwo).2.2 with rfl | ⟨c, hco, hpc⟩
  · simp [hH] at hw
  · have hcr := (P.struct_up hs hor hco).1
    exact ⟨c, hcr, hpc, (attach_iff hs hcr hpc hk).2 ⟨hG, f, hf, h1, o, ho, hco⟩⟩

theorem fieldA_attach_split {P : Pres} {x w : Nat} (hs : P.struct = true) (hk : (x, w) ∈ P.known)
    (hw : P.isHolder w = false) (S T : List Nat) (ℓ : Nat) :
    ∀ b, b ∈ P.fieldA S T ℓ ↔
      ∃ c, P.parentOf c = some w ∧ c ∈ P.refs ∧ b ∈ (P.attach x w c).fieldA S T ℓ := by
  intro b
  constructor
  · rintro ⟨G, hG, hb⟩
    obtain ⟨c, hcr, hpc, hG'⟩ := attach_split hs hk hw hG
    refine ⟨c, hpc, hcr, G, hG', ?_⟩
    have : (P.attach x w c).Ans G S T ℓ ↔ P.Ans G S T ℓ := by
      simp only [Ans, (frame_attach P x w c).den]
    rw [this]; exact hb
  · rintro ⟨c, hpc, hcr, G, hG, hb⟩
    refine ⟨G, attach_sub hs hcr hpc hk hG, ?_⟩
    have : (P.attach x w c).Ans G S T ℓ ↔ P.Ans G S T ℓ := by
      simp only [Ans, (frame_attach P x w c).den]
    rw [← this]; exact hb

/-- **Checked attachment**: refused unless `(x, w)` is known and `c` is a declared part of `w`. -/
def attachC (P : Pres) (x w c : Nat) : Option Pres :=
  if decide ((x, w) ∈ P.known) && decide (c ∈ P.refs) && (P.parentOf c == some w) then
    some (P.attach x w c) else none

theorem attachC_iff {P Q : Pres} {x w c : Nat} (hs : P.struct = true) (h : P.attachC x w c = some Q)
    {G : Comp} : Q.Completes G ↔ P.Completes G ∧ P.Realizes G (x, c) := by
  unfold attachC at h
  split at h
  · rename_i hb
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    simp only [Option.some.injEq] at h; subst h
    exact attach_iff hs hb.1.2 hb.2 hb.1.1
  · cases h

end Pres
end Form
