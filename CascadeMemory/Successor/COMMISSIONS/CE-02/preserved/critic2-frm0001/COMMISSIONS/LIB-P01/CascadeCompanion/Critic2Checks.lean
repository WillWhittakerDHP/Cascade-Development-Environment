import COMMISSIONS.«LIB-P01».CascadeCompanion.Refinement

/-! Critic-2 fidelity probes for FRM-0001 (not part of the formalization). -/

namespace CascadeCompanion.Refinement.Critic2

open CascadeCompanion.Refinement

/-! ### CARD-0015: PT's two-block stability for ONE unlabelled relation E agrees with stability
(`IsBisim` of a setoid, in its block form `isBisim_iff_blocks`). -/

/-- PT stability as on the card: for all blocks B, C, B ⊆ E⁻¹C or B ∩ E⁻¹C = ∅. -/
def PTStable {S : Type*} (E : S → S → Prop) (r : Setoid S) : Prop :=
  ∀ B ∈ r.classes, ∀ C ∈ r.classes,
    B ⊆ {x | ∃ y ∈ C, E x y} ∨ B ∩ {x | ∃ y ∈ C, E x y} = ∅

theorem ptStable_iff {S : Type*} (E : S → S → Prop) (r : Setoid S) :
    PTStable E r ↔ IsBisim (⟨fun (_ : Unit) => E⟩ : LTS S Unit) r := by
  rw [isBisim_iff_blocks]
  constructor
  · intro h a C hC x y hxy hx
    rcases h {z | r z y} ⟨y, rfl⟩ C hC with h1 | h1
    · exact h1 (show r y y from r.refl' y)
    · exfalso
      have : x ∈ ({z | r z y} ∩ {x | ∃ y ∈ C, E x y} : Set S) := ⟨hxy, hx⟩
      rw [h1] at this; exact this
  · rintro h B ⟨b, rfl⟩ C hC
    by_cases hne : ∃ x, r x b ∧ ∃ y ∈ C, E x y
    · left
      obtain ⟨x, hxb, hx⟩ := hne
      intro z hz
      exact h () C hC x z (r.trans' hxb (r.symm' hz)) hx
    · right
      ext z
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz, hz'⟩
      exact hne ⟨z, hz, hz'⟩

/-! ### CARD-0004: `Bisimilar T ⊤` is the greatest bisimulation (union of all) and is one. -/

theorem bisimilar_top_isBisim {S L : Type*} (T : LTS S L) : IsBisim T (Bisimilar T ⊤) := by
  have := csr_isBisim T (⊤ : Setoid S)
  intro x y hxy a
  rw [bisimilar_iff_csr] at hxy
  obtain ⟨h1, h2⟩ := this x y hxy a
  exact ⟨fun x' hx => (h1 x' hx).imp fun y' ⟨hy, hr⟩ => ⟨hy, (bisimilar_iff_csr T ⊤ _ _).2 hr⟩,
    fun y' hy => (h2 y' hy).imp fun x' ⟨hx, hr⟩ => ⟨hx, (bisimilar_iff_csr T ⊤ _ _).2 hr⟩⟩

theorem le_bisimilar_top {S L : Type*} (T : LTS S L) {R : S → S → Prop} (hR : IsBisim T R) :
    ∀ x y, R x y → Bisimilar T ⊤ x y :=
  fun x y h => ⟨R, ⟨hR, fun _ _ _ => trivial⟩, h⟩

/-! ### CARD-0009: the language automaton as a `Det`; its states "do as they are". -/

def langDet (L O : Type*) : Det (List L → O) L O where
  out φ := φ []
  next a φ := fun w => φ (a :: w)

theorem langDet_beh {L O : Type*} (φ : List L → O) : (langDet L O).beh φ = φ := by
  funext w
  induction w generalizing φ with
  | nil => rfl
  | cons a w ih => exact ih (fun v => φ (a :: v))

/-- Coinduction on the language automaton (Rutten 1998 §4), obtained from `csr_iff_beh`. -/
theorem lang_coinduction {L O : Type*} (φ ψ : List L → O)
    (h : Bisimilar (langDet L O).toLTS (Setoid.ker (langDet L O).out) φ ψ) : φ = ψ := by
  rw [bisimilar_iff_csr, Det.csr_iff_beh, langDet_beh, langDet_beh] at h
  exact h

end CascadeCompanion.Refinement.Critic2
