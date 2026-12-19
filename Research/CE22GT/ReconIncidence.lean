import Organization.Incidence

/-! CE-22 experimenter check for T6-a (never published): extraction/reconstruction from local
descriptions (as in q5h377qr §1, S = univ) is the release image adjunction `exImg ⊣ allPre`
at the projection incidence `x ~ ⟨i, r i x⟩`, with local families Σ-encoded. -/

namespace CE22GT.Recon
open Organization.Incidence

variable {X ι : Type} {L : ι → Type} (r : ∀ i, X → L i)

/-- The projection incidence: x is incident to ⟨i, l⟩ iff its i-th description is l. -/
def inc : X → (Σ i, L i) → Prop := fun x w => r w.1 x = w.2

/-- Extraction, local copy (S = univ). -/
def E (A : Set X) : ∀ i, Set (L i) := fun i => r i '' A
/-- Reconstruction, local copy (S = univ). -/
def R (e : ∀ i, Set (L i)) : Set X := {x | ∀ i, r i x ∈ e i}

/-- Σ-encoding of a family of local sets. -/
def enc (e : ∀ i, Set (L i)) : Set (Σ i, L i) := {w | w.2 ∈ e w.1}

theorem exImg_eq (A : Set X) : exImg (inc r) A = enc (E r A) := by
  ext ⟨i, l⟩
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, h⟩

theorem allPre_eq (e : ∀ i, Set (L i)) : allPre (inc r) (enc e) = R r e := by
  ext x
  constructor
  · intro h i; exact h ⟨i, r i x⟩ rfl
  · rintro h ⟨i, l⟩ hw
    change r i x = l at hw
    change l ∈ e i
    rw [← hw]; exact h i

/-- q5h377qr's `gc` (S = univ), obtained from the release `img_gc`. -/
theorem gc (A : Set X) (e : ∀ i, Set (L i)) : (∀ i, E r A i ⊆ e i) ↔ A ⊆ R r e := by
  have h := img_gc (inc r) A (enc e)
  rw [exImg_eq, allPre_eq] at h
  rw [← h]
  constructor
  · rintro hE ⟨i, l⟩ hl; exact hE i hl
  · intro hE i l hl; exact hE (show (⟨i, l⟩ : Σ i, L i) ∈ enc (E r A) from hl)

end CE22GT.Recon
