import Cascade.Approximation

/-! Which lists of separate answer fields can belong to one intermediate family?
    Retrospective comparison using Version M's definitions at the 1.0.1 pin. -/

namespace VersionMRecovery

open Cascade.Answer Cascade.Approximation

variable {M I : Type} {A : I → Type}

/-- The largest upper subfamily respecting every prescribed answer field. -/
def compatible (U : Set M) (q : (i : I) → M → A i) (F : (i : I) → Set (A i)) : Set M :=
  {m | m ∈ U ∧ ∀ i, q i m ∈ F i}

/-- Fixed prescribed fields: keep all compatible rows and check each positive answer on one row. -/
theorem simultaneous_iff {L U : Set M} (hLU : L ⊆ U)
    (q : (i : I) → M → A i) (F : (i : I) → Set (A i)) :
    (∃ G, Bounds L G U ∧ ∀ i, Field G (q i) = F i) ↔
      (∀ i, Field L (q i) ⊆ F i) ∧ ∀ i, F i ⊆ Field (compatible U q F) (q i) := by
  constructor
  · rintro ⟨G, ⟨hLG, hGU⟩, hF⟩
    constructor
    · intro i
      rw [← hF i]
      exact Field.mono hLG _
    · intro i a ha
      rw [← hF i] at ha
      obtain ⟨m, hm, rfl⟩ := ha
      refine ⟨m, ⟨hGU hm, ?_⟩, rfl⟩
      intro j
      rw [← hF j]
      exact ⟨m, hm, rfl⟩
  · rintro ⟨hl, hw⟩
    refine ⟨compatible U q F, ⟨fun m hm => ⟨hLU hm, fun i => hl i ⟨m, hm, rfl⟩⟩,
      fun _ hm => hm.1⟩, fun i => Set.Subset.antisymm ?_ (hw i)⟩
    rintro _ ⟨m, hm, rfl⟩
    exact hm.2 i

/-- One can vary each coordinate field independently throughout the single-question
    intervals exactly if each available answer has a witness anchored in every other lower field. -/
theorem independent_intervals_iff {L U : Set M} (hLU : L ⊆ U) (q : (i : I) → M → A i) :
    (∀ F : (i : I) → Set (A i),
      (∀ i, Field L (q i) ⊆ F i ∧ F i ⊆ Field U (q i)) →
      ∃ G, Bounds L G U ∧ ∀ i, Field G (q i) = F i) ↔
    ∀ i a, a ∈ Field U (q i) →
      ∃ m ∈ U, q i m = a ∧ ∀ j, j ≠ i → q j m ∈ Field L (q j) := by
  classical
  constructor
  · intro allFields i a ha
    let F : (j : I) → Set (A j) := fun j => {b | b ∈ Field L (q j) ∨
      ∃ h : i = j, h ▸ a = b}
    have lower (j : I) : Field L (q j) ⊆ F j := fun _ hb => Or.inl hb
    have upper (j : I) : F j ⊆ Field U (q j) := by
      intro b hb
      rcases hb with hl | ⟨h, he⟩
      · exact Field.mono hLU _ hl
      · subst j
        simpa using he ▸ ha
    obtain ⟨G, hG, eqF⟩ := allFields F (fun j => ⟨lower j, upper j⟩)
    have mem : a ∈ F i := Or.inr ⟨rfl, rfl⟩
    rw [← eqF i] at mem
    obtain ⟨m, hm, hma⟩ := mem
    refine ⟨m, hG.2 hm, hma, ?_⟩
    intro j hji
    have hmem : q j m ∈ Field G (q j) := ⟨m, hm, rfl⟩
    rw [eqF j] at hmem
    rcases hmem with hl | ⟨h, _⟩
    · exact hl
    · exact (hji h.symm).elim
  · intro anchors F hF
    apply (simultaneous_iff hLU q F).2
    refine ⟨fun i => (hF i).1, ?_⟩
    intro i a ha
    obtain ⟨m, hm, he, hrest⟩ := anchors i a ((hF i).2 ha)
    refine ⟨m, ⟨hm, ?_⟩, he⟩
    intro j
    by_cases h : j = i
    · subst j
      simpa [he] using ha
    · exact (hF j).1 (hrest j h)

/-- Without an inner witness, if the target is required nonempty, the correct
    binary universal condition changes to the full rectangle of attained pairs. -/
theorem inhabited_binary_iff {B C : Type} (U : Set M) (q : M → B) (r : M → C) :
    (∀ X : Set B, ∀ Y : Set C, X.Nonempty → Y.Nonempty →
       X ⊆ Field U q → Y ⊆ Field U r →
       ∃ G : Set M, G.Nonempty ∧ G ⊆ U ∧ Field G q = X ∧ Field G r = Y) ↔
    ∀ a ∈ Field U q, ∀ b ∈ Field U r, ∃ m ∈ U, q m = a ∧ r m = b := by
  constructor
  · intro free a ha b hb
    obtain ⟨G, ⟨m, hm⟩, hGU, hX, hY⟩ := free {a} {b} (Set.singleton_nonempty _) (Set.singleton_nonempty _)
      (Set.singleton_subset_iff.mpr ha) (Set.singleton_subset_iff.mpr hb)
    have hq : q m ∈ Field G q := ⟨m, hm, rfl⟩
    have hr : r m ∈ Field G r := ⟨m, hm, rfl⟩
    exact ⟨m, hGU hm, Set.mem_singleton_iff.mp (hX ▸ hq), Set.mem_singleton_iff.mp (hY ▸ hr)⟩
  · intro rect X Y ⟨a, ha⟩ ⟨b, hb⟩ hX hY
    let G : Set M := {m | m ∈ U ∧ q m ∈ X ∧ r m ∈ Y}
    obtain ⟨m, hm, hma, hmb⟩ := rect a (hX ha) b (hY hb)
    refine ⟨G, ⟨m, hm, hma ▸ ha, hmb ▸ hb⟩, fun _ hx => hx.1, ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv.2.1
      · intro hx
        obtain ⟨v, hv, hvx, hvb⟩ := rect x (hX hx) b (hY hb)
        exact ⟨v, ⟨hv, hvx ▸ hx, hvb ▸ hb⟩, hvx⟩
    · ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv.2.2
      · intro hy
        obtain ⟨v, hv, hva, hvy⟩ := rect a (hX ha) y (hY hy)
        exact ⟨v, ⟨hv, hva ▸ ha, hvy ▸ hy⟩, hvy⟩

end VersionMRecovery
