import CascadeMemory.Inquiry.WarrantedDates.Warranted
import CascadeMemory.LawTransport.Descent.Basic

/-!
# Forgetting a report when only observable facts can be learned

Learnings are restricted to events an observation `O` can decide: preimages `O ⁻¹' A`.
A cell `a` is *good at t* when every retained history (in `HK`) observed as `a` satisfies
`C` at `t`, `LawTransport.must HK O {h | C h t} a` (vacuously so if no retained history is observed as `a`).

Let `S` be any set of histories.  A report is never needed at `t`, over all observable learnings that some history in
`S` satisfies, iff either no history in `S` lies in a good cell, or every withdrawal-compatible history (in `HKr`)
lying in a good cell satisfies `C` at `t` (`never_needed_iff`).  With `S = HK` the learnings are those consistent with
the retained record.  If `S` contains `HKr`, only the second alternative is left (`never_needed_iff_of_subset`).  The
two histories that would make the report needed may lie in *different* cells, since a learning can be a union of cells
(`single_cell_form_insufficient`).

For an observation that separates the histories in play the condition is on the histories themselves
(`never_needed_iff_of_injOn`).  So over arbitrary learnings that meet a set containing `HKr`, the report is never
needed iff every history admitted only by its withdrawal satisfies `C` at `t` (`never_needed_arbitrary_iff`).
-/

namespace Cascade.Inquiry.WarrantedDates.ObservableForgetting

open WarrantedDates LawTransport

variable {Η T α : Type*}

theorem never_needed_iff (S HK HKr : Set Η) (O : Η → α) (C : Η → T → Prop) (t : T) :
    (∀ A : Set α, (S ∩ O ⁻¹' A).Nonempty → t ∉ needed (HK ∩ O ⁻¹' A) (HKr ∩ O ⁻¹' A) C) ↔
      (∀ s ∈ S, ¬ must HK O {h | C h t} (O s)) ∨ ∀ h' ∈ HKr, must HK O {h | C h t} (O h') → C h' t := by
  constructor
  · intro H
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨s, hs, hg⟩, h', h'r, hg', hC⟩ := hcon
    refine H {O s, O h'} ⟨s, hs, by simp⟩ ⟨?_, fun hw => hC (hw h' ⟨h'r, by simp⟩)⟩
    rintro h ⟨hK, hA | hA⟩
    exacts [hg h hK hA, hg' h hK hA]
  · rintro H A ⟨s, hs, hsA⟩ ⟨hw, hnw⟩
    have good (x : Η) (hx : O x ∈ A) : must HK O {h | C h t} (O x) := fun h hK he =>
      hw h ⟨hK, by rw [Set.mem_preimage, he]; exact hx⟩
    exact H.elim (fun h => h s hs (good s hsA)) fun h => hnw fun h' hh' => h h' hh'.1 (good h' hh'.2)

theorem never_needed_iff_of_subset {S HK HKr : Set Η} (hS : HKr ⊆ S) (O : Η → α) (C : Η → T → Prop) (t : T) :
    (∀ A : Set α, (S ∩ O ⁻¹' A).Nonempty → t ∉ needed (HK ∩ O ⁻¹' A) (HKr ∩ O ⁻¹' A) C) ↔
      ∀ h' ∈ HKr, must HK O {h | C h t} (O h') → C h' t :=
  (never_needed_iff S HK HKr O C t).trans
    (or_iff_right_of_imp fun h h' hr hg => absurd hg (h h' (hS hr)))

theorem never_needed_iff_of_injOn {S HK HKr : Set Η} {O : Η → α} (hO : Set.InjOn O (HK ∪ HKr ∪ S))
    (C : Η → T → Prop) (t : T) :
    (∀ A : Set α, (S ∩ O ⁻¹' A).Nonempty → t ∉ needed (HK ∩ O ⁻¹' A) (HKr ∩ O ⁻¹' A) C) ↔
      (∀ s ∈ S, s ∈ HK ∧ ¬ C s t) ∨ ∀ h' ∈ HKr \ HK, C h' t := by
  have good {x} (hx : x ∈ HK ∪ HKr ∪ S) : must HK O {h | C h t} (O x) ↔ (x ∈ HK → C x t) :=
    ⟨fun h hK => h x hK rfl, fun h y hy he => by
      obtain rfl := hO (.inl (.inl hy)) hx he; exact h hy⟩
  rw [never_needed_iff]
  refine or_congr (forall₂_congr fun s hs => ?_) (forall_congr' fun h' => ?_)
  · rw [good (.inr hs)]; tauto
  · by_cases hr : h' ∈ HKr
    · simp only [hr, good (.inl (.inr hr)), Set.mem_sdiff]; tauto
    · simp [hr]

theorem never_needed_arbitrary_iff {S HK HKr : Set Η} (hS : HKr ⊆ S) (C : Η → T → Prop) (t : T) :
    (∀ L : Set Η, (S ∩ L).Nonempty → t ∉ needed (HK ∩ L) (HKr ∩ L) C) ↔ ∀ h' ∈ HKr \ HK, C h' t :=
  (never_needed_iff_of_injOn (O := id) Function.injective_id.injOn C t).trans
    (or_iff_right_of_imp fun h h' hh => absurd (h h' (hS hh.1)).1 hh.2)

theorem single_cell_form_insufficient :
    let HK : Set (Fin 2) := {0}
    let HKr : Set (Fin 2) := Set.univ
    let C : Fin 2 → Unit → Prop := fun h _ => h = 0
    (∀ a : Fin 2, ¬ ((∃ h ∈ HK, id h = a ∧ C h ()) ∧ ∃ h' ∈ HKr \ HK, id h' = a ∧ ¬ C h' ())) ∧
      () ∈ needed (HK ∩ id ⁻¹' Set.univ) (HKr ∩ id ⁻¹' Set.univ) C := by
  intro HK HKr C
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨⟨h, hK, rfl, _⟩, ⟨h', ⟨_, h'K⟩, he, _⟩⟩
    simp only [id] at he
    subst he
    exact h'K hK
  · rintro h ⟨hK, _⟩
    simpa [HK, C] using hK
  · intro hw
    have := hw 1 ⟨Set.mem_univ _, Set.mem_univ _⟩
    simp [C] at this

end Cascade.Inquiry.WarrantedDates.ObservableForgetting
