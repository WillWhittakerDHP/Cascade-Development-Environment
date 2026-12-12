import Research.B045.WarrantedDates

/-!
# Forgetting a report when only observable facts can be learned

Learnings are restricted to events an observation `O` can decide: preimages `O ⁻¹' A`.
A cell `a` is *good at t* when every retained history (in `HK`) observed as `a` satisfies
`C` at `t` (vacuously so if no retained history is observed as `a`).

A report is safe to forget at `t`, over every observable learning consistent with the
retained record, iff either no retained history lies in a good cell, or every
withdrawal-compatible history (in `HKr`) lying in a good cell satisfies `C` at `t`.
The two histories that would make `r` needed may lie in *different* cells: a learning can
be a union of cells.  With `O = id` this is the pair condition of
`ForgettingAndExpiry.never_needed_consistent_iff`.
-/

namespace Research.B045.ObservableForgetting

open Research.B045.WarrantedDates

variable {Η T α : Type*}

/-- Every retained history observed as `a` satisfies `C` at `t`. -/
def goodCell (HK : Set Η) (O : Η → α) (C : Η → T → Prop) (t : T) (a : α) : Prop :=
  ∀ h ∈ HK, O h = a → C h t

theorem observable_never_needed_iff (HK HKr : Set Η) (O : Η → α) (C : Η → T → Prop) (t : T) :
    (∀ A : Set α, (HK ∩ O ⁻¹' A).Nonempty → t ∉ needed (HK ∩ O ⁻¹' A) (HKr ∩ O ⁻¹' A) C) ↔
      ((∀ h ∈ HK, ¬ goodCell HK O C t (O h)) ∨
        ∀ h' ∈ HKr, goodCell HK O C t (O h') → C h' t) := by
  constructor
  · intro hsafe
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨h₀, h₀K, hg₀⟩, ⟨h', h'r, hg', hfail⟩⟩ := hcon
    refine hsafe {O h₀, O h'} ⟨h₀, h₀K, by simp⟩ ⟨?_, ?_⟩
    · rintro h ⟨hK, hA⟩
      rcases hA with hA | hA
      · exact hg₀ h hK hA
      · exact hg' h hK hA
    · intro hw
      exact hfail (hw h' ⟨h'r, by simp⟩)
  · rintro hcond A ⟨h₀, h₀K, h₀A⟩ ⟨hw, hnw⟩
    apply hnw
    rcases hcond with hno | hall
    · exact absurd (fun h hK he => hw h ⟨hK, by rw [Set.mem_preimage, he]; exact h₀A⟩) (hno h₀ h₀K)
    · rintro h' ⟨h'r, h'A⟩
      exact hall h' h'r (fun h hK he => hw h ⟨hK, by rw [Set.mem_preimage, he]; exact h'A⟩)

/-- The single-cell form ("no cell contains both a retained history holding at `t` and a
withdrawal-only history failing at `t`") is not enough: the two can sit in different cells.
Histories `0,1`, observation `id`, `HK = {0}`, `HKr = {0,1}`, `C h _ := h = 0`. -/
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

end Research.B045.ObservableForgetting
