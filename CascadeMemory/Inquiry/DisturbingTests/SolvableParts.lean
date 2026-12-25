import CascadeMemory.Inquiry.DisturbingTests.ForkParts

/-!
# Which parts of a fork have a common list

After the mode is read, a set of modes has a common list in the threshold model iff it is bounded
(`Thresholds.fixed_part_M_iff`). So every finite set of modes has one and the set of all modes has none. For every
test, the union of two parts with common lists has one too (`Thresholds.fixed_part_union`), so of two parts that
together cover the readings one has none.

With finitely many readings a fork does split into two parts with common lists whose union has none
(`Model.fork_two_parts`), but the two need not cover the readings, if one of them is a single reading: with four modes
of which a list serves at most two, they cannot (`FourModes.no_cover`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

namespace FourModes

/-- States are one of four modes and a bit. `none` reads the mode and changes nothing. `some A`, for a set `A` of two
modes, reads the bit if the mode is in `A` (otherwise it reads `false`), and clears it. -/
def model : Model (Fin 4 × Bool) (Option {A : Finset (Fin 4) // A.card = 2}) (Fin 4 ⊕ Bool) where
  read
    | none, x => .inl x.1
    | some A, x => .inr (decide (x.1 ∈ A.1) && x.2)
  effect
    | none, x => x
    | some _, x => (x.1, false)

/-- The states that differ in the bit. -/
abbrev bit : Pairs (Fin 4 × Bool) := disagreements (fun _ => True) Prod.snd

theorem fixed_part_iff (S : Finset (Fin 4)) :
    model.fixed (model.part bit none (Sum.inl '' (S : Set (Fin 4)))) ↔ S.card ≤ 2 := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨A, hA⟩ : ∃ A : {A : Finset (Fin 4) // A.card = 2}, ∀ i ∉ A.1,
        model.run (preset w) (i, true) = model.run (preset w) (i, false) := by
      clear hw
      induction w with
      | nil => exact ⟨⟨{0, 1}, rfl⟩, fun _ _ => rfl⟩
      | cons e w ih =>
        cases e with
        | none => exact ih.imp fun A h i hi => congrArg (Sum.inl i :: ·) (h i hi)
        | some A => exact ⟨A, fun i hi => by simp [Model.run_preset_cons, model, hi]⟩
    refine A.2 ▸ Finset.card_le_card fun i hi => by_contra fun h => ?_
    exact hw _ _ ⟨_, ⟨i, hi, rfl⟩, (i, true), (i, false), ⟨trivial, trivial, by simp⟩, rfl, rfl, rfl, rfl⟩ (hA i h)
  · intro h
    obtain ⟨A, hS, hA⟩ := Finset.exists_superset_card_eq h (by simp)
    refine ⟨[some ⟨A, hA⟩], ?_⟩
    rintro _ _ ⟨_, ⟨i, hi, rfl⟩, ⟨a, b⟩, ⟨a', b'⟩, ⟨-, -, hq⟩, h₁, h₂, rfl, rfl⟩ he
    obtain rfl : a = i := Sum.inl.inj h₁
    obtain rfl : a' = a := Sum.inl.inj h₂
    exact hq (by simpa [Model.run, preset, model, hS hi] using he)

theorem no_cover : model.fork bit ∧ ∀ (P : Finset (Fin 4)) (j : Fin 4), insert j P = Finset.univ →
    ¬ model.fixed (model.part bit none (Sum.inl '' (P : Set (Fin 4)))) := by
  refine ⟨⟨fun h => ?_, none, ?_⟩, fun P j hP => ?_⟩
  · refine absurd ((fixed_part_iff Finset.univ).1 (model.fixed_mono ?_ h)) (by decide)
    rintro _ _ ⟨_, -, _, _, hd, -, -, rfl, rfl⟩
    exact hd
  · rintro (i | b)
    · simpa [Model.part_singleton] using (fixed_part_iff {i}).2 (by simp)
    · exact ⟨[], by rintro _ _ ⟨_, _, _, ⟨⟩, _⟩⟩
  · rw [fixed_part_iff]
    have := Finset.card_insert_le j P
    simp only [hP, Finset.card_univ, Fintype.card_fin] at this
    omega

end FourModes
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
