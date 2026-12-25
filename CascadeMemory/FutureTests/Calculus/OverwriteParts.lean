import CascadeMemory.FutureTests.Calculus.Saturation

/-!
# The overwrite example as two parts

In the overwrite example the letter that sets `a` acts on one part and the letter that sets `b` to a target acts on the
part `(b, c)`, and the report is the rectangle `a = 1`, `b = c = 1`.  Which coordinates each letter reads and writes is
the same for both targets, yet the two pure records compose only for the target false (`pure_compose_iff_target`).

The two letters commute for either target (`commute`).  Setting `b` respects the report `a ∧ b ∧ c`, that is, keeps
states with equal reports equal in report, only for the target false (`respects_report_iff`), and this is the condition
of `Cascade.Observation.Retention.fut_union_of_commute` that fails where the separate records do not compose
(`mixed_separates`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus.Examples.Overwrite

theorem respects_report_iff (t : Bool) :
    (∀ x y, q x = q y → q (act t x «false») = q (act t y «false»)) ↔ t = «false» := by
  revert t
  decide

theorem pure_compose_iff_target (t : Bool) :
    let R₁ : Unit → Bool → Bool → Prop := fun _ _ a => a = true
    let R₂ : Unit → Bool × Bool → Bool × Bool → Prop := fun _ x y => y = (t, x.2)
    let Q : Set (Set State) := Rect {{true}} {{(true, true)}}
    (∀ l x y, Lift R₁ R₂ l x y ↔ y = act t x l.isLeft) ∧
      ((∀ D E, (∀ w ∈ PureWords, Same Q (Calculus.run (Lift R₁ R₂) D w) (Calculus.run (Lift R₁ R₂) E w)) →
        ∀ w, Same Q (Calculus.run (Lift R₁ R₂) D w) (Calculus.run (Lift R₁ R₂) E w)) ↔ t = false) := by
  intro R₁ R₂ Q
  refine ⟨by rintro (_ | _) ⟨a, b, c⟩ ⟨a', b', c'⟩ <;> simp [Lift, R₁, R₂, act], ?_⟩
  rw [pure_compose_iff]
  constructor
  · intro h
    by_contra ht
    obtain rfl : t = true := by simpa using ht
    -- the cell `c = 1`, at `a = b = 0`
    obtain ⟨_, hT | hT, hx, hs⟩ := h _ ⟨[()], trivial, _, rfl, rfl⟩ _ ⟨[()], trivial, _, rfl, rfl⟩
      (false, false, true) (by simp [pull, pre, R₁, R₂])
    · obtain ⟨_, -, _, rfl, rfl⟩ := hT
      simp at hx
    · obtain ⟨_, rfl, _, -, rfl⟩ := hT
      simp at hx
  · rintro rfl A hA _ ⟨w, -, _, rfl, rfl⟩
    cases w with
    | nil => exact fun x hx => ⟨_, .inl ⟨A, hA, _, rfl, rfl⟩, hx, subset_rfl⟩
    | cons o w =>
      have hp : ∀ w : List Unit, w ≠ [] → pull R₂ {(true, true)} w = ∅ := by
        intro w hw
        induction w with
        | nil => simp at hw
        | cons o w ih =>
          by_cases e : w = []
          · subst e; ext; simp [pull, pre, R₂]
          · simp [pull, ih e, pre]
      rw [hp _ (by simp)]
      simp [Covered]

end Cascade.FutureTests.Calculus.Examples.Overwrite
