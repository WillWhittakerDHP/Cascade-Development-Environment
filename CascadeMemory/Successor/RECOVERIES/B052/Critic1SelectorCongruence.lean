import RECOVERIES.B052.CommonQuestion

/-!
# Critic-1 on g2kz3455: report links versus subject links as press-congruences

(1) General: a link relation `R` that is invariant under an operation `f`
(`R a b → R (f a) (f b)`) loses nothing when "closed under one common press":
the closure demand is implied by `R`-respect. The collapse to constants in
`report_links_press_closed_const` is therefore a property of the count kernel
(not press-invariant), not of report links as such.

(2) Witness against the general reading of the title: the tagged report
`(wiring, count)` is a report, closed under a common press still admits the
nonconstant question "permission".

(3) The card's "why" section, restated in k4rby2at's vocabulary: the subject
correspondence (same position, answers translated by swapping 1 and 2)
commutes with press (HStrong) and matches observations (HObs); the report
correspondence (equal raw count, identity on answers) matches observations
but fails to commute with press after one step.
-/

namespace B052.Critic1

open B052

/-- (1) Closing an `f`-invariant link relation under a common `f` adds no demand. -/
theorem invariant_links_closure_free {X β : Type*} (R : X → X → Prop) (f : X → X)
    (hinv : ∀ a b, R a b → R (f a) (f b)) (q : X → β)
    (h0 : ∀ a b, R a b → q a = q b) :
    ∀ a b, R a b → q (f a) = q (f b) :=
  fun a b hab => h0 _ _ (hinv a b hab)

/-- The count kernel on tagged cases is not press-invariant. -/
theorem count_kernel_not_press_invariant :
    ¬ ∀ a b : Wiring × Pos, count a.1 a.2 = count b.1 b.2 →
      count a.1 (press a.2) = count b.1 (press b.2) := by
  intro h
  have := h (.A, .one) (.B, .two) rfl
  simp [count, press, switches, pulses] at this

/-- Same position (subject links) is press-invariant. -/
theorem subject_links_press_invariant :
    ∀ a b : Wiring × Pos, a.2 = b.2 → (press a.2) = (press b.2) := by
  intro a b h; rw [h]

/-- (2) With the report `(wiring, count)` (wiring known), the report links and
their one-press images are respected by the nonconstant permission question. -/
theorem tagged_report_press_closed_nonconst :
    let r : Wiring × Pos → Wiring × ℕ := fun a => (a.1, count a.1 a.2)
    let q : Wiring × Pos → Bool := fun a => decide (0 < count a.1 a.2)
    (∀ a b, r a = r b → q a = q b) ∧
      (∀ a b, r a = r b → q (a.1, press a.2) = q (b.1, press b.2)) ∧
      ¬ ∀ a b, q a = q b := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨w, s⟩ ⟨w', s'⟩ h
    cases w <;> cases s <;> cases w' <;> cases s' <;> simp_all [count, switches, pulses]
  · rintro ⟨w, s⟩ ⟨w', s'⟩ h
    cases w <;> cases s <;> cases w' <;> cases s' <;>
      simp_all [count, switches, pulses, press]
  · intro h
    have := h (.A, .off) (.A, .one)
    simp [count, switches, pulses] at this

/-- Swap 1 and 2 on counts: the answer translation between the wirings. -/
def swap12 : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | n => n

/-- (3a) Subject correspondence: identity on positions, `swap12` on answers.
HObs holds and the correspondence commutes with press (HStrong). -/
theorem subject_translation :
    (∀ s, count .B s = swap12 (count .A s)) ∧ (∀ s, press s = press s) := by
  refine ⟨fun s => ?_, fun _ => rfl⟩
  cases s <;> rfl

/-- The report correspondence: the B-position with the same raw count. -/
def reportCorr : Pos → Pos
  | .off => .off
  | .one => .two
  | .two => .one

/-- (3b) Report correspondence, identity on answers: HObs holds, but it fails
to commute with press even up to the next observation (HWeak fails). -/
theorem report_translation :
    (∀ s, count .B (reportCorr s) = count .A s) ∧
      ∃ s, count .B (reportCorr (press s)) ≠ count .B (press (reportCorr s)) := by
  refine ⟨fun s => ?_, ⟨.off, ?_⟩⟩
  · cases s <;> rfl
  · decide

end B052.Critic1
