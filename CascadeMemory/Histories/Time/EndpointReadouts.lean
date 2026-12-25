import CascadeMemory.Histories.Time.ReadoutLifting
import CascadeMemory.Histories.Time.TimedWords
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Equal readouts at the ends without equal readouts between

If the date together with a readout is a key simulation of the timed system, every timed history can be repeated from
a value with the same readout, with its dated operations and its final readout (`exists_hist_of_keySim`).  The readouts
between can be repeated only if segments lift along the readout (`hist_replay_iff_lifts`).  The first does not give the
second (`keySim_not_segLifts`).  In the example a component outside the readout never changes, and if it is `false`, the
readout is `true` at finitely many instants only: any two readouts can stand at the ends, but not `true` throughout.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Examples.EndpointReadouts

open _root_.Cascade.Histories.Equivalence (KeySim)

/-- The value `v` is taken at finitely many instants of the interval. -/
def seldom {V : Type} (v : V) : IntervalLaw ℝ V where
  Adm a b p := {t | t ∈ Set.Icc a b ∧ p t = v}.Finite
  ext h hp := hp.subset fun t ⟨ht, e⟩ => ⟨ht, (h t ht.1 ht.2).trans e⟩
  glue _ _ h₁ h₂ := (h₁.union h₂).subset fun t ⟨ht, e⟩ =>
    (le_total t _).imp (fun h => ⟨⟨ht.1, h⟩, e⟩) fun h => ⟨⟨h, ht.2⟩, e⟩
  mono h1 _ h3 hp := hp.subset fun _ ⟨ht, e⟩ => ⟨⟨h1.trans ht.1, ht.2.trans h3⟩, e⟩

/-- The first component never changes, and if it is `false`, the second is `true` at finitely many instants only. -/
noncomputable def law : SegmentLaw ℝ (Bool × Bool) where
  L := (IntervalLaw.const Prod.fst).inf (seldom (false, true))
  Φ _ := True
  formed _ _ _ _ := trivial
  unit a _ _ := ⟨fun _ _ _ => rfl, (Set.finite_singleton a).subset fun _ ht => ht.1.2.antisymm ht.1.1⟩

theorem keySim_not_segLifts :
    KeySim (timed law fun (o : Empty) _ _ => o.elim) (fun s => (s.1, s.2.2)) ∧
      ¬ SegLifts law.Φ law.L.Adm Prod.snd := by
  constructor
  · rintro ⟨a, s, k⟩ ⟨a', s', k'⟩ (_ | ⟨_, o⟩) ⟨c, u, m⟩ e h
    · obtain ⟨rfl, rfl⟩ : a = a' ∧ k = k' := by simpa using e
      obtain ⟨hac, p, -, hx, hy⟩ := h
      dsimp only at hac hx hy
      -- the readout `true` is taken at the two ends at most
      let g : ℝ → Bool × Bool := fun t => (s', if t = a then k else if t = c then m else false)
      have hg : (g c).2 = m := by
        by_cases h : c = a
        · subst h
          have := congrArg Prod.snd (hx.symm.trans hy)
          simpa [g] using this
        · simp [g, h]
      refine ⟨(c, g c), ⟨hac, g, ⟨fun _ _ _ => rfl, ((Set.finite_singleton c).insert a).subset ?_⟩, by simp [g], rfl⟩,
        by simp [hg]⟩
      rintro t ⟨-, e⟩
      by_contra h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
      simp [g, h.1, h.2] at e
    · exact o.elim
  · intro H
    obtain ⟨p, ⟨h₁, h₂⟩, h₀, h⟩ := H (a := 0) (c := 1) (p := fun _ => (true, true)) zero_le_one
      ⟨fun _ _ _ => rfl, by simp [seldom]⟩ (false, true) trivial rfl
    have h₃ : Set.Icc (0 : ℝ) 1 ⊆ {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ p t = (false, true)} := fun t ht =>
      ⟨ht, Prod.ext ((h₁ t ht.1 ht.2).trans (congrArg Prod.fst h₀)) (h t ht.1 ht.2)⟩
    exact Set.Icc_infinite (zero_lt_one' ℝ) (Set.Finite.subset h₂ h₃)

end Cascade.Histories.Time.Examples.EndpointReadouts
