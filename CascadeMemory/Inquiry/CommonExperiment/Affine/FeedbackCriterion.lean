import CascadeMemory.Inquiry.CommonExperiment.Affine.PresetCourses

/-!
# When feedback separates

For a flat obstruction with all real commands, a plan exists exactly when no record is compatible or at some round the
past fixes the command of every compatible record (`avoids_iff_answered_subsingleton`).  Hence if a plan exists and no
preset course does, the command to avoid at some round depends on the readings before it
(`bad_command_depends_on_readings`); for one round this is also sufficient (`feedback_only_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine

variable {Y : Type} {n : ℕ}

/-- The two histories agree in everything available when command `k` is chosen. -/
def SamePast (k : Fin n) (r s : Hist Y n) : Prop :=
  (∀ j < k, commands r j = commands s j) ∧ ∀ j ≤ k.castSucc, readings r j = readings s j

/-- The commands at round `k` of the records in `P` that share the past of `r`. -/
def answered (P : Hist Y n → Prop) (k : Fin n) (r : Hist Y n) : Set ℝ :=
  {u | ∃ s, P s ∧ SamePast k r s ∧ commands s k = u}

theorem answered_last (P : Hist Y (n + 1) → Prop) (h : Hist Y n) (u : ℝ) (y : Y) :
    answered P (Fin.last n) (h, u, y) = {v | ∃ z, P (h, v, z)} := by
  ext v
  constructor
  · rintro ⟨⟨k, v', z⟩, hP, ⟨hc, hr⟩, e⟩
    obtain rfl : h = k := hist_ext
      (funext fun j => by simpa using hc j.castSucc (Fin.castSucc_lt_last j))
      (funext fun j => by simpa using hr j.castSucc (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j)))
    rw [commands_last] at e
    exact ⟨z, e ▸ hP⟩
  · rintro ⟨z, hP⟩
    refine ⟨(h, v, z), hP, ⟨fun j hj => ?_, fun j hj => ?_⟩, commands_last ..⟩
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj.ne
      simp
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans_lt (Fin.castSucc_lt_last _)).ne
      simp

theorem answered_castSucc (P : Hist Y (n + 1) → Prop) (k : Fin n) (h : Hist Y n) (u : ℝ) (y : Y) :
    answered P k.castSucc (h, u, y) = answered (fun g => ∃ v z, P (g, v, z)) k h := by
  have past (g : Hist Y n) (v : ℝ) (z : Y) :
      SamePast (n := n + 1) k.castSucc (h, u, y) (g, v, z) ↔ SamePast k h g := by
    simp only [SamePast]
    refine and_congr ⟨fun H j hj => ?_, fun H j hj => ?_⟩ ⟨fun H j hj => ?_, fun H j hj => ?_⟩
    · simpa using H j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans (Fin.castSucc_lt_last k)).ne
      simpa using H j (Fin.castSucc_lt_castSucc_iff.1 hj)
    · simpa using H j.castSucc (Fin.castSucc_le_castSucc_iff.2 hj)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (hj.trans_lt (Fin.castSucc_lt_last _)).ne
      simpa using H j (Fin.castSucc_le_castSucc_iff.1 hj)
  ext w
  constructor
  · rintro ⟨⟨g, v, z⟩, hP, hs, e⟩
    exact ⟨g, ⟨v, z, hP⟩, (past ..).1 hs, by rwa [commands_castSucc] at e⟩
  · rintro ⟨g, ⟨v, z, hP⟩, hs, e⟩
    exact ⟨(g, v, z), hP, (past ..).2 hs, by rwa [commands_castSucc]⟩

variable [AddCommGroup Y] [Module ℝ Y]

theorem blend_two_blend_half (h k : Hist Y n) : blend n 2 k (blend n (1 / 2) h k) = h := by
  refine hist_ext ?_ ?_ <;> simp only [commands_blend, readings_blend] <;> module

theorem back_iff_of_two {P : Hist Y (n + 1) → Prop} (hp : Flat P) {h₀ : Hist Y n} {u v : ℝ} {y z : Y}
    (hu : P (h₀, u, y)) (hv : P (h₀, v, z)) (hne : u ≠ v) (h : Hist Y n) :
    back Set.univ P h ↔ ∃ w x, P (h, w, x) := by
  refine ⟨fun H => ⟨0, H 0 trivial⟩, fun ⟨w, x, hw⟩ => ?_⟩
  -- shift `(h, w, x)` by the difference of the two records at `h₀`
  have := hp _ _ hu (hp _ _ hw hv (1 / 2)) 2
  change P (blend n 2 h₀ (blend n (1 / 2) h h₀), _, _) at this
  rw [blend_two_blend_half] at this
  refine two_commands hp h (fun e => hne ?_) ⟨x, hw⟩ ⟨_, this⟩
  linarith

theorem avoids_iff_answered_subsingleton {P : Hist Y n → Prop} (hp : Flat P) :
    Avoids Set.univ P ↔ (∀ r, ¬ P r) ∨ ∃ k, ∀ r, (answered P k r).Subsingleton := by
  rw [avoids_iff ⟨0, trivial⟩]
  induction n with
  | zero => exact not_exists.trans (or_iff_left fun ⟨k, _⟩ => k.elim0).symm
  | succ n ih =>
    change ¬ trapped Set.univ n (back Set.univ P) ↔ _
    by_cases two : ∃ h u v y z, P (h, u, y) ∧ P (h, v, z) ∧ u ≠ v
    · obtain ⟨h₀, u, v, y, z, hu, hv, hne⟩ := two
      have e : back Set.univ P = fun h => ∃ w x, P (h, w, x) :=
        funext fun h => propext (back_iff_of_two hp hu hv hne h)
      rw [ih (flat_back hp), e]
      refine or_congr ⟨fun H r hr => H r.1 ⟨_, _, hr⟩, fun H h ⟨w, x, hr⟩ => H _ hr⟩ ⟨?_, ?_⟩
      · rintro ⟨k, H⟩
        exact ⟨k.castSucc, fun ⟨h, w, x⟩ => by rw [answered_castSucc]; exact H h⟩
      · rintro ⟨k, H⟩
        obtain ⟨k, rfl⟩ | rfl := k.eq_castSucc_or_eq_last
        · exact ⟨k, fun h => by have := H (h, 0, 0); rwa [answered_castSucc] at this⟩
        · have := H (h₀, u, y)
          rw [answered_last] at this
          exact (hne (this ⟨y, hu⟩ ⟨z, hv⟩)).elim
    · push Not at two
      refine iff_of_true (fun H => ?_) (.inr ⟨Fin.last n, fun ⟨h, w, x⟩ => ?_⟩)
      · have none (h) : ¬ back Set.univ P h := fun H => by
          obtain ⟨y, hy⟩ := H 0 trivial
          obtain ⟨z, hz⟩ := H 1 trivial
          exact zero_ne_one (two h 0 1 y z hy hz)
        have := (ih (flat_back hp)).2 (.inl none)
        exact this H
      · rw [answered_last]
        rintro a ⟨y, ha⟩ b ⟨z, hb⟩
        exact two h a b y z ha hb

theorem bad_command_depends_on_readings {P : Hist Y n → Prop} (hp : Flat P)
    (plan : Avoids Set.univ P) (noPreset : ¬ AvoidsPreset Set.univ P) :
    ∃ k, (∀ r, (answered P k r).Subsingleton) ∧ ∃ r s, P r ∧ P s ∧
      (∀ j < k, commands r j = commands s j) ∧ commands r k ≠ commands s k ∧
      ∃ j ≤ k.castSucc, readings r j ≠ readings s j := by
  have word (w : Fin n → ℝ) : ∃ r, P r ∧ commands r = w := by
    by_contra h
    push Not at h
    exact noPreset ⟨w, fun _ => trivial, h⟩
  obtain h | ⟨k, hk⟩ := (avoids_iff_answered_subsingleton hp).1 plan
  · obtain ⟨r, hr, -⟩ := word 0
    exact (h r hr).elim
  obtain ⟨r, hr, er⟩ := word 0
  obtain ⟨s, hs, es⟩ := word (Pi.single k 1)
  have hc : ∀ j < k, commands r j = commands s j := fun j hj => by simp [er, es, hj.ne]
  have hne : commands r k ≠ commands s k := by simp [er, es]
  refine ⟨k, hk, r, s, hr, hs, hc, hne, ?_⟩
  by_contra h
  push Not at h
  exact hne (hk r ⟨r, hr, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩ ⟨s, hs, ⟨hc, h⟩, rfl⟩)

theorem feedback_only_iff {P : Hist Y 1 → Prop} (hp : Flat P) :
    (Avoids Set.univ P ∧ ¬ AvoidsPreset Set.univ P) ↔
      (∀ r, (answered P 0 r).Subsingleton) ∧ ∃ r s, P r ∧ P s ∧ commands r 0 ≠ commands s 0 := by
  constructor
  · rintro ⟨plan, noPreset⟩
    obtain ⟨k, hk, r, s, hr, hs, -, hne, -⟩ := bad_command_depends_on_readings hp plan noPreset
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨hk, r, s, hr, hs, hne⟩
  · rintro ⟨one, r, s, hr, hs, hne⟩
    refine ⟨(avoids_iff_answered_subsingleton hp).2 (.inr ⟨0, one⟩), ?_⟩
    rintro ⟨w, -, hw⟩
    have : commands s 0 - commands r 0 ≠ 0 := sub_ne_zero.2 hne.symm
    refine hw _ (hp r s hr hs ((w 0 - commands r 0) / (commands s 0 - commands r 0))) (funext fun j => ?_)
    rw [Subsingleton.elim j 0, commands_blend]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

end Cascade.Inquiry.CommonExperiment.Affine
