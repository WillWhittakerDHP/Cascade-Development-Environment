import CascadeMemory.Inquiry.CommonExperiment.Affine.CommonPlanLimits
import Mathlib

/-!
# Sharpness of the size of the menu

For `m` obstructions a menu of `m` settings can be too small.  The first reading displays `m` settings, and pair `k`
sets a rule that holds the displayed setting `k` against one that follows the command.  These pairs block every nonempty
menu of at most `m` settings (`display_blocks`), while each pair is flat and separately avoidable with all real commands
(`Dk_flat`, `Dk_avoids`).
-/

namespace Cascade.Inquiry.CommonExperiment.Affine.Sharpness

open Affine

/-! ## Sharpness: display of m settings -/

section Display

variable (m : ℕ)

/-- Readings live in `Fin m → ℝ`: the initial reading is the display `b`, the
reply is a constant vector. Pair k (Follows vs Hold_k) is compatible iff the reply
equals the command and equals the displayed `b k`. -/
def Dk (k : Fin m) : Hist (Fin m → ℝ) 1 → Prop :=
  fun r : (Fin m → ℝ) × ℝ × (Fin m → ℝ) =>
    r.2.2 = (fun _ => r.2.1) ∧ r.2.1 = r.1 k

theorem Dk_flat (k : Fin m) : Flat (Dk m k) := by
  rintro ⟨b, u, y⟩ ⟨b', u', y'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩ t
  change (Fin m → ℝ) at b b'
  change y = (fun _ => u) at h1
  change y' = (fun _ => u') at h1'
  refine ⟨?_, ?_⟩
  · change (1 - t) • y + t • y' = fun _ => (1 - t) * u + t * u'
    rw [h1, h1']; funext i; simp [smul_eq_mul]
  · change (1 - t) * u + t * u' = ((1 - t) • b + t • b') k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change u = b k at h2
    change u' = b' k at h2'
    rw [h2, h2']

theorem Dk_avoids (k : Fin m) : Avoids Set.univ (Dk m k) := by
  rw [avoids_one_iff ⟨0, Set.mem_univ _⟩]
  rintro ⟨b, hb⟩
  obtain ⟨y, -, h2⟩ := hb (b k + 1) (Set.mem_univ _)
  change b k + 1 = b k at h2
  linarith

theorem display_blocks (S : Finset ℝ) (hS : S.Nonempty) (hcard : S.card ≤ m) :
    ¬ Avoids (S : Set ℝ) (fun r => ∃ k, Dk m k r) := by
  classical
  rw [avoids_one_iff (by simpa using hS), not_not]
  -- a surjection Fin m → S
  have hpos : 0 < S.card := Finset.card_pos.mpr hS
  let e := S.equivFin
  let b : Fin m → ℝ := fun k =>
    if h : k.1 < S.card then (e.symm ⟨k.1, h⟩).1 else hS.choose
  refine ⟨b, fun u hu => ⟨fun _ => u, ?_⟩⟩
  have hu' : u ∈ S := by simpa using hu
  let j := e ⟨u, hu'⟩
  refine ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩, rfl, ?_⟩
  change u = b ⟨j.1, _⟩
  simp only [b, dite_cond_eq_true (eq_true j.2)]
  simp [j]

end Display

end Cascade.Inquiry.CommonExperiment.Affine.Sharpness
