import Research.AffineBoundaries
import Mathlib

/-!
# Probes on `AffineExperiments.common_plan` (B063 critic-1, review of t69z4ww2)

1. `common_plan` needs no finiteness of the family: with all real commands,
   any countable family of flat obstructions combines.
2. Sharpness (card §1, argued there): m "hold a displayed setting" pairs block
   every menu of at most m settings, while each pair is separately avoidable.
3. Holds/Follows: every preset course is imitated (card §2 says formal; not in
   the cited Lean).
4. Card §4 "any non-constant bit suffices" needs all real commands: on the menu
   {0,1}, the bit "b ∈ {0,1}" does not.
-/

namespace AffineExperiments.CriticProbes

open AffineExperiments

/-- A countable family is wide in `univ`. -/
theorem wide_univ_of_countable {κ : Type} [Countable κ] : Wide κ Set.univ := by
  intro f
  have hc : (Set.range f).Countable := Set.countable_range f
  obtain ⟨u, hu⟩ : (Set.range f)ᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact Cardinal.not_countable_real (h ▸ hc)
  exact ⟨u, Set.mem_univ _, fun k hk => hu ⟨k, hk.symm⟩⟩

/-- Countably many flat obstructions: one real-command plan avoids all iff each
is avoidable. -/
theorem common_plan_countable {Y : Type} [AddCommGroup Y] [Module ℝ Y] {n : ℕ}
    {κ : Type} [Countable κ] (P : κ → Hist Y n → Prop) (hp : ∀ k, Flat (P k)) :
    Avoids Set.univ (fun r => ∃ k, P k r) ↔ ∀ k, Avoids Set.univ (P k) :=
  common_plan wide_univ_of_countable P hp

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

/-- Every nonempty menu of at most m settings is blocked by the union. -/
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

/-! ## Holds/Follows: preset courses -/

/-- Every preset command `u` is imitated: the run `b = u`, reply `u` is in `E`. -/
theorem preset_imitated (u : ℝ) : HoldsFollows.E (u, u, u) := ⟨rfl, rfl⟩

/-- On the menu `{0,1}`, a rule whose command depends only on the bit
`b ∈ {0,1}` fails: on that fibre its command `c ∈ {0,1}` is itself a reading. -/
theorem bit_in_menu_fails (c : ℝ) (hc : c ∈ ({0, 1} : Set ℝ)) :
    ∃ b ∈ ({0, 1} : Set ℝ), HoldsFollows.E (b, c, b) ∧ b = c :=
  ⟨c, hc, ⟨rfl, rfl⟩, rfl⟩

end AffineExperiments.CriticProbes
