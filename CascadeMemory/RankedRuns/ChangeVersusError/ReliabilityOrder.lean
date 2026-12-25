import CascadeMemory.RankedRuns.ChangeVersusError.Basic

/-!
# Known actions and reports in an order of reliability

As in Hunter and Delgrande's account of actions and observations, the actions fix every change and only reports can
be wrong. Reports are taken from the most reliable down, and each is kept if some run that follows the actions makes
it true along with those already kept. The runs so selected are the best runs of the ranked model whose law forbids
every step but the action's (`actionLaw`) and where report `j` costs `2 ^ j`, more than all less reliable ones together
(`mem_best_actionLaw_iff`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns

open Finset

variable {W : Type*} {n m : ℕ}

/-- The law that allows only the effect `f i` of the action at step `i`, at no cost. -/
noncomputable def actionLaw (f : Fin n → W → W) : Law W n :=
  fun i w w' => open Classical in if w' = f i w then 0 else ⊤

theorem stepCost_actionLaw (f : Fin n → W → W) (h : Run W n) :
    stepCost (actionLaw f) h = open Classical in if ∀ i, h i.succ = f i (h i.castSucc) then 0 else ⊤ := by
  split_ifs with H
  · exact sum_eq_zero fun i _ => if_pos (H i)
  · push Not at H
    obtain ⟨i, hi⟩ := H
    exact ENat.sum_eq_top.2 ⟨i, mem_univ i, if_neg hi⟩

theorem mem_best_actionLaw_iff [Nonempty W] (f : Fin n → W → W) (t : Fin m → Fin (n + 1)) (φ : Fin m → Set W)
    (h : Run W n) :
    h ∈ best (actionLaw f) (fun j => ⟨t j, φ j, ((2 ^ (j : ℕ) : ℕ) : ℕ∞)⟩) ↔
      (∀ i, h i.succ = f i (h i.castSucc)) ∧ ∀ j, h (t j) ∈ φ j ↔ ∃ h' : Run W n,
        (∀ i, h' i.succ = f i (h' i.castSucc)) ∧ (∀ k > j, h (t k) ∈ φ k → h' (t k) ∈ φ k) ∧ h' (t j) ∈ φ j := by
  classical
  set r : Fin m → Report W n := fun j => ⟨t j, φ j, ((2 ^ (j : ℕ) : ℕ) : ℕ∞)⟩ with hr
  let V (h : Run W n) : Finset ℕ := (violated r h).map Fin.valEmbedding
  have mV (h : Run W n) (j : Fin m) : (j : ℕ) ∈ V h ↔ h (t j) ∉ φ j := by
    simp only [V, mem_map, Fin.valEmbedding_apply, mem_violated, hr]
    exact ⟨fun ⟨k, hk, e⟩ => Fin.ext e ▸ hk, fun H => ⟨j, H, rfl⟩⟩
  have hp (h : Run W n) : ∑ j, pen (r j) h = ((∑ k ∈ V h, 2 ^ k : ℕ) : ℕ∞) := by
    rw [← errCost_violated, errCost, sum_map]; push_cast; simp [hr]
  have hR (h : Run W n) (H : ∀ i, h i.succ = f i (h i.castSucc)) :
      rank (actionLaw f) r h = ((∑ k ∈ V h, 2 ^ k : ℕ) : ℕ∞) := by
    rw [rank, stepCost_actionLaw, if_pos H, zero_add, hp]
  have hT (h : Run W n) (H : ¬ ∀ i, h i.succ = f i (h i.castSucc)) : rank (actionLaw f) r h = ⊤ := by
    rw [rank, stepCost_actionLaw, if_neg H, top_add]
  have hlt (h h' : Run W n) : ∑ k ∈ V h', 2 ^ k < ∑ k ∈ V h, 2 ^ k ↔
      ∃ j, h' (t j) ∈ φ j ∧ h (t j) ∉ φ j ∧ ∀ k > j, h (t k) ∈ φ k → h' (t k) ∈ φ k := by
    rw [geomSum_lt_geomSum_iff_toColex_lt_toColex le_rfl, Colex.toColex_lt_toColex_iff_exists_forall_lt]
    constructor
    · rintro ⟨a, ha, ha', H⟩
      obtain ⟨j, -, rfl⟩ := mem_map.1 ha
      refine ⟨j, not_not.1 fun hn => ha' ((mV h' j).2 hn), (mV h j).1 ha, fun k hk hh => ?_⟩
      by_contra hn
      exact absurd (H k ((mV h' k).2 hn) fun hk' => (mV h k).1 hk' hh) (not_lt.2 (Fin.lt_def.1 hk).le)
    · rintro ⟨j, h1, h2, H⟩
      refine ⟨j, (mV h j).2 h2, fun hn => (mV h' j).1 hn h1, fun b hb hb' => ?_⟩
      obtain ⟨k, -, rfl⟩ := mem_map.1 hb
      have hk := (mV h' k).1 hb
      have hk' : h (t k) ∈ φ k := not_not.1 fun hn => hb' ((mV h k).2 hn)
      rcases lt_trichotomy k j with e | rfl | e
      exacts [e, absurd h1 hk, absurd (H k e hk') hk]
  obtain ⟨h₀, H₀⟩ : ∃ h₀ : Run W n, ∀ i, h₀ i.succ = f i (h₀ i.castSucc) :=
    ⟨fun i => Fin.induction (Classical.arbitrary W) (fun i w => f i w) i, fun i => by simp⟩
  constructor
  · intro hb
    have H : ∀ i, h i.succ = f i (h i.castSucc) := by
      by_contra H
      have := hb h₀
      rw [hT h H, hR h₀ H₀, top_le_iff] at this
      exact ENat.natCast_ne_top _ this
    refine ⟨H, fun j => ⟨fun hj => ⟨h, H, fun _ _ => id, hj⟩, fun ⟨h', H', hk, hj⟩ => ?_⟩⟩
    by_contra hn
    have := hb h'
    rw [hR h H, hR h' H', Nat.cast_le] at this
    exact this.not_gt ((hlt h h').2 ⟨j, hj, hn, hk⟩)
  · rintro ⟨H, hg⟩ h'
    by_cases H' : ∀ i, h' i.succ = f i (h' i.castSucc)
    · rw [hR h H, hR h' H', Nat.cast_le]
      by_contra hn
      obtain ⟨j, h1, h2, h3⟩ := (hlt h h').1 (not_le.1 hn)
      exact h2 ((hg j).2 ⟨h', H', h3, h1⟩)
    · rw [hT h' H']; exact le_top

theorem every_report_kept_iff [Nonempty W] (f : Fin n → W → W) (t : Fin m → Fin (n + 1)) (φ : Fin m → Set W) :
    (∀ h ∈ best (actionLaw f) (fun j => ⟨t j, φ j, ((2 ^ (j : ℕ) : ℕ) : ℕ∞)⟩), ∀ j, h (t j) ∈ φ j) ↔
      ∃ h : Run W n, (∀ i, h i.succ = f i (h i.castSucc)) ∧ ∀ j, h (t j) ∈ φ j := by
  constructor
  · intro H
    obtain ⟨h, hh⟩ := ciInf_mem (rank (actionLaw f) fun j => ⟨t j, φ j, ((2 ^ (j : ℕ) : ℕ) : ℕ∞)⟩)
    have hb : h ∈ best (actionLaw f) (fun j => ⟨t j, φ j, ((2 ^ (j : ℕ) : ℕ) : ℕ∞)⟩) := fun h' => hh ▸ iInf_le _ h'
    exact ⟨h, ((mem_best_actionLaw_iff f t φ h).1 hb).1, H h hb⟩
  · rintro ⟨h', H', hj⟩ h hb j
    exact (((mem_best_actionLaw_iff f t φ h).1 hb).2 j).2 ⟨h', H', fun k _ _ => hj k, hj j⟩

end Cascade.RankedRuns
