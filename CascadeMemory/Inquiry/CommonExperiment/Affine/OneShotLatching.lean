import CascadeMemory.Inquiry.CommonExperiment.Affine.PresetCourses

/-!
# One-shot latching

If the initial reading is constant and the first command fixes every later reply, a plan separates a family of pairs
exactly when one first command does (`avoids_latched_iff`).  Pairs that are separable one by one need not be separable
together (`separate_latched_pairs_not_combined`).  Three arrangements tested by "is it arrangement `k`?" are pairwise
separable and never all separated (`yes_no_tests_not_combined`).  Three affine replies with the same agreements at the
tests `1, 2, 3` are all separated on a menu exactly when it has a setting other than these
(`affine_tests_combined_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.CommonExperiment.Affine

variable {Y : Type} [Zero Y] {ι : Type} {n : ℕ} {S : Set ℝ}

/-- The records common to two laws whose replies `f u k`, `g u k` at every round `k` depend only on the first
command `u`, after a constant initial reading. -/
def Latched (f g : ℝ → Fin (n + 1) → Y) (r : Hist Y (n + 1)) : Prop :=
  readings r 0 = 0 ∧ ∀ k, readings r k.succ = f (commands r 0) k ∧ readings r k.succ = g (commands r 0) k

theorem avoids_latched_iff {f g : ι → ℝ → Fin (n + 1) → Y} :
    Avoids S (fun r => ∃ i, Latched (f i) (g i) r) ↔ ∃ u ∈ S, ∀ i, f i u ≠ g i u := by
  constructor
  · rintro ⟨p, hp⟩
    have first {n : ℕ} (p : Plan Y S (n + 1)) :
        ∃ u ∈ S, ∀ r, Follows (n + 1) p r → readings r 0 = 0 → commands r 0 = u := by
      induction n with
      | zero =>
        refine ⟨_, (p.2 (show Hist Y 0 from (0 : Y))).2, ?_⟩
        rintro ⟨z, u, y⟩ ⟨-, hu⟩ h0
        change z = (0 : Y) at h0
        rw [← h0]; exact hu
      | succ n ih =>
        obtain ⟨u, hu, H⟩ := ih p.1
        refine ⟨u, hu, ?_⟩
        rintro ⟨h, v, y⟩ ⟨hh, -⟩ h0
        have := H h hh (by rw [← h0]; exact (readings_castSucc h v y 0).symm)
        rw [← this]; exact commands_castSucc h v y 0
    obtain ⟨u, hu, H⟩ := first p
    refine ⟨u, hu, fun i e => ?_⟩
    obtain ⟨r, hr, hc⟩ := exists_follows p (Fin.cons 0 (f i u))
    have h0 : readings r 0 = 0 := by rw [hc]; rfl
    refine hp r hr ⟨i, h0, fun k => ?_⟩
    rw [H r hr h0, hc, ← e]
    exact ⟨rfl, rfl⟩
  · rintro ⟨u, hu, h⟩
    refine AvoidsPreset.avoids ⟨fun _ => u, fun _ => hu, ?_⟩
    rintro r ⟨i, -, hr⟩ e
    rw [e] at hr
    exact h i (funext fun k => (hr k).1.symm.trans (hr k).2)

theorem avoids_latched_pair_iff {f g : ℝ → Fin (n + 1) → Y} :
    Avoids S (Latched f g) ↔ ∃ u ∈ S, f u ≠ g u := by
  simpa using avoids_latched_iff (ι := Unit) (S := S) (f := fun _ => f) (g := fun _ => g)

theorem separate_latched_pairs_not_combined (n : ℕ) :
    let L (b : ℝ) (i : Fin 2) (u : ℝ) (_ : Fin (n + 1)) : ℝ := if u = (i : ℕ) then b else 0
    (∀ i : Fin 2, Avoids {((i : ℕ) : ℝ)} (Latched (L 0 i) (L 1 i))) ∧
      ¬ Avoids Set.univ fun r => ∃ i, Latched (L 0 i) (L 1 i) r := by
  intro L
  have key (i : Fin 2) (u : ℝ) : L 0 i u ≠ L 1 i u ↔ u = (i : ℕ) := by
    simp [L, funext_iff]
  refine ⟨fun i => avoids_latched_pair_iff.2 ⟨_, rfl, (key i _).2 (by simp)⟩, fun h => ?_⟩
  obtain ⟨u, -, hu⟩ := avoids_latched_iff.1 h
  have h0 := (key 0 u).1 (hu 0)
  have h1 := (key 1 u).1 (hu 1)
  norm_num [h0] at h1

theorem yes_no_tests_not_combined (c : ℝ → Fin n → ℝ) :
    let L (k : Fin 3) (u : ℝ) : Fin (n + 1) → ℝ := Fin.cons (if u = (k : ℕ) + 1 then 1 else 0) (c u)
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ t : Fin 3,
      Avoids {((t : ℕ) + 1 : ℝ)} (Latched (L i) (L j)) ↔ t ≠ k) ∧
      ∀ S, ¬ Avoids S fun r => ∃ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}, Latched (L p.1.1) (L p.1.2) r := by
  intro L
  have key (i j : Fin 3) (u : ℝ) : L i u = L j u ↔ (u = (i : ℕ) + 1 ↔ u = (j : ℕ) + 1) := by
    have ite_iff (p q : Prop) [Decidable p] [Decidable q] :
        ((if p then (1 : ℝ) else 0) = if q then 1 else 0) ↔ (p ↔ q) := by split_ifs <;> simp [*]
    simp only [L, Fin.cons_inj, and_true, ite_iff]
  refine ⟨fun i j k hij hik hjk t => ?_, fun S h => ?_⟩
  · simp only [avoids_latched_pair_iff, Set.mem_singleton_iff, exists_eq_left, ne_eq, key, add_left_inj,
      Nat.cast_inj, Fin.val_inj]
    revert i j k t
    decide
  · obtain ⟨u, -, hu⟩ := avoids_latched_iff.1 h
    have h01 := hu ⟨(0, 1), by decide⟩
    have h02 := hu ⟨(0, 2), by decide⟩
    have h12 := hu ⟨(1, 2), by decide⟩
    simp only [ne_eq, key] at h01 h02 h12
    tauto

theorem affine_tests_combined_iff (c : ℝ → Fin n → ℝ) :
    let a : Fin 3 → ℝ → ℝ := ![fun _ => 0, fun u => u - 3, fun u => 2 * u - 4]
    let L (k : Fin 3) (u : ℝ) : Fin (n + 1) → ℝ := Fin.cons (a k u) (c u)
    (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ u : ℝ,
      Avoids {u} (Latched (L i) (L j)) ↔ u ≠ (k : ℕ) + 1) ∧
      ∀ S, Avoids S (fun r => ∃ p : {p : Fin 3 × Fin 3 // p.1 ≠ p.2}, Latched (L p.1.1) (L p.1.2) r) ↔
        ¬ S ⊆ {1, 2, 3} := by
  intro a L
  have key (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u : ℝ) :
      L i u = L j u ↔ u = (k : ℕ) + 1 := by
    simp only [L, Fin.cons_inj, and_true]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [a] at hij hik hjk ⊢ <;>
      constructor <;> intro h <;> linarith
  refine ⟨fun i j k hij hik hjk u => ?_, fun S => ?_⟩
  · simp [avoids_latched_pair_iff, key i j k hij hik hjk]
  · rw [avoids_latched_iff, Set.not_subset]
    refine exists_congr fun u => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have h01 := h ⟨(0, 1), by decide⟩
      have h02 := h ⟨(0, 2), by decide⟩
      have h12 := h ⟨(1, 2), by decide⟩
      simp only [ne_eq, key 0 1 2 (by decide) (by decide) (by decide),
        key 0 2 1 (by decide) (by decide) (by decide), key 1 2 0 (by decide) (by decide) (by decide)] at h01 h02 h12
      norm_num at h01 h02 h12 ⊢
      exact ⟨h12, h02, h01⟩
    · rintro ⟨⟨i, j⟩, hij⟩ e
      obtain ⟨k, hik, hjk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
        clear e
        revert i j; decide
      have := (key i j k hij hik hjk u).1 e
      refine h ?_
      rw [this]
      fin_cases k <;> norm_num

end Cascade.Inquiry.CommonExperiment.Affine
