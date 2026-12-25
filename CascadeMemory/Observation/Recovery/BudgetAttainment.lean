import CascadeMemory.Observation.Recovery.Exactness

/-!
# Attainment of the least path cost on infinite carriers

Lower semicontinuous costs that confine bounded-cost histories to compact sets have a cheapest history to every
endpoint, so the nonstrict budget set is the nonstrict sublevel set of the cost-to-arrive
(`nonstrict_budget_iff_of_coercive`).  On a compact carrier the confinement holds of every cost.  Without it the
two sets can differ (`nonstrict_budget_fails`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.Exactness

open scoped ENNReal
open Retention

theorem nonstrict_budget_iff_of_coercive {M O : Type} [TopologicalSpace M] {J₀ : M → ℝ≥0∞}
    {w : M → M → ℝ≥0∞} {v : M → O → ℝ≥0∞} {y : ℕ → O} (hJ : LowerSemicontinuous J₀)
    (hw : LowerSemicontinuous fun p : M × M => w p.1 p.2) (hv : ∀ o, LowerSemicontinuous fun m => v m o)
    (hJc : ∀ c ≠ ⊤, ∃ K, IsCompact K ∧ ∀ x, J₀ x ≤ c → x ∈ K)
    (hwc : ∀ K, IsCompact K → ∀ c ≠ ⊤, ∃ K', IsCompact K' ∧ ∀ x ∈ K, ∀ x', w x x' ≤ c → x' ∈ K')
    (k : ℕ) (m : M) (b : ℝ≥0∞) :
    costToArrive J₀ w v y k m ≤ b ↔ ∃ x : ℕ → M, x k = m ∧ pathCost J₀ w v y x k ≤ b := by
  refine ⟨fun hb => ?_, fun ⟨x, hx, hc⟩ => by rw [costToArrive_eq_iInf]; exact (iInf₂_le x hx).trans hc⟩
  suffices ∃ x : ℕ → M, x k = m ∧ pathCost J₀ w v y x k ≤ costToArrive J₀ w v y k m from
    this.imp fun x h => ⟨h.1, h.2.trans hb⟩
  by_cases htop : costToArrive J₀ w v y k m = ⊤
  · exact ⟨fun _ => m, rfl, by simp [htop]⟩
  obtain ⟨x₁, hx₁, hc₁⟩ := (strict_budget_iff k m _).1 (ENNReal.lt_add_right htop one_ne_zero)
  set c := costToArrive J₀ w v y k m + 1
  have hc : c ≠ ⊤ := by simp [c, htop]
  have hlsc : ∀ n, LowerSemicontinuous fun x : ℕ → M => pathCost J₀ w v y x n := by
    intro n
    induction n with
    | zero => exact (hJ.comp (continuous_apply 0)).add ((hv _).comp (continuous_apply 0))
    | succ n ih =>
      exact (ih.add (hw.comp ((continuous_apply n).prodMk (continuous_apply (n + 1))))).add
        ((hv _).comp (continuous_apply (n + 1)))
  have hK : ∀ n, ∃ K, IsCompact K ∧ ∀ x : ℕ → M, pathCost J₀ w v y x n ≤ c → x n ∈ K := by
    intro n
    induction n with
    | zero => exact (hJc c hc).imp fun K h => ⟨h.1, fun x hx => h.2 _ (le_self_add.trans hx)⟩
    | succ n ih =>
      obtain ⟨K, hK, h⟩ := ih
      refine (hwc K hK c hc).imp fun K' h' => ⟨h'.1, fun x hx => ?_⟩
      have hx' := le_self_add.trans hx
      exact h'.2 _ (h x (le_self_add.trans hx')) _ (le_add_self.trans hx')
  choose K hK hKx using hK
  have hmono : ∀ x : ℕ → M, Monotone (pathCost J₀ w v y x) := fun x =>
    monotone_nat_of_le_succ fun n => le_self_add.trans le_self_add
  -- histories within budget `c`, held at `m` from time `k` on, lie in a compact set
  let S : Set (ℕ → M) := Set.univ.pi fun i => if i < k then K i else {m}
  have hS : IsCompact S := isCompact_univ_pi fun i => by split_ifs; exacts [hK i, isCompact_singleton]
  have hmem : ∀ x : ℕ → M, x k = m → pathCost J₀ w v y x k ≤ c →
      (fun i => if i < k then x i else m) ∈ S ∧
        pathCost J₀ w v y (fun i => if i < k then x i else m) k = pathCost J₀ w v y x k := by
    refine fun x hx hxc => ⟨fun i _ => ?_, pathCost_congr fun i hi => ?_⟩
    · by_cases h : i < k
      · simpa [h] using hKx i x ((hmono x h.le).trans hxc)
      · simp [h]
    · rcases hi.lt_or_eq with h | rfl <;> simp [*]
  obtain ⟨x, hxS, hmin⟩ := ((hlsc k).lowerSemicontinuousOn S).exists_isMinOn ⟨_, (hmem x₁ hx₁ hc₁.le).1⟩ hS
  refine ⟨x, by simpa using hxS k trivial, ?_⟩
  rw [costToArrive_eq_iInf]
  refine le_iInf₂ fun x' hx' => ?_
  rcases le_total (pathCost J₀ w v y x' k) c with h | h
  · exact (hmin (hmem x' hx' h).1).trans (hmem x' hx' h).2.le
  · exact ((hmin (hmem x₁ hx₁ hc₁.le).1).trans (hmem x₁ hx₁ hc₁.le).2.le).trans (hc₁.le.trans h)

theorem nonstrict_budget_iff_of_bounded {M O : Type} [PseudoMetricSpace M] [ProperSpace M] {J₀ : M → ℝ≥0∞}
    {w : M → M → ℝ≥0∞} {v : M → O → ℝ≥0∞} {y : ℕ → O} (hJ : LowerSemicontinuous J₀)
    (hw : LowerSemicontinuous fun p : M × M => w p.1 p.2) (hv : ∀ o, LowerSemicontinuous fun m => v m o)
    (hJb : ∀ c ≠ ⊤, Bornology.IsBounded {x | J₀ x ≤ c})
    (hwb : ∀ B, Bornology.IsBounded B → ∀ c ≠ ⊤, Bornology.IsBounded {x' | ∃ x ∈ B, w x x' ≤ c})
    (k : ℕ) (m : M) (b : ℝ≥0∞) :
    costToArrive J₀ w v y k m ≤ b ↔ ∃ x : ℕ → M, x k = m ∧ pathCost J₀ w v y x k ≤ b :=
  nonstrict_budget_iff_of_coercive hJ hw hv
    (fun c hc => ⟨_, (hJb c hc).isCompact_closure, fun _ hx => subset_closure hx⟩)
    (fun K hK c hc => ⟨_, (hwb K hK.isBounded c hc).isCompact_closure,
      fun x hx _ h => subset_closure ⟨x, hx, h⟩⟩) k m b

end Cascade.Observation.Recovery.Exactness
