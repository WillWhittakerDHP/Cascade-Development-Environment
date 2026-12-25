import Cascade.Observation
import Mathlib.Tactic

/-!
# What the ends of a chain of stores say about its continuation

Two end stores with `n` hidden stores between them are joined in a line by branches whose flow is a function of the drop
in level across them; each store is changed by what flows in less what flows out.  If each branch's flow also determines
its drop, and levels can differ at all, then:

* the two end levels determine the end levels after a step exactly when no store is hidden (`endLevels_resolves_iff`);
* the two end levels and the flows in the two end branches determine themselves after a step exactly when at most two
  stores are hidden (`ends_resolves_iff`), since they then determine every level (`ends_injective`);
* the levels of one end store at the start and after each of the first `n + 1` steps determine every level at the start,
  however many stores are hidden (`end_history_injective`).

If a zero drop drives no flow, a chain at a common level stays there, whatever the number of stores (`step_const`).
-/

set_option autoImplicit false

namespace Cascade.Sufficiency.Descent.StoreChains

open Observation

variable {K : Type} [AddCommGroup K] {n : ℕ} {f : ℕ → K → K}

/-- The flow into store `j` from store `j - 1`, by the law `f j` of the branch between them; nothing flows into the
first store or out of the last. -/
def flow (f : ℕ → K → K) (z : Fin (n + 2) → K) (j : ℕ) : K :=
  if h : 0 < j ∧ j < n + 2 then f j (z ⟨j - 1, by omega⟩ - z ⟨j, h.2⟩) else 0

/-- One step of the levels.  The stores have equal areas, which are absorbed in the laws together with the length of the
step. -/
def step (f : ℕ → K → K) (z : Fin (n + 2) → K) : Fin (n + 2) → K := fun i => z i + flow f z i - flow f z (i + 1)

/-- The levels of the two end stores. -/
def endLevels (z : Fin (n + 2) → K) : K × K := (z 0, z (Fin.last _))

/-- The levels of the end stores, and the flows in the branches next to them. -/
def ends (f : ℕ → K → K) (z : Fin (n + 2) → K) : (K × K) × K × K := (endLevels z, flow f z 1, flow f z (n + 1))

theorem ends_injective (hf : ∀ j, (f j).Injective) (hn : n ≤ 2) : (ends (n := n) f).Injective := by
  intro z z' h
  simp only [ends, endLevels, flow, Prod.mk.injEq] at h
  obtain ⟨⟨h0, hl⟩, h1, h2⟩ := h
  rw [dif_pos (by omega), dif_pos (by omega)] at h1 h2
  replace h1 := hf _ h1
  replace h2 := hf _ h2
  interval_cases n <;> ext i <;> fin_cases i <;> simp_all [Fin.last]

theorem flow_update {z : Fin (n + 2) → K} {i : Fin (n + 2)} {x : K} {j : ℕ} (h : (i : ℕ) ≠ j) (h' : (i : ℕ) + 1 ≠ j) :
    flow f (Function.update z i x) j = flow f z j := by
  unfold flow
  split_ifs
  · rw [Function.update_of_ne, Function.update_of_ne] <;> simp only [ne_eq, Fin.ext_iff] <;> omega
  · rfl

theorem step_update_ne (hf : ∀ j, (f j).Injective) (z : Fin (n + 2) → K) {j : ℕ} (hj : j + 1 < n + 2) {x : K}
    (hx : x ≠ z ⟨j + 1, hj⟩) :
    step f (Function.update z ⟨j + 1, hj⟩ x) ⟨j, by omega⟩ ≠ step f z ⟨j, by omega⟩ := by
  simp only [step, flow_update (i := ⟨j + 1, hj⟩) (j := j) (by simp) (by simp; omega)]
  intro e
  have e := hf (j + 1) (by simpa [flow, hj] using e)
  exact hx (by simpa using e)

theorem endLevels_resolves_iff [Nontrivial K] (hf : ∀ j, (f j).Injective) :
    Resolves Set.univ endLevels (endLevels ∘ step (n := n) f) ↔ n = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hn
    obtain ⟨x, hx⟩ := exists_ne (0 : K)
    refine step_update_ne hf 0 (j := 0) (by omega) hx (congrArg Prod.fst (h _ trivial 0 trivial ?_))
    simp [endLevels, Fin.ext_iff, hn]
  · rintro rfl z - z' - h
    have : z = z' := by
      simp only [endLevels, Prod.mk.injEq] at h
      ext i; fin_cases i; exacts [h.1, h.2]
    rw [Function.comp, Function.comp, this]

theorem ends_resolves_iff [Nontrivial K] (hf : ∀ j, (f j).Injective) :
    Resolves Set.univ (ends f) (ends f ∘ step (n := n) f) ↔ n ≤ 2 := by
  refine ⟨fun h => ?_, fun hn z _ z' _ h => by rw [ends_injective hf hn h]⟩
  by_contra hn
  obtain ⟨x, hx⟩ := exists_ne (0 : K)
  have h := h (Function.update 0 ⟨1 + 1, by omega⟩ x) trivial 0 trivial (by
    have h0 : (0 : Fin (n + 2)) ≠ ⟨1 + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hl : Fin.last (n + 1) ≠ ⟨1 + 1, by omega⟩ := by simp only [ne_eq, Fin.ext_iff, Fin.val_last]; omega
    rw [ends, ends, flow_update (by simp) (by simp), flow_update (by simp; omega) (by simp; omega), endLevels,
      Function.update_of_ne h0, Function.update_of_ne hl, endLevels])
  simp only [ends, endLevels, Function.comp, Prod.mk.injEq] at h
  obtain ⟨⟨h0, -⟩, h1, -⟩ := h
  refine step_update_ne (n := n) hf 0 (j := 1) (by omega) hx ?_
  simp only [flow, dif_pos (show 0 < 1 ∧ 1 < n + 2 by omega)] at h1
  have h1 := hf _ h1
  rwa [show (⟨1 - 1, by omega⟩ : Fin (n + 2)) = 0 from rfl, h0, sub_right_inj] at h1

theorem end_history_injective (hf : ∀ j, (f j).Injective) :
    (fun (z : Fin (n + 2) → K) (N : Fin (n + 2)) => (step f)^[N] z 0).Injective := by
  intro z z' h
  have key : ∀ j (hj : j < n + 2) N, j + N < n + 2 → (step f)^[N] z ⟨j, hj⟩ = (step f)^[N] z' ⟨j, hj⟩ := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj N hN
      obtain _ | j := j
      · exact congrFun h ⟨N, by omega⟩
      have a := ih j (by omega) (by omega) N (by omega)
      have b := ih j (by omega) (by omega) (N + 1) (by omega)
      have c : flow f ((step f)^[N] z) j = flow f ((step f)^[N] z') j := by
        unfold flow
        split_ifs
        · rw [ih (j - 1) (by omega) (by omega) N (by omega), a]
        · rfl
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at b
      simp only [step, a, c, sub_right_inj] at b
      simp only [flow, dif_pos (show 0 < j + 1 ∧ j + 1 < n + 2 by omega)] at b
      simpa [a] using hf _ b
  ext i
  exact key i i.2 0 i.2

theorem step_const (hf : ∀ j, f j 0 = 0) (c : K) : step (n := n) f (fun _ => c) = fun _ => c := by
  ext i; simp [step, flow, hf]

end Cascade.Sufficiency.Descent.StoreChains
