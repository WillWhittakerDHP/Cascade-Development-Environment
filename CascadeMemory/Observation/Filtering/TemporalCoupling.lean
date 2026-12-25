import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Constraints across times

A law that equates consecutive values, when there are at least two, and a positive budget summed over all times each
keep the times from splitting into two nonempty blocks that vary independently (`constant_not_split`,
`budget_not_split`; for the budget even when the words agree at all but two times).  Under constraints on adjacent
times two words that agree at one time can be spliced there (`splice_mem`); under a positive summed budget words that
agree at a time between two others need not splice there (`budget_not_splice`).  With the budget `b i` left before time
`i` made part of the state, the constraints are adjacent again (`budget_iff_adjacent`).  Two pasts within the budget
have the same continuations, while any time is left, exactly when they have spent the same amount
(`same_continuations_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Filtering.TemporalCoupling

/-- The words whose adjacent values satisfy the constraints `c i`. -/
def adjacent {α : Type} {n : ℕ} (c : ℕ → α → α → Prop) : Set (Fin n → α) :=
  {u | ∀ i j : Fin n, (j : ℕ) = i + 1 → c i (u i) (u j)}

/-- The words of expenditures within the budget `B`. -/
def budget (n B : ℕ) : Set (Fin n → ℕ) := {u | ∑ i, u i ≤ B}

variable {n : ℕ} {I : Finset (Fin n)} {i j : Fin n}

theorem constant_not_split {α : Type} [Nontrivial α] (hi : i ∈ I) (hj : j ∉ I) :
    ∃ u ∈ adjacent (n := n) fun _ => (Eq : α → α → Prop), ∃ v ∈ adjacent fun _ => (Eq : α → α → Prop),
      I.piecewise u v ∉ adjacent fun _ => (Eq : α → α → Prop) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨fun _ => a, fun _ _ _ => rfl, fun _ => b, fun _ _ _ => rfl, fun h => hab ?_⟩
  have key : ∀ k (hk : k < n), I.piecewise (fun _ => a) (fun _ => b) ⟨k, hk⟩ =
      I.piecewise (fun _ => a) (fun _ => b) ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun hk => (h ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl).symm.trans (ih _)
  have := (key i i.2).trans (key j j.2).symm
  simpa [hi, hj] using this

theorem budget_not_split {B : ℕ} (hB : 0 < B) (hi : i ∈ I) (hj : j ∉ I) :
    ∃ u ∈ budget n B, ∃ v ∈ budget n B, (∀ k, k ≠ i → k ≠ j → u k = v k) ∧ I.piecewise u v ∉ budget n B := by
  refine ⟨Pi.single i B, by simp [budget], Pi.single j B, by simp [budget],
    fun k h h' => by simp [h, h'], fun h => ?_⟩
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  have := (Finset.sum_le_univ_sum_of_nonneg (s := {i, j}) fun _ => Nat.zero_le _).trans h
  rw [Finset.sum_pair hij] at this
  simp [hi, hj] at this
  omega

theorem splice_mem {α : Type} {c : ℕ → α → α → Prop} {u v : Fin n → α} (hu : u ∈ adjacent c) (hv : v ∈ adjacent c)
    (h : u i = v i) : (Finset.Iic i).piecewise u v ∈ adjacent c := by
  intro k l hkl
  simp only [Finset.piecewise, Finset.mem_Iic, Fin.le_def]
  split_ifs with h1 h2 h2
  · exact hu k l hkl
  · obtain rfl : k = i := Fin.ext (by omega)
    exact h ▸ hv k l hkl
  · omega
  · exact hv k l hkl

theorem budget_not_splice {B : ℕ} (hB : 0 < B) {k : Fin n} (hi : i < k) (hj : k < j) :
    ∃ u ∈ budget n B, ∃ v ∈ budget n B, u k = v k ∧ (Finset.Iic k).piecewise u v ∉ budget n B :=
  let ⟨u, hu, v, hv, h, h'⟩ := budget_not_split hB (Finset.mem_Iic.2 hi.le) (by simpa using hj)
  ⟨u, hu, v, hv, h k hi.ne' hj.ne, h'⟩

theorem budget_iff_adjacent {B : ℕ} {u : Fin n → ℕ} :
    u ∈ budget n B ↔ ∃ b : Fin (n + 1) → ℕ, b 0 = B ∧ ∀ i : Fin n, u i + b i.succ = b i.castSucc := by
  induction n generalizing B with
  | zero => exact ⟨fun _ => ⟨fun _ => B, rfl, fun i => i.elim0⟩, fun _ => by simp [budget]⟩
  | succ n ih =>
    constructor
    · intro h
      rw [budget, Set.mem_ofPred_eq, Fin.sum_univ_succ] at h
      obtain ⟨b, h0, hb⟩ := (ih (B := B - u 0) (u := fun i => u i.succ)).1
        (by simp only [budget, Set.mem_ofPred_eq]; omega)
      refine ⟨Fin.cons B b, rfl, Fin.cases ?_ fun i => ?_⟩
      · simp only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, h0]; omega
      · simpa [Fin.castSucc_succ] using hb i
    · rintro ⟨b, rfl, hb⟩
      have := (ih (B := b 1) (u := fun i => u i.succ)).2 ⟨fun i => b i.succ, rfl, fun i => hb i.succ⟩
      have h0 := hb 0
      simp only [budget, Set.mem_ofPred_eq, Fin.sum_univ_succ, Fin.castSucc_zero, Fin.succ_zero_eq_one] at this h0 ⊢
      omega

theorem same_continuations_iff {κ l : Type} [Fintype κ] [Fintype l] [Nonempty l] {B : ℕ} {p p' : κ → ℕ}
    (hp : ∑ i, p i ≤ B) (hp' : ∑ i, p' i ≤ B) :
    (∀ v : l → ℕ, ∑ i, p i + ∑ i, v i ≤ B ↔ ∑ i, p' i + ∑ i, v i ≤ B) ↔ ∑ i, p i = ∑ i, p' i := by
  classical
  refine ⟨fun h => ?_, fun h v => by rw [h]⟩
  let t := Classical.arbitrary l
  have h1 := h (Pi.single t (B - ∑ i, p i))
  have h2 := h (Pi.single t (B - ∑ i, p' i))
  simp only [Finset.sum_pi_single', Finset.mem_univ, if_true] at h1 h2
  omega

end Cascade.Observation.Filtering.TemporalCoupling
