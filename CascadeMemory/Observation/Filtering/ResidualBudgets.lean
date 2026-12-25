import CascadeMemory.Observation.Filtering.SetMembership
import CascadeMemory.Observation.Retention.InformationStates
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# When possible values carry an unspent budget

Under a summed budget the later possibilities depend on the budget each value has left.  For the unit budget on
positions, with exact readings, two families allow the same later readings iff they have the same greatest residual at
each possible next position (`fut_iff_reserve_post`).  The greatest residual at each present position suffices
(`reserve_post_mono`) and is not determined by the later readings (`present_reserve_not_recoverable`).

For an unchanging value read at a cost, let a reading at `x` be able to cost any nonnegative amount.  On a
collection of residual functions the set of possible values updates exactly iff it determines the residual at each of
its points (`exists_update_iff_residual_determined`).  With squared errors and a summed budget, the set and the number
of readings, at least one, determine the set after the next reading (`possible_update_of_length`).  One possible value
can have different continuations (`same_value_different_next`), and the set without the number of readings does not
determine the residual (`date_needed`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Filtering

open Cascade.Family
open _root_.Organization.Incidence (exImg)
open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut)

/-! ## The unit budget on positions -/

/-- The positions of `Γ` with every amount up to a residual held there: the greatest residual at each position, or no
bound where there is no greatest. -/
def reserve (Γ : Set (ℤ × ℕ)) : Set (ℤ × ℕ) := {p | ∃ c, p.2 ≤ c ∧ (p.1, c) ∈ Γ}

/-- The family after a step and the exact reading `y`. -/
def readStep (Γ : Set (ℤ × ℕ)) (y : ℤ) : Set (ℤ × ℕ) := Retention.condUpdate Rb Ob y Γ

theorem reserve_post_mono {Γ Γ' : Set (ℤ × ℕ)} (h : reserve Γ ⊆ reserve Γ') :
    reserve (exImg Rb Γ) ⊆ reserve (exImg Rb Γ') := by
  rintro ⟨x, n⟩ ⟨c, hn, ⟨z, b⟩, hm, hr⟩
  obtain ⟨b', hb, hm'⟩ := h (show (z, b) ∈ reserve Γ from ⟨b, le_rfl, hm⟩)
  simp only [Rb] at hn hr hb
  rcases hr with ⟨rfl, rfl⟩ | ⟨h1, hx, rfl⟩
  · exact ⟨b', by simp only; omega, _, hm', .inl ⟨rfl, rfl⟩⟩
  · exact ⟨b' - 1, by simp only; omega, _, hm', .inr ⟨by simp only; omega, hx, rfl⟩⟩

theorem reserve_readStep (Γ : Set (ℤ × ℕ)) (y : ℤ) :
    reserve (readStep Γ y) = {p ∈ reserve (exImg Rb Γ) | p.1 = y} := by
  ext ⟨x, n⟩
  exact ⟨fun ⟨c, h, hm, hy⟩ => ⟨⟨c, h, hm⟩, hy⟩, fun ⟨⟨c, h, hm⟩, hy⟩ => ⟨c, h, hm, hy⟩⟩

theorem nonempty_iff_reserve_post {Γ : Set (ℤ × ℕ)} : Γ.Nonempty ↔ (reserve (exImg Rb Γ)).Nonempty :=
  ⟨fun ⟨m, hm⟩ => ⟨m, m.2, le_rfl, m, hm, .inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, _, m, hm, _⟩ => ⟨m, hm⟩⟩

theorem exists_word_iff_residual (n : ℕ) (x : ℤ) : ∃ w : List ℤ, ∀ Γ : Set (ℤ × ℕ), (∀ p ∈ Γ, p.1 = x) →
    ((runOps readStep Γ w).Nonempty ↔ ∃ p ∈ Γ, n ≤ p.2) := by
  induction n generalizing x with
  | zero => exact ⟨[], fun Γ _ => by simp [runOps, Set.Nonempty]⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih (x + 1)
    refine ⟨(x + 1) :: w, fun Γ hΓ => (hw (readStep Γ (x + 1)) fun p hp => hp.2).trans ⟨?_, ?_⟩⟩
    · rintro ⟨p, ⟨⟨m, hm, hr⟩, ho⟩, hn⟩
      have := hΓ m hm
      simp only [Rb, Ob] at hr ho
      exact ⟨m, hm, by omega⟩
    · rintro ⟨m, hm, hn⟩
      have := hΓ m hm
      exact ⟨(x + 1, m.2 - 1), ⟨⟨m, hm, .inr ⟨by omega, .inl (by simp [this]), rfl⟩⟩, rfl⟩, by simp only; omega⟩

theorem fut_iff_reserve_post {Γ Γ' : Set (ℤ × ℕ)} :
    Fut readStep Set.Nonempty Set.univ Γ Γ' ↔ reserve (exImg Rb Γ) = reserve (exImg Rb Γ') := by
  constructor
  · have key : ∀ Γ Γ', Fut readStep Set.Nonempty Set.univ Γ Γ' →
        reserve (exImg Rb Γ) ⊆ reserve (exImg Rb Γ') := by
      rintro Γ Γ' h ⟨x, n⟩ ⟨c, hn, hm⟩
      obtain ⟨w, hw⟩ := exists_word_iff_residual n x
      obtain ⟨⟨z, c'⟩, ⟨hm', hz⟩, hn'⟩ := (hw (readStep Γ' x) fun p hp => hp.2).1
        ((h (x :: w) (by simp)).mp ((hw (readStep Γ x) fun p hp => hp.2).2 ⟨(x, c), ⟨hm, rfl⟩, hn⟩))
      obtain rfl : z = x := hz
      exact ⟨c', hn', hm'⟩
    exact fun h => (key _ _ h).antisymm (key _ _ fun w hw => (h w hw).symm)
  · refine le_fut (fun Γ Γ' => reserve (exImg Rb Γ) = reserve (exImg Rb Γ'))
      (fun Γ Γ' h => propext (by rw [nonempty_iff_reserve_post, h, ← nonempty_iff_reserve_post]))
      fun Γ Γ' y _ h => ?_
    have e : reserve (readStep Γ y) = reserve (readStep Γ' y) := by rw [reserve_readStep, reserve_readStep, h]
    exact (reserve_post_mono e.subset).antisymm (reserve_post_mono e.superset)

theorem present_reserve_not_recoverable :
    let Γ (b : ℕ) : Set (ℤ × ℕ) := {(0, 2), (1, b), (2, 2)}
    Fut readStep Set.Nonempty Set.univ (Γ 0) (Γ 1) ∧ Prod.fst '' Γ 0 = Prod.fst '' Γ 1 ∧
      reserve (Γ 0) ≠ reserve (Γ 1) := by
  refine ⟨fut_iff_reserve_post.2 ?_, by simp [Set.image_insert_eq], fun h => ?_⟩
  · ext ⟨x, n⟩
    simp only [reserve, exImg, Rb, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left]
    constructor <;> rintro ⟨c, hn, h⟩
    · by_cases hx : x = 1
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨c, hn, by omega⟩
    · by_cases hx : x = 1
      · exact ⟨1, by omega, by omega⟩
      · by_cases h0 : x = 0 ∨ x = 2
        · exact ⟨2, by omega, by omega⟩
        · exact ⟨c, hn, by omega⟩
  · obtain ⟨c, hn, hc⟩ := h.symm.subset (show ((1 : ℤ), 1) ∈ reserve _ from ⟨1, le_rfl, by simp⟩)
    simp at hn hc
    omega

/-! ## A constant value read at a cost -/

theorem exists_update_iff_residual_determined {X Y : Type} {d : X → Y → ℝ} (h0 : ∀ x y, 0 ≤ d x y)
    (hd : ∀ x c, 0 ≤ c → ∃ y, d x y = c) (𝓡 : Set (X → ℝ)) :
    (∃ Ψ : Set X → Y → Set X, ∀ r ∈ 𝓡, ∀ y, Ψ {x | 0 ≤ r x} y = {x | 0 ≤ r x - d x y}) ↔
      ∀ r ∈ 𝓡, ∀ r' ∈ 𝓡, {x | 0 ≤ r x} = {x | 0 ≤ r' x} → Set.EqOn r r' {x | 0 ≤ r x} := by
  constructor
  · rintro ⟨Ψ, h⟩ r hr r' hr' e x hx
    have key : ∀ y, 0 ≤ r x - d x y ↔ 0 ≤ r' x - d x y := fun y =>
      Set.ext_iff.1 ((h r hr y).symm.trans ((congrArg (Ψ · y) e).trans (h r' hr' y))) x
    obtain ⟨y, hy⟩ := hd x _ hx
    obtain ⟨y', hy'⟩ := hd x _ (e.subset hx)
    have h1 := (key y).1 (by rw [hy, sub_self])
    have h2 := (key y').2 (by rw [hy', sub_self])
    linarith
  · refine fun h => ⟨fun S y => {x | ∃ r ∈ 𝓡, {x | 0 ≤ r x} = S ∧ 0 ≤ r x - d x y}, fun r hr y => Set.ext fun x => ?_⟩
    refine ⟨fun ⟨r', hr', e, hx⟩ => ?_, fun hx => ⟨r, hr, rfl, hx⟩⟩
    have hx' : x ∈ {x | 0 ≤ r' x} := by have := h0 x y; simp only [Set.mem_ofPred_eq] at hx ⊢; linarith
    simpa only [Set.mem_ofPred_eq, h r' hr' r hr e hx'] using hx

/-- What is left at `x` of a unit budget for the summed squared errors of the readings `ys`, latest first. -/
def quadResidual (ys : List ℝ) (x : ℝ) : ℝ := 1 - (ys.map fun y => (y - x) ^ 2).sum

/-- The constant values within the budget after the readings `ys`. -/
def possibleAfter (ys : List ℝ) : Set ℝ := {x | 0 ≤ quadResidual ys x}

theorem quadResidual_cons (y : ℝ) (ys : List ℝ) (x : ℝ) :
    quadResidual (y :: ys) x = quadResidual ys x - (y - x) ^ 2 := by simp [quadResidual]; ring

theorem quadResidual_eq (ys : List ℝ) (x : ℝ) :
    quadResidual ys x = 1 - (ys.length * x ^ 2 - 2 * ys.sum * x + (ys.map (· ^ 2)).sum) := by
  induction ys with
  | nil => simp [quadResidual]
  | cons y ys ih => rw [quadResidual_cons, ih]; push_cast [List.length_cons, List.sum_cons, List.map_cons]; ring

theorem quadResidual_eq_of_possible {ys ys' : List ℝ} (hne : ys ≠ []) (hl : ys.length = ys'.length)
    (h : possibleAfter ys = possibleAfter ys') (hp : (possibleAfter ys).Nonempty) :
    quadResidual ys = quadResidual ys' := by
  have hn : (0 : ℝ) < ys.length := by exact_mod_cast List.length_pos_iff.2 hne
  have key : ∀ zs : List ℝ, zs.length = ys.length → ∀ x, quadResidual zs x = 1 - ((x - zs.sum / ys.length) ^ 2 /
      (ys.length : ℝ)⁻¹ + ((zs.map (· ^ 2)).sum - zs.sum ^ 2 / ys.length)) := by
    intro zs hz x; rw [quadResidual_eq, hz]; field_simp; ring
  have hset : ∀ zs : List ℝ, zs.length = ys.length → possibleAfter zs = {x | (x - zs.sum / ys.length) ^ 2 /
      (ys.length : ℝ)⁻¹ + ((zs.map (· ^ 2)).sum - zs.sum ^ 2 / ys.length) ≤ 1} := by
    intro zs hz; ext x; simp only [possibleAfter, Set.mem_ofPred_eq, key zs hz, sub_nonneg]
  have hd : ∀ zs : List ℝ, zs.length = ys.length → (possibleAfter zs).Nonempty →
      (zs.map (· ^ 2)).sum - zs.sum ^ 2 / ys.length ≤ 1 := by
    rintro zs hz ⟨x, hx⟩
    rw [hset zs hz, Set.mem_ofPred_eq] at hx
    have : 0 ≤ (x - zs.sum / ys.length) ^ 2 / (ys.length : ℝ)⁻¹ := by positivity
    linarith
  obtain ⟨e1, e2⟩ := Retention.ellipsoid_determines (Q := fun x : ℝ => x ^ 2 / (ys.length : ℝ)⁻¹)
    (fun _ _ => by positivity) (fun s x => by simp only [smul_eq_mul]; ring) (hd ys rfl hp) (hd ys' hl.symm (h ▸ hp))
    ((hset ys rfl).symm.trans (h.trans (hset ys' hl.symm)))
  replace e2 := e2 ⟨1, one_ne_zero⟩
  funext x; rw [key ys rfl, key ys' hl.symm, e1, e2]

theorem possible_update_of_length : ∃ Ψ : ℕ → Set ℝ → ℝ → Set ℝ, ∀ ys ≠ [], ∀ y,
    Ψ ys.length (possibleAfter ys) y = possibleAfter (y :: ys) := by
  have h := fun n : ℕ => (exists_update_iff_residual_determined (d := fun x y : ℝ => (y - x) ^ 2)
    (fun _ _ => sq_nonneg _) (fun x c hc => ⟨x + √c, by simp [Real.sq_sqrt hc]⟩)
    {r | ∃ ys ≠ [], ys.length = n ∧ quadResidual ys = r}).2 (by
      rintro _ ⟨ys, hne, hl, rfl⟩ _ ⟨ys', -, hl', rfl⟩ e x hx
      exact congrFun (quadResidual_eq_of_possible hne (hl.trans hl'.symm) e ⟨x, hx⟩) x)
  choose Ψ hΨ using h
  refine ⟨Ψ, fun ys hne y => ?_⟩
  simp only [possibleAfter, quadResidual_cons]
  exact hΨ _ _ ⟨ys, hne, rfl, rfl⟩ y

theorem same_value_different_next :
    {z | (0 : ℝ) ∈ possibleAfter [z, 0]} = Set.Icc (-1) 1 ∧ {z | (0 : ℝ) ∈ possibleAfter [z, 1]} = {0} := by
  constructor <;> ext z
  · simp [possibleAfter, quadResidual, abs_le]
  · simp [possibleAfter, quadResidual, sq_nonpos_iff]

theorem date_needed :
    possibleAfter [0, 0, 0, 0] = possibleAfter [1 / 2, -1 / 2] ∧
      quadResidual [0, 0, 0, 0] 0 = 1 ∧ quadResidual [1 / 2, -1 / 2] 0 = 1 / 2 := by
  refine ⟨?_, by norm_num [quadResidual], by norm_num [quadResidual]⟩
  ext x
  simp only [possibleAfter, quadResidual, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Set.mem_ofPred_eq]
  constructor <;> intro h <;> nlinarith

end Cascade.Observation.Filtering
