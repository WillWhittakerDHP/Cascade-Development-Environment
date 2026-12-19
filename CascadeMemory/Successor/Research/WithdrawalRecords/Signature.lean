import Mathlib

/-!
# One withdrawal by name over `n` bits (B051, Setting C)

Formulation: a *partial input* is `Fin n → Option Bool`, where `none` means the
coordinate is absent (withdrawn). A full input `x : Fin n → Bool` is `some ∘ x`.
Withdrawing coordinate `i` sets it to `none`. The functions `f` are defined on partial
inputs; absent coordinates simply do not count. The signature of `x` under `f` is
`(f x, i ↦ f (x with i withdrawn))`.
-/

namespace WithdrawalRecords.Signature

open Finset

variable {n : ℕ}

abbrev Partial (n : ℕ) := Fin n → Option Bool

def full (x : Fin n → Bool) : Partial n := fun i => some (x i)

def remove (p : Partial n) (i : Fin n) : Partial n := Function.update p i none

def sig {α : Type*} (f : Partial n → α) (x : Fin n → Bool) : α × (Fin n → α) :=
  (f (full x), fun i => f (remove (full x) i))

/-- Number of present `true` coordinates. -/
def countT (p : Partial n) : ℕ := (univ.filter (fun i => p i = some true)).card

/-- Parity of the present `true` coordinates. -/
def parity (p : Partial n) : Bool := decide (countT p % 2 = 1)

/-- Some present coordinate is `true`. -/
def anyT (p : Partial n) : Bool := decide (∃ i, p i = some true)

/-! ## count -/

lemma remove_self (p : Partial n) (i : Fin n) : remove p i i = none := by
  simp [remove]

lemma remove_ne (p : Partial n) {i k : Fin n} (hk : k ≠ i) : remove p i k = p k := by
  simp [remove, hk]

lemma filter_remove (x : Fin n → Bool) (i : Fin n) :
    univ.filter (fun k => remove (full x) i k = some true)
      = (univ.filter (fun k => full x k = some true)).erase i := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
  by_cases hk : k = i
  · subst hk; rw [remove_self]; simp
  · rw [remove_ne _ hk]; simp [hk]

lemma countT_remove (x : Fin n → Bool) (i : Fin n) :
    countT (remove (full x) i) + (if x i then 1 else 0) = countT (full x) := by
  rw [countT, countT, filter_remove]
  cases hx : x i
  · rw [Finset.erase_eq_self.2 (by simp [full, hx])]; simp
  · have hmem : i ∈ univ.filter (fun k => full x k = some true) := by simp [full, hx]
    rw [Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.2 ⟨i, hmem⟩
    simp only [↓reduceIte]
    omega

/-- C: the count signature is injective. -/
theorem sig_countT_injective : Function.Injective (sig (countT (n := n))) := by
  intro x y h
  simp only [sig, Prod.mk.injEq] at h
  funext i
  have hx := countT_remove x i
  have hy := countT_remove y i
  rw [h.1, congrFun h.2 i] at hx
  cases hxi : x i <;> cases hyi : y i
  all_goals first | rfl | (simp only [hxi, hyi] at hx hy; simp at hx hy; omega)

theorem card_classes_countT :
    (univ.image (sig (countT (n := n)))).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ sig_countT_injective]
  simp

/-! ## parity -/

lemma parity_remove (x : Fin n → Bool) (i : Fin n) :
    parity (full x) = (parity (remove (full x) i) ^^ x i) := by
  have h := countT_remove x i
  unfold parity
  generalize countT (remove (full x) i) = a at h
  generalize countT (full x) = b at h
  cases hx : x i <;> simp only [hx] at h <;> simp at h
  · subst h; simp
  · by_cases ha : a % 2 = 1
    · have : ¬ b % 2 = 1 := by omega
      simp [ha, this]
    · have : b % 2 = 1 := by omega
      simp [ha, this]

/-- C: the parity signature is injective. -/
theorem sig_parity_injective : Function.Injective (sig (parity (n := n))) := by
  intro x y h
  simp only [sig, Prod.mk.injEq] at h
  funext i
  have hx := parity_remove x i
  have hy := parity_remove y i
  rw [h.1, congrFun h.2 i, hy] at hx
  cases hxi : x i <;> cases hyi : y i <;> simp_all

theorem card_classes_parity :
    (univ.image (sig (parity (n := n)))).card = 2 ^ n := by
  rw [Finset.card_image_of_injective _ sig_parity_injective]
  simp

/-! ## any -/

lemma anyT_full (x : Fin n → Bool) : anyT (full x) = decide (∃ i, x i = true) := by
  simp [anyT, full]

lemma anyT_remove (x : Fin n → Bool) (j : Fin n) :
    anyT (remove (full x) j) = decide (∃ k, k ≠ j ∧ x k = true) := by
  unfold anyT
  congr 1
  apply propext
  constructor
  · rintro ⟨k, hk⟩
    by_cases hkj : k = j
    · subst hkj; simp [remove] at hk
    · refine ⟨k, hkj, ?_⟩
      simpa [remove, full, hkj] using hk
  · rintro ⟨k, hkj, hk⟩
    exact ⟨k, by simp [remove, full, hkj, Function.update_apply, hk]⟩

/-- The class codes: `none` = at least two trues; `some none` = no true;
`some (some i)` = exactly one true, at `i`. -/
def enc : Option (Option (Fin n)) → Bool × (Fin n → Bool)
  | none => (true, fun _ => true)
  | some none => (false, fun _ => false)
  | some (some i) => (true, fun j => decide (j ≠ i))

def TwoTrue (x : Fin n → Bool) : Prop := ∃ i j, i ≠ j ∧ x i = true ∧ x j = true

lemma sig_any_zero {x : Fin n → Bool} (h : ∀ k, x k = false) : sig anyT x = enc (some none) := by
  simp only [sig, enc, anyT_full, anyT_remove, Prod.mk.injEq]
  refine ⟨by simp [h], funext fun j => by simp [h]⟩

lemma sig_any_single {x : Fin n → Bool} {i : Fin n} (h : ∀ k, x k = true ↔ k = i) :
    sig anyT x = enc (some (some i)) := by
  simp only [sig, enc, anyT_full, anyT_remove, Prod.mk.injEq]
  refine ⟨by simp [h], funext fun j => ?_⟩
  simp only [h]
  simp [eq_comm]

lemma sig_any_two {x : Fin n → Bool} (h : TwoTrue x) : sig anyT x = enc none := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  simp only [sig, enc, anyT_full, anyT_remove, Prod.mk.injEq]
  refine ⟨by simp; exact ⟨i, hi⟩, funext fun k => ?_⟩
  simp only [decide_eq_true_eq]
  by_cases hki : k = i
  · subst hki; exact ⟨j, Ne.symm hij, hj⟩
  · exact ⟨i, Ne.symm hki, hi⟩

/-- Every input is in exactly one of the three kinds (combinatorial trichotomy). -/
lemma trichotomy (x : Fin n → Bool) :
    (∀ k, x k = false) ∨ (∃ i, ∀ k, x k = true ↔ k = i) ∨ TwoTrue x := by
  by_cases h0 : ∃ i, x i = true
  · obtain ⟨i, hi⟩ := h0
    by_cases h2 : ∃ j, j ≠ i ∧ x j = true
    · obtain ⟨j, hji, hj⟩ := h2
      exact Or.inr (Or.inr ⟨i, j, Ne.symm hji, hi, hj⟩)
    · push_neg at h2
      refine Or.inr (Or.inl ⟨i, fun k => ⟨fun hk => ?_, fun hk => hk ▸ hi⟩⟩)
      by_contra hne; exact absurd hk (by simpa using h2 k hne)
  · push_neg at h0
    exact Or.inl (fun k => by simpa using h0 k)

lemma enc_injective : Function.Injective (enc (n := n)) := by
  intro a b h
  rcases a with _ | _ | i <;> rcases b with _ | _ | k <;>
    simp only [enc, Prod.mk.injEq, true_and, false_and, reduceCtorEq] at h
  all_goals first
    | rfl
    | (have := congrFun h k; simp at this)
    | (have := congrFun h i; simp at this)
  have h1 := congrFun h i
  simp at h1
  rw [h1]

/-- C (any), explicit characterization of signature equivalence: same signature iff
equal inputs or both have at least two trues. -/
theorem sig_any_eq_iff (x y : Fin n → Bool) :
    sig anyT x = sig anyT y ↔ x = y ∨ (TwoTrue x ∧ TwoTrue y) := by
  constructor
  · intro h
    rcases trichotomy x with hx | ⟨i, hx⟩ | hx <;>
    rcases trichotomy y with hy | ⟨k, hy⟩ | hy
    all_goals
      first
      | (rw [sig_any_zero hx] at h)
      | (rw [sig_any_single hx] at h)
      | (rw [sig_any_two hx] at h)
    all_goals
      first
      | (rw [sig_any_zero hy] at h)
      | (rw [sig_any_single hy] at h)
      | (rw [sig_any_two hy] at h)
    all_goals have h' := enc_injective h
    all_goals simp only [Option.some.injEq, reduceCtorEq] at h'
    · left; funext k; rw [hx, hy]
    · subst h'; left; funext j
      rw [Bool.eq_iff_iff, hx j, hy j]
    · exact Or.inr ⟨hx, hy⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [sig_any_two hx, sig_any_two hy]

/-- C (any): for `n ≥ 2` there are exactly `n + 2` signature classes. -/
theorem card_classes_anyT (hn : 2 ≤ n) :
    (univ.image (sig (anyT (n := n)))).card = n + 2 := by
  have himg : univ.image (sig (anyT (n := n))) = univ.image enc := by
    ext s
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      rcases trichotomy x with hx | ⟨i, hx⟩ | hx
      · exact ⟨_, (sig_any_zero hx).symm⟩
      · exact ⟨_, (sig_any_single hx).symm⟩
      · exact ⟨_, (sig_any_two hx).symm⟩
    · rintro ⟨c, rfl⟩
      rcases c with _ | _ | i
      · refine ⟨fun _ => true, sig_any_two ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, rfl, rfl⟩⟩
        simp [Fin.ext_iff]
      · exact ⟨fun _ => false, sig_any_zero (fun _ => rfl)⟩
      · exact ⟨fun k => decide (k = i), sig_any_single (fun k => by simp)⟩
  rw [himg, Finset.card_image_of_injective _ enc_injective]
  simp

/-- Boundary: for `n = 1` the "at least two trues" class is empty, so `anyT` has 2 classes,
not `n + 2 = 3`; the hypothesis `2 ≤ n` of `card_classes_anyT` is needed. -/
theorem card_classes_anyT_one : (univ.image (sig (anyT (n := 1)))).card = 2 := by
  have himg : univ.image (sig (anyT (n := 1))) = {enc (some none), enc (some (some 0))} := by
    ext s
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      rcases trichotomy x with hx | ⟨i, hx⟩ | ⟨i, j, hij, -, -⟩
      · exact Or.inl (sig_any_zero hx)
      · have : i = 0 := Subsingleton.elim _ _
        subst this; exact Or.inr (sig_any_single hx)
      · exact absurd (Subsingleton.elim i j) hij
    · rintro (rfl | rfl)
      · exact ⟨fun _ => false, sig_any_zero (fun _ => rfl)⟩
      · exact ⟨fun _ => true, sig_any_single (fun k => by simp [Subsingleton.elim k 0])⟩
  rw [himg, Finset.card_pair]
  intro h
  exact absurd (enc_injective h) (by simp)

end WithdrawalRecords.Signature
