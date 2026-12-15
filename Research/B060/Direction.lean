import Research.B060.Withdrawal

/-!
# B060, items 5 and 6: messages that answer every single withdrawal

Item 5. Binary chain of `n` links, values `Bool` at every layer, `lo = false`, `ro = true`.
Link `i`: both equal pairs possible, plus one change: up (`false → true`) if `d i = true`,
down (`true → false`) otherwise. Report `i` blocks the change of link `i`; equal pairs are free.

Item 6. One-way message count at a cut over boundary `Fin k`.
-/

namespace Research.B060.Direction

open Finset Research.B060

variable {n : ℕ}

/-- The binary chain with direction vector `d`. -/
abbrev chain (n : ℕ) (d : Fin n → Bool) : Layered n (Fin n) where
  V := fun _ => Bool
  poss := fun i x y =>
    x = y ∨ (d i = true ∧ x = false ∧ y = true) ∨ (d i = false ∧ x = true ∧ y = false)
  B := fun i x y => if x = y then ∅ else {i}
  lo := false
  ro := true

/-- (a) Under `W = ∅` a transition is available iff it keeps the value, for every `d`. -/
theorem table_empty (d : Fin n → Bool) (i : Fin n) (x y : Bool) :
    ((chain n d).poss i x y ∧ (chain n d).B i x y ⊆ ∅) ↔ x = y := by
  cases x <;> cases y <;> simp

/-- (a) The effective tables under `∅` do not depend on `d`. -/
theorem tables_empty_indep (d d' : Fin n → Bool) (i : Fin n) (x y : Bool) :
    ((chain n d).poss i x y ∧ (chain n d).B i x y ⊆ ∅) ↔
      ((chain n d').poss i x y ∧ (chain n d').B i x y ⊆ ∅) := by
  rw [table_empty, table_empty]

/-- (b) `Avail_d(W) ↔ ∃ i ∈ W, d i = true`. -/
theorem avail_iff (d : Fin n → Bool) (W : Finset (Fin n)) :
    (chain n d).Avail W ↔ ∃ i ∈ W, d i = true := by
  constructor
  · rintro ⟨Q, hQ, h0, hn⟩
    by_contra hne
    have hne' : ∀ i ∈ W, d i = true → False := fun i hi hd => hne ⟨i, hi, hd⟩
    have hall : ∀ l, Q l = false := by
      intro l
      induction l using Fin.induction with
      | zero => exact h0
      | succ m ih =>
        obtain ⟨hp, hb⟩ := hQ m
        rw [ih] at hp hb
        cases hq : Q m.succ
        · rfl
        · rw [hq] at hp hb
          simp at hp hb
          exact absurd hp (hne' m hb)
    have := hall (Fin.last n)
    rw [hn] at this
    simp at this
  · rintro ⟨i, hi, hd⟩
    refine ⟨fun l => decide ((i : ℕ) < l), fun m => ?_, by simp, by simp⟩
    rcases lt_trichotomy (m : ℕ) i with h | h | h
    · have h1 : ¬ (i : ℕ) < m := by omega
      have h2 : ¬ (i : ℕ) < m + 1 := by omega
      simp [h1, h2]
    · have : m = i := Fin.ext h
      subst this
      simp [hd, hi]
    · have h1 : (i : ℕ) < m := h
      have h2 : (i : ℕ) < m + 1 := by omega
      simp [h1, h2]

/-- (b) A single withdrawal `{r_i}` opens the chain iff link `i` points up. -/
theorem avail_single (d : Fin n → Bool) (i : Fin n) : (chain n d).Avail {i} ↔ d i = true := by
  rw [avail_iff]; simp

/-- (c) Any message from which a recipient answers every single withdrawal is injective. -/
theorem msg_injective {α : Type*} (msg : (Fin n → Bool) → α) (answer : α → Fin n → Bool)
    (h : ∀ d i, answer (msg d) i = true ↔ (chain n d).Avail {i}) : Function.Injective msg := by
  intro d d' hm
  funext i
  have h1 := h d i
  have h2 := h d' i
  rw [hm, avail_single] at h1
  rw [avail_single] at h2
  exact Bool.eq_iff_iff.2 (h1.symm.trans h2)

/-- (c) Hence the message space has at least `2 ^ n` elements. -/
theorem card_ge {α : Type*} [Fintype α] (msg : (Fin n → Bool) → α) (answer : α → Fin n → Bool)
    (h : ∀ d i, answer (msg d) i = true ↔ (chain n d).Avail {i}) : 2 ^ n ≤ Fintype.card α := by
  have := Fintype.card_le_of_injective msg (msg_injective msg answer h)
  simpa using this

/-! ## Item 6: one-way message count at a cut -/

namespace Cut

variable {k : ℕ}

/-- Left relation: reading `false` (closed) relates to every boundary value; reading `true`
(open) relates to the values in `A`. -/
def left (A : Finset (Fin k)) (r : Bool) (s : Fin k) : Prop := r = false ∨ s ∈ A

/-- Partner that opens only at `t`: its open reading relates only to boundary value `t`. -/
def partner (t : Fin k) (s : Fin k) (r' : Bool) : Prop := r' = false ∨ s = t

/-- The composite is open (both sides open) through some boundary value. -/
def opens (A : Finset (Fin k)) (t : Fin k) : Prop := ∃ s, left A true s ∧ partner t s true

theorem opens_iff (A : Finset (Fin k)) (t : Fin k) : opens A t ↔ t ∈ A := by
  simp [opens, left, partner]

/-- The partner answers determine `A`. -/
theorem answers_determine {A A' : Finset (Fin k)} (h : ∀ t, opens A t ↔ opens A' t) : A = A' := by
  ext t; rw [← opens_iff, ← opens_iff]; exact h t

theorem card_nonempty : (univ.filter (fun A : Finset (Fin k) => A.Nonempty)).card = 2 ^ k - 1 := by
  have : univ.filter (fun A : Finset (Fin k) => A.Nonempty) = univ.erase ∅ := by
    ext A; simp [nonempty_iff_ne_empty]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin]

/-- Any one-way message (over the nonempty open rows `A`) from which every partner's answer
can be read off takes at least `2 ^ k - 1` values. -/
theorem card_ge {α : Type*} [Fintype α] (msg : Finset (Fin k) → α) (answer : α → Fin k → Prop)
    (h : ∀ A : Finset (Fin k), A.Nonempty → ∀ t, answer (msg A) t ↔ opens A t) :
    2 ^ k - 1 ≤ Fintype.card α := by
  rw [← card_nonempty, ← card_univ]
  refine card_le_card_of_injOn msg (fun _ _ => mem_univ _) ?_
  intro A hA A' hA' hm
  have hA : A.Nonempty := (mem_filter.1 hA).2
  have hA' : A'.Nonempty := (mem_filter.1 hA').2
  refine answers_determine fun t => ?_
  rw [← h A hA t, ← h A' hA' t, hm]

theorem clog_eq (hk : 2 ≤ k) : Nat.clog 2 (2 ^ k - 1) = k := by
  have hpos : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk' : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.sub_le _ _)
  · have : 2 ^ (k - 1) < 2 ^ k - 1 := by omega
    have := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 this
    omega

end Cut

end Research.B060.Direction
