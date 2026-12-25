import CascadeMemory.Organization.Guarantees.Diagnosis
import CascadeMemory.Organization.Views.BooleanReadings

/-!
# Messages that secure, describe or judge success

On a pass/fail table whose row is seen by the sender alone, `chooseNum` is the least number of
messages from which a receiver can choose a passing column (when every row has one), and `rowsNum`
the least number from which it can judge every column. The numbers agree when each row passes in
exactly one column and no two rows share it. A tolerance on the chosen column can raise the first as
far as the second. The nonempty pass-sets of the rows give modes that represent a two-part
criterion.
-/

set_option autoImplicit false

namespace Cascade.Organization.Guarantees

open Views.BooleanReadings (Represents)

variable {m n : ℕ}

/-! ### Lower bounds, attained -/

/-! In `chooseNum_le_card_message`, `msg r` is what reaches the chooser when the row is `r`. The
count is necessary, not sufficient: a given `msg` can take `chooseNum M` values and leave no securing
rule (`exists_message_card_eq_chooseNum_no_rule`). A rule exists exactly when each message value has
one column passing in all its rows
(`Cascade.DutyAssignment.Designation.exists_clearing_designation_iff`, with `info := msg` and
`duty c := {r | M r c}`). -/

theorem chooseNum_le_card_message {α : Type*} [DecidableEq α] {M : Fin m → Fin n → Bool}
    (msg : Fin m → α) (g : α → Fin n) (h : ∀ r, M r (g (msg r)) = true) :
    chooseNum M ≤ (Finset.univ.image msg).card :=
  (chooseNum_le M (C := (Finset.univ.image msg).image g) fun r =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)), h r⟩).trans
    Finset.card_image_le

/-! The bound is attained by a sender who names the column. -/

theorem exists_message_card_eq_chooseNum (M : Fin m → Fin n → Bool) (hM : ∀ r, ∃ c, M r c = true) :
    ∃ f : Fin m → Fin n, (∀ r, M r (f r) = true) ∧ (Finset.univ.image f).card = chooseNum M := by
  obtain ⟨C, hC, h⟩ := chooseNum_spec M hM
  choose f hf using h
  refine ⟨f, fun r => (hf r).2, le_antisymm ?_
    (chooseNum_le_card_message f id fun r => (hf r).2)⟩
  exact hC ▸ Finset.card_le_card (Finset.image_subset_iff.2 fun r _ => (hf r).1)

theorem exists_message_card_eq_chooseNum_no_rule :
    let M : Fin 4 → Fin 2 → Bool := fun r c => decide ((r : ℕ) / 2 = c)
    ∃ msg : Fin 4 → Fin 2, (Finset.univ.image msg).card = chooseNum M ∧
      ¬ ∃ g : Fin 2 → Fin 2, ∀ r, M r (g (msg r)) = true := by
  intro M
  obtain ⟨f, hf, hc⟩ := exists_message_card_eq_chooseNum M (by decide)
  have h : f = ![0, 0, 1, 1] := by
    funext r
    have := of_decide_eq_true (hf r)
    fin_cases r <;> exact Fin.ext this.symm
  exact ⟨![0, 1, 0, 1], by rw [← hc, h]; decide, by decide⟩

/-! The message `msg = M` attains the next bound, since `rowsNum M` is the number of values of `M`. -/

theorem rowsNum_le_card_message {α : Type*} [DecidableEq α] {M : Fin m → Fin n → Bool}
    (msg : Fin m → α) (judge : α → Fin n → Bool) (h : ∀ r c, judge (msg r) c = M r c) :
    rowsNum M ≤ (Finset.univ.image msg).card := by
  have : M = judge ∘ msg := funext fun r => (funext (h r)).symm
  rw [rowsNum, this, ← Finset.image_image]
  exact Finset.card_image_le

/-! One-way judging on the table of all Boolean rows takes `2 ^ n` messages. If the judge first names
the column, one of `n` requests and a one-bit reply suffice
(`Cascade.Withdrawal.RequestReply.exists_correct_iff`). -/

theorem rowsNum_allRows (n : ℕ) :
    rowsNum (fun (r : Fin (2 ^ n)) (c : Fin n) => (r : ℕ).testBit c) = 2 ^ n := by
  rw [rowsNum, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  refine fun r s h => Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · have hp := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow (r.2.trans_le hp), Nat.testBit_lt_two_pow (s.2.trans_le hp)]

/-! ### Rows that each pass in one column of their own

The pump at `T = 5` is the case `f = id` on `Fin 3` (`pump_T5`: success is equality of the rates):
every inlet has a suitable outlet, and all three numbers are 3. -/

theorem nums_of_injective {M : Fin m → Fin n → Bool} {f : Fin m → Fin n} (hf : f.Injective)
    (h : ∀ r c, M r c = true ↔ c = f r) : chooseNum M = m ∧ coverNum M = m ∧ rowsNum M = m := by
  have hM : ∀ r, ∃ c, M r c = true := fun r => ⟨_, (h r _).2 rfl⟩
  obtain ⟨g, hg, hc⟩ := exists_message_card_eq_chooseNum M hM
  obtain rfl : g = f := funext fun r => (h r _).1 (hg r)
  rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin] at hc
  have h1 := chooseNum_le_coverNum M hM
  have h3 := coverNum_le_rowsNum M
  have h2 : rowsNum M ≤ m := Finset.card_image_le.trans (by simp)
  omega

/-! On the admissible rates `eqSuccess` is success over `[0, 5]`. -/

theorem mem_eqSuccess_iff {a b : ℕ} (ha : a ∈ rates) (hb : b ∈ rates) :
    (a, b) ∈ eqSuccess ↔ SafeOn a b 5 := by
  have cast : ∀ {x : ℕ}, x ∈ rates → (x : ℤ) ∈ pumpRates := by
    rintro x (rfl | rfl | rfl) <;> decide
  rw [pump_T5 a (cast ha) b (cast hb), Nat.cast_inj]; rfl

/-! ### Tolerance on the chosen column -/

/-- The table of columns that pass whatever results from choosing them, when choosing `c` may
result in any column of `N c`. -/
def eroded (N : Fin n → Finset (Fin n)) (M : Fin m → Fin n → Bool) : Fin m → Fin n → Bool :=
  fun r c => decide (∀ c' ∈ N c, M r c' = true)

/-! `chooseNum (eroded N M)` is the least number of messages that secure success despite the
deviations, provided every row has a column that tolerates them. -/

theorem chooseNum_le_eroded {N : Fin n → Finset (Fin n)} (hN : ∀ c, c ∈ N c)
    {M : Fin m → Fin n → Bool} (hM : ∀ r, ∃ c, eroded N M r c = true) :
    chooseNum M ≤ chooseNum (eroded N M) ∧ rowsNum (eroded N M) ≤ rowsNum M := by
  obtain ⟨f, hf, hc⟩ := exists_message_card_eq_chooseNum _ hM
  exact ⟨hc ▸ chooseNum_le_card_message f id fun r => of_decide_eq_true (hf r) _ (hN _),
    rowsNum_le_card_message M (fun v c => decide (∀ c' ∈ N c, v c' = true)) fun _ _ => rfl⟩

/-! Pump at `T = 4`, inlet `9 + r`, outlet setting `7 + c`: one message secures success if the outlet
keeps its setting, and three, as many as judging takes, if it may be off by one. -/

theorem pump_eroded :
    let M : Fin 3 → Fin 7 → Bool := fun r c => decide (okEnd (9 + (r : ℕ)) (7 + (c : ℕ)) 4)
    let M' := eroded (fun c => {c' | (c' : ℕ) ≤ c + 1 ∧ (c : ℕ) ≤ c' + 1}) M
    chooseNum M = 1 ∧ chooseNum M' = 3 ∧ rowsNum M = 3 := by
  intro M M'
  refine ⟨le_antisymm (chooseNum_le M (C := {3}) (by decide)) ?_,
    (nums_of_injective (f := fun r => ⟨r + 2, by omega⟩) (by decide) (by decide)).1, by decide⟩
  obtain ⟨C, hC, h⟩ := chooseNum_spec M (by decide)
  obtain ⟨c, hc, -⟩ := h 0
  exact hC ▸ Finset.card_pos.2 ⟨c, hc⟩

/-! ### Three cases of failure

In `failure_cases` the row is `r` and the chooser, told `msg r`, chooses the failing column `c`.

* No column passes in row `r`.
* Some column passes in row `r`, but none passes in every row that `msg r` leaves open, so no rule on
  `msg` secures every row. If every row has a passing column and `msg` takes fewer than `chooseNum M`
  values, some row is of this kind (`chooseNum_le_card_message`).
* Another column passes in every row that `msg r` leaves open. -/

theorem failure_cases {R C α : Type*} {M : R → C → Bool} (msg : R → α) {r : R} {c : C}
    (h : M r c = false) :
    (∀ c', M r c' = false) ∨
      ((∃ c', M r c' = true) ∧ ∀ c', ∃ r', msg r' = msg r ∧ M r' c' = false) ∨
      ∃ c' ≠ c, ∀ r', msg r' = msg r → M r' c' = true := by
  by_cases hd : ∃ c', ∀ r', msg r' = msg r → M r' c' = true
  · obtain ⟨c', hc⟩ := hd
    exact .inr (.inr ⟨c', by rintro rfl; simp [hc r rfl] at h, hc⟩)
  · by_cases hi : ∃ c', M r c' = true
    · exact .inr (.inl ⟨hi, by simpa using hd⟩)
    · exact .inl (by simpa using hi)

/-! ### Pass-sets as modes -/

/-! The modes are the nonempty pass-sets of the values of part `false`. -/

theorem represents_passSets {V : Bool → Type} (Cr : Set (∀ p, V p)) :
    let pass (x : V false) : Set (V true) := {y | ∃ h ∈ Cr, h false = x ∧ h true = y}
    Represents (Mode := {S // S.Nonempty ∧ S ∈ Set.range pass})
      (fun S p => match p with | false => fun x => pass x = S | true => fun y => y ∈ S.1) Cr := by
  intro pass g
  constructor
  · intro hg
    have : g true ∈ pass (g false) := ⟨g, hg, rfl, rfl⟩
    exact ⟨⟨_, ⟨_, this⟩, _, rfl⟩, Bool.forall_bool.2 ⟨rfl, this⟩⟩
  · rintro ⟨S, hS⟩
    obtain ⟨h, hh, h0, h1⟩ : g true ∈ pass (g false) := (hS false).symm ▸ hS true
    exact (funext (Bool.forall_bool.2 ⟨h0, h1⟩) : h = g) ▸ hh

end Cascade.Organization.Guarantees
