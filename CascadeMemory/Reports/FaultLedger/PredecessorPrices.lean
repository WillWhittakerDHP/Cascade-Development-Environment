import CascadeMemory.Answer.Field.Persistence.Levels

/-!
# Prices that depend on the set of earlier reports

A report `a` read after the set `S` of reports is charged `m S a`.  The total is the same for all orders of reading,
whatever was read before, exactly when `m S a + m (insert a S) b = m S b + m (insert b S) a` for all `S`, `a`, `b`
(`total_perm_iff`).  The totals agree up to an additive congruence in all orders exactly when the two sides of this
equation do (`total_perm_con_iff`).  That the price depends only on the set of earlier reports is not enough: see
`Cascade.Reports.FaultLedger.OrderEffects.primInc_set` and `primacy_order_effect_W`.

With prices in `ℕ` for each history, the best histories are the same for all orders, whatever was read before and
whatever cost is added, exactly when the two sides of this equation differ by a constant over the histories
(`best_total_perm_iff`).  The same holds for the answers to a question if every history has one with another answer
(`ans_total_perm_iff`).  With no added cost the condition is sufficient but not necessary
for the best histories to be the same for all orders (`exists_best_total_perm_not_shiftEq`).

Labelled with its positions, a list is determined by its set of labelled reports, so every function of lists is a
function of that set (`exists_rule_of_positions`).
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger.PredecessorPrices

open Answer.Field.Persistence

variable {R M β H : Type*}

/-- The total charge for reading a list after the reports in `S`, when `a` read after `S` is charged `m S a`. -/
def total [DecidableEq R] [AddCommMonoid M] (m : Finset R → R → M) : Finset R → List R → M
  | _, [] => 0
  | S, a :: l => m S a + total m (insert a S) l

theorem total_perm_con_iff [DecidableEq R] [AddCommMonoid M] (c : AddCon M) (m : Finset R → R → M) :
    (∀ S l l', l.Perm l' → c (total m S l) (total m S l')) ↔
      ∀ S a b, c (m S a + m (insert a S) b) (m S b + m (insert b S) a) := by
  refine ⟨fun h S a b => by simpa [total] using h S _ _ (.swap b a []), fun h S l l' hl => ?_⟩
  induction hl generalizing S with
  | nil => exact c.refl _
  | cons a _ ih => exact c.add (c.refl _) (ih _)
  | swap a b l => simpa only [total, ← add_assoc, Finset.insert_comm a b] using c.add (h S b a) (c.refl _)
  | trans _ _ h₁ h₂ => exact c.trans (h₁ S) (h₂ S)

/-- The congruence of cost functions that differ by a constant. -/
def shiftCon (H : Type*) : AddCon (H → ℕ) where
  r := ShiftEq
  iseqv := ⟨fun _ => ⟨0, by simp⟩, fun ⟨c, h⟩ => ⟨-c, fun x => by rw [h]; ring⟩,
    fun ⟨c, h⟩ ⟨d, k⟩ => ⟨d + c, fun x => by rw [h, k]; ring⟩⟩
  add' := fun ⟨c, h⟩ ⟨d, k⟩ => ⟨c + d, fun x => by simp only [Pi.add_apply, Nat.cast_add, h, k]; ring⟩

theorem total_perm_iff [DecidableEq R] [AddCommMonoid M] (m : Finset R → R → M) :
    (∀ S l l', l.Perm l' → total m S l = total m S l') ↔
      ∀ S a b, m S a + m (insert a S) b = m S b + m (insert b S) a :=
  total_perm_con_iff ⊥ m

theorem best_total_perm_iff [DecidableEq R] [Nonempty H] (m : Finset R → R → H → ℕ) :
    (∀ S l l', l.Perm l' → ∀ g, best (total m S l + g) = best (total m S l' + g)) ↔
      ∀ S a b, ShiftEq (m S a + m (insert a S) b) (m S b + m (insert b S) a) := by
  simp only [best_persist_iff]
  exact total_perm_con_iff (shiftCon H) m

theorem exists_best_total_perm_not_shiftEq :
    ∃ m : Finset Bool → Bool → Fin 3 → ℕ, (∀ S l l', l.Perm l' → best (total m S l) = best (total m S l')) ∧
      ¬ ShiftEq (m ∅ true + m {true} false) (m ∅ false + m {false} true) := by
  let p : Bool → Fin 3 → ℕ := fun a => ![0, 1, bif a then 3 else 2]
  let m : Finset Bool → Bool → Fin 3 → ℕ := fun S a => if S = {!a} then p a else 0
  have ne : ({true, false} : Finset Bool) ≠ ∅ ∧ ({true, false} : Finset Bool) ≠ {true} ∧
      ({true, false} : Finset Bool) ≠ {false} := by decide
  have two (l) : total m {true, false} l = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih => cases a <;> simpa [total, m, ne] using ih
  have two' (l) : total m {false, true} l = 0 := Finset.pair_comm true false ▸ two l
  have one (a l) : total m {a} l = if (!a) ∈ l then p (!a) else 0 := by
    induction l with
    | nil => rfl
    | cons b l ih => cases a <;> cases b <;> simp_all [total, m]
  have hp (a) : best (p a) = {0} := by
    ext h
    cases a <;> fin_cases h <;> simp [best, p, Fin.forall_fin_succ]
  have form (S l) : best (total m S l) =
      if (S = ∅ ∧ true ∈ l ∧ false ∈ l) ∨ (S = {true} ∧ false ∈ l) ∨ (S = {false} ∧ true ∈ l) then {0} else
        best 0 := by
    have hS : S = ∅ ∨ S = {true} ∨ S = {false} ∨ S = {true, false} := by revert S; decide
    obtain rfl | rfl | rfl | rfl := hS
    · cases l with
      | nil => simp [total]
      | cons a l =>
        have : total m ∅ (a :: l) = total m {a} l := by cases a <;> simp [total, m]
        rw [this, one]
        cases a <;> simp <;> split_ifs <;> simp [hp]
    · rw [one]; simp; split_ifs <;> simp [hp]
    · rw [one]; simp; split_ifs <;> simp [hp]
    · rw [two, if_neg (by simp [ne])]
  refine ⟨m, fun S l l' h => by simp only [form, h.mem_iff], fun ⟨c, hc⟩ => ?_⟩
  have h0 := hc 0
  have h2 := hc 2
  simp [m, p] at h0 h2
  omega

theorem ans_total_perm_iff [DecidableEq R] [Nonempty H] {π : H → β} (hπ : Sep π) (m : Finset R → R → H → ℕ) :
    (∀ S l l', l.Perm l' → ∀ g, ans π (total m S l + g) = ans π (total m S l' + g)) ↔
      ∀ S a b, ShiftEq (m S a + m (insert a S) b) (m S b + m (insert b S) a) := by
  simp only [ans_persist_iff π hπ]
  exact total_perm_con_iff (shiftCon H) m

theorem exists_rule_of_positions (f : List R → β) :
    ∃ g : Set (ℕ × R) → β, ∀ xs, f xs = g {p | xs[p.1]? = some p.2} := by
  have inj : Function.Injective fun xs : List R => {p : ℕ × R | xs[p.1]? = some p.2} := fun xs ys h =>
    List.ext_getElem? fun i => Option.ext fun a => Set.ext_iff.1 h (i, a)
  exact ⟨Function.extend _ f fun _ => f [], fun xs => (inj.extend_apply f _ xs).symm⟩

end Cascade.Reports.FaultLedger.PredecessorPrices
