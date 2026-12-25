import CascadeMemory.Answer.Field.Persistence.Levels
import CascadeMemory.Reports.FaultLedger.PredecessorPrices

/-!
# Which tables of answers prices set by the earlier reports can reproduce

A table assigns a set of best histories to each order of a nonempty list of distinct reports.  If the sets are nonempty
and those of different orders are disjoint, some prices that depend only on the set of earlier reports have exactly
these best sets (`exists_total_best`).

The costs of four orders, of two beginnings with the same reports and two endings, satisfy one equation
(`total_add_total`).  If there are only two histories this excludes a table (`no_prices_of_two_histories`).
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger.PredecessorPrices

open Answer.Field.Persistence

variable {R M H : Type*} [DecidableEq R]

theorem total_append [AddCommMonoid M] (m : Finset R → R → M) (S : Finset R) (p q : List R) :
    total m S (p ++ q) = total m S p + total m (S ∪ p.toFinset) q := by
  induction p generalizing S with
  | nil => simp [total]
  | cons a p ih => simp [total, ih, add_assoc]

theorem total_eq_zero_iff (m : Finset R → R → H → ℕ) (S : Finset R) (l : List R) (h : H) :
    total m S l h = 0 ↔ ∀ i (hi : i < l.length), m (S ∪ (l.take i).toFinset) l[i] h = 0 := by
  induction l generalizing S with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total, Pi.add_apply, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨h₀, h₁⟩ (_ | i) hi
      · simpa using h₀
      · simpa using h₁ i (by simpa using hi)
    · exact fun h' => ⟨by simpa using h' 0 (Nat.succ_pos _),
          fun i hi => by simpa using h' (i + 1) (Nat.succ_lt_succ hi)⟩

theorem exists_total_best {L : List R} (hL : L.Nodup) (h₀ : L ≠ []) (B : List R → Set H)
    (hB : ∀ l, l.Perm L → (B l).Nonempty) (hd : ∀ l l' h, l.Perm L → l'.Perm L → h ∈ B l → h ∈ B l' → l = l') :
    ∃ m : Finset R → R → H → ℕ, ∀ l, l.Perm L → best (total m ∅ l) = B l := by
  classical
  let m (S : Finset R) (r : R) (h : H) : ℕ :=
    if ∃ l, l.Perm L ∧ h ∈ B l ∧ ∃ (i : ℕ) (hi : i < l.length), l[i] = r ∧ (l.take i).toFinset = S then 0 else 1
  have key (l) (hl : l.Perm L) (h : H) : total m ∅ l h = 0 ↔ h ∈ B l := by
    simp only [total_eq_zero_iff, Finset.empty_union]
    refine ⟨fun e => ?_, fun hh i hi => if_pos ⟨l, hl, hh, i, hi, rfl, rfl⟩⟩
    have get (i) (hi : i < l.length) : ∃ l', l'.Perm L ∧ h ∈ B l' ∧ l'[i]? = l[i]? := by
      obtain ⟨l', hl', hh, j, hj, hr, hS⟩ := by_contra fun hn => one_ne_zero ((if_neg hn).symm.trans (e i hi))
      have := congrArg Finset.card hS
      rw [List.toFinset_card_of_nodup ((hl'.nodup_iff.2 hL).sublist (List.take_sublist ..)),
        List.toFinset_card_of_nodup ((hl.nodup_iff.2 hL).sublist (List.take_sublist ..)), List.length_take,
        List.length_take, min_eq_left hj.le, min_eq_left hi.le] at this
      subst this
      exact ⟨l', hl', hh, by simp [hj, hi, hr]⟩
    obtain ⟨l', hl', hh, -⟩ := get 0 (by rw [hl.length_eq]; exact List.length_pos_iff.2 h₀)
    have : l' = l := List.ext_getElem? fun i => by
      by_cases hi : i < l.length
      · obtain ⟨l'', hl'', hh', h'⟩ := get i hi
        rwa [hd l' l'' h hl' hl'' hh hh']
      · rw [List.getElem?_eq_none (not_lt.1 hi),
          List.getElem?_eq_none ((hl'.trans hl.symm).length_eq.trans_le (not_lt.1 hi))]
    exact this ▸ hh
  refine ⟨m, fun l hl => Set.ext fun h => ?_⟩
  obtain ⟨k, hk⟩ := hB l hl
  rw [← key l hl] at hk ⊢
  exact ⟨fun hh => Nat.le_zero.1 (hk ▸ hh k), fun hh k => hh ▸ Nat.zero_le _⟩

theorem total_add_total [AddCommMonoid M] (m : Finset R → R → M) {p p' : List R} (hp : p.toFinset = p'.toFinset)
    (S : Finset R) (q q' : List R) :
    total m S (p ++ q) + total m S (p' ++ q') = total m S (p ++ q') + total m S (p' ++ q) := by
  simp only [total_append, hp]
  abel

theorem no_prices_of_two_histories (b : Bool → ℕ) (m : Finset R → R → Bool → ℕ) {p p' : List R}
    (hp : p.toFinset = p'.toFinset) (q q' : List R) :
    ¬ (best (b + total m ∅ (p ++ q)) = {true} ∧ best (b + total m ∅ (p' ++ q')) = {true} ∧
      best (b + total m ∅ (p ++ q')) = {false} ∧ best (b + total m ∅ (p' ++ q)) = {false}) := by
  rintro ⟨h₁, h₂, h₃, h₄⟩
  have lt {f : Bool → ℕ} {x : Bool} (h : best f = {x}) : f x < f !x := by
    by_contra hn
    have : (!x) ∈ best f := fun k => (not_lt.1 hn).trans ((h ▸ rfl : x ∈ best f) k)
    simp [h] at this
  have e := total_add_total m hp ∅ q q'
  have et := congrFun e true
  have ef := congrFun e false
  have := lt h₁
  have := lt h₂
  have := lt h₃
  have := lt h₄
  simp only [Pi.add_apply, Bool.not_true, Bool.not_false] at *
  omega

end Cascade.Reports.FaultLedger.PredecessorPrices
