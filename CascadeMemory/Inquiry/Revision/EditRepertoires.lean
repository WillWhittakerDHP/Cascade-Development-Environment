import CascadeMemory.Inquiry.Revision.Acts
import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# Future equivalence under edits and changes of interpretation

A conclusion is a function `A` of the set of entries that stand, with values of any kind.  Two inquiries with the same
set `E` of entries are future-equivalent for all withdrawals and for admissions of entries of `B` exactly when their
conclusions agree on the subsets of `E ∪ B` (`fut_edit_iff`).  Whether a conclusion is established under a fault bound
does not depend on the producers assigned to grounds whose content is vacuous (`established_congr_units`).

When the interpretation of the question may change too, is reported, and every operation and every interpretation is
allowed, two states are future-equivalent exactly when they have the same present interpretation and are
future-equivalent for each interpretation (`fut_reinterpret_iff`).

Counting steps from `0` and reporting whether the count is a square reaches one state at each length, distinct states
differ in some later answer, and no summary with finitely many values determines all later answers
(`no_finite_record_of_squares`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Withdrawal.Ledgers.EntryLedger (runOps runOps_cons Fut le_fut fut_act)

section Edits
variable {Tok O : Type}

/-- Withdraw the entries `e.1` themselves, then add the entries `e.2`.  What rests on a withdrawn entry stays in the
set; its loss is part of the conclusion, which is a function of the set.  A correction withdraws one version of an
entry and adds another, versions being separate entries. -/
def edit (s : (Set Tok → O) × Set Tok) (e : Set Tok × Set Tok) : (Set Tok → O) × Set Tok :=
  (s.1, s.2 \ e.1 ∪ e.2)

theorem fut_edit_iff (A A' : Set Tok → O) (E B : Set Tok) :
    Fut edit (fun s => s.1 s.2) {e | e.2 ⊆ B} (A, E) (A', E) ↔ ∀ S ⊆ E ∪ B, A S = A' S := by
  constructor
  · intro h S hS
    have := h [(Sᶜ, S ∩ B)] (by simp)
    have e : E \ Sᶜ ∪ S ∩ B = S := by
      ext t; have := @hS t; simp only [Set.mem_union, Set.mem_diff, Set.mem_compl_iff, Set.mem_inter_iff] at *; tauto
    simpa only [runOps, List.foldl_cons, List.foldl_nil, edit, e] using this
  · intro h
    refine le_fut (fun s s' => s.2 = s'.2 ∧ s.2 ⊆ E ∪ B ∧ ∀ S ⊆ E ∪ B, s.1 S = s'.1 S) ?_ ?_
      ⟨rfl, Set.subset_union_left, h⟩
    · rintro ⟨a, D⟩ ⟨a', _⟩ ⟨rfl, hD, h⟩; exact h D hD
    · rintro ⟨a, D⟩ ⟨a', _⟩ e he ⟨rfl, hD, h⟩
      exact ⟨rfl, Set.union_subset (Set.diff_subset.trans hD) (he.trans Set.subset_union_right), h⟩

end Edits

open Support.Additivity in
theorem established_congr_units {G M U : Type*} (c : G → Set M) {u u' : G → U} (C : Set M)
    (h : ∀ g, c g ≠ Set.univ → u g = u' g) (k : ℕ) (T : Finset G) (cond : M → Finset U → Prop) :
    Established c u C k T cond ↔ Established c u' C k T cond := by
  have key (m : M) (F : Finset U) (g : G) : (u g ∉ F → m ∈ c g) ↔ (u' g ∉ F → m ∈ c g) := by
    by_cases hg : c g = Set.univ
    · simp [hg]
    · rw [h g hg]
  simp only [Established, Admitted, key]

section Reinterpretation
variable {S Op J O : Type}

/-- Operate on the state, or change the interpretation of the question. -/
def reinterpret (act : S → Op → S) (s : S × J) : Op ⊕ J → S × J
  | .inl o => (act s.1 o, s.2)
  | .inr j => (s.1, j)

theorem fut_reinterpret_iff (act : S → Op → S) (q : J → S → O) (s s' : S) (j j' : J) :
    Fut (reinterpret act) (fun x => (x.2, q x.2 x.1)) Set.univ (s, j) (s', j') ↔
      j = j' ∧ ∀ i, Fut act (q i) Set.univ s s' := by
  constructor
  · refine fun h => ⟨congrArg Prod.fst (h [] (by simp)), fun i w _ => ?_⟩
    have run (w : List Op) (s : S) : runOps (reinterpret act) (s, i) (w.map .inl) = (runOps act s w, i) := by
      induction w generalizing s with
      | nil => rfl
      | cons o w ih => exact ih _
    have := h (.inr i :: w.map .inl) (by simp)
    simp only [runOps_cons, reinterpret, run] at this
    exact congrArg Prod.snd this
  · rintro ⟨rfl, h⟩
    refine le_fut (fun x y => x.2 = y.2 ∧ ∀ i, Fut act (q i) Set.univ x.1 y.1) ?_ ?_ ⟨rfl, h⟩
    · rintro ⟨x, i⟩ ⟨y, _⟩ ⟨rfl, h⟩; exact Prod.ext rfl (h i [] (by simp))
    · rintro ⟨x, i⟩ ⟨y, _⟩ (o | i') - ⟨rfl, h⟩
      · exact ⟨rfl, fun i => fut_act (h i) trivial⟩
      · exact ⟨rfl, h⟩

end Reinterpretation

theorem no_finite_record_of_squares :
    (∀ w : List Unit, runOps (fun n _ => n + 1) 0 w = w.length) ∧
      (∀ n m, Fut (fun n (_ : Unit) => n + 1) IsSquare Set.univ n m ↔ n = m) ∧
      ∀ (K : Type) [Finite K] (κ : ℕ → K), ¬ ∃ r : K → List Unit → Prop,
        ∀ n w, IsSquare (runOps (fun n _ => n + 1) n w) ↔ r (κ n) w := by
  have run (w : List Unit) (n : ℕ) : runOps (fun n _ => n + 1) n w = n + w.length := by
    induction w generalizing n with
    | nil => rfl
    | cons _ w ih => exact (ih _).trans (by simp; omega)
  have inj (n m : ℕ) (h : Fut (fun n (_ : Unit) => n + 1) IsSquare Set.univ n m) : n = m := by
    by_contra hne
    wlog hlt : n < m generalizing n m
    · exact this m n (fun w hw => (h w hw).symm) (Ne.symm hne) (by omega)
    have hle : n ≤ m * m := hlt.le.trans (Nat.le_mul_self m)
    have h := h (.replicate (m * m - n) ()) (by simp)
    simp only [run, List.length_replicate, Nat.add_sub_cancel' hle, eq_iff_iff] at h
    obtain ⟨a, ha⟩ := h.1 ⟨m, rfl⟩
    have h1 : m < a := by by_contra hc; have := Nat.mul_self_le_mul_self (not_lt.1 hc); omega
    have : m * m + 2 * m + 1 ≤ a * a := by nlinarith
    omega
  refine ⟨fun w => by simp [run], fun n m => ⟨inj n m, fun h _ _ => by rw [h]⟩, fun K _ κ => ?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨n, m, hne, hκ⟩ := Finite.exists_ne_map_eq_of_infinite κ
  exact hne (inj n m fun w _ => propext ((hr n w).trans (hκ ▸ (hr m w).symm)))

end Cascade.Inquiry.Revision
