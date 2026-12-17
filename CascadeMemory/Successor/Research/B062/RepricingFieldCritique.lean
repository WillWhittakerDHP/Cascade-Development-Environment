import Research.B062.RepricingField

/-!
# Critic bridges for gf2j9x2v (B062, critic-1)

* `overwrite_overwrite`: a sequence of overwrites is one overwrite, so "every prefix of every
  sequence" reduces to `overwrite_all_iff`.
* `seq_iff`: agreement after every step of every finite sequence ↔ coordinatewise `Equiv`.
* `equiv_ordConnected`: each `~ᵢ` class is order-convex (corollary of `F_update_interval`).
* `equiv_of_threshold`: all prices above a free explanation's cost are `~ᵢ`.
* `withdraw_card_lt`, `Sharp.withdraw_agree`, `Sharp.withdraw_separate`: the n−1 horizon and
  its witness for withdrawal-only (`v = 0`) instructions.
* `two_coord_difference_separates_now`: class tuples differing at two coordinates can already
  differ in the present field (so "differ only at r and s" does not by itself explain why a
  single repricing fails to separate).
-/

namespace B062.RepricingField.Critique

open Finset Function B062.RepricingField

variable {ι E α : Type*} [DecidableEq ι]

lemma overwrite_overwrite (S T : Finset ι) (u v w : ι → ℕ∞) :
    Field.overwrite T v (Field.overwrite S u w) =
      Field.overwrite (S ∪ T) (Field.overwrite T v u) w := by
  funext j
  by_cases hT : j ∈ T <;> by_cases hS : j ∈ S <;> simp [Field.overwrite, hT, hS]

/-- Apply a list of overwrite instructions in order. -/
def run : List (Finset ι × (ι → ℕ∞)) → (ι → ℕ∞) → (ι → ℕ∞)
  | [], w => w
  | (S, v) :: l, w => run l (Field.overwrite S v w)

lemma run_eq_overwrite (l : List (Finset ι × (ι → ℕ∞))) :
    ∃ S v, ∀ w, run l w = Field.overwrite S v w := by
  induction l with
  | nil => exact ⟨∅, 0, fun w => by funext j; simp [run, Field.overwrite]⟩
  | cons hd l ih =>
    obtain ⟨S, v, h⟩ := ih
    refine ⟨hd.1 ∪ S, Field.overwrite S v hd.2, fun w => ?_⟩
    simp only [run, h, overwrite_overwrite]

/-- Agreement of the observed field after every prefix of every sequence of overwrites is
exactly coordinatewise `~ᵢ`. -/
theorem seq_iff [Fintype ι] (P : Field ι E α) (w w' : ι → ℕ∞) :
    (∀ l : List (Finset ι × (ι → ℕ∞)), P.F (run l w) = P.F (run l w')) ↔
      ∀ i, P.Equiv i (w i) (w' i) := by
  rw [← P.overwrite_all_iff]
  constructor
  · intro h S v
    simpa [run] using h [(S, v)]
  · intro h l
    obtain ⟨S, v, hl⟩ := run_eq_overwrite l
    rw [hl, hl]; exact h S v

theorem equiv_ordConnected [Fintype E] (P : Field ι E α) (i : ι) {a b c : ℕ∞}
    (hab : a ≤ b) (hbc : b ≤ c) (h : P.Equiv i a c) : P.Equiv i a b :=
  fun w => (P.F_update_interval w i hab hbc (h w)).symm

theorem equiv_of_threshold (P : Field ι E α) (i : ι) {f : E} (hf : P.D f = ∅)
    {t t' : ℕ∞} (ht : P.c f < t) (ht' : P.c f < t') : P.Equiv i t t' :=
  fun w => P.F_update_threshold w i hf ht ht'

theorem withdraw_card_lt [Fintype ι] (P : Field ι E α) {w w' : ι → ℕ∞} {S : Finset ι}
    (h : P.F (Field.overwrite S 0 w) ≠ P.F (Field.overwrite S 0 w')) :
    S.card < Fintype.card ι :=
  P.card_lt_of_separating h

theorem Sharp.withdraw_agree (n : ℕ) (S : Finset (Fin (n + 1))) (hS : S.card < n) :
    (Sharp.P n).F (Field.overwrite S 0 (Sharp.w₁ n)) =
      (Sharp.P n).F (Field.overwrite S 0 (Sharp.w₂ n)) :=
  Sharp.agree n S hS 0

theorem Sharp.withdraw_separate (n : ℕ) :
    (Sharp.P n).F (Field.overwrite (univ.erase 0) 0 (Sharp.w₁ n)) ≠
      (Sharp.P n).F (Field.overwrite (univ.erase 0) 0 (Sharp.w₂ n)) :=
  Sharp.separate n

/-- Two price lists on two reports whose classes differ at both coordinates and whose present
fields already differ (no instruction needed). -/
theorem two_coord_difference_separates_now :
    (Sharp.P 1).F (fun _ => 0) ≠ (Sharp.P 1).F (fun _ => 2) := by
  rw [Sharp.F_eq, Sharp.F_eq]
  intro h
  have := congrArg (fun s : Set Bool => true ∈ s) h
  simp at this

/-! ## Moving two reports together breaks the interval property (j6yprft4 "Open: several
reports").  Explanations (`Fin 3`): `0` rejects both reports, cost 0, answer `true`;
`1` rejects nothing, cost 5, answer `true`; `2` rejects report `0`, cost 2, answer `false`.
Setting both prices to `t`: the field is `{true}` at `t = 1` and `t = 4` but contains `false`
at `t = 2`. -/

def Diag : Field (Fin 2) (Fin 3) Bool where
  c := ![0, 5, 2]
  D := ![univ, ∅, {0}]
  q := ![true, true, false]

lemma Diag_K (t : ℕ∞) :
    Diag.K (fun _ => t) 0 = t + t ∧ Diag.K (fun _ => t) 1 = 5 ∧
      Diag.K (fun _ => t) 2 = 2 + t := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Field.K, Diag, two_mul]

theorem Diag_false_mem_two : false ∈ Diag.F (fun _ => (2 : ℕ∞)) := by
  obtain ⟨h0, h1, h2⟩ := Diag_K 2
  refine ⟨2, rfl, ?_, fun f => ?_⟩
  · rw [h2]; decide
  · fin_cases f
    · simp only [Fin.zero_eta, h0, h2]; decide
    · simp only [Fin.mk_one, h1, h2]; decide
    · exact le_rfl

theorem Diag_false_not_mem (t : ℕ∞) (ht : t = 1 ∨ t = 4) :
    false ∉ Diag.F (fun _ => t) := by
  rintro ⟨e, he, -, hmin⟩
  obtain ⟨h0, h1, h2⟩ := Diag_K t
  fin_cases e
  · simp [Diag] at he
  · simp [Diag] at he
  · rcases ht with rfl | rfl
    · have := hmin 0; simp only [Fin.reduceFinMk, h0, h2] at this; revert this; decide
    · have := hmin 1; simp only [Fin.reduceFinMk, h1, h2] at this; revert this; decide

/-- The field along the diagonal `t ↦ (t, t)` is not order-convex in `t`. -/
theorem Diag_not_interval :
    Diag.F (fun _ => (1 : ℕ∞)) ≠ Diag.F (fun _ => (2 : ℕ∞)) ∧
      Diag.F (fun _ => (2 : ℕ∞)) ≠ Diag.F (fun _ => (4 : ℕ∞)) := by
  constructor
  · intro h; exact Diag_false_not_mem 1 (Or.inl rfl) (h ▸ Diag_false_mem_two)
  · intro h; exact Diag_false_not_mem 4 (Or.inr rfl) (h.symm ▸ Diag_false_mem_two)

lemma Diag_true_mem_one : true ∈ Diag.F (fun _ => (1 : ℕ∞)) := by
  obtain ⟨h0, h1, h2⟩ := Diag_K 1
  refine ⟨0, rfl, ?_, fun f => ?_⟩
  · rw [h0]; decide
  · fin_cases f
    · exact le_rfl
    · simp only [Fin.mk_one, h0, h1]; decide
    · simp only [Fin.reduceFinMk, h0, h2]; decide

lemma Diag_true_mem_four : true ∈ Diag.F (fun _ => (4 : ℕ∞)) := by
  obtain ⟨h0, h1, h2⟩ := Diag_K 4
  refine ⟨1, rfl, ?_, fun f => ?_⟩
  · rw [h1]; decide
  · fin_cases f
    · simp only [Fin.zero_eta, h0, h1]; decide
    · exact le_rfl
    · simp only [Fin.reduceFinMk, h1, h2]; decide

theorem Diag_one_eq_four : Diag.F (fun _ => (1 : ℕ∞)) = Diag.F (fun _ => (4 : ℕ∞)) := by
  ext x
  cases x
  · exact iff_of_false (Diag_false_not_mem 1 (Or.inl rfl)) (Diag_false_not_mem 4 (Or.inr rfl))
  · exact iff_of_true Diag_true_mem_one Diag_true_mem_four

end B062.RepricingField.Critique
