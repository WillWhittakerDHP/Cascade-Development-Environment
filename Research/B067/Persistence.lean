import Mathlib

/-!
# B067 Part 1 — persistence collapses the three levels of agreement

A type `H` of histories, a cost `f : H → ℕ`, the minimisers `best f` and the present answer
`ans π f = π '' best f`. A continuation is a further cost `g : H → ℕ` added to `f`.

The continuations `g` model independent later reports whose added penalty does not depend on
what came before (the penalty of the later file is a function of the history alone). Part 3
(`Research/B067/Ledger.lean`) shows what changes when the added penalty depends on earlier
reports (a later report from an already-charged source costs nothing more).

Results:
* `best_persist_iff`: agreement of minimiser sets under every continuation iff the costs differ by
  an integer constant.
* `ans_persist_iff`: the same for answer sets, provided every history has a history with a
  different answer (`Sep π`); `ans_persist_of_const_proj` and `sep_needed` show `Sep` is needed.
* `oneShot_best_not_const`, `oneShot_ans_not_best`: the one-shot comparisons are strictly weaker.

No finiteness of `H` is needed for the two characterisations; only `Nonempty H` is used to name
the constant.
-/

namespace B067.Persistence

open Set

variable {H : Type*} {α : Type*}

/-- Minimisers of a cost. -/
def best (f : H → ℕ) : Set H := {h | ∀ k, f h ≤ f k}

/-- Present answers: the projection of the minimisers. -/
def ans (π : H → α) (f : H → ℕ) : Set α := π '' best f

/-- Every history has a history with a different answer. -/
def Sep (π : H → α) : Prop := ∀ h, ∃ k, π k ≠ π h

/-- The costs differ by an integer constant. -/
def ShiftEq (f f' : H → ℕ) : Prop := ∃ c : ℤ, ∀ h, (f h : ℤ) = f' h + c

open Classical in
/-- Tie penalty: makes `h` and `k` tie for `f + tie`, everything else strictly worse than both
for `f + tie` and for `f' + tie`. -/
noncomputable def tie (f f' : H → ℕ) (h k : H) : H → ℕ := fun j =>
  if j = h then f k else if j = k then f h else f h + f k + f' h + f' k + 1

section tie
variable (f f' : H → ℕ) {h k : H} (hne : h ≠ k)
include hne

omit hne in
lemma tie_h : tie f f' h k h = f k := by simp [tie]
lemma tie_k : tie f f' h k k = f h := by simp [tie, hne.symm]
omit hne in
lemma tie_o {j : H} (hj : j ≠ h) (hj' : j ≠ k) :
    tie f f' h k j = f h + f k + f' h + f' k + 1 := by simp [tie, hj, hj']

lemma tie_best_h : h ∈ best (f + tie f f' h k) := by
  intro j
  simp only [Pi.add_apply, tie_h f f' (h := h) (k := k)]
  by_cases hj : j = h
  · subst hj; simp [tie_h f f' (h := j) (k := k)]
  by_cases hj' : j = k
  · subst hj'; rw [tie_k f f' hne]; omega
  · rw [tie_o f f' hj hj']; omega

lemma tie_best_k : k ∈ best (f + tie f f' h k) := by
  intro j
  simp only [Pi.add_apply, tie_k f f' hne]
  by_cases hj : j = h
  · subst hj; rw [tie_h f f' (h := j) (k := k)]; omega
  by_cases hj' : j = k
  · subst hj'; simp [tie_k f f' hne]
  · rw [tie_o f f' hj hj']; omega

omit hne in
/-- Under `f' + tie`, only `h` or `k` can be best. -/
lemma tie_best'_mem {j : H} (hj : j ∈ best (f' + tie f f' h k)) : j = h ∨ j = k := by
  by_contra hc
  push Not at hc
  have := hj h
  simp only [Pi.add_apply, tie_h f f' (h := h) (k := k), tie_o f f' hc.1 hc.2] at this
  omega

omit hne in
/-- Under `f + tie`, only `h` or `k` can be best. -/
lemma tie_best_mem {j : H} (hj : j ∈ best (f + tie f f' h k)) : j = h ∨ j = k := by
  by_contra hc
  push Not at hc
  have := hj h
  simp only [Pi.add_apply, tie_h f f' (h := h) (k := k), tie_o f f' hc.1 hc.2] at this
  omega

/-- If both `h` and `k` are best for `f' + tie`, the cost differences agree. -/
lemma diff_of_both {hh : h ∈ best (f' + tie f f' h k)} {hk : k ∈ best (f' + tie f f' h k)} :
    (f h : ℤ) - f' h = f k - f' k := by
  have a := hh k
  have b := hk h
  simp only [Pi.add_apply, tie_h f f' (h := h) (k := k), tie_k f f' hne] at a b
  omega

end tie

/-- A constant shift preserves the order of `f + g` against `f' + g`. -/
lemma best_eq_of_shift {f f' : H → ℕ} (hc : ShiftEq f f') (g : H → ℕ) :
    best (f + g) = best (f' + g) := by
  obtain ⟨c, hc⟩ := hc
  ext h
  change (∀ k, f h + g h ≤ f k + g k) ↔ (∀ k, f' h + g h ≤ f' k + g k)
  refine forall_congr' fun k => ?_
  have := hc h; have := hc k
  omega

/-- Constancy of the difference from pairwise equality of differences. -/
lemma shiftEq_of_pairwise [Nonempty H] {f f' : H → ℕ}
    (hp : ∀ h k, (f h : ℤ) - f' h = f k - f' k) : ShiftEq f f' := by
  obtain ⟨h0⟩ := ‹Nonempty H›
  exact ⟨(f h0 : ℤ) - f' h0, fun h => by have := hp h h0; omega⟩

/-- **(1a)** Minimiser sets agree under every continuation iff the costs differ by a constant. -/
theorem best_persist_iff [Nonempty H] (f f' : H → ℕ) :
    (∀ g : H → ℕ, best (f + g) = best (f' + g)) ↔ ∃ c : ℤ, ∀ h, (f h : ℤ) = f' h + c := by
  refine ⟨fun hg => shiftEq_of_pairwise fun h k => ?_, fun hc g => best_eq_of_shift hc g⟩
  by_cases hne : h = k
  · subst hne; rfl
  have e := hg (tie f f' h k)
  have hh := e ▸ tie_best_h f f' hne
  have hk := e ▸ tie_best_k f f' hne
  exact diff_of_both f f' hne (hh := hh) (hk := hk)

/-- **(1b)** Answer sets agree under every continuation iff the costs differ by a constant,
provided every history has a history with a different answer. -/
theorem ans_persist_iff [Nonempty H] (π : H → α) (hs : Sep π) (f f' : H → ℕ) :
    (∀ g : H → ℕ, ans π (f + g) = ans π (f' + g)) ↔ ∃ c : ℤ, ∀ h, (f h : ℤ) = f' h + c := by
  constructor
  · intro hg
    -- different answers: the tie test
    have key : ∀ h k, π h ≠ π k → (f h : ℤ) - f' h = f k - f' k := by
      intro h k hπ
      have hne : h ≠ k := fun e => hπ (e ▸ rfl)
      have e := hg (tie f f' h k)
      have get : ∀ x, x = h ∨ x = k → x ∈ best (f + tie f f' h k) →
          x ∈ best (f' + tie f f' h k) := by
        intro x hx hxb
        have : π x ∈ ans π (f' + tie f f' h k) := e ▸ mem_image_of_mem π hxb
        obtain ⟨y, hy, hyx⟩ := this
        rcases tie_best'_mem f f' hy with rfl | rfl <;>
          rcases hx with rfl | rfl
        · exact hy
        · exact absurd hyx hπ
        · exact absurd hyx.symm hπ
        · exact hy
      exact diff_of_both f f' hne (hh := get h (Or.inl rfl) (tie_best_h f f' hne))
        (hk := get k (Or.inr rfl) (tie_best_k f f' hne))
    refine shiftEq_of_pairwise fun h h' => ?_
    by_cases hπ : π h = π h'
    · obtain ⟨k, hk⟩ := hs h
      have a := key h k (Ne.symm hk)
      have b := key h' k (hπ ▸ Ne.symm hk)
      omega
    · exact key h h' hπ
  · intro hc g
    rw [ans, ans, best_eq_of_shift hc g]

/-- Minimisers exist on a finite nonempty type. -/
lemma best_nonempty [Fintype H] [Nonempty H] (f : H → ℕ) : (best f).Nonempty := by
  obtain ⟨h, -, hh⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨h, fun k => hh k (Finset.mem_univ k)⟩

/-- With a constant projection, answer sets always agree (finite nonempty `H`). -/
theorem ans_persist_of_const_proj [Fintype H] [Nonempty H] (a : α) (f f' : H → ℕ) (g : H → ℕ) :
    ans (fun _ : H => a) (f + g) = ans (fun _ : H => a) (f' + g) := by
  rw [ans, ans, (best_nonempty _).image_const, (best_nonempty _).image_const]

/-- **`Sep` is needed in (1b).** On `Fin 2` with a constant answer, answer sets agree under
every continuation, yet the costs `![0,1]` and `![0,2]` do not differ by a constant. -/
theorem sep_needed :
    (∀ g : Fin 2 → ℕ, ans (fun _ : Fin 2 => ()) (![0, 1] + g) = ans (fun _ => ()) (![0, 2] + g)) ∧
      ¬ ∃ c : ℤ, ∀ h : Fin 2, ((![0, 1] : Fin 2 → ℕ) h : ℤ) = (![0, 2] : Fin 2 → ℕ) h + c := by
  refine ⟨fun g => ans_persist_of_const_proj () _ _ g, ?_⟩
  rintro ⟨c, hc⟩
  have a := hc 0; have b := hc 1
  simp at a b
  omega

/-! ## (1c) One-shot comparisons are strictly weaker -/

/-- Computable minimiser set on a finite type. -/
def bestF [Fintype H] [DecidableEq H] (f : H → ℕ) : Finset H :=
  Finset.univ.filter fun h => ∀ k, f h ≤ f k

lemma best_eq_bestF [Fintype H] [DecidableEq H] (f : H → ℕ) : best f = ↑(bestF f) := by
  ext h; simp [best, bestF]

lemma ans_eq_image [Fintype H] [DecidableEq H] [DecidableEq α] (π : H → α) (f : H → ℕ) :
    ans π f = ↑((bestF f).image π) := by
  rw [ans, best_eq_bestF, Finset.coe_image]

/-- Same minimisers, no constant shift: `![0,1,1]` and `![0,1,2]` on `Fin 3`. -/
theorem oneShot_best_not_const :
    best (![0, 1, 1] : Fin 3 → ℕ) = best ![0, 1, 2] ∧
      ¬ ∃ c : ℤ, ∀ h : Fin 3, ((![0, 1, 1] : Fin 3 → ℕ) h : ℤ) = (![0, 1, 2] : Fin 3 → ℕ) h + c := by
  refine ⟨by rw [best_eq_bestF, best_eq_bestF, Finset.coe_inj]; decide, ?_⟩
  rintro ⟨c, hc⟩
  have a := hc 1; have b := hc 2
  simp at a b
  omega

/-- Same answers, different minimisers: `![0,1,1]` and `![1,0,1]` on `Fin 3` with
`π = ![true, true, false]`. -/
theorem oneShot_ans_not_best :
    ans (![true, true, false] : Fin 3 → Bool) ![0, 1, 1] =
        ans (![true, true, false] : Fin 3 → Bool) ![1, 0, 1] ∧
      best (![0, 1, 1] : Fin 3 → ℕ) ≠ best ![1, 0, 1] := by
  refine ⟨by rw [ans_eq_image, ans_eq_image, Finset.coe_inj]; decide, ?_⟩
  rw [best_eq_bestF, best_eq_bestF, Ne, Finset.coe_inj]
  decide

end B067.Persistence
