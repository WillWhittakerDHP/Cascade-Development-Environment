import Mathlib

/-!
# Agreement of costs, minimisers and answers under added costs

A type `H` of histories, a cost `f : H → ℕ`, the minimisers `best f` and the present answer
`ans π f = π '' best f`. A continuation is a further cost `g : H → ℕ` added to `f`; it is a function of the history
alone.

* `ans_eq_of_comparisons`: costs that compare every two histories with different answers alike give the same answers.
* `ans_class_iff`: for two families of costs, if any two histories can be isolated by raising all others as high as
  wished, the answers agree throughout iff these comparisons do.  If the others can be raised only up to caps `t` and
  `t'`, a comparison matters only where no cap hides it (`ans_capped_iff`).
* `ans_agree_iff`: the answers agree under every continuation iff the two costs differ by the same amount at any two
  histories with different answers.
* `best_persist_iff`: for nonempty `H`, the minimiser sets agree under every continuation iff the costs differ by an
  integer constant.
* `ans_persist_iff`: the same for answer sets, provided every history has a history with a different answer (`Sep π`);
  `sep_needed` shows that this cannot be dropped.
* `oneShot_best_not_const`, `oneShot_ans_not_best`: equal minimisers without a constant difference of the costs, and
  equal answers with different minimisers.
-/

namespace Cascade.Answer.Field.Persistence

open Set

variable {H : Type*} {α : Type*}

/-- Minimisers of a cost. -/
def best (f : H → ℕ) : Set H := {h | ∀ k, f h ≤ f k}

/-- Present answers: the projection of the minimisers.  This is the answer field `RankedRuns.Field.field` of `π` for the
ranking `f` (`PenalizedFieldBridge.ans_eq_field`). -/
def ans (π : H → α) (f : H → ℕ) : Set α := π '' best f

/-- Every history has a history with a different answer. -/
def Sep (π : H → α) : Prop := ∀ h, ∃ k, π k ≠ π h

/-- The costs differ by an integer constant. -/
def ShiftEq (f f' : H → ℕ) : Prop := ∃ c : ℤ, ∀ h, (f h : ℤ) = f' h + c

lemma best_eq_of_shift {f f' : H → ℕ} (hc : ShiftEq f f') (g : H → ℕ) :
    best (f + g) = best (f' + g) := by
  obtain ⟨c, hc⟩ := hc
  ext h
  change (∀ k, f h + g h ≤ f k + g k) ↔ (∀ k, f' h + g h ≤ f' k + g k)
  refine forall_congr' fun k => ?_
  have := hc h; have := hc k
  omega

lemma shiftEq_of_pairwise [Nonempty H] {f f' : H → ℕ}
    (hp : ∀ h k, (f h : ℤ) - f' h = f k - f' k) : ShiftEq f f' := by
  obtain ⟨h0⟩ := ‹Nonempty H›
  exact ⟨(f h0 : ℤ) - f' h0, fun h => by have := hp h h0; omega⟩

/-! ## Classes of continuations -/

theorem ans_eq_of_comparisons (π : H → α) {f f' : H → ℕ} (h : ∀ h k, π h ≠ π k → (f h ≤ f k ↔ f' h ≤ f' k)) :
    ans π f = ans π f' := by
  have key : ∀ {f f' : H → ℕ}, (∀ h k, π h ≠ π k → (f h ≤ f k ↔ f' h ≤ f' k)) → ans π f ⊆ ans π f' := by
    rintro f f' h _ ⟨x, hx, rfl⟩
    have : Nonempty H := ⟨x⟩
    obtain ⟨k, hk⟩ := WellFounded.has_min (measure f').wf Set.univ ⟨x, trivial⟩
    have hk : ∀ j, f' k ≤ f' j := fun j => not_lt.1 (hk.2 j trivial)
    by_cases e : π k = π x
    · exact ⟨k, hk, e⟩
    · exact ⟨x, fun j => ((h x k (Ne.symm e)).1 (hx k)).trans (hk j), rfl⟩
  exact (key h).antisymm (key fun a b hab => (h a b hab).symm)

/-- If `h` costs at most `k` in one file, and at most every cap `t`, then in the other file it costs at most `k` too, or
some history with its answer is capped at or below `k`.  The costs of `h` and `k` are `p`, `q` in the first file
and `p'`, `q'` in the second. -/
def Carries (π : H → α) (t t' : H → ℕ∞) (h : H) (p q p' q' : ℕ) : Prop :=
  p ≤ q → (∀ j, (p : ℕ∞) ≤ t j) → p' ≤ q' ∨ ∃ j, π j = π h ∧ t' j ≤ q'

theorem ans_capped_iff {Y : Type*} (π : H → α) (u u' : Y → H → ℕ) (t t' : H → ℕ∞) (ht : ∀ y j, (u y j : ℕ∞) ≤ t j)
    (ht' : ∀ y j, (u' y j : ℕ∞) ≤ t' j)
    (raise : ∀ (y : Y) (h k : H) (n : ℕ), ∃ z, u z h = u y h ∧ u z k = u y k ∧ u' z h = u' y h ∧ u' z k = u' y k ∧
      ∀ j, j ≠ h → j ≠ k → min (n : ℕ∞) (t j) ≤ u z j ∧ min (n : ℕ∞) (t' j) ≤ u' z j) :
    (∀ y, ans π (u y) = ans π (u' y)) ↔
      ∀ y h k, π h ≠ π k → Carries π t t' h (u y h) (u y k) (u' y h) (u' y k) ∧
        Carries π t' t h (u' y h) (u' y k) (u y h) (u y k) := by
  have suff : ∀ {f f' : H → ℕ} {t t' : H → ℕ∞}, (∀ j, (f j : ℕ∞) ≤ t j) → (∀ j, (f' j : ℕ∞) ≤ t' j) →
      (∀ h k, π h ≠ π k → Carries π t t' h (f h) (f k) (f' h) (f' k)) → ans π f ⊆ ans π f' := by
    rintro f f' t t' ht ht' H' _ ⟨x, hx, rfl⟩
    have : Nonempty H := ⟨x⟩
    obtain ⟨k, hk⟩ := WellFounded.has_min (measure f').wf Set.univ ⟨x, trivial⟩
    have hk : ∀ j, f' k ≤ f' j := fun j => not_lt.1 (hk.2 j trivial)
    by_cases e : π k = π x
    · exact ⟨k, hk, e⟩
    rcases H' x k (Ne.symm e) (hx k) fun j => (Nat.cast_le.2 (hx j)).trans (ht j) with h | ⟨j, ej, hj⟩
    · exact ⟨x, fun j => h.trans (hk j), rfl⟩
    · exact ⟨j, fun i => (Nat.cast_le.1 ((ht' j).trans hj)).trans (hk i), ej⟩
  have nec : ∀ {f f' : H → ℕ} {t t' : H → ℕ∞} {h k : H} {n : ℕ}, f h ≤ n → f' k < n → π h ≠ π k →
      (∀ j, j ≠ h → j ≠ k → min (n : ℕ∞) (t j) ≤ f j ∧ min (n : ℕ∞) (t' j) ≤ f' j) → ans π f = ans π f' →
      Carries π t t' h (f h) (f k) (f' h) (f' k) := by
    intro f f' t t' h k n hn hn' hne hj e hle hcap
    have hb : h ∈ best f := fun j => by
      by_cases a : j = h
      · rw [a]
      by_cases b : j = k
      · rwa [b]
      exact Nat.cast_le.1 ((le_min (Nat.cast_le.2 hn) (hcap j)).trans (hj j a b).1)
    obtain ⟨x, hx, ex⟩ : π h ∈ ans π f' := e ▸ ⟨h, hb, rfl⟩
    by_cases a : x = h
    · exact .inl (a ▸ hx k)
    by_cases b : x = k
    · exact absurd (b ▸ ex).symm hne
    rcases min_le_iff.1 ((hj x a b).2.trans (Nat.cast_le.2 (hx k))) with h | h
    · exact absurd (Nat.cast_le.1 h) (not_le.2 hn')
    · exact .inr ⟨x, ex, h⟩
  refine ⟨fun e y h k hne => ?_, fun e y => (suff (ht y) (ht' y) fun h k hne => (e y h k hne).1).antisymm
    (suff (ht' y) (ht y) fun h k hne => (e y h k hne).2)⟩
  obtain ⟨z, h1, h2, h1', h2', hz⟩ := raise y h k (u y h + u y k + u' y h + u' y k + 1)
  rw [← h1, ← h2, ← h1', ← h2'] at hz ⊢
  exact ⟨nec (by omega) (by omega) hne hz (e z),
    nec (by omega) (by omega) hne (fun j a b => (hz j a b).symm) (e z).symm⟩

theorem ans_class_iff {Y : Type*} (π : H → α) (u u' : Y → H → ℕ)
    (isolate : ∀ (y : Y) (h k : H) (n : ℕ), ∃ z, u z h = u y h ∧ u z k = u y k ∧ u' z h = u' y h ∧ u' z k = u' y k ∧
      ∀ j, j ≠ h → j ≠ k → n < u z j ∧ n < u' z j) :
    (∀ y, ans π (u y) = ans π (u' y)) ↔
      ∀ y h k, π h ≠ π k → (u y h ≤ u y k ↔ u' y h ≤ u' y k) := by
  rw [ans_capped_iff π u u' ⊤ ⊤ (fun _ _ => le_top) (fun _ _ => le_top) fun y h k n => ?_]
  · simp [Carries, iff_iff_implies_and_implies]
  · obtain ⟨z, h1, h2, h3, h4, hz⟩ := isolate y h k n
    exact ⟨z, h1, h2, h3, h4, fun j a b => ⟨min_le_of_left_le (Nat.cast_le.2 (hz j a b).1.le),
      min_le_of_left_le (Nat.cast_le.2 (hz j a b).2.le)⟩⟩

/-! ## All continuations -/

theorem ans_agree_iff (π : H → α) (f f' : H → ℕ) :
    (∀ g : H → ℕ, ans π (f + g) = ans π (f' + g)) ↔ ∀ h k, π h ≠ π k → (f h : ℤ) - f' h = f k - f' k := by
  classical
  rw [ans_class_iff π (fun g => f + g) (fun g => f' + g) fun g h k n =>
    ⟨fun j => if j = h ∨ j = k then g j else n + 1, by simp, by simp, by simp, by simp,
      fun j a b => by simp [a, b]; omega⟩]
  refine ⟨fun e h k hne => ?_, fun e g h k hne => ?_⟩
  · have hkh : k ≠ h := fun a => hne (a ▸ rfl)
    have a := e (fun j => if j = h then f k else f h) h k hne
    have b := e (fun j => if j = h then f' k else f' h) h k hne
    have c := e (fun j => if j = h then f k else f h) k h hne.symm
    have d := e (fun j => if j = h then f' k else f' h) k h hne.symm
    simp [hkh] at a b c d
    omega
  · have := e h k hne
    simp only [Pi.add_apply]; omega

theorem ans_persist_iff [Nonempty H] (π : H → α) (hs : Sep π) (f f' : H → ℕ) :
    (∀ g : H → ℕ, ans π (f + g) = ans π (f' + g)) ↔ ∃ c : ℤ, ∀ h, (f h : ℤ) = f' h + c := by
  rw [ans_agree_iff]
  refine ⟨fun e => shiftEq_of_pairwise fun h k => ?_, fun ⟨c, hc⟩ h k _ => by rw [hc, hc]; ring⟩
  by_cases hπ : π h = π k
  · obtain ⟨j, hj⟩ := hs h
    exact (e h j hj.symm).trans (e k j (hπ ▸ hj.symm)).symm
  · exact e h k hπ

theorem best_persist_iff [Nonempty H] (f f' : H → ℕ) :
    (∀ g : H → ℕ, best (f + g) = best (f' + g)) ↔ ∃ c : ℤ, ∀ h, (f h : ℤ) = f' h + c := by
  have := ans_agree_iff (id : H → H) f f'
  simp only [ans, image_id] at this
  rw [this]
  refine ⟨fun e => shiftEq_of_pairwise fun h k => ?_, fun ⟨c, hc⟩ h k _ => by rw [hc, hc]; ring⟩
  by_cases a : h = k
  · rw [a]
  · exact e h k a

theorem sep_needed :
    (∀ g : Fin 2 → ℕ, ans (fun _ : Fin 2 => ()) (![0, 1] + g) = ans (fun _ => ()) (![0, 2] + g)) ∧
      ¬ ∃ c : ℤ, ∀ h : Fin 2, ((![0, 1] : Fin 2 → ℕ) h : ℤ) = (![0, 2] : Fin 2 → ℕ) h + c := by
  refine ⟨(ans_agree_iff _ _ _).2 fun _ _ h => absurd rfl h, ?_⟩
  rintro ⟨c, hc⟩
  have a := hc 0; have b := hc 1
  simp at a b
  omega

/-! ## One-shot comparisons are strictly weaker -/

/-- Computable minimiser set on a finite type. -/
def bestF [Fintype H] [DecidableEq H] (f : H → ℕ) : Finset H :=
  Finset.univ.filter fun h => ∀ k, f h ≤ f k

lemma best_eq_bestF [Fintype H] [DecidableEq H] (f : H → ℕ) : best f = ↑(bestF f) := by
  ext h; simp [best, bestF]

lemma ans_eq_image [Fintype H] [DecidableEq H] [DecidableEq α] (π : H → α) (f : H → ℕ) :
    ans π f = ↑((bestF f).image π) := by
  rw [ans, best_eq_bestF, Finset.coe_image]

theorem oneShot_best_not_const :
    best (![0, 1, 1] : Fin 3 → ℕ) = best ![0, 1, 2] ∧
      ¬ ∃ c : ℤ, ∀ h : Fin 3, ((![0, 1, 1] : Fin 3 → ℕ) h : ℤ) = (![0, 1, 2] : Fin 3 → ℕ) h + c := by
  refine ⟨by rw [best_eq_bestF, best_eq_bestF, Finset.coe_inj]; decide, ?_⟩
  rintro ⟨c, hc⟩
  have a := hc 1; have b := hc 2
  simp at a b
  omega

theorem oneShot_ans_not_best :
    ans (![true, true, false] : Fin 3 → Bool) ![0, 1, 1] =
        ans (![true, true, false] : Fin 3 → Bool) ![1, 0, 1] ∧
      best (![0, 1, 1] : Fin 3 → ℕ) ≠ best ![1, 0, 1] := by
  refine ⟨by rw [ans_eq_image, ans_eq_image, Finset.coe_inj]; decide, ?_⟩
  rw [best_eq_bestF, best_eq_bestF, Ne, Finset.coe_inj]
  decide

end Cascade.Answer.Field.Persistence
