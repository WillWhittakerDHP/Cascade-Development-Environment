import CascadeMemory.Excursion.Hiding.ProbeLimits
import CascadeMemory.Settling.Policies.KonigBridge

/-!
# Finding the cost of one passage by asking about routes

The unknown is one passage between two accessible ports, of weight `n ≥ 1`, or no passage at all.  A policy chooses each
question, a bounded route question in a context of its choice, from the answers so far.  If the passage is known to be
present, asking for a route within `1, 2, 4, …` until the first yes and then halving the interval finds `n` after at
most `max 1 (2 * clog₂ n)` questions (`search_finds`).  No bound on the number of yes-or-no answers, whatever the
questions, serves every `n` (`no_uniform_bound`).  If the passage may be absent, a policy that stops when it is absent
gives the same answer for every large weight (`absent_or_heavy`), so none is right in every case.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.AdaptiveProbes

open Cascade.Excursion Passage Interfaces ProbeLimits
open Settling.Policies

variable {V Y ι : Type}

/-- What the answers so far say: `lo < n`, and if `found`, then `n ≤ lo + w`; the next question asks for a bound of
`lo + w` until `found`, and of `lo + w / 2` afterwards. -/
structure Bracket where
  lo : ℕ
  w : ℕ
  found : Bool

def Bracket.next (s : Bracket) : ℕ ⊕ ℕ :=
  if s.found then if s.w ≤ 1 then .inr (s.lo + 1) else .inl (s.lo + s.w / 2) else .inl (s.lo + s.w)

def Bracket.update (s : Bracket) (yes : Bool) : Bracket :=
  if s.found then ⟨if yes then s.lo else s.lo + s.w / 2, s.w / 2, true⟩
  else if yes then ⟨s.lo, s.w, true⟩ else ⟨s.lo + s.w, s.lo + s.w, false⟩

/-- Ask for the bounds `1, 2, 4, …` until the first yes, then halve. -/
def search : Closure.Policy ℕ ℕ := fun r => (r.foldl Bracket.update ⟨0, 1, false⟩).next

open scoped Classical in
theorem search_finds {n : ℕ} (hn : 1 ≤ n) (a b : V) :
    search (Closure.run
      (fun ℓ (n : ℕ) => decide (RouteW (union none (edge n a b)) (· = a) (· = b) ℓ)) search n
      (max 1 (2 * Nat.clog 2 n))) = .inr n := by
  set t : ℕ → ℕ → Bool := fun ℓ n => decide (RouteW (union none (edge n a b)) (· = a) (· = b) ℓ)
  have ht ℓ : t ℓ n = decide (n ≤ ℓ) := decide_eq_decide.2 (route_edge_iff hn a b ℓ)
  let s (k : ℕ) := (Closure.run t search n k).foldl Bracket.update ⟨0, 1, false⟩
  have hs k {ℓ} (h : (s k).next = .inl ℓ) : s (k + 1) = (s k).update (decide (n ≤ ℓ)) := by
    have h' : search (Closure.run t search n k) = .inl ℓ := h
    simp only [s, Closure.run, h', List.foldl_append, ht, List.foldl_cons, List.foldl_nil]
  have grow : ∀ k ≤ Nat.clog 2 n, s k = ⟨2 ^ k / 2, 2 ^ k - 2 ^ k / 2, false⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := (Nat.lt_clog_iff_pow_lt one_lt_two).1 hk
      have h3 : 2 ^ k / 2 + (2 ^ k - 2 ^ k / 2) = 2 ^ k := Nat.add_sub_cancel' (Nat.div_le_self ..)
      have h4 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
      have h5 : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
      rw [hs k (by rw [h1]; rfl), h1]
      simp [Bracket.update, h3, h4, h5, h2]
  have halve : ∀ i k lo, s k = ⟨lo, 2 ^ i, true⟩ → lo < n → n ≤ lo + 2 ^ i → s (k + i) = ⟨n - 1, 1, true⟩ := by
    intro i
    induction i with
    | zero => intro k lo h h1 h2; rw [Nat.add_zero, h]; simp at h2 ⊢; omega
    | succ i ih =>
      intro k lo h h1 h2
      have h3 : 2 ^ (i + 1) / 2 = 2 ^ i := by omega
      have h4 := Nat.one_le_two_pow (n := i)
      have h5 := hs k (ℓ := lo + 2 ^ i) (by rw [h]; simp [Bracket.next, h3])
      rw [h] at h5
      simp only [Bracket.update, h3, if_true] at h5
      rw [show k + (i + 1) = k + 1 + i by omega]
      by_cases h6 : n ≤ lo + 2 ^ i
      · exact ih _ lo (by simpa [h6] using h5) h1 h6
      · exact ih _ (lo + 2 ^ i) (by simpa [h6] using h5) (by omega) (by omega)
  have hj := grow _ le_rfl
  have hn' := Nat.le_pow_clog one_lt_two n
  suffices s (max 1 (2 * Nat.clog 2 n)) = ⟨n - 1, 1, true⟩ by
    change (s _).next = _
    rw [this]; simp [Bracket.next]; omega
  cases hc : Nat.clog 2 n with
  | zero =>
    rw [hc] at hj hn'
    refine halve 0 1 0 ?_ (by omega) (by simpa using hn')
    rw [hs 0 (by rw [hj]; rfl), hj]; simpa [Bracket.update] using hn'
  | succ j =>
    rw [hc] at hj hn'
    have h1 := (Nat.lt_clog_iff_pow_lt (x := n) (y := j) one_lt_two).1 (by omega)
    have h2 : 2 ^ (j + 1) / 2 = 2 ^ j := by omega
    have h3 : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by omega
    rw [h2, h3] at hj
    rw [show max 1 (2 * (j + 1)) = j + 1 + 1 + j by omega]
    refine halve j _ (2 ^ j) ?_ h1 (by omega)
    rw [hs (j + 1) (by rw [hj]; rfl), hj]
    simp [Bracket.update]; omega

/-- The answer to the question `e = (C, S, T, ℓ)`, whether a route goes from `S` to `T` within `ℓ` through `C` and the
unknown passage from `a` to `b`, which is absent for `none`. -/
noncomputable def answer (a b : V) (e : WRel V × (V → Prop) × (V → Prop) × ℕ) (o : Option ℕ) : Bool :=
  open scoped Classical in decide (RouteW (union e.1 (o.elim none (edge · a b))) e.2.1 e.2.2.1 e.2.2.2)

theorem absent_or_heavy (a b : V) (p : Closure.Policy (WRel V × (V → Prop) × (V → Prop) × ℕ) Y)
    (k : ℕ) : ∃ N, ∀ n ≥ N, Closure.run (answer a b) p (some n) k =
      Closure.run (answer a b) p Option.none k := by
  induction k with
  | zero => exact ⟨0, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    cases hp : p (Closure.run (answer a b) p Option.none k) with
    | inr y => exact ⟨N, fun n hn => by simp only [Closure.run, hN n hn, hp]⟩
    | inl e =>
      obtain ⟨M, hM⟩ := finite_menu_blind a b [e]
      refine ⟨max N M, fun n hn => ?_⟩
      have h : answer a b e (some n) = answer a b e Option.none :=
        decide_eq_decide.2 ((hM n (le_of_max_le_right hn) e (by simp)).trans
          (route_union_iff_of_heavy fun _ _ _ h => h.elim).symm)
      simp only [Closure.run, hN n (le_of_max_le_left hn), hp, h]

theorem no_uniform_bound (t : ι → ℕ → Bool) (p : Closure.Policy ι ℕ) (k : ℕ) :
    ∃ n ≥ 1, p (Closure.run t p n k) ≠ .inr n := by
  by_contra! h
  have hl : ∀ n k, (Closure.run t p n k).length ≤ k := fun n k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => simp only [Closure.run]; split <;> grind
  refine Set.infinite_range_of_injective (f := fun n => Closure.run t p (n + 1) k)
    (fun m n e => ?_) ((List.finite_length_le Bool k).subset (Set.range_subset_iff.2 fun n => hl _ k))
  have := (h (m + 1) (by omega)).symm.trans ((congrArg p e).trans (h (n + 1) (by omega)))
  simpa using this

end Cascade.Excursion.Hiding.AdaptiveProbes
