import CascadeMemory.Withdrawal.LayeredPaths.OneWayMessages
import CascadeMemory.Combinatorics.RectangleCover.SpernerNumber
import Mathlib.Data.Nat.Choose.Central

/-!
# How many withdrawal-indexed profiles layered left sides have

A left side with `n` links and `k` values at every layer is a table of blocker sets over `r` reports.  There are at most
`2 ^ ((r + 1) * n * k ^ 2)` tables, so sending the table answers every withdrawal in that many bits
(`encard_profile_le`).  Conversely `n * (k - 2)` layer-value pairs can be given incomparable sets of `p` reports once
`n * (k - 2) ≤ p.choose (p / 2)`, and then with `r = 2 * p + d` reports there are at least
`2 ^ ((n - 2) * (k - 2) ^ 2 * d)` profiles (`le_encard_profile`); so for `n, k ≥ 3` and `r ≥ 8 * Nat.clog 2 (n * k)` the
number of profiles is at least `2 ^ (n * k ^ 2 * r / 54)` (`two_pow_le_encard_profile_pow`).  By `exists_message_iff`
the number of profiles is the least number of values of a message that answers every withdrawal.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths

open Finset

variable {n : ℕ} {ρ K : Type*}

/-- The layered path with the same values `K` at every layer and the transitions of the table `T`: `none` for an
impossible one, otherwise its blocker set. -/
abbrev ofTable {K : Type} [Fintype K] [DecidableEq K] (T : Fin n → K → K → Option (Finset ρ)) (lo ro : K) :
    Layered n ρ where
  V := fun _ => K
  poss := fun i x y => (T i x y).isSome
  B := fun i x y => (T i x y).getD ∅
  lo := lo
  ro := ro

/-- The values of the last layer that are reached from `lo` under each withdrawal. -/
def profile {K : Type} [Fintype K] [DecidableEq K] (lo : K) (T : Fin n → K → K → Option (Finset ρ))
    (W : Finset ρ) : Set K :=
  {t | (ofTable T lo t).Avail W}

theorem encard_profile_le {K : Type} [Fintype K] [DecidableEq K] [Fintype ρ] (lo : K) :
    (Set.range (profile (n := n) (ρ := ρ) lo)).encard ≤
      (2 ^ ((Fintype.card ρ + 1) * n * Fintype.card K ^ 2) : ℕ) := by
  classical
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Nat.cast_le]
  simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_finset, Fintype.card_fin]
  calc _ ≤ (((2 ^ (Fintype.card ρ + 1)) ^ Fintype.card K) ^ Fintype.card K) ^ n := by
        gcongr
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := Fintype.card ρ)
        omega
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf

section Lower

variable {X δ : Type} [Fintype X] [DecidableEq X] {p : ℕ}

/-- `inl false` and `inl true` keep their value freely.  Entering `x` from `inl false`, and leaving it for `inl true`,
at link `i` is blocked by the entry and the exit reports `E (i, x)`; the link `x → y` by the reports `B i x y`. -/
def gated (E : Fin n × X → Finset (Fin p)) (B : Fin n → X → X → Finset δ) (i : Fin n) :
    Bool ⊕ X → Bool ⊕ X → Option (Finset (Fin p ⊕ Fin p ⊕ δ))
  | .inl a, .inl b => if a = b then some ∅ else none
  | .inl false, .inr y => some (disjSum (E (i, y)) (disjSum ∅ ∅))
  | .inl true, .inr _ | .inr _, .inl false => none
  | .inr x, .inl true => some (disjSum ∅ (disjSum (E (i, x)) ∅))
  | .inr x, .inr y => some (disjSum ∅ (disjSum ∅ (B i x y)))

private theorem blocks_subset {α β γ : Type*} {s s' : Finset α} {t t' : Finset β} {u u' : Finset γ} :
    s.disjSum (t.disjSum u) ⊆ s'.disjSum (t'.disjSum u') ↔ s ⊆ s' ∧ t ⊆ t' ∧ u ⊆ u' := by
  simp [subset_iff]

theorem mem_profile_gated {E : Fin n × X → Finset (Fin p)} (hE : ∀ a b, E a ⊆ E b → a = b)
    (B : Fin n → X → X → Finset δ) {h i j : Fin n} (hi : (i : ℕ) = h + 1) (hj : (j : ℕ) = i + 1) (x y : X)
    (D : Finset δ) :
    .inl true ∈ profile (.inl false) (gated E B) ((E (h, x)).disjSum ((E (j, y)).disjSum D)) ↔ B i x y ⊆ D := by
  constructor
  · rintro ⟨q, hq, h0, hn⟩
    have inv : ∀ l : Fin (n + 1), q l = .inl false ∨ ((l : ℕ) = i ∧ q l = .inr x) ∨
        ((l : ℕ) = i + 1 ∧ ∃ z, q l = .inr z ∧ B i x z ⊆ D) ∨ ((i : ℕ) + 1 < l ∧ ∃ z, q l = .inr z) ∨ B i x y ⊆ D := by
      intro l
      induction l using Fin.induction with
      | zero => exact .inl h0
      | succ m ih =>
        have hm := hq m
        have key {l l' : Fin n} {z z' : X} (h' : E (l, z) ⊆ E (l', z')) : (l : ℕ) = l' ∧ z = z' := by
          simpa [Fin.ext_iff] using hE _ _ h'
        rcases ih with e | ⟨e', e⟩ | ⟨e', z, e, hz⟩ | ⟨e', z, e⟩ | e
        all_goals first | exact .inr (.inr (.inr (.inr e))) | rw [e] at hm
        all_goals
          rcases hs : q m.succ with (_ | _) | w <;> rw [hs] at hm <;>
          simp [gated, blocks_subset, -disjSum_empty, -empty_disjSum] at hm ⊢
        · exact .inl ⟨by have := (key hm).1; omega, (key hm).2⟩
        · have := (key hm).1; simp at e'; omega
        · obtain rfl : m = i := Fin.ext e'
          exact .inr (.inl ⟨rfl, hm⟩)
        · obtain ⟨-, rfl⟩ := key hm; exact hz
        · exact .inr (.inr (.inl (Fin.lt_def.2 (by simp at e'; omega))))
        · have := (key hm).1; simp at e'; omega
        · exact .inr (.inr (.inl (Fin.lt_def.2 (by simp at e'; omega))))
    rcases inv (Fin.last n) with e | ⟨_, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, e⟩ | e
    · exact absurd (hn.symm.trans e) (by simp)
    · exact absurd (hn.symm.trans e) (by simp)
    · exact absurd (hn.symm.trans e) (by simp)
    · exact absurd (hn.symm.trans e) (by simp)
    · exact e
  · intro hB
    refine ⟨fun l => if (l : ℕ) < i then .inl false else if (l : ℕ) = i then .inr x else if (l : ℕ) = j then .inr y
      else .inl true, fun m => ?_, ?_, ?_⟩
    · rcases (by omega : (m : ℕ) < h ∨ m = h ∨ m = i ∨ m = j ∨ (j : ℕ) < m) with h' | rfl | rfl | rfl | h'
      · simp [gated, show (m : ℕ) < i by omega, show (m : ℕ) + 1 < i by omega]
      · simp [gated, blocks_subset, hi, -disjSum_empty, -empty_disjSum]
      · simp [gated, blocks_subset, hj, hB, -disjSum_empty, -empty_disjSum]
      · simp [gated, blocks_subset, hj, show ¬ (i : ℕ) + 1 + 1 < i by omega, show ¬ (i : ℕ) + 1 + 1 = i by omega,
          -disjSum_empty, -empty_disjSum]
      · simp [gated, show ¬ (m : ℕ) < i by omega, show ¬ (m : ℕ) = i by omega, show ¬ (m : ℕ) = j by omega,
          show ¬ (m : ℕ) + 1 < i by omega, show ¬ (m : ℕ) + 1 = i by omega, show ¬ (m : ℕ) + 1 = j by omega]
    · simp [hi]
    · have := j.isLt
      simp [show ¬ n < i by omega, show ¬ n = i by omega, show ¬ n = j by omega]

theorem le_encard_profile {q : ℕ} [Fintype δ] (h : (q + 2) * Fintype.card X ≤ p.choose (p / 2)) :
    (2 ^ (q * Fintype.card X ^ 2 * Fintype.card δ) : ℕ) ≤
      (Set.range (profile (n := q + 2) (ρ := Fin p ⊕ Fin p ⊕ δ) (.inl false : Bool ⊕ X))).encard := by
  classical
  obtain ⟨f, hf⟩ := (Combinatorics.RectangleCover.OffDiagonal.antichainOf_iff _ p).2 h
  let e := Fintype.equivFinOfCardEq (α := Fin (q + 2) × X) (n := (q + 2) * Fintype.card X) (by simp)
  have hE : ∀ a b, f (e a) ⊆ f (e b) → a = b := fun a b hab => e.injective (by_contra fun hne => hf _ _ hne hab)
  let ext (B : Fin q → X → X → Finset δ) (i : Fin (q + 2)) : X → X → Finset δ :=
    if hi : 0 < (i : ℕ) ∧ (i : ℕ) < q + 1 then B ⟨i - 1, by omega⟩ else fun _ _ => ∅
  have inj : Function.Injective fun B => profile (.inl false) (gated (fun a => f (e a)) (ext B)) := by
    intro B B' hBB
    funext i x y
    have key (D : Finset δ) : B i x y ⊆ D ↔ B' i x y ⊆ D := by
      have hi (B) : ext B i.succ.castSucc x y = B i x y := by simp [ext]
      rw [← hi B, ← hi B', ← mem_profile_gated hE (h := i.castSucc.castSucc) (j := i.succ.succ) _ (by simp) (by simp),
        ← mem_profile_gated hE (h := i.castSucc.castSucc) (j := i.succ.succ) _ (by simp) (by simp)]
      exact iff_of_eq (congrArg (Sum.inl true ∈ ·) (congrFun hBB _))
    exact ((key _).2 subset_rfl).antisymm ((key _).1 subset_rfl)
  calc _ = (Set.range fun B => profile (.inl false) (gated (fun a => f (e a)) (ext B))).encard := by
        rw [inj.encard_range, ENat.card_eq_coe_fintype_card]
        simp only [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, ← pow_mul]
        congr 2
        ring
    _ ≤ _ := Set.encard_le_encard (by rintro _ ⟨B, rfl⟩; exact ⟨_, rfl⟩)

end Lower

theorem encard_profile_le_of_embedding {ρ ρ' : Type*} {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K']
    [DecidableEq K'] (e : K ≃ K') (f : ρ ↪ ρ') (lo : K) :
    (Set.range (profile (n := n) (ρ := ρ) lo)).encard ≤ (Set.range (profile (n := n) (ρ := ρ') (e lo))).encard := by
  refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (fun P W => e ⁻¹' P (W.map f)) _)
  rintro _ ⟨T, rfl⟩
  refine ⟨_, ⟨fun i x y => (T i (e.symm x) (e.symm y)).map (Finset.map f), rfl⟩, ?_⟩
  have key (o : Option (Finset ρ)) (W : Finset ρ) :
      ((o.map (Finset.map f)).isSome ∧ (o.map (Finset.map f)).getD ∅ ⊆ W.map f) ↔ o.isSome ∧ o.getD ∅ ⊆ W := by
    cases o <;> simp [Finset.map_subset_map]
  funext W
  ext t
  constructor
  · rintro ⟨p, hp, h0, hn⟩
    exact ⟨fun l => e.symm (p l), fun i => (key _ _).1 (hp i), e.symm_apply_eq.2 h0, e.symm_apply_eq.2 hn⟩
  · rintro ⟨p, hp, h0, hn⟩
    refine ⟨fun l => e (p l), fun i => (key _ _).2 ?_, congrArg e h0, congrArg e hn⟩
    simpa using hp i

theorem two_pow_le_encard_profile_pow {K : Type} [Fintype ρ] [Fintype K] [DecidableEq K]
    (hn : 3 ≤ n) (hk : 3 ≤ Fintype.card K) (hr : 8 * Nat.clog 2 (n * Fintype.card K) ≤ Fintype.card ρ) (lo : K) :
    (2 ^ (n * Fintype.card K ^ 2 * Fintype.card ρ) : ℕ) ≤
      (Set.range (profile (n := n) (ρ := ρ) lo)).encard ^ 54 := by
  classical
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x, Fintype.card K = x + 2 := ⟨Fintype.card K - 2, by omega⟩
  set m := Nat.clog 2 ((q + 2) * Fintype.card K) with hm
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card ρ = 4 * m + c := ⟨Fintype.card ρ - 4 * m, by omega⟩
  have hb : ∀ m : ℕ, 2 ^ m ≤ m.centralBinom := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      refine Nat.le_of_mul_le_mul_left ?_ m.succ_pos
      rw [Nat.succ_mul_centralBinom_succ, pow_succ]
      nlinarith
  have hp : (q + 2) * Fintype.card (Fin x) ≤ (2 * m).choose (2 * m / 2) := by
    rw [Nat.mul_div_cancel_left _ two_pos, Fintype.card_fin]
    exact le_trans (by rw [hx]; gcongr; omega) ((Nat.le_pow_clog one_lt_two _).trans (hb m))
  let e₀ : Bool ⊕ Fin x ≃ K := Fintype.equivOfCardEq (by simp [hx]; omega)
  let e := e₀.trans (Equiv.swap (e₀ (.inl false)) lo)
  have he : e (.inl false) = lo := by simp [e]
  let f : Fin (2 * m) ⊕ Fin (2 * m) ⊕ Fin c ≃ ρ := Fintype.equivOfCardEq (by simp [hc]; omega)
  have h := (le_encard_profile (δ := Fin c) hp).trans (encard_profile_le_of_embedding e f.toEmbedding _)
  rw [he] at h
  refine le_trans ?_ (pow_le_pow_left₀ zero_le h 54)
  rw [← Nat.cast_pow, Nat.cast_le, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  simp only [Fintype.card_fin]
  rw [hx, hc]
  have h1 : q + 2 ≤ 3 * q := by omega
  have h2 : x + 2 ≤ 3 * x := by omega
  have h3 : 4 * m + c ≤ 2 * c := by omega
  calc _ ≤ (3 * q) * (3 * x) ^ 2 * (2 * c) := by gcongr
    _ = _ := by ring

end Cascade.Withdrawal.LayeredPaths
