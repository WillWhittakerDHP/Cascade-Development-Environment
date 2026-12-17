import B050.Remedy

/-!
# B050 — a remedy invisible in every finite record: the drawers

Cases: `none` (empty cabinet) or `some m` (the token is in drawer `m`, `m : ℕ`). Test `i` opens
drawer `i`. Question: is there a token in an even drawer? The warrant "a token exists" confines the
cases to `Set.range some`.

* `no_strategy_settles_warranted`: no well-founded adaptive strategy (`Strat`, any allowance) settles
  even the warranted family. Every `Strat` over two-valued tests has a finite all-miss branch.
* `search_settles_eventually`: the search in order, a policy on finite histories that may run
  forever, settles every warranted case eventually.
* `no_policy_settles_unwarranted`: without the warrant no policy settles eventually: the empty cabinet
  must stop after finitely many misses, where an even and an odd unopened drawer share its record.
* `run_none_eq_run_some`: the empty cabinet's record at every finite stage is also the record of
  some (indeed all but finitely many) warranted cases: the warrant changes no finite record.
-/

namespace B050.Drawer

open B050.Remedy
open A009.Settle

abbrev Case := Option ℕ

def t (i : ℕ) (c : Case) : Bool := decide (c = some i)

def ans : Case → Bool
  | none => false
  | some m => decide (Even m)

def R (c : Case) (b : Bool) : Prop := b = ans c

/-- The warrant: a token exists. -/
def W : Set Case := Set.range some

/-! ## Well-founded strategies cannot settle, even with the warrant -/

theorem strat_tail (σ : Strat ℕ Bool Bool) :
    ∃ N : ℕ, ∀ Γ : Set Case, settles R t σ Γ → ∀ m m', N ≤ m → N ≤ m' →
      some m ∈ Γ → some m' ∈ Γ → ans (some m) = ans (some m') := by
  induction σ with
  | stop y =>
      refine ⟨0, fun Γ hs m m' _ _ hm hm' => ?_⟩
      have a := hs _ hm; have b := hs _ hm'
      simp only [R] at a b; rw [← a, ← b]
  | ask i k ih =>
      obtain ⟨N, hN⟩ := ih false
      refine ⟨max N (i + 1), fun Γ hs m m' hm1 hm2 hmΓ hm'Γ => ?_⟩
      have hi : ∀ j, max N (i + 1) ≤ j → t i (some j) = false := by
        intro j hj; simp [t]; omega
      exact hN (cell t Γ i false) (hs false) m m' (le_of_max_le_left hm1) (le_of_max_le_left hm2)
        ⟨hmΓ, hi m hm1⟩ ⟨hm'Γ, hi m' hm2⟩

theorem no_strategy_settles_warranted (σ : Strat ℕ Bool Bool) : ¬ settles R t σ W := by
  intro hs
  obtain ⟨N, hN⟩ := strat_tail σ
  have := hN W hs (2 * N) (2 * N + 1) (by omega) (by omega) ⟨_, rfl⟩ ⟨_, rfl⟩
  simp [ans, Nat.even_add_one] at this

/-- Hence no allowance, however large, suffices with the warrant. -/
theorem not_settleable_warranted (A : Set ℕ) (n : ℕ) : ¬ Settleable R t A n W := by
  rintro ⟨σ, -, hs⟩; exact no_strategy_settles_warranted σ hs

/-! ## Policies on finite records: inquiries that may run forever -/

/-- A policy reads the record of outcomes so far and either opens a drawer or answers. -/
def Policy := List Bool → ℕ ⊕ Bool

/-- The record after `k` steps of policy `p` on case `c` (it stays put once `p` answers). -/
def run (p : Policy) (c : Case) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
      match p (run p c k) with
      | .inl i => run p c k ++ [t i c]
      | .inr _ => run p c k

/-- `p` settles `Γ` eventually: every case reaches an answer acceptable for every case of `Γ` with
the same record. -/
def SettlesEventually (p : Policy) (Γ : Set Case) : Prop :=
  ∀ c ∈ Γ, ∃ k y, p (run p c k) = .inr y ∧ ∀ c' ∈ Γ, run p c' k = run p c k → R c' y

/-- The drawers the policy opens on the empty cabinet's record during the first `k` steps. -/
def opened (p : Policy) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (opened p k) (match p (run p none k) with | .inl i => i + 1 | .inr _ => 0)

theorem run_some_eq_none (p : Policy) :
    ∀ k m, opened p k ≤ m → run p (some m) k = run p none k
  | 0, _, _ => rfl
  | k + 1, m, hm => by
      have hk : opened p k ≤ m := le_trans (le_max_left _ _) hm
      have ih := run_some_eq_none p k m hk
      simp only [run, ih]
      cases h : p (run p none k) with
      | inl i =>
          have : i + 1 ≤ m := by
            have := le_max_right (opened p k)
              (match p (run p none k) with | .inl i => i + 1 | .inr _ => 0)
            simp only [opened, h] at hm this ⊢; omega
          have h1 : t i (some m) = false := by simp [t]; omega
          have h2 : t i none = false := by simp [t]
          simp [h1, h2]
      | inr y => rfl

/-- The warrant is invisible in every finite record: whatever the policy and the stage, the empty
cabinet's record is the record of a warranted case (all but finitely many, in fact). -/
theorem run_none_eq_run_some (p : Policy) (k : ℕ) : ∃ c ∈ W, run p c k = run p none k :=
  ⟨some (opened p k), ⟨_, rfl⟩, run_some_eq_none p k _ le_rfl⟩

/-- Without the warrant, no policy settles eventually. -/
theorem no_policy_settles_unwarranted (p : Policy) : ¬ SettlesEventually p Set.univ := by
  intro h
  obtain ⟨k, y, -, hy⟩ := h none trivial
  set N := opened p k
  have a := hy (some (2 * N)) trivial (run_some_eq_none p k _ (by omega))
  have b := hy (some (2 * N + 1)) trivial (run_some_eq_none p k _ (by omega))
  simp only [R, ans] at a b
  rw [a] at b; simp [Nat.even_add_one] at b

/-! ## The search in order settles every warranted case -/

/-- Open drawers `0, 1, 2, …`; on the first hit, at record length `j + 1`, answer whether `j` is
even. -/
def search : Policy := fun h =>
  if true ∈ h then .inr (decide (Even (h.length - 1))) else .inl h.length

theorem run_search_before (m : ℕ) : ∀ k, k ≤ m → run search (some m) k = List.replicate k false
  | 0, _ => rfl
  | k + 1, hk => by
      have ih := run_search_before m k (by omega)
      simp only [run, ih, search]
      have : true ∉ List.replicate k false := by simp
      simp only [this, if_false, List.length_replicate]
      have : t k (some m) = false := by simp [t]; omega
      rw [this, List.replicate_succ']

theorem run_search_hit (m : ℕ) :
    run search (some m) (m + 1) = List.replicate m false ++ [true] := by
  simp only [run, run_search_before m m le_rfl, search]
  have : true ∉ List.replicate m false := by simp
  simp [this, t]

theorem search_settles_eventually : SettlesEventually search W := by
  rintro _ ⟨m, rfl⟩
  refine ⟨m + 1, decide (Even m), ?_, ?_⟩
  · rw [run_search_hit]; simp [search]
  · rintro _ ⟨m', rfl⟩ hrec
    -- the record pins down `m'`
    rw [run_search_hit] at hrec
    have hm' : m' = m := by
      rcases lt_trichotomy m' m with hlt | heq | hgt
      · -- m' < m: the search hits m' first, then stops; its record has a `true` at position m'
        exfalso
        have hstop : ∀ j, m' + 1 ≤ j → run search (some m') j = run search (some m') (m' + 1) := by
          intro j hj
          induction j with
          | zero => omega
          | succ j ihj =>
              rcases Nat.lt_or_ge j (m' + 1) with hj' | hj'
              · have : j = m' := by omega
                subst this; rfl
              · rw [← ihj hj']
                simp only [run]
                rw [ihj hj', run_search_hit]
                simp [search]
        rw [hstop (m + 1) (by omega), run_search_hit] at hrec
        have := congrArg List.length hrec
        simp at this; omega
      · exact heq
      · exfalso
        rw [run_search_before m' (m + 1) (by omega)] at hrec
        have : true ∈ List.replicate (m + 1) false := by rw [hrec]; simp
        simp at this
    subst hm'; rfl

end B050.Drawer
