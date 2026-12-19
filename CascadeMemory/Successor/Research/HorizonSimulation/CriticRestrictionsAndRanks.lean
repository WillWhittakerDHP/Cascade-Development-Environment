import Research.HorizonSimulation.Certificates

/-!
# Critic probe for ekeen34e (B068, critic-1)

1. `IsSimFull`: alternating simulation with no restriction on the matched choice.  Both
   restrictions built into `IsSim` (admitted responses, nonempty responses) are load-bearing for
   `V_eq_L_iff_star_isSim`: `EmptyChoice` and `ExitAdm` have `V = L` (so the restricted `IsSim`
   holds for `hle (star M)`) while `hle (star M)` is not an unrestricted simulation.
   Conversely, under `IsSimFull` the inclusion in `hle` needs no `NoEmptyResp`
   (`simFull_le_hle`): the hypothesis of `sim_le_hle` is the price of the nonempty restriction.
2. General finite-rank lemma behind the card's "combined reading":
   `not_mem_L_iff_finite_rank` (s ∉ L iff some ordinal ranking certifies s with a finite rank)
   and `mem_L_diff_V_iff` (s ∈ L ∖ V iff s is lost and every ranking certifying it gives rank ≥ ω).
-/

set_option autoImplicit false

namespace HorizonSimulationCritic

open B040.ChoicePredecessor HorizonSimulation Ordinal

section General

variable {S C : Type} (M : ChoiceSys S C)

/-- Unrestricted alternating simulation: every enabled choice of `x` is matched. -/
def IsSimFull (R : S → S → Prop) : Prop :=
  ∀ x y, R x y → x ∈ M.adm → ∀ c, M.en x c →
    ∃ c', M.en y c' ∧ ∀ y' ∈ M.resp y c', ∃ x' ∈ M.resp x c, R x' y'

theorem isSim_of_isSimFull {R : S → S → Prop} (h : IsSimFull M R) : IsSim M R :=
  fun x y hxy hx c hc _ _ => h x y hxy hx c hc

/-- Under the unrestricted notion, simulations lie below `hle` with no `NoEmptyResp`. -/
theorem simFull_le_hle {R : S → S → Prop} (hR : IsSimFull M R)
    (ha : AdmPres M R) : ∀ x y, R x y → hle M x y := by
  intro x y hxy n
  induction n generalizing x y with
  | zero => exact ha x y hxy
  | succ n ih =>
    change x ∈ P M (iter M n) → y ∈ P M (iter M n)
    rintro ⟨hx, c, hc, hr⟩
    obtain ⟨c', hc', hsim⟩ := hR x y hxy hx c hc
    refine ⟨ha x y hxy hx, c', hc', fun y' hy' => ?_⟩
    obtain ⟨x', hx', hR'⟩ := hsim y' hy'
    exact ih x' y' hR' (hr hx')

/-- A finite ordinal rank `≤ n` in any ranking certificate forces loss by horizon `n + 1`. -/
theorem not_mem_iter_of_rank_le {W : Set S} {ρ : S → Ordinal.{0}} (h : IsRanking M W ρ) :
    ∀ n : ℕ, ∀ w ∈ W, ρ w ≤ n → w ∉ iter M (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro w hw hρ hmem
    change w ∈ P M (iter M 0) at hmem
    obtain ⟨ha, c, hc, -⟩ := hmem
    obtain ⟨w', -, -, hlt⟩ := h w hw ha c hc
    have h0 : ρ w' < ((0 : ℕ) : Ordinal.{0}) := lt_of_lt_of_le hlt hρ
    simp at h0
  | succ m ih =>
    intro w hw hρ hmem
    change w ∈ P M (iter M (m + 1)) at hmem
    obtain ⟨ha, c, hc, hr⟩ := hmem
    obtain ⟨w', hw', hw'W, hlt⟩ := h w hw ha c hc
    have h1 : ρ w' < (m : Ordinal.{0}) + 1 := by
      have := lt_of_lt_of_le hlt hρ
      push_cast at this
      exact this
    have h2 : ρ w' ≤ m := Order.lt_add_one_iff.1 h1
    exact ih w' hw'W h2 (hr hw')

/-- The least horizon a state fails. -/
noncomputable def finRank (s : S) : ℕ := sInf {n | s ∉ iter M n}

theorem finRank_spec {s : S} (hs : s ∉ L M) : s ∉ iter M (finRank M s) := by
  have h : ∃ n, s ∉ iter M n := by
    by_contra h
    push Not at h
    exact hs ((mem_L_iff M).2 h)
  exact Nat.sInf_mem (show ({n | s ∉ iter M n} : Set ℕ).Nonempty from h)

theorem finRank_le {s : S} {n : ℕ} (hn : s ∉ iter M n) : finRank M s ≤ n := Nat.sInf_le hn

/-- The complement of `L` is certified by the ℕ-valued rank `finRank`. -/
theorem natRanking_compl_L :
    IsCert M (L M)ᶜ (fun a b => finRank M a < finRank M b) := by
  intro w hw ha c hc
  have hk := finRank_spec M hw
  rcases hkw : finRank M w with _ | j
  · rw [hkw] at hk; exact absurd ha hk
  · rw [hkw] at hk
    change w ∉ P M (iter M j) at hk
    obtain ⟨w', hw', hw'n⟩ := (not_mem_P_iff M ha).1 hk c hc
    refine ⟨w', hw', fun hL => hw'n ((mem_L_iff M).1 hL j), ?_⟩
    show finRank M w' < finRank M w
    rw [hkw]
    exact lt_of_le_of_lt (finRank_le M hw'n) (Nat.lt_succ_self j)

/-- `s ∉ L` iff some ordinal ranking certificate gives `s` a finite rank. -/
theorem not_mem_L_iff_finite_rank (s : S) :
    s ∉ L M ↔ ∃ (W : Set S) (ρ : S → Ordinal.{0}), s ∈ W ∧ IsRanking M W ρ ∧ ρ s < ω := by
  constructor
  · intro hs
    refine ⟨(L M)ᶜ, fun a => (finRank M a : Ordinal.{0}), hs, ?_, natCast_lt_omega0 _⟩
    intro w hw ha c hc
    obtain ⟨w', h1, h2, h3⟩ := natRanking_compl_L M w hw ha c hc
    exact ⟨w', h1, h2, Nat.cast_lt.2 h3⟩
  · rintro ⟨W, ρ, hsW, hR, hlt⟩ hL
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hlt
    exact not_mem_iter_of_rank_le M hR n s hsW hn.le ((mem_L_iff M).1 hL (n + 1))

/-- The card's "combined reading", proved: `s ∈ L ∖ V` iff `s` is lost and every ranking
certificate containing `s` gives it rank at least `ω`. -/
theorem mem_L_diff_V_iff (s : S) :
    (s ∈ L M ∧ s ∉ V M) ↔
      (s ∉ V M ∧ ∀ (W : Set S) (ρ : S → Ordinal.{0}), s ∈ W → IsRanking M W ρ → ω ≤ ρ s) := by
  constructor
  · rintro ⟨hL, hV⟩
    refine ⟨hV, fun W ρ hsW hR => ?_⟩
    by_contra hlt
    exact (not_mem_L_iff_finite_rank M s).2 ⟨W, ρ, hsW, hR, not_le.1 hlt⟩ hL
  · rintro ⟨hV, h⟩
    refine ⟨?_, hV⟩
    by_contra hL
    obtain ⟨W, ρ, hsW, hR, hlt⟩ := (not_mem_L_iff_finite_rank M s).1 hL
    exact absurd (h W ρ hsW hR) (not_le.2 hlt)

end General

namespace EmptyChoice

/-- One admitted state whose one choice has an empty response set. -/
def M : ChoiceSys Unit Unit where
  adm := Set.univ
  en _ _ := True
  resp _ _ := ∅

theorem V_eq_L : V M = L M := by
  apply (V_sub_L M).antisymm
  have hU : (Set.univ : Set Unit) ⊆ V M :=
    (P M).le_gfp (fun _ _ => ⟨trivial, (), trivial, Set.empty_subset _⟩)
  exact fun x _ => hU (Set.mem_univ x)

/-- `V = L`, so the restricted `IsSim` holds for `hle (star M)`, but the unrestricted one fails:
`some ()` (empty-response choice) sits below `⋆`, whose only choice has a response. -/
theorem restricted_but_not_full :
    V M = L M ∧ IsSim (star M) (hle (star M)) ∧ ¬ IsSimFull (star M) (hle (star M)) := by
  refine ⟨V_eq_L, (V_eq_L_iff_star_isSim M).1 V_eq_L, ?_⟩
  intro h
  have hle1 : hle (star M) (some ()) none := fun n _ => by
    rw [iter_star]; exact none_mem_lift _
  obtain ⟨c', hc', hm⟩ := h (some ()) none hle1 trivial (some ()) trivial
  cases c' with
  | some c => exact hc'.elim
  | none =>
    obtain ⟨x', hx', -⟩ := hm none rfl
    obtain ⟨t, ht, -⟩ := hx'
    exact absurd ht (Set.notMem_empty t)

end EmptyChoice

namespace ExitAdm

/-- States `0, 1, 2`; `0` and `2` admitted; `0`'s one choice goes to `1` (not admitted);
`2` has no choice. -/
def M : ChoiceSys (Fin 3) Unit where
  adm := {0, 2}
  en s _ := s = 0
  resp _ _ := {1}

theorem iter_one : iter M 1 = ∅ := by
  apply Set.eq_empty_of_subset_empty
  intro s hs
  change s ∈ P M (iter M 0) at hs
  obtain ⟨-, c, -, hr⟩ := hs
  have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := hr (Set.mem_singleton 1)
  simp at h1

theorem L_eq : L M = ∅ := by
  apply Set.eq_empty_of_subset_empty
  intro s hs
  have h := (mem_L_iff M).1 hs 1
  rw [iter_one] at h
  exact h

theorem V_eq_L : V M = L M :=
  (V_sub_L M).antisymm (by rw [L_eq]; exact Set.empty_subset _)

theorem hle02 : hle (star M) (some 0) (some 2) := by
  intro n hn
  rw [iter_star, some_mem_lift] at hn ⊢
  cases n with
  | zero => show (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3)); simp
  | succ k =>
    have h := iter_antitone M (by omega : 1 ≤ k + 1) hn
    rw [iter_one] at h
    exact absurd h (Set.notMem_empty _)

/-- `V = L`, so the restricted `IsSim` holds for `hle (star M)`, but the unrestricted one fails:
`0`'s choice leaves `adm`, and `2` (above `0` in the horizon order) has no choice to answer it. -/
theorem restricted_but_not_full :
    V M = L M ∧ IsSim (star M) (hle (star M)) ∧ ¬ IsSimFull (star M) (hle (star M)) := by
  refine ⟨V_eq_L, (V_eq_L_iff_star_isSim M).1 V_eq_L, ?_⟩
  intro h
  have h0 : (some (0 : Fin 3)) ∈ (star M).adm := by
    show (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3)); simp
  obtain ⟨c', hc', -⟩ := h (some 0) (some 2) hle02 h0 (some ()) (rfl : (0 : Fin 3) = 0)
  cases c' with
  | none => exact hc'.elim
  | some c =>
    have h2 : (2 : Fin 3) = 0 := hc'
    exact absurd h2 (by decide)

end ExitAdm

end HorizonSimulationCritic
