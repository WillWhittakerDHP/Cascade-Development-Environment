import CascadeMemory.ChoiceSystem.Predecessor.FiniteWitness

/-!
# The horizon preorder and simulations of choice systems

The construction (`ChoiceSys`, `P`, `iter`, `L`, `V`) is that of `ChoiceSystem/Predecessor/Basic.lean`.

* `hle M x y`: every finite horizon `iter M n` survived by `x` is survived by `y`.
* `IsSim M R`: the simulation clause, tested only at choices of `x` whose response sets are
  admitted and nonempty.
* `IsSimStay M R`: a simulation with a clause for a choice of `x` with no response, read as staying at `x`: it is
  answered by a choice all of whose responses are related to `x` itself.
* `IsSimStay.le_hle`: every such `R` that preserves admittedness is contained in `hle` and transports membership in `V`,
  with no hypothesis on `M`.
* `sim_le_hle`, `sim_preserves_V`: under `NoEmptyResp M` (no enabled choice has an empty
  response set), every admittedness-preserving simulation is contained in `hle` and transports
  membership in `V`.  Without `NoEmptyResp` both fail (`Examples.EmptyResponse.sim_le_hle_fails` in
  `ChoiceSystem/Simulation/Examples/DescendingChains.lean`).
* `hle_isSim_iff`: exact form of the simulation property of `hle`.
* `hle_isSim_iff_dichotomy`: `hle` is a simulation iff `P (neChoices M) (L M) = ∅ ∨ V M = L M`, with no
  hypothesis; `neChoices M` keeps only the choices with nonempty response sets.
* `hle_isSim_iff_dichotomy_of_ne`: under `NoEmptyResp M`, the same with `P M` in place of `P (neChoices M)`.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor

variable {S C : Type} (M : ChoiceSys S C)

/-- The horizon preorder: `y` survives every finite horizon that `x` survives. -/
def hle (x y : S) : Prop := ∀ n, x ∈ iter M n → y ∈ iter M n

/-- Simulation: for `R x y` with `x` admitted, every enabled choice `c` of `x` whose response set
is admitted and nonempty is answered by an enabled choice `c'` of `y`, each response of which is
related by `R` to some response of `c`. -/
def IsSim (R : S → S → Prop) : Prop :=
  ∀ x y, R x y → x ∈ M.adm → ∀ c, M.en x c → M.resp x c ⊆ M.adm → (M.resp x c).Nonempty →
    ∃ c', M.en y c' ∧ ∀ y' ∈ M.resp y c', ∃ x' ∈ M.resp x c, R x' y'

/-- `R` relates admitted states only to admitted states. -/
def AdmPres (R : S → S → Prop) : Prop := ∀ x y, R x y → x ∈ M.adm → y ∈ M.adm

/-- No enabled choice has an empty response set. -/
def NoEmptyResp : Prop := ∀ s c, M.en s c → (M.resp s c).Nonempty

/-- The system that keeps only the choices with a nonempty response set. -/
def neChoices : ChoiceSys S C :=
  ⟨M.adm, fun s c => M.en s c ∧ (M.resp s c).Nonempty, M.resp⟩

theorem P_neChoices_sub (D : Set S) : P (neChoices M) D ⊆ P M D :=
  fun _ ⟨hs, c, hc, hr⟩ => ⟨hs, c, hc.1, hr⟩

theorem P_neChoices_eq (hne : NoEmptyResp M) (D : Set S) : P (neChoices M) D = P M D :=
  (P_neChoices_sub M D).antisymm fun s ⟨hs, c, hc, hr⟩ => ⟨hs, c, ⟨hc, hne s c hc⟩, hr⟩

theorem iter_sub_adm (n : ℕ) : iter M n ⊆ M.adm := iter_antitone M (Nat.zero_le n)

theorem mem_L_iff {x : S} : x ∈ L M ↔ ∀ n, x ∈ iter M n := Set.mem_iInter

theorem L_sub_adm : L M ⊆ M.adm := fun _ hx => (mem_L_iff M).1 hx 0

theorem hle_refl (x : S) : hle M x x := fun _ h => h

theorem hle_trans {x y z : S} (h1 : hle M x y) (h2 : hle M y z) : hle M x z :=
  fun n h => h2 n (h1 n h)

theorem hle_admPres : AdmPres M (hle M) := fun _ _ h hx => h 0 hx

theorem hle_of_mem_L {x y : S} (hy : y ∈ L M) : hle M x y := fun n _ => (mem_L_iff M).1 hy n

theorem mem_L_of_hle {x y : S} (hx : x ∈ L M) (h : hle M x y) : y ∈ L M :=
  (mem_L_iff M).2 fun n => h n ((mem_L_iff M).1 hx n)

/-! ## Simulations lie below the horizon preorder and transport viability -/

/-- `R` is a simulation and, for `R x y` with `x` admitted, an enabled choice of `x` with no response is
answered by an enabled choice of `y` all of whose responses are related to `x`. -/
def IsSimStay (R : S → S → Prop) : Prop :=
  IsSim M R ∧ ∀ x y, R x y → x ∈ M.adm → ∀ c, M.en x c → M.resp x c = ∅ →
    ∃ c', M.en y c' ∧ ∀ y' ∈ M.resp y c', R x y'

variable {M} in
theorem IsSimStay.le_hle {R : S → S → Prop} (hR : IsSimStay M R) (ha : AdmPres M R) {x y : S}
    (h : R x y) : hle M x y ∧ (x ∈ V M → y ∈ V M) := by
  constructor
  · intro n
    induction n generalizing x y with
    | zero => exact ha x y h
    | succ n ih =>
      intro hx
      obtain ⟨hxa, c, hc, hr⟩ := id hx
      obtain he | hne := (M.resp x c).eq_empty_or_nonempty
      · obtain ⟨c', hc', h'⟩ := hR.2 x y h hxa c hc he
        exact ⟨ha x y h hxa, c', hc', fun y' hy' => ih (h' y' hy') (iter_succ_sub M n hx)⟩
      · obtain ⟨c', hc', h'⟩ := hR.1 x y h hxa c hc (hr.trans (iter_sub_adm M n)) hne
        exact ⟨ha x y h hxa, c', hc', fun y' hy' => let ⟨_, hx', q⟩ := h' y' hy'; ih q (hr hx')⟩
  · refine fun hx => (P M).le_gfp (a := {y | ∃ x ∈ V M, R x y}) ?_ ⟨x, hx, h⟩
    rintro y ⟨x, hx, h⟩
    obtain ⟨hxa, c, hc, hr⟩ := (P M).map_gfp.ge hx
    obtain he | hne := (M.resp x c).eq_empty_or_nonempty
    · obtain ⟨c', hc', h'⟩ := hR.2 x y h hxa c hc he
      exact ⟨ha x y h hxa, c', hc', fun y' hy' => ⟨x, hx, h' y' hy'⟩⟩
    · obtain ⟨c', hc', h'⟩ := hR.1 x y h hxa c hc (hr.trans (V_sub_adm M)) hne
      exact ⟨ha x y h hxa, c', hc', fun y' hy' => let ⟨x', hx', q⟩ := h' y' hy'; ⟨x', hr hx', q⟩⟩

variable {M} in
theorem IsSim.stay (hne : NoEmptyResp M) {R : S → S → Prop} (h : IsSim M R) : IsSimStay M R :=
  ⟨h, fun x _ _ _ c hc he => ((hne x c hc).ne_empty he).elim⟩

theorem sim_le_hle (hne : NoEmptyResp M) {R : S → S → Prop} (hR : IsSim M R)
    (ha : AdmPres M R) : ∀ x y, R x y → hle M x y := fun _ _ h => ((hR.stay hne).le_hle ha h).1

theorem sim_preserves_V (hne : NoEmptyResp M) {R : S → S → Prop} (hR : IsSim M R)
    (ha : AdmPres M R) {x y : S} (hxy : R x y) (hx : x ∈ V M) : y ∈ V M := ((hR.stay hne).le_hle ha hxy).2 hx

/-! ## When the horizon preorder is a simulation -/

theorem resp_cases {x : S} {c : C} (hsub : M.resp x c ⊆ M.adm) :
    M.resp x c ⊆ L M ∨
      ∃ m, ∃ x0 ∈ M.resp x c, M.resp x c ⊆ iter M m ∧ x0 ∉ iter M (m + 1) := by
  classical
  by_cases h : ∃ k, ∃ x' ∈ M.resp x c, x' ∉ iter M (k + 1)
  · right
    obtain ⟨x0, hx0, hx0n⟩ := Nat.find_spec h
    refine ⟨Nat.find h, x0, hx0, ?_, hx0n⟩
    intro x' hx'
    rcases Nat.eq_zero_or_eq_succ_pred (Nat.find h) with h0 | hs
    · rw [h0]; exact hsub hx'
    · have hk : Nat.find h - 1 < Nat.find h := by omega
      have hmin := Nat.find_min h hk
      push Not at hmin
      rw [hs]
      exact hmin x' hx'
  · left
    push Not at h
    intro x' hx'
    rw [mem_L_iff]
    intro n
    cases n with
    | zero => exact hsub hx'
    | succ k => exact h k x' hx'

theorem hle_of_rank {x0 y' : S} {m : ℕ} (hx0 : x0 ∉ iter M (m + 1)) (hy' : y' ∈ iter M m) :
    hle M x0 y' := by
  intro n hn
  by_cases hnm : n ≤ m
  · exact iter_antitone M hnm hy'
  · exact absurd (iter_antitone M (by omega : m + 1 ≤ n) hn) hx0

theorem hle_isSim_iff :
    IsSim M (hle M) ↔ ∀ x y, hle M x y → x ∈ P (neChoices M) (L M) → y ∈ P M (L M) := by
  constructor
  · rintro hsim x y hxy ⟨hx, c, ⟨hc, hne⟩, hr⟩
    obtain ⟨c', hc', h⟩ := hsim x y hxy hx c hc (hr.trans (L_sub_adm M)) hne
    refine ⟨hle_admPres M x y hxy hx, c', hc', fun y' hy' => ?_⟩
    obtain ⟨x', hx', hle'⟩ := h y' hy'
    exact mem_L_of_hle M (hr hx') hle'
  · intro hP x y hxy hx c hc hsub hne
    rcases resp_cases M hsub with hL | ⟨m, x0, hx0, hsm, hx0n⟩
    · obtain ⟨-, c', hc', hr'⟩ := hP x y hxy ⟨hx, c, ⟨hc, hne⟩, hL⟩
      obtain ⟨x0, hx0⟩ := hne
      exact ⟨c', hc', fun y' hy' => ⟨x0, hx0, hle_of_mem_L M (hr' hy')⟩⟩
    · have hxm : x ∈ iter M (m + 1) := ⟨hx, c, hc, hsm⟩
      obtain ⟨-, c', hc', hr'⟩ := hxy (m + 1) hxm
      exact ⟨c', hc', fun y' hy' => ⟨x0, hx0, hle_of_rank M hx0n (hr' hy')⟩⟩

theorem hle_isSim_iff_dichotomy :
    IsSim M (hle M) ↔ (P (neChoices M) (L M) = ∅ ∨ V M = L M) := by
  rw [hle_isSim_iff]
  constructor
  · intro h
    by_cases he : P (neChoices M) (L M) = ∅
    · exact Or.inl he
    · right
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 he
      have hxL : x ∈ L M := by
        obtain ⟨hxa, c, ⟨hc, -⟩, hr⟩ := hx
        exact (mem_L_iff M).2 fun n => by
          cases n with
          | zero => exact hxa
          | succ n => exact ⟨hxa, c, hc, hr.trans fun t ht => (mem_L_iff M).1 ht n⟩
      refine (V_sub_L M).antisymm ((P M).le_gfp fun y hy => h x y (hle_of_mem_L M hy) hx)
  · rintro (he | hV) x y hxy hx
    · rw [he] at hx; exact hx.elim
    · have hxL : x ∈ L M := by
        rw [← hV, ← show P M (V M) = V M from (P M).map_gfp, hV]; exact P_neChoices_sub M _ hx
      have hyL := mem_L_of_hle M hxL hxy
      rw [← hV] at hyL ⊢
      rw [show P M (V M) = V M from (P M).map_gfp]; exact hyL

theorem hle_isSim_of_dichotomy (h : P M (L M) = ∅ ∨ V M = L M) : IsSim M (hle M) := by
  rw [hle_isSim_iff_dichotomy]
  rcases h with h | h
  · exact Or.inl (Set.eq_empty_of_subset_empty (h ▸ P_neChoices_sub M _))
  · exact Or.inr h

theorem hle_isSim_iff_dichotomy_of_ne (hne : NoEmptyResp M) :
    IsSim M (hle M) ↔ (P M (L M) = ∅ ∨ V M = L M) := by
  rw [hle_isSim_iff_dichotomy, P_neChoices_eq M hne]

end Cascade.ChoiceSystem.Simulation
