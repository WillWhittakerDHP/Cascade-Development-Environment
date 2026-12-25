import CascadeMemory.ChoiceSystem.Simulation.Certificates
import CascadeMemory.ChoiceSystem.Simulation.FreshState
import CascadeMemory.ChoiceSystem.Simulation.HorizonOrder

/-!
# The restrictions in the simulation clause, and finite ranks

1. `IsSimFull` is alternating simulation with no restriction on the matched choice.  Both restrictions
   built into `IsSim` (admitted responses, nonempty responses) are needed for `V_eq_L_iff_star_isSim`:
   `Examples.EmptyChoice` and `Examples.ExitingAdmitted` have `V = L`, so `hle (star M)` is a simulation
   in the sense of `IsSim`, but it is not one in the sense of `IsSimFull`.
   Conversely, under `IsSimFull` the inclusion in `hle` needs no `NoEmptyResp`
   (`simFull_le_hle`).
2. A state is lost at a finite horizon iff some ordinal ranking certifies it with a finite rank
   (`not_mem_L_iff_finite_rank`), and iff some ranking by natural numbers certifies it
   (`not_mem_L_iff_nat_ranking`).  The states so lost are certified together by the last horizon they
   survive (`horizon_isCert_compl_L`).  So `s ∈ L ∖ V` iff `s ∉ V` and every ranking certifying it gives it
   rank at least `ω` (`mem_L_diff_V_iff`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation.Restrictions

open Predecessor Simulation Ordinal

section General

variable {S C : Type} (M : ChoiceSys S C)

/-- Unrestricted alternating simulation: every enabled choice of `x` is matched. -/
def IsSimFull (R : S → S → Prop) : Prop :=
  ∀ x y, R x y → x ∈ M.adm → ∀ c, M.en x c →
    ∃ c', M.en y c' ∧ ∀ y' ∈ M.resp y c', ∃ x' ∈ M.resp x c, R x' y'

theorem isSim_of_isSimFull {R : S → S → Prop} (h : IsSimFull M R) : IsSim M R :=
  fun x y hxy hx c hc _ _ => h x y hxy hx c hc

variable {M} in
theorem IsSimFull.stay {R : S → S → Prop} (h : IsSimFull M R) : IsSimStay M R :=
  ⟨isSim_of_isSimFull M h, fun x y hxy hx c hc he =>
    (h x y hxy hx c hc).imp fun _ h' => ⟨h'.1, fun y' hy' => by obtain ⟨x', hx', -⟩ := h'.2 y' hy'; simp [he] at hx'⟩⟩

theorem simFull_le_hle {R : S → S → Prop} (hR : IsSimFull M R)
    (ha : AdmPres M R) : ∀ x y, R x y → hle M x y := fun _ _ h => (hR.stay.le_hle ha h).1

theorem horizon_isCert_compl_L : IsCert M (L M)ᶜ (fun a b => horizon M a < horizon M b) := by
  classical
  intro w hw ha c hc
  have hex : ∃ n, w ∉ iter M n := by simpa [mem_L_iff] using hw
  obtain hj | ⟨j, hj⟩ : Nat.find hex = 0 ∨ ∃ j, Nat.find hex = j + 1 := by
    cases Nat.find hex <;> simp
  · exact absurd ha (hj ▸ Nat.find_spec hex : w ∉ iter M 0)
  · obtain ⟨t, ht, hn⟩ := (not_mem_P_iff M ha).1 (hj ▸ Nat.find_spec hex : w ∉ iter M (j + 1)) c hc
    have hwj : w ∈ iter M j := not_not.1 (Nat.find_min hex (by omega))
    exact ⟨t, ht, fun hL => hn ((mem_L_iff M).1 hL j),
      (not_le.1 fun h => hn ((mem_iter_iff_le_horizon M t j).2 h)).trans_le
        ((mem_iter_iff_le_horizon M w j).1 hwj)⟩

theorem not_mem_L_iff_finite_rank (s : S) :
    s ∉ L M ↔ ∃ (W : Set S) (ρ : S → Ordinal.{0}), s ∈ W ∧ IsRanking M W ρ ∧ ρ s < omega0 := by
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := not_forall.1 (mt (mem_L_iff M).2 hs)
    obtain ⟨W, ρ, hW, h, hle⟩ := (not_mem_P_gfpApprox_iff M n s).1 fun hP =>
      hn ((iter_interleave_gfpApprox M n).1 hP)
    exact ⟨W, ρ, hW, h, hle.trans_lt (natCast_lt_omega0 n)⟩
  · rintro ⟨W, ρ, hW, h, hlt⟩ hL
    exact not_le.2 hlt (omega0_le.2 fun n => le_of_mem_iter M h hW ((mem_L_iff M).1 hL n))

theorem not_mem_L_iff_nat_ranking (s : S) :
    s ∉ L M ↔ ∃ (W : Set S) (ρ : S → ℕ), s ∈ W ∧ IsCert M W (fun a b => ρ a < ρ b) := by
  rw [not_mem_L_iff_finite_rank]
  constructor
  · rintro ⟨W, ρ, hs, h, hlt⟩
    refine ⟨{a | a ∈ W ∧ ρ a < ω}, fun a => Cardinal.toNat (ρ a).card, ⟨hs, hlt⟩, ?_⟩
    rintro w ⟨hw, hwω⟩ ha c hc
    obtain ⟨t, ht, htW, htw⟩ := h w hw ha c hc
    obtain ⟨n, hn⟩ := lt_omega0.1 hwω
    obtain ⟨m, hm⟩ := lt_omega0.1 (htw.trans hwω)
    exact ⟨t, ht, ⟨htW, htw.trans hwω⟩, by simpa [hn, hm] using htw⟩
  · rintro ⟨W, ρ, hs, h⟩
    exact ⟨W, fun a => ρ a, hs, fun w hw ha c hc => (h w hw ha c hc).imp fun _ h =>
      ⟨h.1, h.2.1, Nat.cast_lt.2 h.2.2⟩, natCast_lt_omega0 _⟩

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

namespace Examples.EmptyChoice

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

end Examples.EmptyChoice

namespace Examples.ExitingAdmitted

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

end Examples.ExitingAdmitted

end Cascade.ChoiceSystem.Simulation.Restrictions
