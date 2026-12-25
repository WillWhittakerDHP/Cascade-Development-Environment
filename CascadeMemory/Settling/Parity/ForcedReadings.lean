import CascadeMemory.Settling.Obstructions.AnchoredAdversaries
import CascadeMemory.Settling.Obstructions.BlockSensitivity
import CascadeMemory.Settling.Parity.Criterion
import CascadeMemory.Settling.Strategies.FreeAccess
import CascadeMemory.Settling.Strategies.SettlingDepth

/-!
# Readings that every settling strategy makes

For parity each settling strategy reads every relevant unread switch on every branch (`mem_branch_of_settles`).

There is no lucky branch when no case has a certificate, a set of accessible tests whose outcomes at the case warrant a
response, smaller than the settling depth (`noLuckyBranch_of_certificates`).  The condition is not necessary: with four
cases to be told apart by "is it below 2?", "is it odd?" and "is it 0?", the last alone settles the case `0`
(`noLuckyBranch_with_small_certificate`).  OR on two switches has a lucky branch, and has none once a test that reads
the OR itself is added (`presentation_removes_luck`); each of its switches alone changes it only where all are off
(`forall_or_update_ne_iff`).  At depth `n + 1` there is no lucky branch iff every outcome that occurs, of every first
reading of an optimal strategy, leaves depth `n` and no lucky branch (`noLuckyBranch_iff_of_depth_succ`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Parity

open Choice.Transversal (jointCell)
open _root_.Inquiry.Resolution BlockSensitivity Remedies
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

section

variable {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X}

/-- Every strategy that settles `Γ` within its settling depth reads that many tests at every case. -/
def NoLuckyBranch (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ : Set X) : Prop :=
  ∀ (n : ℕ) (σ : Tree ι O Y), depth R t A Γ = n → σ.Within A n → settles R t σ Γ →
    ∀ x ∈ Γ, (branch t σ x).length = n

theorem noLuckyBranch_of_certificates
    (h : ∀ x ∈ Γ, ∀ T : Finset ι, ↑T ⊆ A → jointCell t ↑T Γ x ∈ mentionSome R → depth R t A Γ ≤ T.card) :
    NoLuckyBranch R t A Γ := by
  classical
  intro n σ hn hw hs x hx
  obtain ⟨hl, hA⟩ := branch_within t A σ n x hw
  have := h x hx (branch t σ x).toFinset (fun i hi => hA i (by simpa using hi)) ⟨leaf t σ x, fun z hz =>
    (leaf_eq_of_agree t σ x z fun i hi => hz.2 i (by simpa using hi)).2 ▸ (settles_iff_run R t σ Γ).1 hs z hz.1⟩
  rw [hn] at this
  exact hl.antisymm ((Nat.cast_le.1 this).trans (List.toFinset_card_le _))

end

theorem mem_branch_of_settles {κ : Type} [DecidableEq κ] {S U : Finset κ} {v : κ → Bool} {σ : Tree κ Bool Bool}
    (hs : settles (R S) sw σ (live U v)) {x : κ → Bool} (hx : x ∈ live U v) {j : κ} (hj : j ∈ S ∩ U) :
    j ∈ branch sw σ x := by
  obtain ⟨hS, hU⟩ := Finset.mem_inter.1 hj
  obtain ⟨k, hk, hne⟩ := exists_mem_branch_ne hs hx (x' := Function.update x j (!x j))
    (fun k hk => (Function.update_of_ne (by rintro rfl; exact hk hU) _ _).trans (hx k hk))
    fun y ⟨h, h'⟩ => by simp_all [R, par_update_not x hS]
  exact (not_not.1 fun e => hne (Function.update_of_ne e _ _) : k = j) ▸ hk

theorem noLuckyBranch_with_small_certificate :
    let t : Fin 3 → Fin 4 → Bool := fun i x => ![decide (x < 2), decide (x.val % 2 = 1), decide (x = 0)] i
    NoLuckyBranch (fun x y => x = y) t Set.univ Set.univ ∧ depth (fun x y => x = y) t Set.univ Set.univ = 2 ∧
      jointCell t {2} Set.univ 0 ∈ mentionSome fun x y : Fin 4 => x = y := by
  intro t
  have key (σ : Tree (Fin 3) Bool (Fin 4)) (hw : σ.Within Set.univ 2) (hs : settles (fun x y => x = y) t σ Set.univ)
      (x : Fin 4) : 2 ≤ (branch t σ x).length := by
    have h1 : ∀ (i : Fin 3) (x : Fin 4), (i = 2 ∧ x = 0) ∨ ∃ z, z ≠ x ∧ t i z = t i x := by decide
    have h2 : ∀ j : Fin 3, ∃ a b, a ≠ b ∧ t 2 a = false ∧ t 2 b = false ∧ t j a = t j b := by decide
    match σ, hw with
    | .done y, _ => exact absurd ((hs 0 trivial).trans (hs 1 trivial).symm) (by decide)
    | .ask i k, hw =>
      cases hk : k (t i x) with
      | ask j l => simp [branch, Tree.path, hk]
      | done y =>
        have hx := hs (t i x); rw [hk] at hx
        obtain ⟨rfl, rfl⟩ | ⟨z, hz, h⟩ := h1 i x
        · have hf := hs false; have wf := hw.2 false
          cases hk' : k false with
          | done y =>
            rw [hk'] at hf
            exact absurd ((hf 1 ⟨trivial, by decide⟩).trans (hf 2 ⟨trivial, by decide⟩).symm) (by decide)
          | ask j l =>
            rw [hk'] at hf wf
            obtain ⟨a, b, hab, ha, hb, h⟩ := h2 j
            have hj := hf (t j a); have wj := wf.2 (t j a)
            cases hl : l (t j a) with
            | done y =>
              rw [hl] at hj
              exact absurd ((hj a ⟨⟨trivial, ha⟩, rfl⟩).trans (hj b ⟨⟨trivial, hb⟩, h.symm⟩).symm) hab
            | ask _ _ => rw [hl] at wj; exact wj.elim
        · exact absurd ((hx z ⟨trivial, h⟩).trans (hx x ⟨trivial, rfl⟩).symm) hz
  have h2 : Settleable (fun x y => x = y) t Set.univ 2 Set.univ :=
    FreeAccess.settleable_readAll _ t _ [0, 1] (by simp) _ fun x _ => ⟨x, by revert x; decide⟩
  have hd : depth (fun x y => x = y) t Set.univ Set.univ = 2 := by
    refine (depth_le_iff.2 h2).antisymm (le_of_not_gt fun h => ?_)
    obtain ⟨σ, hw, hs⟩ := depth_le_iff.1 (show _ ≤ ((1 : ℕ) : ℕ∞) from Order.le_of_lt_add_one h)
    have := key σ (within_mono subset_rfl σ one_le_two hw) hs 0
    have := (branch_within t _ σ 1 0 hw).1
    omega
  refine ⟨fun n σ hn hw hs x _ => ?_, hd, 0, by rintro z ⟨-, h⟩; revert z; decide⟩
  obtain rfl : n = 2 := by rw [hd] at hn; exact_mod_cast hn.symm
  exact (branch_within t _ σ 2 x hw).1.antisymm (key σ hw hs x)

theorem presentation_removes_luck :
    ¬ NoLuckyBranch Examples.OrQuestion.ROr sw Set.univ Set.univ ∧
      NoLuckyBranch Examples.OrQuestion.ROr (fun (i : Option (Fin 2)) x => i.elim (x 0 || x 1) x)
        Set.univ Set.univ := by
  constructor
  · intro h
    have hd : depth Examples.OrQuestion.ROr sw Set.univ Set.univ = (2 : ℕ) :=
      (depth_le_iff.2 (Examples.OrQuestion.settleable_univ_iff.2 le_rfl)).antisymm
        (le_of_not_gt fun h => absurd
          (Examples.OrQuestion.settleable_univ_iff.1 (depth_le_iff.1 (Order.le_of_lt_add_one h))) (by decide))
    have := h 2 (.ask 0 fun a => if a then .done true else .ask 1 .done) hd
      ⟨trivial, fun a => by cases a; exacts [⟨trivial, fun _ => trivial⟩, trivial]⟩
      (by rintro (_ | _)
          · rintro o x ⟨⟨-, h⟩, rfl⟩; simp_all [sw, Examples.OrQuestion.ROr]
          · rintro x ⟨-, h⟩; simp_all [sw, Examples.OrQuestion.ROr]) (fun _ => true) trivial
    simp [branch, Tree.path, sw] at this
  · refine noLuckyBranch_of_certificates fun x _ T _ hT => ?_
    have h1 : Settleable Examples.OrQuestion.ROr
        (fun (i : Option (Fin 2)) x => i.elim (x 0 || x 1) x) Set.univ 1 Set.univ :=
      ⟨.ask none .done, ⟨trivial, fun _ => trivial⟩, fun o x hx => hx.2.symm⟩
    refine (depth_le_iff.2 h1).trans ?_
    norm_cast
    refine Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 ?_)
    rintro rfl
    obtain ⟨y, hy⟩ := hT
    exact absurd ((hy (fun _ => false) ⟨trivial, by simp⟩).symm.trans (hy (fun _ => true) ⟨trivial, by simp⟩)) (by simp)

section

variable {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X}

theorem noLuckyBranch_of_depth_zero (h : depth R t A Γ = 0) : NoLuckyBranch R t A Γ := by
  intro n σ hn hw _ x _
  obtain rfl : n = 0 := by exact_mod_cast hn.symm.trans h
  cases σ with
  | done => rfl
  | ask => exact hw.elim

theorem noLuckyBranch_iff_of_depth_succ (h : depth R t A Γ = (n + 1 : ℕ)) :
    NoLuckyBranch R t A Γ ↔ ∀ i ∈ A, (∀ o, Settleable R t A n (cell t Γ i o)) →
      ∀ o, (cell t Γ i o).Nonempty → depth R t A (cell t Γ i o) = n ∧ NoLuckyBranch R t A (cell t Γ i o) := by
  classical
  constructor
  · intro H i hi hs o ⟨x, hx⟩
    choose k hk hk' using hs
    have key (m : ℕ) (τ : Tree ι O Y) (hm : m ≤ n) (hw : τ.Within A m) (hτ : settles R t τ (cell t Γ i o)) (x : X)
        (hx : x ∈ cell t Γ i o) : (branch t τ x).length = n := by
      have := H (n + 1) (.ask i (Function.update k o τ)) h ⟨hi, fun o' => ?_⟩ (fun o' => ?_) x hx.1
      · simpa [branch, Tree.path, hx.2] using this
      all_goals
        obtain rfl | ho := eq_or_ne o' o
        · rw [Function.update_self]; first | exact within_mono subset_rfl τ hm hw | exact hτ
        · rw [Function.update_of_ne ho]; first | exact hk o' | exact hk' o'
    have hle : depth R t A (cell t Γ i o) ≤ n := depth_le_iff.2 ⟨k o, hk o, hk' o⟩
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hle.trans_lt (ENat.coe_lt_top n)).ne
    have hmn : m ≤ n := by exact_mod_cast hm ▸ hle
    obtain ⟨τ, hw, hτ⟩ := depth_le_iff.1 hm.ge
    have hnm : n ≤ m := key m τ hmn hw hτ x hx ▸ (branch_within t A τ m x hw).1
    refine ⟨hm ▸ congrArg _ (hmn.antisymm hnm), fun m' σ hm' hw' hσ x hx => ?_⟩
    obtain rfl : m = m' := by exact_mod_cast hm.trans hm'
    exact (key m σ hmn hw' hσ x hx).trans (hnm.antisymm hmn)
  · intro H m σ hm hw hσ x hx
    obtain rfl : n + 1 = m := by exact_mod_cast h.symm.trans hm
    cases σ with
    | done y =>
      have := depth_le_iff.2 ((settleable_zero_iff R t A Γ).2 ⟨y, hσ⟩)
      rw [h] at this
      exact absurd this (by exact_mod_cast n.succ_pos.not_ge)
    | ask i k =>
      obtain ⟨hd, hl⟩ := H i hw.1 (fun o => ⟨k o, hw.2 o, hσ o⟩) (t i x) ⟨x, hx, rfl⟩
      simpa [branch, Tree.path] using hl n (k (t i x)) hd (hw.2 _) (hσ _) x ⟨hx, rfl⟩

end
theorem forall_or_update_ne_iff {κ : Type} [DecidableEq κ] {S : Finset κ} (hS : 2 ≤ S.card) (x : κ → Bool) :
    (∀ j ∈ S, ¬ ((∃ i ∈ S, Function.update x j (!x j) i = true) ↔ ∃ i ∈ S, x i = true)) ↔ ∀ i ∈ S, x i = false := by
  constructor
  · intro h i hi
    by_contra hx
    rw [Bool.not_eq_false] at hx
    obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hS i
    exact h j hj (iff_of_true ⟨i, hi, by rwa [Function.update_of_ne hji.symm]⟩ ⟨i, hi, hx⟩)
  · intro h j hj e
    obtain ⟨i, hi, hx⟩ := e.1 ⟨j, hj, by simp [h j hj]⟩
    simp [h i hi] at hx

end Cascade.Settling.Parity
