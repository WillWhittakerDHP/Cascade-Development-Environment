import CascadeMemory.RankedRuns.Field.SharedFaults
import CascadeMemory.RankedRuns.ChangeVersusError.Diagnosis
import CascadeMemory.Support.Additivity.ClassesOfGrounds

/-!
# Pricing rejected reports by source: diagnoses and bounded faults

With one price per faulty source, and a law that prices a step only by whether it is a change, the rank of a run is the
weight of a set of sources and steps (`runRank_copyCost_eq_weight`).  Two reports of one source with a finite nonzero
price make the pricing different from every price per report (`copyCost_ne_additive`).  At unit prices, a budget `k` is
the bound `k` on faulty sources under which a claim is admitted (`exists_admitted_iff_copyCost_le`); under a law that
only permits or forbids, what holds of every run of rank at most `k` is what the reports establish about the lawful runs
when at most `k` sources are faulty (`forall_runRank_le_iff_established`).
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Field.DropCost

open Finset Support.Additivity

variable {J Src : Type*} [DecidableEq Src] {src : J → Src}

theorem runRank_copyCost_eq_weight [Fintype J] {W : Type*} {n : ℕ} {c : Law W n} {s : Fin n → ℕ∞}
    (hc : Diagnosis.ChangeOnly c s) (w : Src → ℕ∞) (hon : J → Run W n → Prop) [∀ j h, Decidable (hon j h)]
    (h : Run W n) :
    runRank (stepCost c) (copyCost src w) hon h =
      ∑ x ∈ ((falsified hon h).image src).disjSum (Diagnosis.changedSteps h), Sum.elim w s x := by
  simp [runRank, copyCost, sum_disjSum, Diagnosis.stepCost_eq hc, add_comm]

theorem copyCost_ne_additive {i j : J} (hij : i ≠ j) (hs : src i = src j) {w : Src → ℕ∞}
    (h0 : w (src i) ≠ 0) (ht : w (src i) ≠ ⊤) (e : J → ℕ∞) : copyCost src w ≠ additive e := by
  classical
  intro h
  have hi := congrFun h {i}
  have hj := congrFun h {j}
  have h2 := congrFun h {i, j}
  simp only [copyCost, additive, image_insert, image_singleton, sum_singleton, sum_pair hij, ← hs,
    pair_eq_singleton] at hi hj h2
  rw [← hi, ← hj] at h2
  exact h0 (((ENat.add_right_injective_of_ne_top ht) ((add_zero _).trans h2))).symm

theorem exists_admitted_iff_copyCost_le {M : Type*} (c : J → Set M) (k : ℕ) (T : Finset J) (m : M)
    [DecidablePred fun g => m ∉ c g] :
    (∃ F, Admitted c src k T m F) ↔ copyCost src (fun _ => 1) {g ∈ T | m ∉ c g} ≤ k := by
  have h1 : copyCost src (fun _ => 1) {g ∈ T | m ∉ c g} = (({g ∈ T | m ∉ c g}.image src).card : ℕ∞) := by
    simp [copyCost]
  rw [h1, Nat.cast_le]
  constructor
  · rintro ⟨F, hF, h⟩
    refine (card_le_card fun s hs => ?_).trans hF
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hs
    exact by_contra fun hn => (mem_filter.1 hg).2 (h g (mem_filter.1 hg).1 hn)
  · exact fun h => ⟨_, h, fun g hg hn => by_contra fun hm => hn (mem_image_of_mem _ (mem_filter.2 ⟨hg, hm⟩))⟩

theorem forall_runRank_le_iff_established [Fintype J] {H : Type*} {law : H → ℕ∞}
    (hl : ∀ h, law h = 0 ∨ law h = ⊤) (hon : J → H → Prop) [∀ j h, Decidable (hon j h)] (k : ℕ) (C : Set H) :
    (∀ h, runRank law (copyCost src fun _ => 1) hon h ≤ k → h ∈ C) ↔
      Established (fun j => {h | hon j h}) src C k univ fun h _ => law h = 0 := by
  have key (h : H) := exists_admitted_iff_copyCost_le (src := src) (fun j => {h | hon j h}) k univ h
  constructor
  · intro hC h F h0 hF
    exact hC h (by simpa [runRank, h0, falsified] using (key h).1 ⟨F, hF⟩)
  · intro hE h hk
    rcases hl h with h0 | h0
    · obtain ⟨F, hF⟩ := (key h).2 (by simpa [runRank, h0, falsified] using hk)
      exact hE h F h0 hF
    · simp [runRank, h0] at hk

end Cascade.RankedRuns.Field.DropCost
