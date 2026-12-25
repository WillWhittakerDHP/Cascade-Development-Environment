import CascadeMemory.Inquiry.RestrictionFutures.RestrictionFutures
import Mathlib.Order.SupClosed

/-!
# Minimal evidence hulls of obstructions

For an evidence class closed under intersection, containing the whole carrier and with no infinite strictly descending
chain (a finite class, for instance), the minimal hulls of the obstructions inside a family determine its restriction
futures, for a downward-closed issue and obstruction-complete families (`rfutRep_iff_minHulls_eq`).  Closure under all
intersections alone does not suffice, even for a partition issue with some answer: the hulls can descend without a
minimal one (`minHulls_not_complete`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.RestrictionFutures.MinimalHulls

open _root_.Inquiry.Resolution Issues.MentionSome RestrictionFutures

variable {W : Type}

/-- The intersection of the evidence sets of `C` that contain `S`. -/
def hull (C : Set (Set W)) (S : Set W) : Set W := ⋂₀ {E ∈ C | S ⊆ E}

/-- The inclusion-minimal hulls of the obstructions of `I` inside `Γ`. -/
def minHulls (C : Set (Set W)) (I : Issue W) (Γ : Set W) : Set (Set W) :=
  {H | Minimal (· ∈ hull C '' Obs I Γ) H}

theorem hull_subset_iff {C : Set (Set W)} {S E : Set W} (hE : E ∈ C) : hull C S ⊆ E ↔ S ⊆ E :=
  ⟨(Set.subset_sInter fun _ (h : _ ∈ C ∧ S ⊆ _) => h.2).trans, fun h => Set.sInter_subset_of_mem ⟨hE, h⟩⟩

theorem hull_mem {C : Set (Set W)} [WellFoundedLT C] (hC : InfClosed C) (hu : Set.univ ∈ C) (S : Set W) :
    hull C S ∈ C := by
  obtain ⟨M, -, hM⟩ := exists_minimal_le_of_wellFoundedLT (fun E : C => S ⊆ E.1) ⟨_, hu⟩ S.subset_univ
  have : hull C S = M := ((hull_subset_iff M.2).2 hM.prop).antisymm <| Set.subset_sInter fun E hE =>
    Set.Subset.trans (hM.le_of_le (y := ⟨_, hC M.2 hE.1⟩) (Set.subset_inter hM.prop hE.2)
      Set.inter_subset_left) Set.inter_subset_right
  exact this ▸ M.2

theorem rfutRep_iff_minHulls_eq {C : Set (Set W)} [WellFoundedLT C] (hC : InfClosed C)
    (hu : Set.univ ∈ C) {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I) {Γ Γ' : Set W}
    (hc : ObsComplete I Γ) (hc' : ObsComplete I Γ') :
    RFutRep C I Γ Γ' ↔ minHulls C I Γ = minHulls C I Γ' := by
  have hw : RFutRep C I Γ Γ' ↔ ∀ E ∈ C, (Γ ∩ E ∉ I ↔ Γ' ∩ E ∉ I) := by
    refine ⟨fun h E hE => not_congr (by simpa [restrictWord] using h [E] (by simpa)), fun h l hl => ?_⟩
    rw [restrictWord_eq, restrictWord_eq]
    refine not_iff_not.1 (h _ ?_)
    induction l with
    | nil => simpa
    | cons E l ih => rw [biInter_cons]; exact hC (hl E (by simp)) (ih fun F hF => hl F (by simp [hF]))
  have key : ∀ Γ, ObsComplete I Γ → ∀ E ∈ C, (Γ ∩ E ∉ I ↔ ∃ H ∈ hull C '' Obs I Γ, H ⊆ E) := by
    refine fun Γ hc E hE => ⟨fun h => ?_, ?_⟩
    · obtain ⟨S, hS, hO⟩ := hc _ Set.inter_subset_left h
      exact ⟨_, ⟨S, ⟨hS.trans Set.inter_subset_left, hO⟩, rfl⟩,
        (hull_subset_iff hE).2 (hS.trans Set.inter_subset_right)⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, h⟩ hI
      exact hS.2.1 (hdown _ _ (Set.subset_inter hS.1 ((hull_subset_iff hE).1 h)) hI)
  have hmem : ∀ Γ, ∀ H ∈ hull C '' Obs I Γ, H ∈ C := by rintro Γ _ ⟨S, -, rfl⟩; exact hull_mem hC hu S
  have hmin : ∀ Γ, ∀ H ∈ hull C '' Obs I Γ, ∃ M ∈ minHulls C I Γ, M ⊆ H := fun Γ H hH => by
    obtain ⟨M, hMH, hM⟩ := exists_minimal_le_of_wellFoundedLT
      (fun E : C => E.1 ∈ hull C '' Obs I Γ) ⟨H, hmem Γ H hH⟩ hH
    exact ⟨M, ⟨hM.prop, fun K hK hKM => hM.le_of_le (y := ⟨K, hmem Γ K hK⟩) hK hKM⟩, hMH⟩
  have hsub : ∀ Γ Γ', ObsComplete I Γ → ObsComplete I Γ' → (∀ E ∈ C, (Γ ∩ E ∉ I ↔ Γ' ∩ E ∉ I)) →
      minHulls C I Γ ⊆ minHulls C I Γ' := by
    intro Γ Γ' hc hc' h H hH
    have hHC := hmem Γ H hH.prop
    obtain ⟨K, hK, hKH⟩ := (key Γ' hc' H hHC).1 ((h H hHC).1 ((key Γ hc H hHC).2 ⟨H, hH.prop, subset_rfl⟩))
    obtain ⟨M, hM, hMK⟩ := hmin Γ' K hK
    have hMC := hmem Γ' M hM.prop
    obtain ⟨L, hL, hLM⟩ := (key Γ hc M hMC).1 ((h M hMC).2 ((key Γ' hc' M hMC).2 ⟨M, hM.prop, subset_rfl⟩))
    have : H = M := ((hH.le_of_le hL (hLM.trans (hMK.trans hKH))).trans hLM).antisymm (hMK.trans hKH)
    exact this ▸ hM
  rw [hw]
  refine ⟨fun h => (hsub _ _ hc hc' h).antisymm (hsub _ _ hc' hc fun E hE => (h E hE).symm), fun h E hE => ?_⟩
  have e : ∀ Γ, (∃ H ∈ hull C '' Obs I Γ, H ⊆ E) ↔ ∃ M ∈ minHulls C I Γ, M ⊆ E := fun Γ =>
    ⟨fun ⟨H, hH, hHE⟩ => (hmin Γ H hH).imp fun _ h => ⟨h.1, h.2.trans hHE⟩, fun ⟨M, hM, h⟩ => ⟨M, hM.prop, h⟩⟩
  rw [key Γ hc E hE, key Γ' hc' E hE, e, e, h]

/-- The empty set and the tails `{(m, b) | n ≤ m}` of `ℕ × Bool`. -/
def tails : Set (Set (ℕ × Bool)) := insert ∅ (Set.range fun n => {w | n ≤ w.1})

theorem minHulls_not_complete :
    (∀ D ⊆ tails, ⋂₀ D ∈ tails) ∧
      minHulls tails (partIssue Prod.snd) Set.univ = minHulls tails (partIssue Prod.snd) ∅ ∧
      ¬ RFutRep tails (partIssue Prod.snd) Set.univ ∅ := by
  classical
  have h0 : (∅ : Set (ℕ × Bool)) ∈ partIssue Prod.snd := ⟨true, fun _ h => h.elim⟩
  refine ⟨fun D hD => ?_, ?_, fun h => ?_⟩
  · have hup : ∀ w ∈ ⋂₀ D, ∀ v : ℕ × Bool, w.1 ≤ v.1 → v ∈ ⋂₀ D := fun w hw v hwv E hE => by
      have hwE := hw E hE
      obtain rfl | ⟨n, rfl⟩ := hD hE
      exacts [hwE.elim, le_trans (α := ℕ) hwE hwv]
    by_cases hne : ∃ n, (n, true) ∈ ⋂₀ D
    · refine Or.inr ⟨Nat.find hne, Set.ext fun w => ⟨hup _ (Nat.find_spec hne) w, fun hw => ?_⟩⟩
      exact Nat.find_min' hne (hup w hw (w.1, true) le_rfl)
    · exact Or.inl (Set.eq_empty_iff_forall_notMem.2 fun w hw => hne ⟨w.1, hup w hw _ le_rfl⟩)
  · have empty : ∀ S, IsObstruction (partIssue Prod.snd) S → S.Nonempty := fun S hS =>
      Set.nonempty_iff_ne_empty.2 fun e => hS.1 (e ▸ h0)
    trans ∅
    · refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨S, hS, rfl⟩, hmin⟩
      obtain ⟨w, hw⟩ := empty S hS.2
      have hO := partIssue_pair_obstruction (Prod.snd : ℕ × Bool → Bool)
        (show (w.1 + 1, false).2 ≠ (w.1 + 1, true).2 by simp)
      have := hmin ⟨_, ⟨Set.subset_univ _, hO⟩, rfl⟩ (Set.subset_sInter fun E hE => by
        refine (hull_subset_iff hE.1).2 (Set.pair_subset ?_ ?_) <;>
        · obtain ⟨rfl | ⟨n, rfl⟩, hSE⟩ := hE
          exacts [(hSE hw).elim, Nat.le_succ_of_le (hSE hw)])
      have hlt : w.1 + 1 ≤ w.1 := (this.trans ((hull_subset_iff (Or.inr ⟨w.1 + 1, rfl⟩)).2
        (Set.pair_subset (le_refl (w.1 + 1)) (le_refl (w.1 + 1))))) (Set.mem_sInter.2 fun E hE => hE.2 hw)
      omega
    · refine (Set.eq_empty_iff_forall_notMem.2 ?_).symm
      rintro _ ⟨⟨S, hS, -⟩, -⟩
      exact (empty S hS.2).ne_empty (Set.subset_empty_iff.1 hS.1)
  · obtain ⟨b, hb⟩ := (h [] (by simp)).2 h0
    cases (hb (0, true) trivial).trans (hb (0, false) trivial).symm

end Cascade.Inquiry.RestrictionFutures.MinimalHulls
