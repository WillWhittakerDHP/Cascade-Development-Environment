import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Family.UpperSets.IdentificationCost
import CascadeMemory.Settling.Obstructions.BlockSensitivity

/-!
# Listing the minimal supplies by asking which supplies suffice

Every upper family of supplies is the family that suffice, beside one held test, for some two-valued demand
(`isUpperSet_iff_exists_sufficient`), and no such test is needed (`isUpperSet_iff_exists_sufficient_tests`).
A procedure that asks "does `B` suffice?" and names the minimal sufficient
supplies of every upper family asks, on each family, about every maximal insufficient supply; the same holds of the
upper sets of any partial order (`maximal_mem_branch`).  With `m` pairs of tests and a supply sufficient when it
contains a pair, there are `m` minimal supplies and at least `2 ^ m` questions (`pairs_two_pow_le_queries`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Settling Settling.BlockSensitivity Family.UpperSets
open Family.UpperSets.Boundary
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {ι : Type}

theorem isUpperSet_iff_exists_sufficient {F : Set (Set ι)} :
    IsUpperSet F ↔ ∃ (X O : Type) (q : X → Bool) (t : Option ι → X → O),
      F = {B | Sufficient (partIssue q) t ({none} ∪ some '' B) Set.univ} := by
  constructor
  · intro hF
    refine ⟨{M // M ∉ F} × Bool, Set ι × Prop, Prod.snd,
      fun i x => i.elim (x.1.1, False) fun i => (∅, i ∉ x.1.1 ∧ x.2 = true), Set.ext fun B => ?_⟩
    refine Iff.trans ?_ (sufficient_partIssue_iff _).symm
    constructor
    · rintro hB ⟨⟨M, hM⟩, b⟩ - ⟨⟨M', hM'⟩, b'⟩ - hb
      by_cases he : M = M'
      · subst he
        obtain ⟨i, hi, hiM⟩ := Set.not_subset.1 fun h => hM (hF h hB)
        refine ⟨some i, .inr ⟨i, hi, rfl⟩, ?_⟩
        cases b <;> cases b' <;> simp_all
      · exact ⟨none, .inl rfl, by simp [he]⟩
    · intro h
      by_contra hB
      obtain ⟨_, rfl | ⟨i, hi, rfl⟩, hne⟩ := h (⟨B, hB⟩, true) trivial (⟨B, hB⟩, false) trivial (by simp)
      · exact hne rfl
      · exact hne (by simp [hi])
  · rintro ⟨X, O, q, t, rfl⟩ B B' h hB
    exact sufficient_mono (mentionSome_down fun x a => q x = a)
      (Set.union_subset_union_right _ (Set.image_mono h)) hB

theorem isUpperSet_iff_exists_sufficient_tests {F : Set (Set ι)} :
    IsUpperSet F ↔ ∃ (X O : Type) (q : X → Bool) (t : ι → X → O),
      F = {B | Sufficient (partIssue q) t B Set.univ} := by
  classical
  constructor
  · intro hF
    refine ⟨{M // M ∉ F} × Bool, Set ι × Option Bool, Prod.snd,
      fun i x => (x.1.1, if i ∈ x.1.1 then none else some x.2), Set.ext fun B => ?_⟩
    refine Iff.trans ?_ (sufficient_partIssue_iff _).symm
    constructor
    · rintro hB ⟨⟨M, hM⟩, b⟩ - ⟨⟨M', hM'⟩, b'⟩ - hb
      obtain ⟨i, hi, hiM⟩ := Set.not_subset.1 fun h => hM (hF h hB)
      refine ⟨i, hi, fun e => ?_⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      simp only [hiM, ite_false, Option.some.injEq] at e
      exact hb e
    · intro h
      by_contra hB
      obtain ⟨i, hi, hne⟩ := h (⟨B, hB⟩, true) trivial (⟨B, hB⟩, false) trivial (by simp)
      exact hne (by simp [hi])
  · rintro ⟨X, O, q, t, rfl⟩ B B' h hB
    exact sufficient_mono (mentionSome_down fun x a => q x = a) h hB

/-- A procedure `σ` that names the minimal members of every upper family by asking whether single sets belong to it. -/
def ListsMinimal (σ : Tree (Set ι) Prop (Set (Set ι))) : Prop :=
  settles (fun F y => y = minimals F) (fun B (F : Set (Set ι)) => B ∈ F) σ {F | IsUpperSet F}

theorem maximal_mem_branch {α : Type} [PartialOrder α] {σ : Tree α Prop (Set α)}
    (hσ : settles (fun F y => y = minimals F) (fun a (F : Set α) => a ∈ F) σ {F | IsUpperSet F}) {F : Set α}
    (hF : IsUpperSet F) {M : α} (hM : Maximal (· ∉ F) M) : M ∈ branch (fun a F => a ∈ F) σ F := by
  by_contra hn
  have hF' := isUpperSet_insert_maximal hF hM
  have hl := (leaf_eq_of_agree (fun B F => B ∈ F) σ F (insert M F) fun B hB =>
    propext (or_iff_right fun h : B = M => hn (h ▸ hB))).2
  replace hl := ((settles_iff_run _ _ σ _).1 hσ _ hF').symm.trans (hl.trans ((settles_iff_run _ _ σ _).1 hσ _ hF))
  have : M ∈ minimals (insert M F) := by
    refine ⟨.inl rfl, fun B hB h => ?_⟩
    rcases hB with rfl | hB
    exacts [le_rfl, absurd (hF h hB) hM.1]
  exact hM.1 (hl ▸ this : M ∈ minimals F).1

/-- The supplies that contain both tests of one of `m` pairs. -/
def pairs (m : ℕ) : Set (Set (Fin m × Bool)) := {B | ∃ k, ∀ b, (k, b) ∈ B}

theorem pairs_two_pow_le_queries {m : ℕ} {σ : Tree (Set (Fin m × Bool)) Prop (Set (Set (Fin m × Bool)))}
    (hσ : ListsMinimal σ) :
    (minimals (pairs m)).encard = m ∧ 2 ^ m ≤ (branch (fun B F => B ∈ F) σ (pairs m)).length := by
  classical
  obtain ⟨h₁, -, h₂⟩ := ncard_containing_pair (J := Fin m)
  rw [Fintype.card_fin] at h₁ h₂
  refine ⟨by rw [← (Set.toFinite _).cast_ncard_eq]; exact congrArg _ h₁, h₂ ▸ ?_⟩
  have hU : IsUpperSet (pairs m) := fun _ _ h ⟨k, hk⟩ => ⟨k, fun b => h (hk b)⟩
  refine (Set.ncard_le_ncard (t := ↑(branch (fun B F => B ∈ F) σ (pairs m)).toFinset) fun M hM =>
    List.mem_toFinset.2 (maximal_mem_branch hσ hU hM)).trans ?_
  rw [Set.ncard_coe_finset]
  exact List.toFinset_card_le _

end Cascade.Choice.Transversal
