import CascadeMemory.Support.Transversals.ViolationFamily
import CascadeMemory.Withdrawal.Cuts.Composition
import CascadeMemory.Withdrawal.Exclusion
import CascadeMemory.Withdrawal.MinimalLosses
import CascadeMemory.Withdrawal.SurvivalDepth

/-!
# Supports and minimal violation sets block each other

The minimal withdrawals that lose an exclusion are the inclusion-minimal violation sets of the unwanted situations, for
any catalogue (`minimals_losses_eq`).  In a finite catalogue the supports are the minimal transversals of these sets and
these sets are the minimal transversals of the supports (`mutual_blockers`).  When all unwanted situations have the same
violation set, its singletons are the supports (`isSupport_iff_of_viol_eq`) and it is the only minimal loss
(`minimal_loss_iff_of_viol_eq`).  When the premise of a source is that all its retained claims hold, the violation set
of `x` is the set of its blockers (`viol_sources`).
-/

set_option autoImplicit false

namespace Cascade.Support.Transversals

open Withdrawal Family.UpperSets.Boundary

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A} {C : Set P}

theorem minimals_losses_eq :
    minimals {D | ¬ Excludes base prem q X (C \ D)} = minimals (viol prem C '' {m ∈ base | q m ∈ X}) := by
  have h : {D | ¬ Excludes base prem q X (C \ D)} = Generated (viol prem C '' {m ∈ base | q m ∈ X}) := by
    ext D
    simp [not_excludes_diff_iff, Generated, and_assoc]
  exact h ▸ Cuts.Composition.minSet_generated _

theorem mutual_blockers (hC : C.Finite) :
    {S | IsSupport base prem q X C S} = minimals (blocker (minimals (viol prem C '' {m ∈ base | q m ∈ X}))) ∧
      minimals (viol prem C '' {m ∈ base | q m ∈ X}) = minimals (blocker {S | IsSupport base prem q X C S}) := by
  rw [← minimals_losses_eq]
  exact ⟨grounds_eq_minimals_blocker isUpperSet_excluding hC,
    congrArg minimals (setOf_dies_eq_blocker isUpperSet_excluding (minComplete_of_finite _ hC))⟩

theorem ncard_viol_le (hb : base.Finite) : (viol prem C '' {m ∈ base | q m ∈ X}).ncard ≤ base.ncard :=
  (Set.ncard_image_le (hb.subset (Set.sep_subset _ _))).trans (Set.ncard_le_ncard (Set.sep_subset _ _) hb)

theorem isSupport_iff_of_viol_eq {B S : Set P} (hne : ∃ m ∈ base, q m ∈ X)
    (h : ∀ m ∈ base, q m ∈ X → viol prem C m = B) : IsSupport base prem q X C S ↔ ∃ p ∈ B, S = {p} := by
  obtain ⟨m, hm, hX⟩ := hne
  have key (T : Set P) : (∀ m ∈ base, q m ∈ X → (T ∩ viol prem C m).Nonempty) ↔ (T ∩ B).Nonempty :=
    ⟨fun k => h m hm hX ▸ k m hm hX, fun k m hm hX => (h m hm hX).symm ▸ k⟩
  rw [isSupport_iff_minimal_transversal]
  simp only [key]
  constructor
  · rintro ⟨-, ⟨p, hS, hB⟩, hmin⟩
    refine ⟨p, hB, by_contra fun hn => hmin {p} ?_ ⟨p, rfl, hB⟩⟩
    exact (Set.singleton_subset_iff.2 hS).ssubset_of_ne (Ne.symm hn)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Set.singleton_subset_iff.2 ((h m hm hX).ge hp).1, ⟨p, rfl, hp⟩, fun T hT => ?_⟩
    simp [Set.ssubset_singleton_iff.1 hT]

theorem not_excludes_diff_iff_of_viol_eq {B D : Set P} (hne : ∃ m ∈ base, q m ∈ X)
    (h : ∀ m ∈ base, q m ∈ X → viol prem C m = B) : ¬ Excludes base prem q X (C \ D) ↔ B ⊆ D := by
  obtain ⟨m, hm, hX⟩ := hne
  rw [not_excludes_diff_iff]
  exact ⟨fun ⟨k, hk, hk', hD⟩ => h k hk hk' ▸ hD, fun hD => ⟨m, hm, hX, (h m hm hX).symm ▸ hD⟩⟩

theorem minimal_loss_iff_of_viol_eq {B D : Set P} (hne : ∃ m ∈ base, q m ∈ X)
    (h : ∀ m ∈ base, q m ∈ X → viol prem C m = B) :
    Minimal (fun D => ¬ Excludes base prem q X (C \ D)) D ↔ D = B := by
  simp only [not_excludes_diff_iff_of_viol_eq hne h]
  exact ⟨fun hD => (hD.eq_of_subset subset_rfl hD.prop).symm, fun e => e ▸ ⟨subset_rfl, fun _ hT _ => hT⟩⟩

theorem viol_sources {S Q Y : Type} (R : Finset (S × Q)) (holds : Q → Y → Prop) (x : Y) :
    viol (fun s y => ∀ c, (s, c) ∈ R → holds c y) Set.univ x = SurvivalDepth.blockers R holds x := by
  ext s
  simp [viol, SurvivalDepth.blockers]

end Cascade.Support.Transversals
