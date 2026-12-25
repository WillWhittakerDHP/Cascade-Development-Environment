import CascadeMemory.Organization.CellIso.ListedClassification
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The obstruction to a listed isomorphism is a count of blobs

`number` always embeds the cell organization in the generated one, so only a surplus generated blob can prevent an
isomorphism.  Injectivity of the cell map does not detect it: see `duplicate_cell_injective`.  When the cell map is
injective, the two organizations have the same constituents at every numbered blob (`const_number_iff`), so they differ
only at the classes with an invalid tag.
-/

set_option autoImplicit false

namespace Cascade.Organization.CellIso.ListedClassification
open _root_.Organization.Perspectives _root_.Organization.CellIso _root_.Organization.CellGen
open Cascade.PriorArt.Harel Cascade.FinHigraph

theorem listedIso_iff_card (S : Spec) :
    Nonempty (HigraphIso (CellOrg S.toClsL) (Cascade.Correspondence.Harel.toSource S.H)) ↔
      Nat.card (Blob S.toClsL) = S.n := by
  refine ⟨fun ⟨e⟩ => (Nat.card_congr e.blob).trans (Nat.card_fin _), fun h => ?_⟩
  have hs := ((Nat.bijective_iff_injective_and_card (number S)).2
    ⟨number_injective S, h.trans (Nat.card_fin _).symm⟩).2
  refine (listedIso_iff_wellTagged S).2 fun k hk => ?_
  by_contra bad
  obtain ⟨u, hu⟩ := hs (S.clsF hk)
  exact bad_class_missed S ⟨k, hk⟩ bad u hu

theorem const_number_iff (S : Spec) (hi : Function.Injective S.cellSig) (u : Blob S.toClsL)
    (b : {b // b ∈ S.bs}) :
    ConstituentOf S.org.H S.org.μ (number S u) b.1 ↔
      SetMeans (CellOrg S.toClsL) (cellModel S.toClsL) u (.atom b) := by
  have persp (p : Fin S.np) : ConstituentOf S.org.H S.org.μ (S.perspF p.2) b.1 ↔
      SetMeans (CellOrg S.toClsL) (cellModel S.toClsL) (.persp p) (.atom b) := by
    rw [S.const_persp_iff, cell_persp_iff]
    exact ⟨fun ⟨_, k, hk, hp, h⟩ => ⟨⟨⟨k, hk⟩, hp⟩, h⟩,
      fun ⟨c, h⟩ => ⟨b.2, c.1.1, c.1.2, c.2, h⟩⟩
  rcases u with _ | p | ⟨p, c⟩ | s
  · trans ∃ p : Fin S.np, ConstituentOf S.org.H S.org.μ (S.perspF p.2) b.1
    · constructor
      · rintro ⟨a, ha, hat, hb⟩
        rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨y, hy, hya⟩
        · simp [Spec.org, number, Spec.rootF, Spec.μN] at hb
        · obtain ⟨p, hp, e⟩ := S.mem_sub_root.1 hy
          obtain rfl : y = S.perspF hp := Fin.ext e
          exact ⟨⟨p, hp⟩, a, hya, hat, hb⟩
      · rintro ⟨p, a, ha, hat, hb⟩
        exact ⟨a, .head (S.mem_sub_root.2 ⟨p, p.2, rfl⟩) ha, hat, hb⟩
    · simp only [persp]
      constructor
      · rintro ⟨p, h⟩
        exact .union (fun hA => (Set.ext_iff.1 hA (.persp p)).1 ⟨p, rfl⟩) (cell_not_partitioned _ _) ⟨p, rfl⟩ h
      · intro h
        cases h with
        | atom _ h => exact absurd h (Set.notMem_empty b)
        | union _ _ hy hv => obtain ⟨p, rfl⟩ := hy; exact ⟨p, hv⟩
  · exact persp p
  · rw [cell_const_iff]
    exact (S.const_cls_iff c.1.2 b.1).trans (and_iff_right b.2)
  · have full : S.sigOf b.1 = S.sigs.getD (representative S s) [] ↔ sig S.toClsL b = s.1 := by
      rw [← S.sigOf_cellBearer]
      have hs : sig S.toClsL (S.cellBearer (representative S s)) = s.1 :=
        congrArg Subtype.val (representative_spec S s)
      exact ⟨fun h => (visible_of_full S _ _ h).trans hs,
        fun h => (cells_bijective_iff S).1 ⟨hi, S.cellSig_surjective⟩ _ _ (h.trans hs.symm)⟩
    trans sig S.toClsL b = s.1
    · rw [← full]
      constructor
      · rintro ⟨a, ha, -, hb⟩
        rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨y, hy, -⟩
        · have : b.1 ∈ S.μN (S.cellB (representative S s)) := hb
          rw [S.μN_cell] at this; simpa using (List.mem_filter.1 this).2
        · exact absurd ((S.sub_cell_nil (representative S s).2).symm ▸ hy : y ∈ ([] : List (Fin S.n))) List.not_mem_nil
      · intro h
        refine ⟨_, .refl, S.sub_cell_nil (representative S s).2, ?_⟩
        show b.1 ∈ S.μN (S.cellB (representative S s))
        rw [S.μN_cell]; exact List.mem_filter.2 ⟨b.2, by simpa using h⟩
    · constructor
      · exact fun h => .atom (cell_atom _ s) h
      · intro h
        cases h with
        | atom _ h => exact h
        | union hA _ _ _ => exact absurd (cell_atom _ s) hA

end Cascade.Organization.CellIso.ListedClassification
