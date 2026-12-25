import Organization.CellIso

/-!
# When a listed classification corresponds to its generated organization

The blobs of a listed classification correspond to those of its generated organization iff every class is tagged with an
existing perspective (`listedIso_iff_wellTagged`).  The cells alone correspond to the realized signatures iff bearers
with the same signature over the perspectives have the same full signature (`cells_bijective_iff`).  The second can hold
without the first, even with two listed bearers (`duplicate_bad`, `duplicate_cell_injective`).
-/

namespace Cascade.Organization.CellIso.ListedClassification
open _root_.Organization _root_.Organization.Perspectives _root_.Organization.CellIso _root_.Organization.CellGen
open Organization.CellGen.Spec

variable (S : Spec)

/-- A full signature above each realized perspective signature. -/
noncomputable def representative : RSig S.toClsL → Fin S.nS :=
  Function.surjInv S.cellSig_surjective

theorem representative_spec (s : RSig S.toClsL) : S.cellSig (representative S s) = s :=
  Function.surjInv_eq _ s

/-- The generated blob of each blob of the listed classification; classes with an invalid tag are not among these. -/
noncomputable def number : Blob S.toClsL → Fin S.n
  | .root => S.rootF
  | .persp p => S.perspF p.2
  | .cls _ c => S.clsF c.1.2
  | .cell s => S.cellF (representative S s).2

theorem number_injective : Function.Injective (number S) := by
  intro u v h
  have hv := congrArg Fin.val h
  rcases u with _ | p | ⟨p, c⟩ | s <;> rcases v with _ | p' | ⟨p', c'⟩ | s' <;>
    simp only [number, rootF, perspF, clsF, cellF, perspB, clsB, cellB] at hv
  all_goals try first | rfl | omega
  · exact congrArg _ (Fin.ext (by omega))
  · have hk : c.1 = c'.1 := Fin.ext (by omega)
    have hp : p = p' := Fin.ext (by rw [← c.2, ← c'.2, hk])
    subst hp
    have he : c = c' := Subtype.ext hk
    subst he
    rfl
  · have he := congrArg S.cellSig (Fin.ext (by omega) : representative S s = representative S s')
    rw [representative_spec, representative_spec] at he
    rw [he]

theorem bad_class_missed (k : Fin S.K) (hk : ¬ S.ks.getD k 0 < S.np) :
    ∀ u : Blob S.toClsL, number S u ≠ S.clsF k.2 := by
  intro u h
  have hv := congrArg Fin.val h
  rcases u with _ | p | ⟨p,c⟩ | s <;>
    simp only [number, rootF, perspF, clsF, cellF, perspB, clsB, cellB] at hv
  all_goals try omega
  have he : c.1 = k := Fin.ext (by omega)
  have ht := c.2
  rw [he] at ht
  exact hk (ht ▸ p.2)

theorem listedIso_iff_wellTagged :
    Nonempty (HigraphIso (CellOrg S.toClsL) (Cascade.Correspondence.Harel.toSource S.H)) ↔
    S.WellTagged := by
  constructor
  · rintro ⟨e⟩ k hk
    by_contra bad
    let f : Fin S.n → Fin S.n := number S ∘ e.blob.symm
    have hsurj : Function.Surjective f :=
      Finite.surjective_of_injective ((number_injective S).comp e.blob.symm.injective)
    obtain ⟨x, hx⟩ := hsurj (S.clsF hk)
    exact bad_class_missed S ⟨k,hk⟩ bad (e.blob.symm x) hx
  · exact fun h => ⟨S.listedIso h⟩

theorem visible_of_full (b d : {x // x ∈ S.bs}) (h : S.sigOf b.1 = S.sigOf d.1) :
    sig S.toClsL b = sig S.toClsL d := by
  funext p
  ext c
  simp only [sig, toClsL, Set.mem_ofPred_eq]
  rw [(S.sigOf_eq_iff _ _).1 h c.1.1 c.1.2]

theorem repr_for (b : {x // x ∈ S.bs}) :
    ∃ j : Fin S.nS, S.sigOf (S.cellBearer j).1 = S.sigOf b.1 ∧
      (S.cellSig j).1 = sig S.toClsL b := by
  obtain ⟨j, hj, h⟩ := S.sig_index b.2
  let i : Fin S.nS := ⟨j, hj⟩
  have H : S.sigOf (S.cellBearer i).1 = S.sigOf b.1 := (S.sigOf_cellBearer i).trans h
  exact ⟨i, H, visible_of_full S _ _ H⟩

theorem cells_bijective_iff :
    Function.Bijective S.cellSig ↔
      ∀ b d : {x // x ∈ S.bs}, sig S.toClsL b = sig S.toClsL d → S.sigOf b.1 = S.sigOf d.1 := by
  constructor
  · intro h b d hv
    obtain ⟨i, hi, vi⟩ := repr_for S b
    obtain ⟨j, hj, vj⟩ := repr_for S d
    have hij : i = j := h.1 (Subtype.ext (vi.trans (hv.trans vj.symm)))
    cases hij
    exact hi.symm.trans hj
  · intro reflect
    refine ⟨?_, S.cellSig_surjective⟩
    intro j k he
    have h := reflect (S.cellBearer j) (S.cellBearer k) (congrArg Subtype.val he)
    rw [S.sigOf_cellBearer, S.sigOf_cellBearer, getD_eq' j.2, getD_eq' k.2] at h
    exact Fin.ext ((List.Nodup.getElem_inj S.sigs_nodup).mp h)

/-- Two classes with the same members; the tag of the second names no perspective. -/
def duplicateClass : Spec where
  np := 1
  ks := [0,1]
  bs := [0,1]
  cls _ b := b == 1

theorem duplicate_bad : ¬ duplicateClass.WellTagged :=
  fun h => absurd (h 1 (by decide)) (by decide)

theorem duplicate_cell_injective : Function.Injective duplicateClass.cellSig := by
  intro j k h
  let S := duplicateClass
  let c : {i : Fin S.K // S.ks.getD i 0 = (⟨0, by decide⟩ : Fin S.np)} := ⟨⟨0, by decide⟩, rfl⟩
  have H := Set.ext_iff.1 (congrFun (congrArg Subtype.val h) (⟨0, by decide⟩ : Fin S.np)) c
  change (S.cls 0 (S.cellBearer j).1 = true ↔ S.cls 0 (S.cellBearer k).1 = true) at H
  have h0 := Bool.eq_iff_iff.2 H
  have hs : S.sigOf (S.cellBearer j).1 = S.sigOf (S.cellBearer k).1 :=
    (S.sigOf_eq_iff _ _).2 (fun _ _ => h0)
  rw [S.sigOf_cellBearer, S.sigOf_cellBearer, getD_eq' j.2, getD_eq' k.2] at hs
  exact Fin.ext ((List.Nodup.getElem_inj S.sigs_nodup).mp hs)

end Cascade.Organization.CellIso.ListedClassification
