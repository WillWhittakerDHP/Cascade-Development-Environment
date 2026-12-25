import CascadeMemory.Reorganization.Refinement.AtomCorrespondence

/-!
# Refinements of tree-shaped organizations

If both hierarchies are acyclic and no blob is a part of two blobs, a refinement keeps the set of parts of every old
compound place (`Refines.keepsChildrenSet`).  The order of the parts is not determined, since `Refines` does not read
it.  All four organizational atoms about old bearers are then kept if no orthogonality is introduced beneath old atomic
places, old labels are kept and no edges are added or removed (`Refines.atomCorrespondence_of_tree`).  In `E2_does_work`
the refined organization shares a part, and both conclusions fail.
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph Relation

/-- No blob is an immediate part of two blobs. -/
def OneParent {n : ℕ} (H : FinHigraph n) : Prop := ∀ x y z, z ∈ H.sub x → z ∈ H.sub y → x = y

theorem OneParent.above {n : ℕ} {H : FinHigraph n} (ht : OneParent H) {w p c : Fin n} (h : H.SubStar w c) (hne : w ≠ c)
    (hc : c ∈ H.sub p) : H.SubStar w p := by
  rcases ReflTransGen.cases_tail h with e | ⟨b, hb, hbc⟩
  · exact absurd e.symm hne
  · exact ht b p c hbc hc ▸ hb

theorem eq_of_subStar {n : ℕ} {H : FinHigraph n} (hc : H.Acyclic) {x y : Fin n} (h : H.SubStar x y)
    (h' : H.SubStar y x) : x = y := by
  rcases reflTransGen_iff_eq_or_transGen.1 h with e | h
  · exact e.symm
  · exact absurd (h.trans_left h') (hc x)

theorem Refines.keepsChildrenSet {O O' : Org} {g : ℕ → ℕ} (hR : Refines O O' g) (hc : O.H.Acyclic) (hc' : O'.H.Acyclic)
    (ht : OneParent O.H) (ht' : OneParent O'.H) : KeepsChildrenSet O O' g hR.range := by
  have hinj {X Y} (h : gF g hR.range X = gF g hR.range Y) : X = Y := Fin.ext (hR.inj X Y X.2 Y.2 (congrArg Fin.val h))
  have hne {n} {H : FinHigraph n} (hc : H.Acyclic) {x y} (h : y ∈ H.sub x) : x ≠ y := by
    rintro rfl; exact hc _ (.single h)
  have new {y} (h : ¬ ∃ Y, y = gF g hR.range Y) : ∃ W, O.H.sub W = [] ∧ O'.H.SubPlus (gF g hR.range W) y :=
    hR.newBeneath y fun X e => h ⟨X, Fin.ext e.symm⟩
  intro X hX y
  constructor
  · intro hy
    by_cases h : ∃ Y, y = gF g hR.range Y
    · obtain ⟨Y, rfl⟩ := h
      rcases ReflTransGen.cases_tail ((hR.contain X Y).2 (.single hy)) with rfl | ⟨P, hP, hPY⟩
      · exact absurd rfl (hne hc' hy)
      · have := ht'.above ((hR.contain P Y).1 (.single hPY)) (fun e => hne hc hPY (hinj e)) hy
        exact ⟨Y, eq_of_subStar hc hP ((hR.contain P X).2 this) ▸ hPY, rfl⟩
    · obtain ⟨W, hW, hs⟩ := new h
      have := ht'.above hs.to_reflTransGen (fun e => h ⟨W, e.symm⟩) hy
      exact absurd (subStar_atomic hW ((hR.contain W X).2 this) ▸ hW) hX
  · rintro ⟨Y, hY, rfl⟩
    rcases ReflTransGen.cases_tail ((hR.contain X Y).1 (.single hY)) with e | ⟨p, hp, hpY⟩
    · exact absurd (hinj e.symm) (hne hc hY)
    by_cases h : ∃ Z, p = gF g hR.range Z
    · obtain ⟨Z, rfl⟩ := h
      have := ht.above ((hR.contain Z Y).2 (.single hpY)) (fun e => hne hc' hpY (e ▸ rfl)) hY
      exact eq_of_subStar hc ((hR.contain X Z).2 hp) this ▸ hpY
    · obtain ⟨W, hW, hs⟩ := new h
      cases subStar_atomic hW ((hR.contain W Y).2 (hs.tail hpY).to_reflTransGen)
      exact absurd (hs.tail hpY) (hc' _)

theorem Refines.atomCorrespondence_of_tree {O O' : Org} {g : ℕ → ℕ} (hR : Refines O O' g) (hc : O.H.Acyclic)
    (hc' : O'.H.Acyclic) (ht : OneParent O.H) (ht' : OneParent O'.H) (h1 : NoNewOrthogonality O O' g hR.range)
    (h4 : KeepsLabels O O' g hR.range) (h5 : NoNewEdges O O' g hR.range) : AtomCorrespondence O O' g (OldBearer O) :=
  atomCorrespondence_of hR.const hR.out (fun X h _ => h1 X h) (hR.keepsChildrenSet hc hc' ht ht') h4
    (keepsEdgesInto_of (fun X Y h => Fin.ext (hR.inj X Y X.2 Y.2 (congrArg Fin.val h))) h5)

end Cascade.Reorganization.Refinement
