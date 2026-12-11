import Research.RelativeSplitThreeCoords

/-!
# Probes of the relative-split classification (B035, critic-1)

* Non-vacuity of `Bool3.classification`: a concrete role form (majority on the
  admitted set where `H → L`).
* The flip in coordinate 1 is needed in `three_values_of_and1_or1`: with `X1 = Bool`,
  AND and OR splits along `{1}|{2,3}` coexist with flips in coordinates 2 and 3.
-/

namespace RelativeSplitProbes
open RelativeSplit RelativeSplit.Bool3

/-- Admitted set: `H → L` with `L = x.1`, `H = x.2.1`. -/
def Γm : Set B3 := {x | x.2.1 = true → x.1 = true}

def Qm (x : B3) : Bool := x.1 && (x.2.1 || x.2.2)

theorem roleForm_example : RoleForm Γm Qm 0 1 2 false false false := by
  refine ⟨fun x hx => ⟨?_, ?_⟩, ⟨(false, false, true), ?_, ?_⟩, ⟨(true, false, false), ?_, ?_⟩,
    ⟨(true, false, true), ?_, ?_⟩, ⟨(true, true, false), ?_, ?_⟩⟩ <;>
    simp_all [Γm, Qm, ori, crd_zero, crd_one, crd_two]

theorem classification_nonvacuous :
    (AndSplit1 Γm Qm ∨ AndSplit2 Γm Qm ∨ AndSplit3 Γm Qm) ∧
      (OrSplit1 Γm Qm ∨ OrSplit2 Γm Qm ∨ OrSplit3 Γm Qm) ∧
      Flip1 Γm Qm ∧ Flip2 Γm Qm ∧ Flip3 Γm Qm :=
  (classification Γm Qm).2 ⟨0, 1, 2, by decide, by decide, by decide, false, false, false,
    roleForm_example⟩

/-- Without the coordinate-1 flip: `Q = x.2.1 && x.2.2` on all of `Bool³` has an AND and
an OR split along `{1}|{2,3}` (with constant singleton predicates) and flips in 2 and 3. -/
theorem flip1_needed :
    AndSplit1 (Set.univ : Set B3) (fun x => x.2.1 && x.2.2) ∧
    OrSplit1 (Set.univ : Set B3) (fun x => x.2.1 && x.2.2) ∧
    Flip2 (Set.univ : Set B3) (fun x => x.2.1 && x.2.2) ∧
    Flip3 (Set.univ : Set B3) (fun x => x.2.1 && x.2.2) := by
  refine ⟨⟨fun _ => true, fun y z => y && z, fun x _ => by simp⟩,
    ⟨fun _ => false, fun y z => y && z, fun x _ => by simp⟩,
    ⟨false, false, true, true, trivial, trivial, by decide⟩,
    ⟨false, true, false, true, trivial, trivial, by decide⟩⟩

end RelativeSplitProbes
