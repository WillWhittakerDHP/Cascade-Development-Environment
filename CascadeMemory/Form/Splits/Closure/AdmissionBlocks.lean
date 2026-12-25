import CascadeMemory.Form.Splits.Closure.Groupings

/-!
# The groups of an admitted family as compound coordinates

If `Γ` splits along `r`, it is the free product of its projections to the groups of `r`
(`unblock_bijOn`).  A criterion on `Γ` is then a criterion on that product, and its splittings there are
exactly its splittings relative to `Γ` along partitions coarser than `r` (`splitsS_unblock_iff`).  A
relative splitting that cuts a group of `r` is not seen there.

Take `r = rΓ`, the finest splitting of `Γ`, and let `rD` be the finest splitting of `C ∩ Γ`.  The finest
partition that respects `Γ` and along which `C` splits relative to `Γ` is `rΓ ⊔ rD` (`finest_respecting`).  Both
partitions are relative to the given coordinates: an invertible recoding can remove a tie
(`Recoding.XorRecoding.rect_image`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure

variable {ι : Type} {X : ι → Type}

/-- The restriction of a configuration to the group `k`. -/
def onBlock {r : Setoid ι} (k : Quotient r) (x : ∀ i, X i) : ∀ i : {i // Quotient.mk r i = k}, X i.1 :=
  fun i => x i.1

/-- The states of the group `k` that occur in `Γ`. -/
abbrev BlockState (r : Setoid ι) (Γ : Set (∀ i, X i)) (k : Quotient r) : Type := onBlock k '' Γ

/-- The configuration with the given group states. -/
def unblock {r : Setoid ι} {Γ : Set (∀ i, X i)} (y : ∀ k, BlockState r Γ k) : ∀ i, X i :=
  fun i => (y (Quotient.mk r i)).1 ⟨i, rfl⟩

theorem unblock_bijOn {r : Setoid ι} {Γ : Set (∀ i, X i)} (hΓ : SplitsS r Γ) :
    Set.BijOn (unblock (r := r) (Γ := Γ)) Set.univ Γ := by
  refine ⟨fun y _ => ?_, fun y _ z _ h => ?_, fun x hx => ⟨fun k => ⟨_, x, hx, rfl⟩, trivial, rfl⟩⟩
  · choose c hc h using fun k => (y k).2
    rw [show unblock y = glue (Quotient.mk r) c from funext fun i => (congrFun (h _) ⟨i, rfl⟩).symm]
    exact hΓ c hc
  · refine funext fun k => Subtype.ext (funext ?_)
    rintro ⟨i, rfl⟩
    exact congrFun h i

theorem splitsS_unblock_iff {r : Setoid ι} {Γ : Set (∀ i, X i)} (hΓ : SplitsS r Γ)
    (C : Set (∀ i, X i)) (s : Setoid (Quotient r)) :
    SplitsS s (unblock (r := r) (Γ := Γ) ⁻¹' C) ↔
      RelSplits (fun i => Quotient.mk s (Quotient.mk r i)) Γ C := by
  refine Iff.trans ?_
    (relSplits_iff_of_splits _ (splits_coarsen (Quotient.mk r) (Quotient.mk s) hΓ) C).symm
  refine ⟨fun h x hx => ?_, fun h y hy =>
    (h (fun q => unblock (y q)) fun q => ⟨hy q, (unblock_bijOn hΓ).mapsTo trivial⟩).1⟩
  choose y _ hy using fun q => (unblock_bijOn hΓ).surjOn (hx q).2
  obtain rfl : x = fun q => unblock (y q) := (funext hy).symm
  exact ⟨h y fun q => (hx q).1, (unblock_bijOn hΓ).mapsTo (x := glue (Quotient.mk s) y) trivial⟩

end Cascade.Form.Splits.Closure
