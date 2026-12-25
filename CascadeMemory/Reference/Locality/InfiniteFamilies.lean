import Cascade.Reference.Locality
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The admissible interpretations of an input are none or infinitely many

An interpretation gives attributes to every bearer, and an input lists finitely many candidates for its descriptions, so
the attributes of a bearer that no description refers to can be changed freely (`admissible_infinite`).
-/

set_option autoImplicit false

namespace Cascade.Reference

theorem admissible_infinite {A : Atoms} {I : InputA} (h : ∃ W, AdmissibleA A I W) :
    {W | AdmissibleA A I W}.Infinite := by
  obtain ⟨W, hW⟩ := h
  refine Set.infinite_of_injOn_mapsTo (f := fun b => setAttr W 0 b (!W.val 0 b)) ?_ ?_
    I.candBearers.finite_toSet.infinite_compl
  · intro b _ c _ e
    by_contra hbc
    simpa [setAttr, hbc] using congrFun (congrFun (congrArg World.val e) 0) b
  · exact fun b hb => (unreferred_invisibleA A I ⟨.tt, .tt⟩ W 0 b _ fun d hd => hb (hW.ref_mem_candBearers hd)).1.2 hW

end Cascade.Reference
