import CascadeMemory.FutureTests.Calculus.Basic
import CascadeMemory.Support.Transversals.ViolationFamily

/-!
# Which points keep a record of hits

A part `D` of `C` hits the same tests as `C` exactly when, reading each point as the premise that a test misses it, `D`
excludes every test that `C` hits.  So the minimal sufficient parts are the supports of this exclusion, and the
points that every sufficient part contains are its essential premises: those met alone by some test, within `C`.
-/

set_option autoImplicit false

namespace Cascade.Support.Transversals

open FutureTests.Calculus

variable {Ω : Type} {S : Set (Set Ω)} {C D : Set Ω}

theorem same_iff_excludes (h : D ⊆ C) :
    Same S D C ↔ Excludes S (fun x T => x ∉ T) (Hit C) {True} D := by
  refine ⟨fun hs T hT hX => ?_, fun hx T hT => ⟨fun ⟨x, hx, hT⟩ => ⟨x, h hx, hT⟩, fun hC => ?_⟩⟩
  · obtain ⟨x, hx, hxT⟩ := (hs T hT.1).2 (of_eq_true hX)
    exact hT.2 x hx hxT
  · by_contra hD
    exact hx T ⟨hT, fun x hx hxT => hD ⟨x, hx, hxT⟩⟩ (eq_true hC)

theorem forall_same_mem_iff {x : Ω} (hx : x ∈ C) :
    (∀ D ⊆ C, Same S D C → x ∈ D) ↔ ∃ T ∈ S, C ∩ T = {x} := by
  constructor
  · intro h
    by_contra! hn
    refine (h (C \ {x}) Set.sdiff_subset fun T hT => ⟨fun ⟨y, hy, hyT⟩ => ⟨y, hy.1, hyT⟩, fun ⟨y, hy, hyT⟩ => ?_⟩).2 rfl
    by_contra hD
    have key : ∀ z ∈ C ∩ T, z = x := fun z hz => by_contra fun hne => hD ⟨z, ⟨hz.1, hne⟩, hz.2⟩
    exact hn T hT (Set.eq_singleton_iff_unique_mem.2 ⟨key y ⟨hy, hyT⟩ ▸ ⟨hy, hyT⟩, key⟩)
  · rintro ⟨T, hT, he⟩ D hD hs
    obtain ⟨y, hy, hyT⟩ := (hs T hT).2 ⟨x, hx, (he.ge rfl).2⟩
    exact (show y = x from he.le ⟨hD hy, hyT⟩) ▸ hy

end Cascade.Support.Transversals
