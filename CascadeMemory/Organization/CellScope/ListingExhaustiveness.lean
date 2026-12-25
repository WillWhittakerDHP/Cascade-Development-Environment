import CascadeMemory.Organization.CellScope.ListingStability

/-!
# The marker `listed` does not say that the listing is exhaustive

A question about `10` is marked `listed` both over a specification that lists only `10` and puts the unlisted `13` in
the class asked about, and over an extension that lists `13` too (`listed_not_exhaustive`).  What `listed` guarantees is
that listing more bearers keeps the verdict (`cellScopeC_listed_sound`).
-/

set_option autoImplicit false

namespace Cascade.Organization.CellScope.Listing

open _root_.Organization.CellGen Counterexamples

theorem listed_not_exhaustive : ∃ S₁ S₂ : Spec, Spec.ListingExtension S₁ S₂ ∧
    (13 ∉ S₁.bs ∧ 13 ∈ S₂.bs ∧ S₁.cls 0 13 = true) ∧
    ∀ T ∈ [S₁, S₂], T.cellScope ⟨1, [[some 10]], T.org, [], [], [], []⟩ qGas = .listed :=
  ⟨⟨1, [0], [10], fun k b => k == 0 && (b == 10 || b == 13)⟩,
    ⟨1, [0], [10, 13], fun k b => k == 0 && (b == 10 || b == 13)⟩,
    ⟨rfl, rfl, by decide, fun _ _ _ => rfl⟩, by decide, by decide⟩

end Cascade.Organization.CellScope.Listing
