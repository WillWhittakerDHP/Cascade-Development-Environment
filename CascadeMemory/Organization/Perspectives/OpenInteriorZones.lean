import Organization.Indispensable

/-!
# Overlapping zone records with an open interior

`OverlappingZones` lists three portions, the last standing for the anonymous interior.  Here the portions are any
type `X` with a map `rep` onto these three.  Every question that does not distinguish portions with the same
representative has the same field over `X` as over the list, for every record.  If the interior is infinite, the
landings left by the second record alone form no finite list, so no listed route returns them, though the two records
`(0, 1)` together still place the landing at a portion represented by `1`.
-/

set_option autoImplicit false

namespace Cascade.Organization.Perspectives.OpenInteriorZones
open Cascade.Answer _root_.Organization.Indispensable.OverlappingZones

variable {X A : Type} {rep : X → Por}

theorem field_eq_listed (h : Function.Surjective rep) (o : Fin 2 × Fin 2 → Prop) (q : Por → A) :
    Field {x | ∃ y, o y ∧ K (rep x) y} (q ∘ rep) = Field {p | ∃ y, o y ∧ K p y} q := by
  unfold Field
  rw [Set.image_comp]
  exact congrArg _ (Set.image_preimage_eq {p | ∃ y, o y ∧ K p y} h)

theorem second_record_not_listed (h : (rep ⁻¹' {2}).Infinite) :
    (∀ x, K (rep x) (0, 1) ↔ rep x = 1) ∧ ¬ ∃ l : List X, ∀ x, x ∈ l ↔ ∃ y, y.2 = 1 ∧ K (rep x) y := by
  refine ⟨fun x => (by decide : ∀ p, K p (0, 1) ↔ p = 1) _, fun ⟨l, hl⟩ => h (l.finite_toSet.subset fun x hx => ?_)⟩
  exact (hl x).2 ⟨(1, 1), rfl, by rw [show rep x = 2 from hx]; decide⟩

end Cascade.Organization.Perspectives.OpenInteriorZones
