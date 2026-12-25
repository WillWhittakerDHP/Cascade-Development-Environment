import CascadeMemory.Organization.ElementField.FieldFormula

/-!
# Records that relate the answer to a reported value

A record may report a value `z` to which the answer is only related, by a relation `K`: a region it falls
in, where regions may overlap.  With nonempty admissible sets the field is the licensed answers with some admissible
value and some reported value that `K` allows and the record accepts (`field_relationFamily`), whatever `K` is.
Overlap of the reported values matters only for one interface serving all of them: single interface values
do so, for nonempty admissible sets, iff `K` is difunctional on the licensed reach set
(`single_valued_iff`).  Set-valued ones always do (`Cascade.Assembly.setRep_always`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ElementField
open Cascade.Answer Cascade.Assembly

variable {X V Z : Type}

/-- Answer, valuation and reported value, where the answer bears `K` to the reported value and the record
`S` reads the value at the answer together with the reported one. -/
def relationFamily (A : X → Set V) (Lic : X → Prop) (K : X → Z → Prop) (S : V → Z → Prop) :
    Set (X × (X → V) × Z) :=
  {p | Lic p.1 ∧ K p.1 p.2.2 ∧ S (p.2.1 p.1) p.2.2 ∧ ∀ x, p.2.1 x ∈ A x}

theorem field_relationFamily (A : X → Set V) (Lic : X → Prop) (K : X → Z → Prop) (S : V → Z → Prop)
    (hA : ∀ x, (A x).Nonempty) :
    Field (relationFamily A Lic K S) Prod.fst = {x | Lic x ∧ ∃ a ∈ A x, ∃ z, K x z ∧ S a z} := by
  ext x
  constructor
  · rintro ⟨⟨x, v, z⟩, ⟨hl, hk, hs, hv⟩, rfl⟩
    exact ⟨hl, v x, hv x, z, hk, hs⟩
  · rintro ⟨hl, a, ha, z, hk, hs⟩
    obtain ⟨⟨x, v⟩, ⟨hl, hs, hv⟩, rfl⟩ :=
      (field_elementFamily A Lic (S · z) hA).ge (show x ∈ {x | _} from ⟨hl, a, ha, hs⟩)
    exact ⟨(x, v, z), ⟨hl, hk, hs, hv⟩, rfl⟩

theorem single_valued_iff (A : X → Set V) (Lic : X → Prop) (K : X → Z → Prop) (R : V → Prop)
    (hA : ∀ x, (A x).Nonempty) :
    (∃ (I : Type) (ι : X → I) (κ : Z → I), ∀ z,
      Field (relationFamily A Lic K fun a z' => R a ∧ z' = z) Prod.fst =
        {x | (Lic x ∧ x ∈ reachSet A R) ∧ ι x = κ z}) ↔
      Difunctional fun (x : {x // Lic x ∧ x ∈ reachSet A R}) z => K x z := by
  classical
  have hF : ∀ z, Field (relationFamily A Lic K fun a z' => R a ∧ z' = z) Prod.fst =
      {x | (Lic x ∧ x ∈ reachSet A R) ∧ K x z} := fun z => by
    rw [field_relationFamily A Lic K _ hA]; ext x; simp only [reachSet, Set.mem_setOf_eq]; aesop
  simp only [hF, ← eqRep_iff_difunctional]
  constructor
  · rintro ⟨I, ι, κ, h⟩
    exact ⟨I, fun x => ι x, κ, fun x z => by simpa [x.2] using Set.ext_iff.1 (h z) x⟩
  · rintro ⟨I, ι, κ, h⟩
    refine ⟨Option I, fun x => if hx : _ then some (ι ⟨x, hx⟩) else none, fun z => some (κ z), fun z => ?_⟩
    ext x
    exact and_congr_right fun hx => by simpa [dif_pos hx] using h ⟨x, hx⟩ z

end Cascade.Organization.ElementField
