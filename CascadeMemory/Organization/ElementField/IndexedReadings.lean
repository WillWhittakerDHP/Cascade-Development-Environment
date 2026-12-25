import CascadeMemory.Organization.ElementField.FieldFormula
import Cascade.Support

/-!
# Readings at another index, and what an exclusion rests on

A bearer's value may be its history over times or conditions; `field_elementFamily` then applies as it
stands, with a record that reads one index.  If the admissible sets at different indices are unrelated and
nonempty, those at the other indices are idle (`field_unlinked`).  If values persist, a reading at any index
counts at all of them, and the sets intersect (`field_persistent`).

With nonempty sets, `excludes_iff` says which premises exclude a licensed answer `x`: only the one about `x` can,
unless the record accepts no value.
-/

set_option autoImplicit false

namespace Cascade.Organization.ElementField
open Cascade.Answer

variable {I X W : Type}

theorem field_unlinked (B : I → X → Set W) (Lic : X → Prop) (R : W → Prop)
    (hB : ∀ i x, (B i x).Nonempty) (t : I) :
    Field (elementFamily (fun x => {h : I → W | ∀ i, h i ∈ B i x}) Lic fun h => R (h t)) Prod.fst =
      Field (elementFamily (B t) Lic R) Prod.fst := by
  classical
  refine field_congr_reach _ _ _ _ _ (fun x => ⟨fun i => (hB i x).some, fun i => (hB i x).some_mem⟩)
    (hB t) fun x => ⟨fun ⟨h, hh, hr⟩ => ⟨h t, hh t, hr⟩, fun ⟨a, ha, hr⟩ => ?_⟩
  refine ⟨Function.update (fun i => (hB i x).some) t a, fun i => ?_, by simpa using hr⟩
  by_cases e : i = t
  · subst e; simpa using ha
  · simpa [e] using (hB i x).some_mem

theorem field_persistent (B : I → X → Set W) (Lic : X → Prop) (R : W → Prop) (t : I) :
    Field (elementFamily (fun x => {h : I → W | (∀ i, h i ∈ B i x) ∧ ∀ i j, h i = h j}) Lic
      fun h => R (h t)) Prod.fst = Field (elementFamily (fun x => ⋂ i, B i x) Lic R) Prod.fst :=
  field_eq_of_codes _ _ _ _ _ (fun p => (p.1, fun x => p.2 x t)) (fun p => (p.1, fun x _ => p.2 x))
    (fun _ ⟨hl, hr, hv⟩ => ⟨⟨hl, hr, fun x => Set.mem_iInter.2 fun i => by
      simpa only [(hv x).2 t i] using (hv x).1 i⟩, rfl⟩)
    (fun _ ⟨hl, hr, hv⟩ => ⟨⟨hl, hr, fun x => ⟨Set.mem_iInter.1 (hv x), fun _ _ => rfl⟩⟩, rfl⟩)

theorem excludes_iff (A : X → Set W) (Lic : X → Prop) (R : W → Prop) (hA : ∀ x, (A x).Nonempty)
    (S : Set X) {x : X} (hx : Lic x) :
    Support.Excludes {p : X × (X → W) | Lic p.1 ∧ R (p.2 p.1)} (fun y p => p.2 y ∈ A y) Prod.fst {x} S ↔
      ∀ a, R a → x ∈ S ∧ a ∉ A x := by
  classical
  constructor
  · intro h a ha
    by_contra hn
    refine h (x, Function.update (fun y => (hA y).some) x a) ⟨⟨hx, by simpa using ha⟩, fun y hy => ?_⟩ rfl
    by_cases e : y = x
    · subst e; simpa using not_not.1 fun h' => hn ⟨hy, h'⟩
    · simpa [e] using (hA y).some_mem
  · rintro h ⟨y, v⟩ ⟨⟨-, hr⟩, hv⟩ rfl
    exact (h _ hr).2 (hv _ (h _ hr).1)

end Cascade.Organization.ElementField
