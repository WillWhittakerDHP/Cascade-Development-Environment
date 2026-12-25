import Cascade.Family
import Cascade.Support

/-!
# Reporting what a law excludes and what evidence excludes

An answer that lists separately the values excluded by a law, those excluded by the evidence and those that remain
leaves none out exactly when every value compatible with each is compatible with both (`separate_exclusions_iff`). A
value can be excluded only by the two together: when the law is that two Booleans are equal and the evidence that the
first is `true`, each alone leaves both values of the second open (`excluded_only_together`).  When neither the laws nor
the records of a catalogue exclude a set of answers alone, every support of its exclusion contains a law and a record
(`IsSupport.meets_both`).
-/

set_option autoImplicit false

namespace Cascade.Family.Restriction
open Cascade.Answer

variable {M A : Type}

theorem separate_exclusions_iff (Γ : Set M) (law evidence : M → Prop) (q : M → A) :
    Field Γ q = (Field Γ q \ Field (restrict Γ law) q) ∪ (Field Γ q \ Field (restrict Γ evidence) q) ∪
        Field (restrict (restrict Γ law) evidence) q ↔
      Field (restrict Γ law) q ∩ Field (restrict Γ evidence) q ⊆ Field (restrict (restrict Γ law) evidence) q := by
  have h1 := restrict_field_sub Γ law q
  have h2 := (restrict_field_sub (restrict Γ law) evidence q).trans h1
  rw [← Set.diff_inter]
  constructor
  · rintro h a ha
    exact (h.subset (h1 ha.1)).resolve_left fun h => h.2 ha
  · intro h
    refine Set.Subset.antisymm (fun a ha => ?_) (Set.union_subset Set.sdiff_subset h2)
    exact (em _).symm.imp (⟨ha, ·⟩) (h ·)

theorem excluded_only_together :
    let law : Bool × Bool → Prop := fun m => m.1 = m.2
    let evidence : Bool × Bool → Prop := fun m => m.1 = true
    Field (restrict Set.univ law) Prod.snd = Set.univ ∧ Field (restrict Set.univ evidence) Prod.snd = Set.univ ∧
      Field (restrict (restrict Set.univ law) evidence) Prod.snd = {true} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext b <;> simp [Field, restrict]

theorem IsSupport.meets_both {P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}
    {laws records S : Set P} (hl : ¬ Support.Excludes base prem q X laws)
    (hr : ¬ Support.Excludes base prem q X records) (h : Support.IsSupport base prem q X (laws ∪ records) S) :
    (S ∩ laws).Nonempty ∧ (S ∩ records).Nonempty := by
  constructor <;> by_contra hn
  · exact hr (h.2.1.mono fun p hp => (h.1 hp).resolve_left fun hp' => hn ⟨p, hp, hp'⟩)
  · exact hl (h.2.1.mono fun p hp => (h.1 hp).resolve_right fun hp' => hn ⟨p, hp, hp'⟩)

end Cascade.Family.Restriction
