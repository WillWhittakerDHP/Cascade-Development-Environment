import CascadeMemory.Inquiry.WarrantedDates.Warranted

/-!
# Which changes of family and date keep a verdict

Passing from a date `t` and a family `G` to a date `t'` and a family `G'` keeps a warranted yes
for every condition exactly when the date is the same and the family has only shrunk (or no
history is left).  When one condition's verdict does improve, some history that failed has been
removed or has itself come to satisfy the condition.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.WarrantedDates

variable {Η T : Type*}

theorem forall_condition_warranted_imp_iff (G G' : Set Η) (t t' : T) :
    (∀ C : Η → T → Prop, t ∈ warranted G C → t' ∈ warranted G' C) ↔
      G' = ∅ ∨ (t' = t ∧ G' ⊆ G) := by
  constructor
  · intro H
    have key := H (fun h s => s = t ∧ h ∈ G) fun h hh => ⟨rfl, hh⟩
    rcases G'.eq_empty_or_nonempty with he | ⟨h, hh⟩
    · exact Or.inl he
    · exact Or.inr ⟨(key h hh).1, fun k hk => (key k hk).2⟩
  · rintro (rfl | ⟨rfl, hs⟩) C ht
    · exact fun h hh => hh.elim
    · exact warranted_anti hs C ht

theorem exists_removed_or_recovered {H H' : Set Η} {C : Η → T → Prop} {t t' : T}
    (ht : t ∉ warranted H C) (ht' : t' ∈ warranted H' C) :
    ∃ h ∈ H, ¬ C h t ∧ (h ∉ H' ∨ C h t') := by
  by_contra hcon
  push Not at hcon
  exact ht fun h hh => by_contra fun hC => (hcon h hh hC).2 (ht' h (hcon h hh hC).1)

end Cascade.Inquiry.WarrantedDates
