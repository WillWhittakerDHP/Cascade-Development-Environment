import CascadeMemory.Choice.Transversal.MinimalObstructions

/-!
# Which families of sufficient choices occur

Every family `E` of sets of tests is the family of breaking sets of the minimal obstructions of some data, and the
sufficient choices are then its transversals (`exists_breakers_eq`).  An upper family `F` is the family of transversals
of its blocker (`blocker_blocker`), so with `E = blocker F` every upper family of choices is the family of sufficient
choices of some data.
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open Family.UpperSets.Boundary _root_.Inquiry.Resolution

theorem exists_breakers_eq {ι : Type} (E : Set (Set ι)) :
    ∃ (X : Type) (t : ι → X → Prop) (I : Issue X), IsLowerSet I ∧
      breakers t '' {S | Minimal (Obstruction I t ∅ Set.univ) S} = E ∧ {J | Sufficient I t J Set.univ} = blocker E := by
  -- two cases for each `e ∈ E`, told apart by the tests in `e` alone; a set of cases resolves the issue when it
  -- contains no such pair
  let t (i : ι) (x : E × Bool) : Prop := i ∈ x.1.1 ∧ x.2
  let p (e : E) : Set (E × Bool) := {(e, false), (e, true)}
  let I : Issue (E × Bool) := {S | ∀ e, ¬ p e ⊆ S}
  have hI : IsLowerSet I := fun s u hu hs e he => hs e (he.trans hu)
  have hb (e : E) : breakers t (p e) = e.1 := by
    ext i; simp [breakers, Breaks, t, p]
  have ho (e : E) : Obstruction I t ∅ Set.univ (p e) :=
    ⟨Set.subset_univ _, ⟨(e, false), by simp [p]⟩, fun h => h e subset_rfl, fun _ h => h.elim⟩
  have hp {S : Set (E × Bool)} (hS : S ∉ I) : ∃ e, p e ⊆ S := by simpa [I] using hS
  refine ⟨E × Bool, t, I, hI, ?_, ?_⟩
  · ext B
    constructor
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨e, he⟩ := hp hS.1.2.2.1
      rw [Set.Subset.antisymm (hS.2 (ho e) he) he, hb]
      exact e.2
    · intro hB
      refine ⟨p ⟨B, hB⟩, ⟨ho _, fun S hS hle => ?_⟩, hb _⟩
      obtain ⟨e, he⟩ := hp hS.2.2.1
      obtain rfl : e = ⟨B, hB⟩ := by simpa [p] using hle (he (by simp [p] : (e, false) ∈ p e))
      exact he
  · ext J
    rw [Set.mem_setOf_eq, sufficient_iff_hits hI]
    constructor
    · intro h e he
      obtain ⟨i, hi, hbr⟩ := h _ (Set.subset_univ _) (ho ⟨e, he⟩).2.1 (ho ⟨e, he⟩).2.2.1
      exact ⟨i, (hb ⟨e, he⟩).subset hbr, hi⟩
    · intro h S _ _ hS
      obtain ⟨e, he⟩ := hp hS
      obtain ⟨i, hie, hi⟩ := h e.1 e.2
      exact ⟨i, hi, Breaks.mono he ((hb e).symm.subset hie)⟩

end Cascade.Choice.Transversal
