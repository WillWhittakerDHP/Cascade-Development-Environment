import CascadeMemory.Organization.Supplier.Readings

/-!
# One thing followed over dates, its bearer not recorded

At each of finitely many dates some keys are read of one thing: is it a constituent or a member of a whole, in a
component of it, does it reach it in so many steps.  Which bearer it was at is not recorded.  The organization is
any well-formed one with at least `N` blobs, and nobody has described it.

One unchanged organization explains all the readings, the thing being at some bearer at each date, exactly when the
readings of each date have no conflict and no whole has the thing as a member by one reading and in a component by
another (`unrecorded_bearers_iff`).  The bearers may be chosen different at different dates, so only the second
condition relates dates.  When the bearers are recorded,
`Cascade.Organization.Supplier.Readings.exists_fits_iff_not_conflict` applies to the readings of all dates together.
-/

set_option autoImplicit false

namespace Cascade.State.Present.UnrecordedBearers
open Cascade.Reference Cascade.Organization.Supplier.Realization Cascade.Organization.Supplier.Readings

/-- The readings, taken at the bearer `b`. -/
def atB (b : ℕ) (l : List (Key × Bool)) : List ((Key × ℕ) × Bool) := l.map fun e => ((e.1, b), e.2)

theorem conflict_atB (b b' : ℕ) (l : List (Key × Bool)) : Conflict (atB b l) ↔ Conflict (atB b' l) := by
  simp [Conflict, atB]

theorem unrecorded_bearers_iff {ι : Type} [Finite ι] (r : ι → List (Key × Bool)) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ∃ b : ι → ℕ, ∀ i, Fits O.atoms (atB (b i) (r i))) ↔
      (∀ i, ¬ Conflict (atB 0 (r i))) ∧ ∀ i j X c, (.member X, true) ∈ r i → (.inComponent X c, true) ∉ r j := by
  constructor
  · rintro ⟨O, hO, -, b, h⟩
    have law := organizational_atoms hO
    refine ⟨fun i => (conflict_atB (b i) 0 _).not.1 (not_conflict_of_fits law (h i)), fun i j X c hm hc => ?_⟩
    exact (law.components X ⟨c, b j, (h j _ (List.mem_map.2 ⟨_, hc, rfl⟩)).2 rfl⟩ (b i)).1
      ((h i _ (List.mem_map.2 ⟨_, hm, rfl⟩)).2 rfl)
  · rintro ⟨hloc, hno⟩
    have := Fintype.ofFinite ι
    let b : ι → ℕ := fun i => (Finite.equivFin ι i).val
    have hb : ∀ {i j}, b i = b j → i = j := fun h => (Finite.equivFin ι).injective (Fin.ext h)
    let R := Finset.univ.toList.flatMap fun i => atB (b i) (r i)
    have mem : ∀ {e}, e ∈ R → ∃ i, e.1.2 = b i ∧ e ∈ atB (b i) (r i) ∧ (e.1.1, e.2) ∈ r i := fun he => by
      obtain ⟨i, -, he⟩ := List.mem_flatMap.1 he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      exact ⟨i, rfl, he, hx⟩
    obtain ⟨O, hO, hN, hf⟩ := (exists_fits_iff_not_conflict R N).2 <| by
      rintro (⟨e, he, e', he', ht, hq, hE⟩ | ⟨⟨⟨k, _⟩, v⟩, he, ⟨⟨k', _⟩, v'⟩, he', ⟨ht, ht'⟩, hX⟩ |
        ⟨e, he, e', he', e'', he'', ht, hq, hC⟩)
      · obtain ⟨i, h1, h2, -⟩ := mem he
        obtain ⟨j, h1', h2', -⟩ := mem he'
        obtain rfl : i = j := hb (h1.symm.trans (hq.trans h1'))
        exact (conflict_atB _ (b i) _).not.1 (hloc i) (.inl ⟨e, h2, e', h2', ht, hq, hE⟩)
      · obtain ⟨i, -, -, h3⟩ := mem he
        obtain ⟨j, -, -, h3'⟩ := mem he'
        subst ht; subst ht'
        cases k <;> cases k' <;> simp only [Excludes] at hX <;> subst hX
        exacts [hno _ _ _ _ h3 h3', hno _ _ _ _ h3' h3]
      · obtain ⟨i, h1, h2, -⟩ := mem he
        obtain ⟨j, h1', h2', -⟩ := mem he'
        obtain ⟨l, h1'', h2'', -⟩ := mem he''
        obtain rfl : i = j := hb (h1.symm.trans (hq.1.trans h1'))
        obtain rfl : i = l := hb (h1.symm.trans (hq.2.trans h1''))
        exact (conflict_atB _ (b i) _).not.1 (hloc i) (.inr (.inr ⟨e, h2, e', h2', e'', h2'', ht, hq, hC⟩))
    exact ⟨O, hO, hN, b, fun i e he => hf e (List.mem_flatMap.2 ⟨i, by simp, he⟩)⟩

end Cascade.State.Present.UnrecordedBearers
