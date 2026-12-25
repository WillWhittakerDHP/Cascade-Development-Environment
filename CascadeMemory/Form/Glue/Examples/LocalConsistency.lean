import CascadeMemory.Form.Glue.Examples.NoEar
import CascadeMemory.Form.Glue.LocalConsistency
import CascadeMemory.Form.Glue.MultivaluedDependency

/-!
# Three readings that glue while pairs of them do not

The three readings of `NoEar` glue although two of their kernels do not permute (`glues_without_permuting`).  On three
disjoint copies of it, with the readings rotated, all three glue and no two do (`glues_but_no_pair`).  On
`00, 01, 10, 22` with the two coordinates, the multivalued dependency over the empty overlap and permutability both
fail, while the join of the kernels is finer than the overlap kernel (`mvd_iff_permute_without_join_eq`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Examples.LocalConsistency

open JoinInterface Setoid NoEar

theorem glues_without_permuting :
    GluesOn (L := fun _ => Fin 3 × Fin 3) va Set.univ ∧ ¬ Permute (ker (va 0)) (ker (va 1)) := by
  refine ⟨realized, fun h => ?_⟩
  have := (permute_iff.1 h 0 5).1 ⟨1, rfl, rfl⟩
  simp only [ker_def] at this
  revert this
  decide

/-- Three disjoint copies of the six points; in copy `c` the reading `k` is reading `k + c` of `NoEar`. -/
def rotated (k : Fin 3) (x : Fin 3 × Fin 6) : Fin 3 × Fin 3 × Fin 3 := (x.1, va (k + x.1) x.2)

theorem rotated_join {k l : Fin 3} {x y : Fin 3 × Fin 6}
    (h : joinSetoid (L := fun _ => Fin 3 × Fin 3 × Fin 3) rotated k l x y) :
    x.1 = y.1 ∧ joinSetoid (L := fun _ => Fin 3 × Fin 3) va (k + x.1) (l + x.1) x.2 y.2 := by
  let q : Fin 3 × Fin 6 → Σ c, Quotient (joinSetoid (L := fun _ => Fin 3 × Fin 3) va (k + c) (l + c)) :=
    fun x => ⟨x.1, Quotient.mk _ x.2⟩
  have hle : joinSetoid (L := fun _ => Fin 3 × Fin 3 × Fin 3) rotated k l ≤ ker q := by
    refine sup_le ?_ ?_ <;> rintro ⟨c, s⟩ ⟨d, t⟩ h <;> obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (ker_def.1 h)
    · exact congrArg (Sigma.mk c) (Quotient.sound (joinSetoid_of_left h))
    · exact congrArg (Sigma.mk c) (Quotient.sound (joinSetoid_of_right h))
  obtain ⟨c, s⟩ := x
  obtain ⟨d, t⟩ := y
  have := ker_def.1 (le_def.1 hle h)
  simp only [q, Sigma.mk.injEq] at this
  obtain ⟨rfl, this⟩ := this
  exact ⟨rfl, Quotient.exact (eq_of_heq this)⟩

theorem glues_but_no_pair :
    GluesOn (L := fun _ => Fin 3 × Fin 3 × Fin 3) rotated Set.univ ∧
      ∀ i j, i ≠ j → ¬ GluesOn (L := fun _ => Fin 3 × Fin 3 × Fin 3) rotated {i, j} := by
  constructor
  · intro e hA hJ
    refine (realizedOn_iff hA).2 fun k _ ⟨c, s⟩ hs => ?_
    -- the part of the family in copy `c`
    obtain ⟨f, hf⟩ : ∃ f : ∀ _ : Fin 3, Set (Fin 3 × Fin 3), ∀ l a, a ∈ f (l + c) ↔ (c, a) ∈ e l :=
      ⟨fun m => {a | (c, a) ∈ e (m - c)}, fun l a => by rw [Set.mem_setOf_eq, add_sub_cancel_right]⟩
    have hl : ∀ m, ∃ l, l + c = m := fun m => ⟨m - c, sub_add_cancel m c⟩
    have hr := realized f (fun m _ a ha => ?_) fun m _ n _ hmn => ?_
    · obtain ⟨u, hu, hus⟩ := (hr (k + c) trivial).superset ((hf k _).2 hs)
      exact ⟨(c, u), fun l _ => (hf l _).1 (hu (l + c) trivial), congrArg (Prod.mk c) hus⟩
    · obtain ⟨l, rfl⟩ := hl m
      obtain ⟨⟨d, t⟩, ht⟩ := hA l trivial ((hf l a).1 ha)
      obtain rfl : d = c := congrArg Prod.fst ht
      exact ⟨t, congrArg Prod.snd ht⟩
    · obtain ⟨l, rfl⟩ := hl m
      obtain ⟨l', rfl⟩ := hl n
      have hJ := jimg_eq_iff.1 (hJ l trivial l' trivial fun h => hmn (congrArg (· + c) h))
      refine jimg_eq_iff.2 ⟨fun s hs => ?_, fun t ht => ?_⟩
      · obtain ⟨⟨d, t⟩, ht, hst⟩ := hJ.1 (c, s) ((hf l _).1 hs)
        obtain ⟨rfl, hst⟩ := rotated_join hst
        exact ⟨t, (hf l' _).2 ht, hst⟩
      · obtain ⟨⟨d, s'⟩, hs', hst⟩ := hJ.2 (c, t) ((hf l' _).1 ht)
        obtain ⟨rfl, hst⟩ := rotated_join hst
        exact ⟨s', (hf l _).2 hs', hst⟩
  · intro i j hij h
    replace h := permute_iff.1 ((gluesOn_pair_iff_permute hij).1 h)
    -- the copy in which the two readings are the ones that do not permute
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, i + c = 0 ∧ j + c = 1 ∨ i + c = 1 ∧ j + c = 0 :=
      (by decide : ∀ i j : Fin 3, i ≠ j → ∃ c : Fin 3, i + c = 0 ∧ j + c = 1 ∨ i + c = 1 ∧ j + c = 0) i j hij
    have key : ∀ (a b : Fin 3) (u : Fin 3 × Fin 6), a + c = 0 → b + c = 1 → rotated b (c, 0) = rotated b u →
        rotated a u ≠ rotated a (c, 5) := by
      rintro a b ⟨d, u⟩ ha hb h1 h2
      obtain rfl : c = d := congrArg Prod.fst h1
      have h1 := congrArg Prod.snd h1
      have h2 := congrArg Prod.snd h2
      simp only [rotated, ha, hb] at h1 h2
      exact (by decide : ∀ u, va 1 0 = va 1 u → va 0 u ≠ va 0 5) u h1 h2
    rcases hc with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · obtain ⟨u, h1, h2⟩ := (h (c, 0) (c, 5)).1
        ⟨(c, 1), by simp [ker_def, rotated, hi]; decide, by simp [ker_def, rotated, hj]; decide⟩
      exact key i j u hi hj h1 h2
    · obtain ⟨u, h1, h2⟩ := (h (c, 0) (c, 5)).2
        ⟨(c, 1), by simp [ker_def, rotated, hj]; decide, by simp [ker_def, rotated, hi]; decide⟩
      exact key j i u hj hi h1 h2

theorem mvd_iff_permute_without_join_eq :
    let v : ∀ _ : Fin 2, Fin 4 → Fin 3 := ![![0, 0, 1, 2], ![0, 1, 0, 2]]
    (¬ ∀ s t, (⊤ : Setoid (Fin 4)) s t → ∃ u, ker (v 0) s u ∧ ker (v 1) u t) ∧ ¬ Permute (ker (v 0)) (ker (v 1)) ∧
      ∀ s t, (ker (v 0) ⊔ ker (v 1)) s t ↔ (s = 3 ↔ t = 3) := by
  intro v
  have hP : ¬ Permute (ker (v 0)) (ker (v 1)) := fun h => by
    have := (permute_iff.1 h 1 2).1 ⟨0, rfl, rfl⟩
    simp only [ker_def, v] at this
    revert this
    decide
  refine ⟨fun h => hP ((MultivaluedDependency.mvd_iff_permute_and_join_eq _ _ ⊤ le_top le_top).1 h).1, hP,
    fun s t => ?_⟩
  rw [← @decide_eq_decide (s = 3)]
  exact joinSetoid_iff_of_class (v := v) (i := 0) (j := 1) (fun s => decide (s = 3)) (by decide) (by decide) (by decide)

end Cascade.Form.Glue.Examples.LocalConsistency
