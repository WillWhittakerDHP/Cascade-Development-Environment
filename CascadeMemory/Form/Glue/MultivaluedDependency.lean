import CascadeMemory.Form.Glue.JoinInterface

/-!
# Multivalued dependency over a declared interface, and permutability

Let `ω` be any setoid coarser than both kernels, such as the kernel of the coordinate overlap of two windows.  Any two
`ω`-related points can be recombined iff the two kernels permute and `ω` is their join (`mvd_iff_permute_and_join_eq`).

At `θi = x ⊓ z`, `θj = y ⊓ z` and `ω = z` this is the conditional independence of `x` and `y` given `z`: whenever two
points agree on `z`, some point has the `x`-reading of the first, the `y`-reading of the second and their common
`z`-reading.  For kernels of functions it is variation independence, Definition 2.5 of SRC-0061 (arXiv 1512.00245v1,
p. 8) in the form (iii) of Proposition 2.5.  It is symmetric, and holds whenever `z ≤ y`.

* **A pair.** `x` is independent of `y` and `w` together given `z` iff it is independent of `y` given `z` and of `w`
  given `y` and `z` (`mvd_inf_iff`).  This one equivalence contains decomposition, weak union and contraction, the
  separoid axioms P3, P4 and P5 of Definition 2.1 there.  Theorem 2.7 (p. 9) asserts them for variation independence,
  its P5 printed with the weaker conclusion that `x` is independent of `y` given `w` and `z`.
* **The common part.** For interfaces `z k` that `y` determines, `x` is independent of `y` given each iff it is so
  given their join `⨆ k, z k`, the information common to all of them (`mvd_iSup_iff`).  From each to the
  join, for two interfaces, this is the axiom P6 of a strong separoid (Definition 2.2, p. 4), which SRC-0061 states for
  variation independence after Theorem 2.7 without proof.
* **Limits.** `y` must determine the interfaces: two interfaces can each give independence and their join not
  (`mvd_sup_needs_le`).  The intersection property that drops the common part fails: `x` can be independent of `y`
  given `w` and of `w` given `y` without being independent of the two together (`mvd_intersection_fails`).
-/

namespace Cascade.Form.Glue.MultivaluedDependency

open JoinInterface Setoid

variable {S : Type}

theorem mvd_iff_permute_and_join_eq (θi θj ω : Setoid S) (hi : θi ≤ ω) (hj : θj ≤ ω) :
    (∀ s t, ω s t → ∃ u, θi s u ∧ θj u t) ↔ (Permute θi θj ∧ θi ⊔ θj = ω) := by
  constructor
  · intro H
    have hle : ω ≤ θi ⊔ θj := Setoid.le_def.mpr fun {s t} h => by
      obtain ⟨u, h1, h2⟩ := H s t h
      exact (θi ⊔ θj).trans' (Setoid.le_def.mp le_sup_left h1) (Setoid.le_def.mp le_sup_right h2)
    have heq : θi ⊔ θj = ω := le_antisymm (sup_le hi hj) hle
    refine ⟨?_, heq⟩
    rw [permute_iff]
    intro s u
    constructor
    · rintro ⟨t, h1, h2⟩
      have hsu : ω s u := ω.trans' (Setoid.le_def.mp hi h1) (Setoid.le_def.mp hj h2)
      obtain ⟨w, hw1, hw2⟩ := H u s (ω.symm' hsu)
      exact ⟨w, θj.symm' hw2, θi.symm' hw1⟩
    · rintro ⟨t, h1, h2⟩
      have hsu : ω s u := ω.trans' (Setoid.le_def.mp hj h1) (Setoid.le_def.mp hi h2)
      exact H s u hsu
  · rintro ⟨hp, heq⟩ s t h
    rw [← heq] at h
    exact (sup_rel_iff_of_permute hp).mp h

/-! ## Conditional independence -/

theorem mvd_inf_iff (x y w z : Setoid S) :
    (∀ s t, z s t → ∃ u, (x ⊓ z) s u ∧ (y ⊓ w ⊓ z) u t) ↔
      (∀ s t, z s t → ∃ u, (x ⊓ z) s u ∧ (y ⊓ z) u t) ∧
        ∀ s t, (y ⊓ z) s t → ∃ u, (x ⊓ (y ⊓ z)) s u ∧ (w ⊓ (y ⊓ z)) u t := by
  constructor
  · refine fun h => ⟨fun s t hst => ?_, fun s t hst => ?_⟩
    · obtain ⟨u, h1, ⟨h2, -⟩, h3⟩ := h s t hst
      exact ⟨u, h1, h2, h3⟩
    · obtain ⟨u, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h s t hst.2
      exact ⟨u, ⟨h1, y.trans' hst.1 (y.symm' h3), h2⟩, h4, h3, h5⟩
  · rintro ⟨h, h'⟩ s t hst
    obtain ⟨u, ⟨h1, h2⟩, hut⟩ := h s t hst
    obtain ⟨v, ⟨g1, -, g2⟩, g3, g4, g5⟩ := h' u t hut
    exact ⟨v, ⟨x.trans' h1 g1, z.trans' h2 g2⟩, ⟨g4, g3⟩, g5⟩

theorem mvd_iSup_iff {κ : Sort*} (x y : Setoid S) (z : κ → Setoid S) (hz : ∀ k, y ≤ z k) :
    (∀ s t, (⨆ k, z k) s t → ∃ u, (x ⊓ ⨆ k, z k) s u ∧ (y ⊓ ⨆ k, z k) u t) ↔
      ∀ k s t, z k s t → ∃ u, (x ⊓ z k) s u ∧ (y ⊓ z k) u t := by
  have le (k : κ) {s t : S} (h : z k s t) : (⨆ k, z k) s t := Setoid.le_def.1 (le_iSup z k) h
  constructor
  · intro h k s t hst
    obtain ⟨u, ⟨h1, -⟩, h2, -⟩ := h s t (le k hst)
    have hut := hz k h2
    exact ⟨u, ⟨h1, (z k).trans' hst ((z k).symm' hut)⟩, h2, hut⟩
  · intro h s t hst
    have hst' : Relation.EqvGen (fun a b => ∃ k, z k a b) s t := by
      rw [iSup, Setoid.sSup_eq_eqvGen] at hst
      simpa only [Set.exists_range_iff] using (show Relation.EqvGen (fun a b => ∃ r ∈ Set.range z, r a b) s t from hst)
    have : Std.Symm fun a b => ∃ k, z k a b := ⟨fun _ _ ⟨k, h⟩ => ⟨k, (z k).symm' h⟩⟩
    rw [Relation.EqvGen.eqvGen_eq_reflTransGen] at hst'
    clear hst
    induction hst' with
    | refl => exact ⟨s, Setoid.refl' _ _, Setoid.refl' _ _⟩
    | tail _ hab ih =>
      obtain ⟨k, hab⟩ := hab
      obtain ⟨u, ⟨h1, h2⟩, h3, -⟩ := ih
      obtain ⟨v, ⟨g1, g2⟩, g3, g4⟩ := h k u _ ((z k).trans' (hz k h3) hab)
      exact ⟨v, ⟨x.trans' h1 g1, Setoid.trans' _ h2 (le k g2)⟩, g3, le k g4⟩

theorem mvd_sup_needs_le : ∃ x y z w : Setoid (Fin 3),
    (∀ s t, z s t → ∃ u, (x ⊓ z) s u ∧ (y ⊓ z) u t) ∧ (∀ s t, w s t → ∃ u, (x ⊓ w) s u ∧ (y ⊓ w) u t) ∧
      ¬ ∀ s t, (z ⊔ w) s t → ∃ u, (x ⊓ (z ⊔ w)) s u ∧ (y ⊓ (z ⊔ w)) u t := by
  let x : Setoid (Fin 3) := ker fun s => decide (s = 2)
  let y : Setoid (Fin 3) := ker fun s => decide (s = 0)
  refine ⟨x, y, x, y, fun s t h => ⟨t, ⟨h, h⟩, Setoid.refl' _ _⟩, fun s t h => ⟨s, Setoid.refl' _ _, h, h⟩, fun h => ?_⟩
  have h01 : (x ⊔ y) 0 1 := Setoid.le_def.1 le_sup_left (show x 0 1 by simp [x, ker_def])
  have h12 : (x ⊔ y) 1 2 := Setoid.le_def.1 le_sup_right (show y 1 2 by simp [y, ker_def])
  obtain ⟨u, ⟨h1, -⟩, h2, -⟩ := h 2 0 (Setoid.symm' _ (Setoid.trans' _ h01 h12))
  replace h1 : decide ((2 : Fin 3) = 2) = decide (u = 2) := h1
  replace h2 : decide (u = 0) = decide ((0 : Fin 3) = 0) := h2
  clear h
  revert u; decide

theorem mvd_intersection_fails : ∃ x y w : Setoid Bool,
    (∀ s t, w s t → ∃ u, (x ⊓ w) s u ∧ (y ⊓ w) u t) ∧ (∀ s t, y s t → ∃ u, (x ⊓ y) s u ∧ (w ⊓ y) u t) ∧
      ¬ ∀ s t, (⊤ : Setoid Bool) s t → ∃ u, (x ⊓ ⊤) s u ∧ (y ⊓ w ⊓ ⊤) u t := by
  refine ⟨⊥, ⊥, ⊥, fun s t h => ⟨s, Setoid.refl' _ _, h, h⟩, fun s t h => ⟨s, Setoid.refl' _ _, h, h⟩, fun h => ?_⟩
  obtain ⟨u, ⟨h1, -⟩, ⟨h2, -⟩, -⟩ := h true false trivial
  replace h1 : true = u := h1
  replace h2 : u = false := h2
  exact absurd (h1.trans h2) (by decide)

end Cascade.Form.Glue.MultivaluedDependency
