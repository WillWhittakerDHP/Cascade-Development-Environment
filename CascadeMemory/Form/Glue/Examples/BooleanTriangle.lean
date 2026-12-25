import CascadeMemory.Form.Glue.EarConditions
import CascadeMemory.Form.Glue.Windows.Examples

/-!
# Join gluing on the Boolean triangle

For each set `S` of Boolean triples with the readings `xy`, `yz`, `xz`, every attainable join-consistent family is
realized iff the readings can be eliminated one by one, iff one of them is injective on `S` (`glues_iff_eliminable`);
this holds for 131 of the 256 sets (`ncard_eliminable`).  On ternary values the first can hold without the second
(`Examples.NoEar`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Examples.BooleanTriangle

open JoinInterface Windows.Examples

/-- Two points have the same reading `k`. -/
def Same (k : Fin 3) (s t : Fin 8) : Prop := ∀ p, p ≠ ![2, 0, 1] k → ptFull s p = ptFull t p
deriving Decidable

/-- The reading of `s` in window `k` is kept when one value is struck out in window `k₀` and one in the next. -/
def Kept (k₀ : Fin 3) (p : Fin 8) (k : Fin 3) (s : Fin 8) : Prop :=
  ¬(k = k₀ ∧ Same k s p) ∧ ¬(k = k₀ + 1 ∧ Same k s (p ^^^ 1))
deriving Decidable

set_option synthInstance.maxSize 1000 in
theorem struck_out : ∀ b : Fin 8 → Bool, (∀ k, ∃ s t, b s ∧ b t ∧ s ≠ t ∧ Same k s t) →
    ∃ k₀ p, (∃ k s, b s ∧ Kept k₀ p k s ∧ ∀ u, b u → Same k u s → ∃ l, ¬ Kept k₀ p l u) ∧
      ∀ k l, k ≠ l → ∀ s, b s → Kept k₀ p k s → ∃ t, b t ∧ Kept k₀ p l t ∧
        ∃ m, b m ∧ (Same k s m ∨ Same l s m) ∧ (Same k m t ∨ Same l m t) := by
  decide +kernel

theorem glues_iff_eliminable (S : Set (Fin 8)) :
    let v := wr Utri fun s : S => ptFull s
    [∀ e, Attainable v Set.univ e → JoinConsistent v Set.univ e → RealizedOn v Set.univ e,
      Eliminable v Set.univ, ∃ k, Function.Injective (v k)].TFAE := by
  classical
  intro v
  have hv : ∀ k (s t : S), v k s = v k t ↔ Same k s t := fun k s t => wr_eq_iff _ k s t
  tfae_have 2 → 1 := realizedOn_of_eliminable
  tfae_have 3 → 2 := by
    rintro ⟨k, hk⟩
    have : ∀ i, Setoid.ker (v k) ≤ Setoid.ker (v i) := fun i s t h => congrArg (v i) (hk h)
    convert eliminable_insert_of_ker_le (i := k + 1) (by simp) (this _) <|
      eliminable_insert_of_ker_le (i := k + 2) (by simp) (this _) (.single (v := v) k) using 1
    ext i; clear this hk; revert i k; simp; decide
  tfae_have 1 → 3 := by
    intro h
    by_contra hn
    obtain ⟨k₀, p, ⟨k, s, hs, hks, hu⟩, hJ⟩ := struck_out (fun s => decide (s ∈ S)) fun k => by
      obtain ⟨s, t, hst, hne⟩ := Function.not_injective_iff.1 (not_exists.1 hn k)
      exact ⟨s, t, by simp, by simp, fun h => hne (Subtype.ext h), (hv k s t).1 hst⟩
    simp only [decide_eq_true_eq] at hs hu hJ
    let e : ∀ k, Set (Utri k → Fin 2) := fun k => v k '' {s | Kept k₀ p k s}
    have he : ∀ k (s : S), v k s ∈ e k ↔ Kept k₀ p k s := fun k s =>
      ⟨fun ⟨t, ht, hts⟩ => by
        have hts := (hv k t s).1 hts
        exact ⟨fun h => ht.1 ⟨h.1, fun q hq => (hts q hq).trans (h.2 q hq)⟩,
          fun h => ht.2 ⟨h.1, fun q hq => (hts q hq).trans (h.2 q hq)⟩⟩, fun h => ⟨s, h, rfl⟩⟩
    have hlink : ∀ k l, k ≠ l → ∀ s : S, v k s ∈ e k → ∃ t, v l t ∈ e l ∧ joinSetoid v k l s t := by
      intro k l hkl s hs
      obtain ⟨t, ht, hlt, m, hm, h1, h2⟩ := hJ k l hkl s s.2 ((he k s).1 hs)
      exact ⟨⟨t, ht⟩, (he l _).2 hlt, (joinSetoid v k l).trans'
        (h1.elim (fun h => joinSetoid_of_left ((hv k s ⟨m, hm⟩).2 h))
          fun h => joinSetoid_of_right ((hv l s ⟨m, hm⟩).2 h))
        (h2.elim (fun h => joinSetoid_of_left ((hv k ⟨m, hm⟩ ⟨t, ht⟩).2 h))
          fun h => joinSetoid_of_right ((hv l ⟨m, hm⟩ ⟨t, ht⟩).2 h))⟩
    obtain ⟨u, hu', hus⟩ := (h e (fun k _ => Set.image_subset_range _ _) (fun k _ l _ hkl => jimg_eq_iff.2
      ⟨hlink k l hkl, fun t ht => (hlink l k hkl.symm t ht).imp fun s hs => ⟨hs.1, by
        have := (joinSetoid v l k).symm' hs.2
        rwa [joinSetoid, sup_comm] at this⟩⟩) k trivial).superset ((he k ⟨s, hs⟩).2 hks)
    obtain ⟨l, hl⟩ := hu u u.2 ((hv k u ⟨s, hs⟩).1 hus)
    exact hl ((he l u).1 (hu' l trivial))
  tfae_finish

theorem ncard_eliminable :
    {S : Set (Fin 8) | Eliminable (wr Utri fun s : S => ptFull s) Set.univ}.ncard = 131 := by
  have h : {S : Set (Fin 8) | Eliminable (wr Utri fun s : S => ptFull s) Set.univ} =
      (fun S : Finset (Fin 8) => (S : Set (Fin 8))) ''
        ({S | ∃ k, ∀ s ∈ S, ∀ t ∈ S, Same k s t → s = t} : Finset (Finset (Fin 8))) := by
    ext S
    obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
    rw [Set.mem_setOf_eq, (glues_iff_eliminable (S : Set (Fin 8))).out 2 3 rfl rfl, Finset.coe_injective.mem_set_image]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact exists_congr fun k => ⟨fun h s hs t ht e => congrArg Subtype.val
        (@h ⟨s, hs⟩ ⟨t, ht⟩ ((wr_eq_iff ..).2 e)),
      fun h s t e => Subtype.ext (h s s.2 t t.2 ((wr_eq_iff ..).1 e))⟩
  rw [h, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  decide +kernel

end Cascade.Form.Glue.Examples.BooleanTriangle
