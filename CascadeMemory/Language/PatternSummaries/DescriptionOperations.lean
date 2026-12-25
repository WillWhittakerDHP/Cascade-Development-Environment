import CascadeMemory.Language.PatternSummaries.Congruences

/-!
# Operations on descriptions and on their pattern multisets

Adding, withdrawing, selecting, forgetting and coarsening the constituents of a finite description `t : X → Finset F`
act on its pattern multiset `desc t` as `add`, `del`, `sel`, `forget` and `coarse`.  For coarsening along a map the
portions are its fibres, and an empty fibre gives a constituent with the empty pattern (`desc_fibres`).  A relation
between descriptions that respects isomorphism of its input, and whose outputs from one input are isomorphic, acts on
pattern multisets as a partial function (`desc_eq_of_rel`).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.Congruence

open Finset

variable {F X Y : Type} [Fintype X] [Fintype Y]

theorem desc_option (t : X → Finset F) (T : Finset F) :
    desc (fun x : Option X => x.elim T t) = add T (desc t) := by
  simp [desc, add, univ_option, Finset.insertNone, Function.comp_def]

theorem desc_subtype (t : X → Finset F) (p : X → Prop) [DecidablePred p] :
    desc (fun x : {x // p x} => t x) = ((univ : Finset X).val.filter p).map t := by
  rw [← Finset.filter_val, ← Finset.subtype_map, Finset.map_val, Multiset.map_map, Finset.subtype_univ]
  rfl

theorem desc_sel (t : X → Finset F) (φ : Finset F → Prop) [DecidablePred φ] :
    desc (fun x : {x // φ (t x)} => t x) = sel φ (desc t) := by
  rw [desc_subtype, sel, desc, Multiset.filter_map]; rfl

theorem desc_del [DecidableEq F] [DecidableEq X] (t : X → Finset F) (x₀ : X) :
    desc (fun x : {x // x ≠ x₀} => t x) = del (t x₀) (desc t) := by
  rw [desc_subtype, del, desc, ← Multiset.map_erase_of_mem _ _ (mem_univ x₀), univ.nodup.erase_eq_filter]

theorem desc_forget [DecidableEq F] (t : X → Finset F) (G : Finset F) :
    desc (fun x => t x ∩ G) = forget G (desc t) := by
  simp [desc, forget]

theorem desc_fibres [Fintype F] [DecidableEq F] [DecidableEq Y] (t : X → Finset F) (f : X → Y) :
    let P := (univ : Finset Y).val.map fun y => desc fun x : {x // f x = y} => t x
    fine P = desc t ∧ coarse P = desc fun y => (univ.filter (f · = y)).biUnion t := by
  refine ⟨?_, ?_⟩
  · have h : fine ((univ : Finset Y).val.map fun y => desc fun x : {x // f x = y} => t x) =
        desc fun s : Σ y, {x // f x = y} => t s.2 := by
      rw [desc, ← Finset.univ_sigma_univ]
      simp [fine, desc, Finset.sigma, Multiset.sigma, Multiset.map_bind]
      rfl
    rw [h, desc, desc, ← Multiset.map_univ_val_equiv (Equiv.sigmaFiberEquiv f), Multiset.map_map]
    exact Multiset.map_congr rfl fun ⟨_, _, rfl⟩ _ => rfl
  · rw [coarse, Multiset.map_map]
    refine Multiset.map_congr rfl fun y _ => ?_
    ext a
    simp [mem_sup_iff, desc]

theorem sup_congr_add [DecidableEq F] (T : Finset F) : Congr Multiset.sup (add T) := fun M N h => by
  simp [add, h]

theorem sup_congr_forget [Fintype F] [DecidableEq F] (G : Finset F) : Congr Multiset.sup (forget G) := by
  have key (M : Multiset (Finset F)) : (forget G M).sup = M.sup ∩ G := by
    ext a; simp [mem_sup_iff, forget, ← and_assoc]
  intro M N h
  rw [key, key, h]

theorem desc_eq_of_rel [Fintype F] [DecidableEq F]
    (R : ∀ {X Y : Type} [Fintype X] [Fintype Y], (X → Finset F) → (Y → Finset F) → Prop)
    (transport : ∀ {X X' Y : Type} [Fintype X] [Fintype X'] [Fintype Y] {t : X → Finset F} {t' : X' → Finset F}
      {u : Y → Finset F} (e : X ≃ X'), (∀ x, t' (e x) = t x) → R t u →
      ∃ (Y' : Type) (_ : Fintype Y') (u' : Y' → Finset F), R t' u' ∧ ∃ i : Y ≃ Y', ∀ y, u' (i y) = u y)
    (outputs : ∀ {X Y Y' : Type} [Fintype X] [Fintype Y] [Fintype Y'] {t : X → Finset F} {u : Y → Finset F}
      {u' : Y' → Finset F}, R t u → R t u' → ∃ i : Y ≃ Y', ∀ y, u' (i y) = u y)
    {X X' Y Y' : Type} [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y'] {t : X → Finset F} {t' : X' → Finset F}
    {u : Y → Finset F} {u' : Y' → Finset F} (h : desc t = desc t') (hu : R t u) (hu' : R t' u') :
    desc u = desc u' := by
  obtain ⟨e, he⟩ := (desc_eq_iff_iso t t').1 h
  obtain ⟨_, _, v, hv, hi⟩ := transport e he hu
  exact ((desc_eq_iff_iso u v).2 hi).trans ((desc_eq_iff_iso v u').2 (outputs hv hu'))

end Cascade.Language.PatternSummaries.Congruence
