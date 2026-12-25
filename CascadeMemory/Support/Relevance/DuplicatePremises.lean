import CascadeMemory.Family.Hull.ResponseSets

/-!
# Two premises that say the same

If `r` holds in the same situations of the background as `p`, and `p` alone excludes while the background does not, then
`{p}` and `{p, r}` leave the same situations but have the support families `{{p}}` (the case `r = p`) and `{{p}, {r}}`.
So the admitted family does not determine the supports, nor their hull.
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

open Family.Hull.ResponseSets

theorem supportFam_duplicate {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A} {p r : P}
    (h : ∀ m ∈ base, prem p m ↔ prem r m) (hx : Excludes base prem q X {p}) (h0 : ¬ Excludes base prem q X ∅) :
    fam base prem {p, r} = fam base prem {p} ∧ supportFam base prem q X {p, r} = {{p}, {r}} ∧
      Family.hull (supportFam base prem q X {p, r}) = (OrderDual.toDual ({p} ∩ {r}), {p, r}) := by
  have hr : Excludes base prem q X {r} := fun m hm => hx m ⟨hm.1, by
    rintro _ rfl; exact (h m hm.1).2 (hm.2 r rfl)⟩
  have hs : supportFam base prem q X {p, r} = {{p}, {r}} := by
    have single {s : P} (hs : Excludes base prem q X {s}) (hm : s ∈ ({p, r} : Set P)) :
        IsSupport base prem q X {p, r} {s} :=
      ⟨Set.singleton_subset_iff.2 hm, hs, fun T hT => Set.ssubset_singleton_iff.1 hT ▸ h0⟩
    ext S
    refine ⟨fun hS => ?_, ?_⟩
    · obtain ⟨s, hsS⟩ := Set.nonempty_iff_ne_empty.2 fun e => h0 (e ▸ hS.2.1)
      have key (hs : Excludes base prem q X {s}) : S = {s} := by
        by_contra hne
        exact hS.2.2 {s} ((Set.singleton_subset_iff.2 hsS).ssubset_of_ne (Ne.symm hne)) hs
      rcases hS.1 hsS with rfl | rfl
      exacts [.inl (key hx), .inr (key hr)]
    · rintro (rfl | rfl)
      exacts [single hx (.inl rfl), single hr (.inr rfl)]
  refine ⟨?_, hs, by simp [hs, Family.hull, Set.pair_comm r p]⟩
  ext m
  simp only [fam, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.mem_ofPred_eq]
  exact and_congr_right fun hm => and_iff_left_of_imp (h m hm).1

end Cascade.Support.Relevance
