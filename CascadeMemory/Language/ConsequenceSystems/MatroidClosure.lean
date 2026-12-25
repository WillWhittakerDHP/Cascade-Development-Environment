import CascadeMemory.Language.ConsequenceSystems.Exchange

/-!
# Consequence systems, closure operators and matroids

Consequence systems are Mathlib's closure operators on sets (`isConsequence_iff_closureOperator`).  On a finite set of
facts, exchange says exactly that the consequence is the closure of a matroid (`exchange_iff_matroid_closure`).  In any
consequence system, exchange fails exactly when two additions to one set have consequences lying strictly one inside the
other, both strictly above those of the set (`not_exchange_iff_strict_chain`).
-/

set_option autoImplicit false

namespace Cascade.Language.ConsequenceSystems

open Set

variable {E : Type*} {cl : Set E → Set E}

theorem isConsequence_iff_closureOperator :
    IsConsequence cl ↔ ∃ c : ClosureOperator (Set E), ⇑c = cl :=
  ⟨fun h => ⟨⟨⟨cl, fun _ _ => h.mono⟩, h.ext, h.idem, _, fun {_} => Iff.rfl⟩, rfl⟩, by
    rintro ⟨c, rfl⟩
    exact ⟨c.le_closure, fun h => c.monotone h, c.idempotent⟩⟩

theorem not_exchange_iff_strict_chain (hcl : IsConsequence cl) :
    ¬ Exchange cl ↔ ∃ (S : Set E) (e f : E),
      cl S ⊂ cl (insert f S) ∧ cl (insert f S) ⊂ cl (insert e S) := by
  have sub : ∀ {S e f}, f ∈ cl (insert e S) → cl (insert f S) ⊆ cl (insert e S) := fun {S e f} h =>
    hcl.idem (insert e S) ▸ hcl.mono (insert_subset h ((subset_insert _ _).trans (hcl.ext _)))
  constructor
  · intro h
    simp only [Exchange, not_forall] at h
    obtain ⟨S, e, f, hf, hfS, he⟩ := h
    exact ⟨S, e, f, ⟨hcl.mono (subset_insert _ _), fun h => hfS (h (hcl.ext _ (mem_insert _ _)))⟩,
      sub hf, fun h => he (h (hcl.ext _ (mem_insert _ _)))⟩
  · rintro ⟨S, e, f, h1, h2⟩ hx
    refine h2.2 (sub (hx S e f (h2.1 (hcl.ext _ (mem_insert _ _))) fun hf => h1.2 ?_))
    exact hcl.idem S ▸ hcl.mono (insert_subset hf (hcl.ext S))

theorem exchange_iff_matroid_closure [Finite E] (hcl : IsConsequence cl) :
    Exchange cl ↔ ∃ M : Matroid E, M.E = univ ∧ M.closure = cl := by
  constructor
  · intro hx
    let Indep : Set E → Prop := fun I => ∀ e ∈ I, e ∉ cl (I \ {e})
    have hins : ∀ {I e}, Indep I → e ∉ cl I → Indep (insert e I) := by
      intro I e hI he x hxI hxc
      have heI : e ∉ I := fun h => he (hcl.ext I h)
      rcases hxI with rfl | hxI
      · rw [insert_sdiff_self_of_notMem heI] at hxc
        exact he hxc
      · have hne : e ≠ x := fun h => heI (h ▸ hxI)
        rw [insert_sdiff_of_notMem _ (by simpa using hne)] at hxc
        have := hx _ _ _ hxc (hI x hxI)
        rw [insert_sdiff_singleton, insert_eq_of_mem hxI] at this
        exact he this
    have hsub : ∀ {I J}, Indep J → I ⊆ J → Indep I := fun hJ h e he hc =>
      hJ e (h he) (hcl.mono (sdiff_subset_sdiff_left h) hc)
    have hdep : ∀ {I e}, Indep (insert e I) → e ∈ cl I → e ∈ I := by
      intro I e hI he
      by_contra heI
      exact hI e (mem_insert _ _) (by rwa [insert_sdiff_self_of_notMem heI])
    let IM : IndepMatroid E :=
      { E := univ
        Indep := Indep
        indep_empty := fun _ h => h.elim
        indep_subset := fun _ _ => hsub
        indep_aug := by
          intro I B hI hImax hB
          by_contra! hn
          have hBI : B ⊆ cl I := fun x hxB => by
            by_contra hxI
            exact hn x ⟨hxB, fun h => hxI (hcl.ext I h)⟩ (hins hI hxI)
          have hspan : ∀ x, x ∈ cl I := fun x => by
            rw [← hcl.idem I]
            refine hcl.mono hBI ?_
            by_contra hxB
            exact hxB (hcl.ext B (hB.le_of_ge (hins hB.prop hxB) (subset_insert _ _) (mem_insert _ _)))
          exact hImax ⟨hI, fun J hJ hIJ x hxJ => hdep (hsub hJ (insert_subset hxJ hIJ)) (hspan x)⟩
        indep_maximal := fun X _ I hI hIX =>
          (toFinite {J | Indep J ∧ J ⊆ X}).exists_le_maximal ⟨hI, hIX⟩
        subset_ground := fun _ _ => subset_univ _ }
    refine ⟨IM.matroid, rfl, funext fun X => ?_⟩
    obtain ⟨I, hI⟩ := IM.matroid.exists_isBasis X (subset_univ _)
    have hIi : Indep I := hI.indep
    have key : IM.matroid.closure I = cl I := by
      ext x
      rw [hI.indep.mem_closure_iff']
      refine ⟨fun h => ?_, fun h => ⟨mem_univ _, fun hi => hdep hi h⟩⟩
      by_contra hxI
      exact hxI (hcl.ext I (h.2 (hins hIi hxI)))
    have hXI : X ⊆ cl I := key ▸ hI.subset_closure
    rw [← hI.closure_eq_closure, key]
    exact (hcl.mono hI.subset).antisymm (hcl.idem I ▸ hcl.mono hXI)
  · rintro ⟨M, -, rfl⟩ S e f hf hfS
    exact (M.closure_exchange ⟨hf, hfS⟩).1

end Cascade.Language.ConsequenceSystems
