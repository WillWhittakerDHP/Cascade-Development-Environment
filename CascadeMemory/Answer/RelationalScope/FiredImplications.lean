import CascadeMemory.Answer.Scope.Converse.ConstraintKeeping

/-!
# The implications that fire support the whole verdict

The implication route searches forward from the known tuples and backward from the impossible ones.  The implications
used, those with a forced premise or an excluded conclusion, already give both searches the same results
(`closure_eq_of_fired`, `interior_eq_of_fired`).  So on the route's class every set of constraints containing them has
the verdict of all the constraints (`verdict_eq_of_fired`), and they are read off the two lists the route computes
(`IntervalSpec.verdict_keepSpec_of_fired`).
-/

set_option autoImplicit false

namespace Cascade.Language

namespace Implication
variable {σ : Signature} {E : Type} {K K' : Set (Implication σ E)} {lo up : σ.rel → List E → Prop}

theorem closure_eq_of_fired (hs : K' ⊆ K) (h : ∀ i ∈ K, closure K lo i.prem.1 i.prem.2 → i ∈ K') :
    closure K' lo = closure K lo := by
  have le : ∀ r es, closure K' lo r es → closure K lo r es := fun _ _ =>
    closure_le (fun i hi => closure_closed i (hs hi)) fun _ _ => le_closure
  funext r es
  exact propext ⟨le r es, closure_le (fun i hi hp => closure_closed i (h i hi (le _ _ hp)) hp) fun _ _ => le_closure⟩

theorem interior_eq_of_fired (hs : K' ⊆ K) (h : ∀ i ∈ K, ¬ interior K up i.concl.1 i.concl.2 → i ∈ K') :
    interior K' up = interior K up := by
  have le : ∀ r es, interior K up r es → interior K' up r es := fun _ _ =>
    le_interior (fun i hi => interior_closed i (hs hi)) fun _ _ => interior_le
  funext r es
  refine propext ⟨le_interior (X := interior K' up) (fun i hi hp => ?_) fun _ _ => interior_le, le r es⟩
  by_cases hc : interior K up i.concl.1 i.concl.2
  · exact le _ _ hc
  · exact interior_closed i (h i hi hc) hp

theorem verdict_eq_of_fired {base : Interp σ E} (q : Question σ) {py pn pi : σ.rel → Bool}
    (hy : q.yesCond.Oriented py) (hn : q.noCond.Oriented pn) (hi : q.inapCond.Oriented pi)
    (hKy : Upward py K) (hKn : Upward pn K) (hKi : Upward pi K) (hs : K' ⊆ K)
    (h : ∀ i ∈ K, closure K lo i.prem.1 i.prem.2 ∨ ¬ interior K up i.concl.1 i.concl.2 → i ∈ K') :
    q.verdict (family base lo up K') = q.verdict (family base lo up K) := by
  have hc := closure_eq_of_fired (lo := lo) hs fun i hi hp => h i hi (.inl hp)
  have hu := interior_eq_of_fired (up := up) hs fun i hi hp => h i hi (.inr hp)
  by_cases hg : Guard K lo up
  · have hg' : Guard K' lo up := by unfold Guard; rwa [hc]
    rw [verdict_eq q hg hy hn hi hKy hKn hKi, verdict_eq q hg' hy hn hi (fun i h => hKy i (hs h))
      (fun i h => hKn i (hs h)) fun i h => hKi i (hs h)]
    have e : ∀ p, upper base lo up K' p = upper base lo up K p := fun p => by unfold upper; rw [hc, hu]
    rw [e, e, e]
  · have hg' : ¬ Guard K' lo up := by unfold Guard; rwa [hc]
    rw [verdict_of_not_guard q hg, verdict_of_not_guard q hg']

end Implication

open Cascade.Answer Cascade.Answer.Scope.Converse.Relational in
theorem IntervalSpec.verdict_keepSpec_of_fired {σ : Signature} [DecidableEq σ.rel] (V : IntervalSpec σ) (q : Question σ)
    {K : List (Implication σ ℕ)} (hK : V.implications = some K) (hq : V.implicationApplies q = true) (T : ℕ → Bool)
    (hT : ∀ (n : ℕ) (hn : n < K.length), K[n].prem ∈ V.forced K ∨ K[n].concl ∈ V.excluded K → T n = true) :
    q.verdict (keepSpec T V).family = q.verdict V.family := by
  obtain ⟨K₁, h1, ⟨py, hy, hKy⟩, ⟨pn, hn, hKn⟩, ⟨pi, hi, hKi⟩⟩ := (V.implicationApplies_iff q).1 hq
  obtain rfl : K₁ = K := Option.some.inj (h1.symm.trans hK)
  have hK' : (keepSpec T V).implications = some (keepFrom T 0 K₁) := asImplications_keepFrom V.known T 0 _ _ hK
  rw [V.family_eq_implication hK, (keepSpec T V).family_eq_implication hK']
  refine Implication.verdict_eq_of_fired q hy hn hi hKy hKn hKi (fun i hi => ?_) fun i hi h => ?_
  · obtain ⟨n, hn, -, e⟩ := (mem_keepFrom 0 K₁).1 hi
    exact e ▸ List.getElem_mem hn
  · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hi
    suffices hf : K₁[n].prem ∈ V.forced K₁ ∨ K₁[n].concl ∈ V.excluded K₁ from
      (mem_keepFrom 0 K₁).2 ⟨n, hn, by rw [Nat.zero_add]; exact hT n hn hf, rfl⟩
    rcases h with h | h
    · refine .inl (((V.closure_iff K₁ _ _).1 h).elim (fun hl => ?_) id)
      exact Reach.subset_reach _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hi, rfl⟩, (V.loB_iff _).2 hl⟩)
    · by_contra hne
      refine h ((V.interior_iff K₁ _ _).2 ⟨?_, fun hx => hne (.inr hx)⟩)
      by_contra hup
      refine hne (.inr (Reach.subset_reach _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hi, rfl⟩, ?_⟩)))
      simpa [← V.upB_iff] using hup

end Cascade.Language
