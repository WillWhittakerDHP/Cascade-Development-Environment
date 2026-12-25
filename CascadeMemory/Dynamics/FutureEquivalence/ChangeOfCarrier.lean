import CascadeMemory.Dynamics.FutureEquivalence.Exchange

/-!
# Future equivalence and exchange when the states are replaced

Old and new states are paired by a relation `C` that the updates preserve, such as the graph of a map commuting with the
updates, in either direction.  When some new diagnosis exists at all, old future equivalence passes to paired states
exactly if the new diagnosis at a paired state is a function of the old diagnoses after every list of reports
(`fut_transfer_rel_iff`).  When it passes, so does exchange on a closed set of states (`exchangeOn_rel`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.Exchange

open Withdrawal.Ledgers.EntryLedger (runOps runOps_nil runOps_cons runOps_append Fut)

variable {S S' X α β : Type*} {δ : S → X → S} {δ' : S' → X → S'} {D : S → α} {D' : S' → β}
  {C : S → S' → Prop}

theorem fut_transfer_rel_iff [Nonempty β] (hC : ∀ s s' x, C s s' → C (δ s x) (δ' s' x)) :
    (∀ s s' t t', C s s' → C t t' → Fut δ D Set.univ s t → Fut δ' D' Set.univ s' t') ↔
      ∃ g : (List X → α) → β, ∀ s s', C s s' → D' s' = g fun w => D (runOps δ s w) := by
  classical
  constructor
  · intro h
    refine ⟨fun f => if hf : ∃ s s', C s s' ∧ f = fun w => D (runOps δ s w) then D' hf.choose_spec.choose
      else Classical.arbitrary β, fun s s' hs => ?_⟩
    have hf : ∃ t t', C t t' ∧ (fun w => D (runOps δ s w)) = fun w => D (runOps δ t w) := ⟨s, s', hs, rfl⟩
    refine Eq.trans ?_ (dif_pos hf).symm
    exact h _ _ _ _ hs hf.choose_spec.choose_spec.1
      (fun w _ => congrFun hf.choose_spec.choose_spec.2 w) [] (by simp)
  · rintro ⟨g, hg⟩ s s' t t' hs ht h w -
    have run : ∀ (w : List X) s s', C s s' → C (runOps δ s w) (runOps δ' s' w) := fun w => by
      induction w with
      | nil => exact fun _ _ => id
      | cons x w ih => exact fun s s' h => ih _ _ (hC s s' x h)
    rw [hg _ _ (run w s s' hs), hg _ _ (run w t t' ht)]
    exact congrArg g (funext fun u => by simpa only [runOps_append] using h (w ++ u) (by simp))

theorem exchangeOn_rel (hC : ∀ s s' x, C s s' → C (δ s x) (δ' s' x))
    (h : ∀ s s' t t', C s s' → C t t' → Fut δ D Set.univ s t → Fut δ' D' Set.univ s' t')
    {R : Set S} {Y : Set X} (hR : ClosedUnder δ R) (hex : ExchangeOn δ D R Y) :
    ClosedUnder δ' {s' | ∃ s ∈ R, C s s'} ∧ ExchangeOn δ' D' {s' | ∃ s ∈ R, C s s'} Y :=
  ⟨fun _ ⟨s, hs, hc⟩ x => ⟨δ s x, hR s hs x, hC _ _ x hc⟩, fun _ ⟨s, hs, hc⟩ x hx y hy =>
    h _ _ _ _ (hC _ _ y (hC _ _ x hc)) (hC _ _ x (hC _ _ y hc)) (hex s hs x hx y hy)⟩

end Cascade.Dynamics.FutureEquivalence.Exchange
