import CascadeMemory.Reports.FaultLedger.OrderEffects

/-!
# The charged sources are the coarsest exact state

If every source has a positive cost, two files have the same per-source costs after every continuation exactly when they
charge the same sources at every history, that is, when their ledgers agree (`OrderEffects.ledger_eq_iff_violSrc_eq`).
The continuations are arbitrary: any source may report again, with any content (`future_pcost_eq_iff`).

Let no later report come from the sources in `C`, and let every continuation charge at least the sources `K h` at each
history `h`.  Two files have the same costs after such a continuation if at every `h` the charged sources outside `K h`
have the same total cost and the same members outside `C`, whatever the costs of the sources
(`pcost_append_eq_of_closed`): the sources charged anyway can be left out of the state, and of the closed sources only
the total cost is needed.  If the sources outside `C` have positive costs and some file with no source in `C` charges
exactly the sources `K h`, this is also necessary (`future_pcost_eq_iff_of_closed`).  `C` and `K h` may be empty.
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger

variable {H σ : Type*} [DecidableEq σ]

theorem pcost_append_eq_of_closed (b : H → ℕ) (cost : σ → ℕ) (C : Set σ) [DecidablePred (· ∈ C)] {K : H → Finset σ}
    {xs xs' ys : List (LReport H σ)} (hy : ∀ h, K h ⊆ violSrc ys h) (hC : ∀ r ∈ ys, r.src ∉ C)
    (e : ∀ h, ∑ s ∈ violSrc xs h \ K h, cost s = ∑ s ∈ violSrc xs' h \ K h, cost s ∧
      (violSrc xs h \ K h).filter (· ∉ C) = (violSrc xs' h \ K h).filter (· ∉ C)) :
    pcost b cost (xs ++ ys) = pcost b cost (xs' ++ ys) := by
  funext h
  have hY : ∀ s ∈ violSrc ys h, s ∉ C := fun s hs => by
    obtain ⟨r, hr, -, rfl⟩ := mem_violSrc.1 hs; exact hC r hr
  have key (us : List (LReport H σ)) : ∑ s ∈ violSrc (us ++ ys) h, cost s =
      ∑ s ∈ (violSrc us h \ K h).filter (· ∈ C), cost s +
        ∑ s ∈ (violSrc us h \ K h).filter (· ∉ C) ∪ violSrc ys h, cost s := by
    rw [← Finset.sum_union]
    · congr 1
      ext s
      have := @hy h s
      simp only [violSrc_append, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter] at *
      tauto
    · rw [Finset.disjoint_left]
      intro s hs hs'
      have := hY s
      simp only [Finset.mem_union, Finset.mem_filter] at hs hs'
      tauto
  obtain ⟨e₁, e₂⟩ := e h
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ C), ← Finset.sum_filter_add_sum_filter_not (violSrc xs' h \ K h)
    (· ∈ C), e₂] at e₁
  simp only [pcost, key, e₂, Nat.add_right_cancel e₁]

theorem future_pcost_eq_iff_of_closed (b : H → ℕ) {cost : σ → ℕ} (C : Set σ) [DecidablePred (· ∈ C)]
    (hc : ∀ s ∉ C, 0 < cost s) {K : H → Finset σ}
    (hK : ∃ zs : List (LReport H σ), violSrc zs = K ∧ ∀ r ∈ zs, r.src ∉ C) (xs xs' : List (LReport H σ)) :
    (∀ ys, (∀ h, K h ⊆ violSrc ys h) → (∀ r ∈ ys, r.src ∉ C) → pcost b cost (xs ++ ys) = pcost b cost (xs' ++ ys)) ↔
      ∀ h, ∑ s ∈ violSrc xs h \ K h, cost s = ∑ s ∈ violSrc xs' h \ K h, cost s ∧
        (violSrc xs h \ K h).filter (· ∉ C) = (violSrc xs' h \ K h).filter (· ∉ C) := by
  obtain ⟨zs, rfl, hz⟩ := hK
  refine ⟨fun e h => ?_, fun e ys hy hC => pcost_append_eq_of_closed b cost C hy hC e⟩
  have split (us : List (LReport H σ)) (Y : Finset σ) : ∑ s ∈ violSrc us h ∪ Y, cost s =
      ∑ s ∈ violSrc us h \ Y, cost s + ∑ s ∈ Y, cost s := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
  have e₀ := congrFun (e zs (fun _ => subset_rfl) hz) h
  simp only [pcost, violSrc_append, Nat.add_left_cancel_iff, split, Nat.add_right_cancel_iff] at e₀
  refine ⟨e₀, ?_⟩
  ext s
  simp only [Finset.mem_filter, and_congr_left_iff]
  intro hs
  have e₁ := congrFun (e (zs ++ [⟨s, fun _ => true⟩]) (fun _ => by
    rw [violSrc_append]; exact Finset.subset_union_left) (by simpa [or_imp, forall_and] using ⟨hz, hs⟩)) h
  have key : violSrc [(⟨s, fun _ => true⟩ : LReport H σ)] h = {s} := by simp [violSrc]
  simp only [pcost, violSrc_append, key, Nat.add_left_cancel_iff, split, Nat.add_right_cancel_iff] at e₁
  have d (us : List (LReport H σ)) : violSrc us h \ (violSrc zs h ∪ {s}) = (violSrc us h \ violSrc zs h).erase s := by
    ext; simp; tauto
  rw [d, d] at e₁
  have p := hc s hs
  have a (T : Finset σ) (ht : s ∈ T) := Finset.sum_erase_add T cost ht
  by_cases h₁ : s ∈ violSrc xs h \ violSrc zs h <;> by_cases h₂ : s ∈ violSrc xs' h \ violSrc zs h
  · simp only [h₁, h₂]
  · have := a _ h₁; rw [Finset.erase_eq_of_notMem h₂] at e₁; omega
  · have := a _ h₂; rw [Finset.erase_eq_of_notMem h₁] at e₁; omega
  · simp only [h₁, h₂]

theorem future_pcost_eq_iff (b : H → ℕ) {cost : σ → ℕ} (hc : ∀ s, 0 < cost s) (xs xs' : List (LReport H σ)) :
    (∀ ys, pcost b cost (xs ++ ys) = pcost b cost (xs' ++ ys)) ↔ violSrc xs = violSrc xs' := by
  classical
  simpa [funext_iff, Finset.filter_true] using
    (future_pcost_eq_iff_of_closed b ∅ (fun s _ => hc s) (K := fun _ => ∅) ⟨[], rfl, by simp⟩ xs xs').trans
      (forall_congr' fun h => and_iff_right_of_imp fun e => by simp_all)

end Cascade.Reports.FaultLedger
