import CascadeMemory.Causation.Actual.MinimalEdits
import CascadeMemory.Causation.Actual.ProductionAccounts
import CascadeMemory.Inquiry.Attribution.InterventionEquivalence

/-!
# Causes any one of which would do

Let the effect hold when some coordinate has the value `v`, and let all have it.  Only changing every coordinate defeats
the effect, each coordinate alone certifies it, each is an updated cause (hence an original one), and none is a modified
cause if there are two or more (`redundant_causes`).  For two barriers these facts are unchanged by exchanging the
barriers, so no criterion that respects the exchange picks out the one that arrested the cart, even if the route order
is known (`no_exchangeable_criterion_for_arrester`).  The law that some component is active has an account on which
every active component produces, and one on which only the first barrier met does (`parallel_and_series_accounts`).
-/

set_option autoImplicit false

namespace Cascade.Causation.Actual

open MinimalEdits Inquiry.Attribution.InterventionEquivalence

theorem redundant_causes {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (v : Bool) :
    let f : (ι → Bool) → Prop := fun b => ∃ i, b i = v
    let a : ι → Bool := fun _ => v
    (∀ b, ¬ f b ↔ diff (α := fun _ => Bool) a b = Finset.univ) ∧
      (∀ S, Minimal (ExactCertifies (α := fun _ => Bool) f a) S ↔ ∃ i, S = {i}) ∧
      ∀ i, UpdatedCause (α := fun _ => Bool) f a i ∧
        (ModifiedCause (α := fun _ => Bool) f a i ↔ ∀ j, j = i) := by
  intro f a
  have hf : f a := ⟨Classical.arbitrary ι, rfl⟩
  have hc (S : Finset ι) : ExactCertifies (α := fun _ => Bool) f a S ↔ S.Nonempty := by
    refine ⟨fun h => ?_, fun ⟨i, hi⟩ y hy => ⟨i, hy i hi⟩⟩
    by_contra hS
    obtain ⟨i, hi⟩ := h (fun _ => !v) (by simp [Finset.not_nonempty_iff_eq_empty.1 hS])
    simp at hi
  have hm (S : Finset ι) : Minimal (ExactCertifies (α := fun _ => Bool) f a) S ↔ ∃ i, S = {i} := by
    constructor
    · intro h
      obtain ⟨i, hi⟩ := (hc S).1 h.1
      have hs := Finset.singleton_subset_iff.2 hi
      exact ⟨i, (h.2 ((hc {i}).2 ⟨i, by simp⟩) hs).antisymm hs⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(hc _).2 ⟨i, by simp⟩, fun T hT hTi => ?_⟩
      exact ((Finset.Nonempty.subset_singleton_iff ((hc T).1 hT)).1 hTi).ge
  refine ⟨fun b => by simp [f, a, diff, Finset.filter_eq_self], hm, fun i => ⟨?_, ?_⟩⟩
  · exact (updatedCause_iff_mem_minimal_exactCertificate_bool f a i).2 ⟨{i}, (hm _).2 ⟨i, rfl⟩, by simp⟩
  · simp [modifiedCause_iff_mem_all_minimal_exactCertificate hf, hm, eq_comm]

theorem no_exchangeable_criterion_for_arrester (crit : (Settings → Bool) → Settings → Fin 2 → Prop)
    (h : ∀ f s i, crit (fun t => f (t ∘ Equiv.swap 0 1)) (s ∘ Equiv.swap 0 1) (Equiv.swap 0 1 i) ↔ crit f s i)
    (o : Order) : ¬ ∀ i, crit (stops o) bothClosed i ↔ arrester o bothClosed = some i := by
  intro hc
  have e : (fun t : Settings => stops o (t ∘ Equiv.swap 0 1)) = stops o := by
    funext t; cases o <;> simp [stops, Bool.or_comm]
  have := h (stops o) bothClosed 0
  rw [e, show bothClosed ∘ Equiv.swap 0 1 = bothClosed from rfl, hc, hc] at this
  revert this; cases o <;> decide

open Classical in
theorem parallel_and_series_accounts (o : Order) :
    let series : Set (Fin 2) → Set (Fin 2) := fun s => {k | arrester o (fun j => decide (j ∈ s)) = some k}
    ProductionAccount Set.Nonempty (id : Set (Fin 2) → Set (Fin 2)) ∧ ProductionAccount Set.Nonempty series ∧
      ∃ k, series Set.univ = {k} := by
  refine ⟨fun s => ⟨subset_rfl, id, Set.not_nonempty_iff_eq_empty.1⟩, fun s => ?_, ?_⟩
  · by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;> cases o <;>
      simp [arrester, h0, h1, Set.Nonempty, Set.subset_def, Fin.exists_fin_two, Set.eq_empty_iff_forall_notMem]
  · cases o
    · exact ⟨0, by ext; simp [arrester, eq_comm]⟩
    · exact ⟨1, by ext; simp [arrester, eq_comm]⟩

end Cascade.Causation.Actual
