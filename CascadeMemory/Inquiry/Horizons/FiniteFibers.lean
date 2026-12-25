import CascadeMemory.ChoiceSystem.Predecessor.FiniteWitness
import CascadeMemory.Inquiry.Horizons.AnswerFields

/-!
# When a loss from the viable field shows at a finite horizon

Among the laws with one input on given admitted conditions whose viability kernel is the limit of the
finite horizons, an answer lost from the viable field is always lost at some finite horizon exactly when
finitely many admitted conditions give it, and the laws with at most one successor at every state already decide this
(`finite_fiber_tfae`).  So finitely many admitted successors at every state do not suffice.  Finiteness of the fibre
alone does not suffice once the kernel can be smaller than the limit (`Fan.finite_fiber_without_finite_witness`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Horizons.AnswerFields

open ChoiceSystem.Viability.FormedPresents (Sys viabChoice mem_iter_viabChoice_succ_iff)
open ChoiceSystem.Predecessor (iter L V V_sub_L)
open ChoiceSystem.Viability (succSet viab_eq_iInter_of_finiteSucc)
open Schema.OutcomeCells (cell)

theorem finite_fiber_tfae {S A : Type} (K : Set S) (q : S → A) (a : A) : List.TFAE [(cell K q a).Finite,
    ∀ T : Sys S Unit, T.adm = K → V (viabChoice T) = L (viabChoice T) →
      (∀ n, a ∈ q '' iter (viabChoice T) n) → a ∈ q '' V (viabChoice T),
    ∀ T : Sys S Unit, T.adm = K → (∀ s, (succSet T s).Subsingleton) →
      (∀ n, a ∈ q '' iter (viabChoice T) n) → a ∈ q '' V (viabChoice T)] := by
  tfae_have 1 → 2 := by
    rintro hf T rfl hVL ha
    by_contra h
    obtain ⟨N, hN⟩ := finite_witness_of_loss T q a hf hVL h
    exact hN (ha N)
  tfae_have 2 → 3 := fun h T hT hs => h T hT (viab_eq_iInter_of_finiteSucc T fun s _ => (hs s).finite)
  tfae_have 3 → 1 := by
    intro h
    by_contra hinf
    let e := Set.Infinite.natEmbedding _ hinf
    let T : Sys S Unit := ⟨K, fun s _ t => ∃ n, s = e (n + 1) ∧ t = e n⟩
    have hi : ∀ n k, n ≤ k → (e k : S) ∈ iter (viabChoice T) n := fun n => by
      induction n with
      | zero => exact fun k _ => (e k).2.1
      | succ n ih =>
        rintro (_ | k) hk
        · omega
        · exact (mem_iter_viabChoice_succ_iff T).2 ⟨(e _).2.1, (), _, ⟨k, rfl, rfl⟩, ih k (by omega)⟩
    have hu : ∀ n s, s ∈ iter (viabChoice T) (n + 1) → ∃ k ≥ n + 1, s = e k := fun n => by
      induction n with
      | zero =>
        intro s hs
        obtain ⟨-, -, _, ⟨k, rfl, -⟩, -⟩ := (mem_iter_viabChoice_succ_iff T).1 hs
        exact ⟨k + 1, by omega, rfl⟩
      | succ n ih =>
        intro s hs
        obtain ⟨-, -, _, ⟨k, rfl, rfl⟩, ht⟩ := (mem_iter_viabChoice_succ_iff T).1 hs
        obtain ⟨j, hj, hk⟩ := ih _ ht
        cases e.injective (Subtype.ext hk)
        exact ⟨k + 1, by omega, rfl⟩
    have hL : L (viabChoice T) = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
      rw [L, Set.mem_iInter] at hs
      obtain ⟨k, -, rfl⟩ := hu 0 s (hs 1)
      obtain ⟨j, hj, hk⟩ := hu k _ (hs (k + 1))
      cases e.injective (Subtype.ext hk)
      omega
    have hV : V (viabChoice T) = ∅ := Set.subset_empty_iff.1 (hL ▸ V_sub_L _)
    have hs : ∀ s, (succSet T s).Subsingleton := by
      rintro _ _ ⟨-, _, n, rfl, rfl⟩ _ ⟨-, _, m, hm, rfl⟩
      cases e.injective (Subtype.ext hm); rfl
    simpa [hV] using h T rfl hs fun n => ⟨e n, hi n n le_rfl, (e n).2.2⟩
  tfae_finish

theorem Fan.finite_fiber_without_finite_witness :
    (cell sys.adm q Ans.waiting).Finite ∧ Ans.waiting ∉ q '' V (viabChoice sys) ∧
      ∀ N, Ans.waiting ∈ q '' iter (viabChoice sys) N := by
  refine ⟨(Set.finite_singleton St.root).subset ?_, waiting_mem_L_not_viab.2, fun N => ⟨_, root_mem_iter N, rfl⟩⟩
  rintro (_ | n | _) ⟨-, h⟩
  · rfl
  all_goals cases h

end Cascade.Inquiry.Horizons.AnswerFields
