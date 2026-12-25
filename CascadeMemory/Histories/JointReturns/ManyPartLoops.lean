import CascadeMemory.Dynamics.Composition.JointReturn
import CascadeMemory.Histories.JointReturns.ManyPartCuts

/-!
# Joint loops of finitely many parts

Part `i` has a local loop with word `p i`.  The loops join when they have a common history at some positive numbers of
turns `m i`.  Such numbers make observers of a kind record it equally often, a system of linear equations in the
occurrence counts of the `p i`.  The loops join exactly when they do at any one positive solution of the equations
(`loops_join_iff`), and `hasCommonHistory_iff` decides that one.  Loops that join in every pair need not join
(`Examples.ThreeLoops.no_joint_loop`); for two loops, commuting shared projections are enough
(`Dynamics.Composition.exists_joint_loop_iff_comm`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.ManyPartCuts

open CommonHistory Dynamics.Composition

variable {L : Type} {ι : Type*} {A : ι → L → Prop} [∀ i, DecidablePred (A i)] {p : ι → List L}

theorem count_lpow [DecidableEq L] (q : List L) (m : ℕ) (x : L) : (lpow q m).count x = m * q.count x := by
  induction m with
  | zero => simp
  | succ m ih => rw [lpow_succ, List.count_append, ih]; ring

theorem loops_join_iff [Finite ι] [DecidableEq L] {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    (hcount : ∀ i j x, A i x → A j x → n i * (p i).count x = n j * (p j).count x) :
    (∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ HasCommonHistory A (fun i => lpow (p i) (m i)) Set.univ) ↔
      HasCommonHistory A (fun i => lpow (p i) (n i)) Set.univ := by
  refine ⟨fun ⟨m, hm, w, hw⟩ => ?_, fun h => ⟨n, hn, h⟩⟩
  replace hw : ∀ i, proj (A i) w = lpow (p i) (m i) := fun i => hw i trivial
  have := Fintype.ofFinite ι
  let N := ∑ i, n i
  have hN : ∀ i, proj (A i) (lpow w N) = lpow (p i) (n i) ++ lpow (p i) (m i * N - n i) := fun i => by
    have h1 : n i ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : N ≤ m i * N := Nat.le_mul_of_pos_left _ (hm i)
    rw [proj_lpow, hw i, ← lpow_mul, ← lpow_add]
    congr 1; omega
  have hp : ∀ i, ∀ x ∈ p i, A i x := fun i x hx => by
    have : x ∈ lpow (p i) (m i) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hm i).ne'
      rw [hk, lpow_succ]; simp [hx]
    rw [← hw i] at this
    simpa using (List.mem_filter.1 this).2
  have htake : ∀ i, (proj (A i) (lpow w N)).take (n i * (p i).length) = lpow (p i) (n i) := fun i => by
    rw [hN, List.take_left' (length_lpow _ _)]
  obtain ⟨v, _, hv⟩ := exists_split (A := A) (lpow w N) (fun i => n i * (p i).length) fun i j => by
    simp only [htake]
    have pre : ∀ i j, proj (A j) (lpow (p i) (n i)) <+: proj (A j) (proj (A i) (lpow w N)) := fun i j => by
      rw [hN, proj_append]; exact List.prefix_append _ _
    have hlen : (proj (A j) (lpow (p i) (n i))).length = (proj (A i) (lpow (p j) (n j))).length := by
      refine (List.perm_iff_count.2 fun x => ?_).length_eq
      have hz : ∀ i j, ¬ (A i x ∧ A j x) → (proj (A j) (lpow (p i) (n i))).count x = 0 := fun i j h =>
        List.count_eq_zero.2 fun hx => h
          ⟨hp i x (mem_of_mem_lpow (List.mem_filter.1 hx).1), by simpa using (List.mem_filter.1 hx).2⟩
      by_cases h : A i x ∧ A j x
      · rw [count_proj _ h.2, count_proj _ h.1, count_lpow, count_lpow, hcount i j x h.1 h.2]
      · rw [hz i j h, hz j i (by tauto)]
    exact (List.prefix_of_prefix_length_le (pre i j) (by rw [proj_proj (A i) (A j)]; exact pre j i)
      hlen.le).eq_of_length hlen
  exact ⟨v, fun i _ => by rw [(hv i).1, htake]⟩

namespace Examples.ThreeLoops

open CommonHistory.Examples.ThreeRecords

theorem no_joint_loop : (∀ i j, HasCommonHistory Watches record {i, j}) ∧
    ¬ ∃ m : Fin 3 → ℕ, (∀ i, 0 < m i) ∧
      HasCommonHistory Watches (fun i => lpow (record i) (m i)) Set.univ := by
  refine ⟨fun i j => (hasCommonHistory_pair_iff agree_no_common.1 i j).2 (agree_no_common.2.1 i j), ?_⟩
  rw [loops_join_iff (n := fun _ => 1) (by simp) (by unfold Watches record; decide)]
  simpa [lpow] using agree_no_common.2.2

end Examples.ThreeLoops

end Cascade.Histories.JointReturns.ManyPartCuts
