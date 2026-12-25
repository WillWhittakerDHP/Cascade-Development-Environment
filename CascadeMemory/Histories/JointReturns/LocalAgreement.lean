import CascadeMemory.Histories.JointReturns.CommonHistory
import CascadeMemory.MinimalFailure.Fit.Basic

/-!
# Agreement in groups of `k`, for any number of observers

`locally_common_suffices_iff_circuit` holds for infinitely many observers too, for records in which finitely many
kinds occur, and records without repetition of at most two occurrences already decide it
(`locally_common_suffices_tfae`, for `k ≥ 2`).  For `k ≤ 1` and records of watched kinds the criterion is that no
kind has two observers (`suffices_le_one_iff`).

The criterion concerns the whole family of observers and is not inherited by sub-families: a further observer who
watches all three kinds removes the circuit of `Examples.ThreeRecords`
(`PossibleRecords.Examples.possiblePairsSuffice_triangle_with_witness`).  For `k ≥ 2`, every failing group of records
contains a failing one of at most `k` exactly when no finite sub-family has a circuit longer than `k`
(`hellyWitness_iff`).

`RecordsWithin` is needed in `pairwise_suffices_iff_circuit` (`Examples.within_needed`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.CommonHistory

open OrderedCuts (mem_proj)

variable {L : Type} {ι : Type*} {A : ι → L → Prop} [∀ i, DecidablePred (A i)]

theorem locally_common_suffices_tfae {k : ℕ} (hk : 2 ≤ k) : List.TFAE [
    ∀ u : ι → List L, {x | ∃ i, x ∈ u i}.Finite → (∀ S : Finset ι, S.card ≤ k → HasCommonHistory A u S) →
      HasCommonHistory A u Set.univ,
    ∀ u : ι → List L, {x | ∃ i, x ∈ u i}.Finite → (∀ i, (u i).Nodup ∧ (u i).length ≤ 2) →
      (∀ S : Finset ι, S.card ≤ k → HasCommonHistory A u S) → HasCommonHistory A u Set.univ,
    ∀ n > k, ¬ ∃ c, Circuit A n c] := by
  classical
  tfae_have 1 → 2 := fun h u hf _ => h u hf
  tfae_have 2 → 3 := fun h n hn ⟨c, hc⟩ => by
    obtain ⟨u, hf, hs, h1, h2⟩ := hc.short_records hk hn
    exact h2 (h u hf hs h1)
  tfae_have 3 → 1 := fun hno u hf hloc => by
    have hu : RecordsWithin A u := recordsWithin_of_locally_common (by omega) hloc
    have ha : PairwiseAgree A u := fun i j => (hasCommonHistory_pair_iff hu i j).1 <| by
      simpa using hloc {i, j} (Finset.card_le_two.trans hk)
    -- one observer for each set of occurring kinds that some observer watches
    let g : ι → Set L := fun i => {x | (∃ j, x ∈ u j) ∧ A i x}
    have : Finite (Set.range g) := hf.finite_subsets.subset (by
      rintro _ ⟨i, rfl⟩; exact fun x hx => hx.1)
    choose r hr using fun s : Set.range g => s.2
    have hrA : ∀ (s : Set.range g) x, x ∈ s.1 ↔ (∃ j, x ∈ u j) ∧ A (r s) x := fun s x => by
      conv_lhs => rw [← hr s]
      rfl
    have hP : ∀ (s : Set.range g) w, proj (A (r s)) w = u (r s) → proj (· ∈ s.1) w = u (r s) := fun s w h => by
      rw [← proj_of_all (· ∈ s.1) (w := u (r s)) fun x hx => (hrA s x).2 ⟨⟨_, hx⟩, hu _ x hx⟩, ← h,
        OrderedCuts.proj_proj_of_imp _ _ fun x _ hx => ((hrA s x).1 hx).2]
    obtain ⟨w, hw⟩ := (locally_common_suffices_iff_circuit (A := fun (s : Set.range g) x => x ∈ s.1) hk).2
      (fun n hn ⟨c, hc⟩ => hno n hn ⟨c, hc.injective, fun t => (hc.linked t).imp' r fun s h =>
        ⟨((hrA s _).1 h.1).2, ((hrA s _).1 h.2).2⟩, fun i => (hc.narrow ⟨g i, i, rfl⟩).imp fun e he t ht =>
          he t ⟨(hc.linked t).elim fun s h => ((hrA s _).1 h.1).1, ht⟩⟩)
      (fun s => u (r s)) (fun s x hx => (hrA s x).2 ⟨⟨_, hx⟩, hu _ x hx⟩) fun S hS => by
        obtain ⟨w, hw⟩ := hloc (S.image r) (Finset.card_image_le.trans hS)
        exact ⟨w, fun s hs => hP s w (hw _ (Finset.mem_coe.2 (Finset.mem_image_of_mem r hs)))⟩
    refine ⟨proj (fun x => ∃ j, x ∈ u j) w, fun i _ => ?_⟩
    let s : Set.range g := ⟨g i, i, rfl⟩
    have hs : ∀ x, (∃ j, x ∈ u j) → (A i x ↔ A (r s) x) := fun x hx =>
      ⟨fun h => ((hrA s x).1 ⟨hx, h⟩).2, fun h => ((hrA s x).2 ⟨hx, h⟩).2⟩
    calc proj (A i) (proj (fun x => ∃ j, x ∈ u j) w) = proj (· ∈ s.1) w := by
          unfold proj; rw [List.filter_filter]
          exact List.filter_congr fun x _ => by simp [s, g, and_comm]
      _ = u (r s) := by convert hw s trivial
      _ = proj (A i) (u (r s)) := (proj_of_all _ fun x hx => (hs x ⟨_, hx⟩).2 (hu _ x hx)).symm
      _ = proj (A (r s)) (u i) := ha _ _
      _ = u i := proj_of_all _ fun x hx => (hs x ⟨_, hx⟩).1 (hu _ x hx)
  tfae_finish

theorem suffices_le_one_iff {k : ℕ} (hk : k ≤ 1) :
    (∀ u, RecordsWithin A u → {x | ∃ i, x ∈ u i}.Finite →
      (∀ S : Finset ι, S.card ≤ k → HasCommonHistory A u S) → HasCommonHistory A u Set.univ) ↔
      ∀ i j x, A i x → A j x → i = j := by
  classical
  constructor
  · intro h i j x hi hj
    by_contra hij
    let u : ι → List L := fun l => if l = i then [x] else []
    have hu : ∀ l, ∀ y ∈ u l, l = i ∧ y = x := fun l y hy => by
      by_cases e : l = i <;> simp_all [u]
    have hA : RecordsWithin A u := fun l y hy => by obtain ⟨rfl, rfl⟩ := hu l y hy; exact hi
    obtain ⟨w, hw⟩ := h u hA ((Set.finite_singleton x).subset fun y ⟨l, hy⟩ => (hu l y hy).2) fun S hS => by
      rcases S.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
      · exact ⟨[], by simp⟩
      · refine ⟨u l, fun m hm => ?_⟩
        rw [Finset.card_le_one.1 (hS.trans hk) m hm l hl, proj_of_all _ (hA l)]
    have h1 := hw i trivial
    have h2 := hw j trivial
    simp only [u, ite_true, Ne.symm hij, ite_false] at h1 h2
    have := (mem_proj (A i)).1 (h1 ▸ List.mem_singleton_self x)
    simpa [h2] using (mem_proj (A j)).2 ⟨this.1, hj⟩
  · intro h u hu hf _
    refine hasCommonHistory_iff.2 ⟨hu, hf, fun i j x hi hj => by rw [h i j x hi hj], fun p hp => ?_⟩
    obtain ⟨q, ⟨i, hi⟩, -⟩ := Relation.TransGen.head'_iff.1 hp
    have : ∀ {q}, Relation.TransGen (Precedes u) p q → Relation.TransGen (Before (u i)) p q ∧ A i q.1 := by
      intro q hq
      have one : ∀ {a b}, A i a.1 → Precedes u a b → Before (u i) a b ∧ A i b.1 := fun ha ⟨j, hj⟩ => by
        obtain rfl := h i j _ ha (hu j _ (mem_of_lt_count hj.left))
        exact ⟨hj, hu _ _ (mem_of_lt_count hj.right)⟩
      induction hq with
      | single hq => exact (one (hu i _ (mem_of_lt_count hi.left)) hq).imp_left .single
      | tail _ hq ih => exact (one ih.2 hq).imp_left ih.1.tail
    exact not_transGen_before (this hp).1

theorem hellyWitness_iff {k : ℕ} (hk : 2 ≤ k) :
    (∀ u : ι → List L, MinimalFailure.HellyWitness (fun (_ : Unit) i => {w | proj (A i) w = u i}) () k) ↔
      ∀ S : Finset ι, ∀ n > k, ¬ ∃ c, Circuit (fun i : S => A i) n c := by
  classical
  have res : ∀ (u : ι → List L) (S : Finset ι) (T : Finset S),
      HasCommonHistory (fun i : S => A i) (fun i => u i) T ↔ HasCommonHistory A u (T.map (.subtype _)) :=
    fun u S T => by simp [HasCommonHistory]
  have resu : ∀ (u : ι → List L) (S : Finset ι),
      HasCommonHistory (fun i : S => A i) (fun i => u i) Set.univ ↔ HasCommonHistory A u S :=
    fun u S => by simp [HasCommonHistory]
  constructor
  · intro h S
    refine ((locally_common_suffices_tfae (A := fun i : S => A i) hk).out 1 3).1 fun v _ hv => ?_
    let u : ι → List L := fun i => if hi : i ∈ S then v ⟨i, hi⟩ else []
    have huv : (fun i : S => u i) = v := funext fun i => by simp [u]
    rw [← huv] at hv ⊢
    rw [resu]
    by_contra hS
    obtain ⟨T, hTS, hT, hTu⟩ := h u S hS
    refine hTu ?_
    have := (res u S (T.subtype (· ∈ S))).1 (hv _ (by
      rw [Finset.card_subtype]; exact (Finset.card_filter_le _ _).trans hT))
    rwa [Finset.subtype_map_of_mem fun x hx => hTS hx] at this
  · intro h u S hS
    by_contra hcon
    push Not at hcon
    have suff := ((locally_common_suffices_tfae (A := fun i : S => A i) hk).out 1 3).2 (h S)
    refine hS ((resu u S).1 (suff _ ?_ fun T hT => ?_))
    · exact (Set.finite_iUnion fun i : S => List.finite_toSet (u i)).subset fun x ⟨i, hx⟩ =>
        Set.mem_iUnion.2 ⟨i, hx⟩
    · exact (res u S T).2 (hcon _ (Finset.map_subtype_subset T) (by simpa using hT))

theorem Examples.within_needed : (∀ n ≥ 3, ¬ ∃ c, Circuit (fun _ _ : Unit => False) n c) ∧
    PairwiseAgree (fun _ _ : Unit => False) (fun _ => [()]) ∧
    ¬ HasCommonHistory (fun _ _ : Unit => False) (fun _ => [()]) Set.univ :=
  ⟨fun _ _ ⟨_, hc⟩ => (hc.linked 0).elim fun _ h => h.1, fun _ _ => rfl, fun ⟨w, hw⟩ => by
    simpa [proj] using hw () trivial⟩

end Cascade.Histories.JointReturns.CommonHistory
