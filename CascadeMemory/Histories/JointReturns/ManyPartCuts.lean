import CascadeMemory.Histories.JointReturns.CommonHistory

/-!
# Joint occasions of any number of parts

`u i` is the word of part `i`, and a joint word is a common history of the `u i`.  A cut `c` gives each part a
position `c i` in its word.  It is consistent when the beginnings it marks agree pairwise.  Given one common
history of the whole words, finitely many cuts are prefixes of a single common history exactly when each is consistent
and any two are comparable (`exists_history_through_iff`), and a cut is a prefix of every common history exactly when it
is consistent and comparable with every consistent cut (`unavoidable_iff`).  For two parts these are
`OrderedCuts.exists_realizing_through_iff` and `UnavoidableCuts.unavoidable_iff`.  So a return is possible, or happens
at two fixed cuts in every common history, exactly when there are suitable consistent cuts (`possibleReturn_iff`,
`identifiedReturn_iff`).  Without a common history of the whole words pairwise agreement is not enough:
`CommonHistory.Examples.ThreeRecords.agree_no_common`.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.ManyPartCuts

open CommonHistory

variable {L : Type} {ι : Type*} {A : ι → L → Prop} [∀ i, DecidablePred (A i)] {u : ι → List L} {w : List L}
  {c d : ι → ℕ}

/-- The cut reached by the first `k` letters of `w`. -/
def cutAt (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (w : List L) (k : ℕ) (i : ι) : ℕ :=
  (proj (A i) (w.take k)).length

/-- The beginnings marked by `c` agree, two by two, on the letters both parts have. -/
def ConsistentCut (A : ι → L → Prop) [∀ i, DecidablePred (A i)] (u : ι → List L) (c : ι → ℕ) : Prop :=
  (∀ i, c i ≤ (u i).length) ∧ PairwiseAgree A fun i => (u i).take (c i)

theorem exists_split (w : List L) (c : ι → ℕ) (h : PairwiseAgree A fun i => (proj (A i) w).take (c i)) :
    ∃ w₁ w₂, ∀ i, proj (A i) w₁ = (proj (A i) w).take (c i) ∧ proj (A i) w₂ = (proj (A i) w).drop (c i) := by
  induction w generalizing c with
  | nil => exact ⟨[], [], by simp⟩
  | cons a w ih =>
    by_cases h0 : ∃ i, A i a ∧ c i = 0
    · obtain ⟨i, hi, hci⟩ := h0
      have hc : ∀ j, A j a → c j = 0 := fun j hj => by
        by_contra hne
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have := h i j
        simp [hci, hn, proj_cons_pos _ hj, proj_cons_pos _ hi] at this
      have ht : ∀ j, (proj (A j) (a :: w)).take (c j) = (proj (A j) w).take (c j) := fun j => by
        by_cases hj : A j a
        · simp [hc j hj]
        · rw [proj_cons_neg _ hj]
      simp only [ht] at h ⊢
      obtain ⟨w₁, w₂, hw⟩ := ih c h
      refine ⟨w₁, a :: w₂, fun j => ⟨(hw j).1, ?_⟩⟩
      by_cases hj : A j a
      · simp [proj_cons_pos _ hj, (hw j).2, hc j hj]
      · simp [proj_cons_neg _ hj, (hw j).2]
    · push Not at h0
      have hc : ∀ j, A j a → c j = (c j - 1) + 1 := fun j hj => by have := h0 j hj; omega
      obtain ⟨w₁, w₂, hw⟩ := ih (fun j => if A j a then c j - 1 else c j) fun i j => by
        have := h i j
        by_cases hi : A i a <;> by_cases hj : A j a
        · dsimp only at this
          rw [proj_cons_pos _ hi, proj_cons_pos _ hj, hc i hi, hc j hj, List.take_succ_cons,
            List.take_succ_cons, proj_cons_pos _ hi, proj_cons_pos _ hj] at this
          simpa [hi, hj] using this
        · dsimp only at this
          rw [proj_cons_pos _ hi, proj_cons_neg _ hj, hc i hi, List.take_succ_cons, proj_cons_neg _ hj] at this
          simpa [hi, hj] using this
        · dsimp only at this
          rw [proj_cons_neg _ hi, proj_cons_pos _ hj, hc j hj, List.take_succ_cons, proj_cons_neg _ hi] at this
          simpa [hi, hj] using this
        · simpa [proj_cons_neg _ hi, proj_cons_neg _ hj, hi, hj] using this
      refine ⟨a :: w₁, w₂, fun j => ?_⟩
      by_cases hj : A j a
      · rw [proj_cons_pos _ hj, proj_cons_pos _ hj, hc j hj]
        simpa [hj] using hw j
      · rw [proj_cons_neg _ hj, proj_cons_neg _ hj]
        simpa [hj] using hw j

theorem take_cutAt (hw : ∀ i, proj (A i) w = u i) (k : ℕ) (i : ι) :
    (u i).take (cutAt A w k i) = proj (A i) (w.take k) :=
  (List.prefix_iff_eq_take.1 (hw i ▸ (List.take_prefix k w).filter _)).symm

theorem consistent_cutAt (hw : ∀ i, proj (A i) w = u i) (k : ℕ) : ConsistentCut A u (cutAt A w k) :=
  ⟨fun i => hw i ▸ ((List.take_prefix k w).filter _).length_le, fun i j => by
    simp only [take_cutAt hw, proj_proj (A i)]⟩

theorem cutAt_mono {k l : ℕ} (h : k ≤ l) : cutAt A w k ≤ cutAt A w l :=
  fun i => (OrderedCuts.proj_take_prefix (A i) w h).length_le

theorem exists_history_through_iff (h : HasCommonHistory A u Set.univ) (C : Finset (ι → ℕ)) :
    (∃ w, (∀ i, proj (A i) w = u i) ∧ ∀ c ∈ C, ∃ k ≤ w.length, cutAt A w k = c) ↔
      (∀ c ∈ C, ConsistentCut A u c) ∧ ∀ c ∈ C, ∀ d ∈ C, c ≤ d ∨ d ≤ c := by
  classical
  constructor
  · rintro ⟨w, hw, hC⟩
    refine ⟨fun c hc => ?_, fun c hc d hd => ?_⟩ <;> obtain ⟨k, -, rfl⟩ := hC c hc
    · exact consistent_cutAt hw k
    · obtain ⟨l, -, rfl⟩ := hC d hd
      exact (le_total k l).imp cutAt_mono cutAt_mono
  · rintro ⟨hC, hcomp⟩
    induction C using Finset.strongInduction generalizing u with
    | H C ih =>
      obtain ⟨w, hw⟩ := h
      replace hw : ∀ i, proj (A i) w = u i := fun i => hw i trivial
      rcases C.eq_empty_or_nonempty with rfl | hne
      · exact ⟨w, hw, by simp⟩
      obtain ⟨m, hm⟩ := C.exists_maximal hne
      have hle : ∀ c ∈ C, c ≤ m := fun c hc => (hcomp c hc m hm.1).elim id fun h => hm.2 hc h
      obtain ⟨w₁, w₂, h12⟩ := exists_split (A := A) w m (by simpa only [hw] using (hC m hm.1).2)
      simp only [hw] at h12
      have htake : ∀ c ∈ C, ∀ i, ((u i).take (m i)).take (c i) = (u i).take (c i) := fun c hc i => by
        rw [List.take_take, min_eq_left (hle c hc i)]
      obtain ⟨v, hv, hvC⟩ := ih (C.erase m) (Finset.erase_ssubset hm.1) (u := fun i => (u i).take (m i))
        ⟨w₁, fun i _ => (h12 i).1⟩
        (fun c hc => by
          have hc := Finset.mem_of_mem_erase hc
          refine ⟨fun i => ?_, fun i j => ?_⟩
          · rw [List.length_take]; exact le_min (hle c hc i) ((hC c hc).1 i)
          · simpa only [htake c hc] using (hC c hc).2 i j)
        fun c hc d hd => hcomp c (Finset.mem_of_mem_erase hc) d (Finset.mem_of_mem_erase hd)
      refine ⟨v ++ w₂, fun i => by rw [proj_append, hv, (h12 i).2, List.take_append_drop], fun c hc => ?_⟩
      by_cases hcm : c = m
      · subst hcm
        refine ⟨v.length, by simp, funext fun i => ?_⟩
        simp [cutAt, hv, (hC c hc).1 i]
      · obtain ⟨k, hk, rfl⟩ := hvC c (Finset.mem_erase.2 ⟨hcm, hc⟩)
        exact ⟨k, by simp; omega, funext fun i => by simp [cutAt, List.take_append_of_le_length hk]⟩

theorem passes_of_comparable (hw : ∀ i, proj (A i) w = u i) (hc : ConsistentCut A u c)
    (hcomp : ∀ k ≤ w.length, c ≤ cutAt A w k ∨ cutAt A w k ≤ c) : ∃ k ≤ w.length, cutAt A w k = c := by
  classical
  by_contra hne
  push Not at hne
  have hle : ∀ k ≤ w.length, cutAt A w k ≤ c := fun k => by
    induction k with
    | zero => intro _ i; simp [cutAt]
    | succ k ih =>
      intro hk
      refine (hcomp _ hk).elim (fun hck => ?_) id
      have ih := ih (by omega)
      have step : ∀ i, cutAt A w (k + 1) i = cutAt A w k i + if A i w[k] then 1 else 0 := fun i => by
        rw [cutAt, List.take_add_one, List.getElem?_eq_getElem (by omega), proj_append]
        by_cases hi : A i w[k] <;> simp [cutAt, proj, hi]
      -- the watchers of the letter `w[k]` have all reached it at `c`, or none has
      have key : ∀ i j, A i w[k] → A j w[k] → c i = cutAt A w k i → c j = cutAt A w (k + 1) j → False := by
        intro i j hi hj ei ej
        have e : (proj (A j) ((u i).take (c i))).count w[k] = (proj (A i) ((u j).take (c j))).count w[k] :=
          congrArg _ (hc.2 i j)
        rw [count_proj _ hj, count_proj _ hi, ei, ej, take_cutAt hw, take_cutAt hw, count_proj _ hi,
          count_proj _ hj, List.take_add_one, List.getElem?_eq_getElem (by omega),
          List.count_append] at e
        simp at e
      exfalso
      by_cases hex : ∃ i, A i w[k] ∧ c i = cutAt A w k i
      · obtain ⟨i, hi, ei⟩ := hex
        refine hne k (by omega) (le_antisymm ih fun j => ?_)
        by_cases hj : A j w[k]
        · have h1 : c j ≤ cutAt A w (k + 1) j := hck j
          have h2 := step j
          have h3 : cutAt A w k j ≤ c j := ih j
          have h4 : c j ≠ cutAt A w (k + 1) j := key i j hi hj ei
          simp only [hj, ite_true] at h2
          change c j ≤ cutAt A w k j
          omega
        · simpa [step, hj] using hck j
      · push Not at hex
        refine hne (k + 1) hk (le_antisymm (fun j => ?_) hck)
        by_cases hj : A j w[k]
        · have h1 := hex j hj
          have h2 := step j
          have h3 : cutAt A w k j ≤ c j := ih j
          simp only [hj, ite_true] at h2
          change cutAt A w (k + 1) j ≤ c j
          omega
        · simpa [step, hj] using ih j
  refine hne w.length le_rfl (le_antisymm (hle _ le_rfl) fun i => ?_)
  simpa [cutAt, hw] using hc.1 i

theorem unavoidable_iff (h : HasCommonHistory A u Set.univ) :
    (∀ w, (∀ i, proj (A i) w = u i) → ∃ k ≤ w.length, cutAt A w k = c) ↔
      ConsistentCut A u c ∧ ∀ d, ConsistentCut A u d → c ≤ d ∨ d ≤ c := by
  classical
  constructor
  · intro hall
    obtain ⟨w, hw⟩ := h
    obtain ⟨k, -, rfl⟩ := hall w fun i => hw i trivial
    refine ⟨consistent_cutAt (fun i => hw i trivial) k, fun d hd => ?_⟩
    obtain ⟨w', hw', hd'⟩ := (exists_history_through_iff ⟨w, hw⟩ {d}).2 (by simpa using hd)
    obtain ⟨l, -, hl⟩ := hd' d (by simp)
    obtain ⟨l', -, hl'⟩ := hall w' hw'
    rw [← hl, ← hl']
    exact (le_total l' l).imp cutAt_mono cutAt_mono
  · exact fun ⟨hc, hcomp⟩ w hw => passes_of_comparable hw hc fun k _ => hcomp _ (consistent_cutAt hw k)

/-! In the next two theorems `s i n` is the state of part `i` after `n` letters of its word. -/

theorem possibleReturn_iff {X : ι → Type*} (h : HasCommonHistory A u Set.univ) (s : ∀ i, ℕ → X i) :
    (∃ w k l, (∀ i, proj (A i) w = u i) ∧ cutAt A w k < cutAt A w l ∧
        ∀ i, s i (cutAt A w k i) = s i (cutAt A w l i)) ↔
      ∃ c d, c < d ∧ ConsistentCut A u c ∧ ConsistentCut A u d ∧ ∀ i, s i (c i) = s i (d i) := by
  classical
  constructor
  · rintro ⟨w, k, l, hw, hlt, hs⟩
    exact ⟨_, _, hlt, consistent_cutAt hw k, consistent_cutAt hw l, hs⟩
  · rintro ⟨c, d, hlt, hc, hd, hs⟩
    obtain ⟨w, hw, hC⟩ := (exists_history_through_iff h {c, d}).2 (by simp [hc, hd, hlt.le])
    obtain ⟨k, -, rfl⟩ := hC c (by simp)
    obtain ⟨l, -, rfl⟩ := hC d (by simp)
    exact ⟨w, k, l, hw, hlt, hs⟩

theorem identifiedReturn_iff {X : ι → Type*} (h : HasCommonHistory A u Set.univ) (s : ∀ i, ℕ → X i) :
    (∃ c d, c < d ∧ (∀ i, s i (c i) = s i (d i)) ∧ ∀ w, (∀ i, proj (A i) w = u i) →
        (∃ k ≤ w.length, cutAt A w k = c) ∧ ∃ l ≤ w.length, cutAt A w l = d) ↔
      ∃ c d, c < d ∧ (∀ i, s i (c i) = s i (d i)) ∧ ConsistentCut A u c ∧ ConsistentCut A u d ∧
        ∀ e, ConsistentCut A u e → (c ≤ e ∨ e ≤ c) ∧ (d ≤ e ∨ e ≤ d) := by
  refine exists₂_congr fun c d => and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [forall_and, unavoidable_iff h]
  tauto

end Cascade.Histories.JointReturns.ManyPartCuts
