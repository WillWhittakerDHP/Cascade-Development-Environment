import CascadeMemory.Dynamics.FutureEquivalence.NamedEdits

/-!
# Edits that some items ignore

A case `x` is the set of items present at the start with the set of items that ignore edits.  A record `r` is the set of
items edited so far with a set that says which of them were last added; the others were last deleted.  Then `after r x`
is the set present.  Every finite sequence of edits leaves such a record, the same in every case (`exists_record`), and
once all items of an earlier record are edited again the earlier one leaves no trace (`after_after`).

**What the records show.**  The sets present at all records that contain `T` determine exactly which items ignore edits,
and the start at every item outside `T` or ignoring edits (`forall_after_eq_iff`).

**The set at the start.**  Let `Q` be a monotone condition on the set at the start, and let the items of `T` have been
edited.  Consider the two records at which all of `T` was last deleted and all of `T` last added, the items that ignore
edits staying as they were.  If neither the start nor the items that ignore edits are known, the sets present at all
records that contain `T` settle `Q` of the start iff `Q` holds at the first of the two or fails at the second, and then
it is enough to know whether `Q` holds at each of the two (`start_settled_tfae`).  That `Q` holds at the first or fails
at the second is necessary for any `Q`, also when the items that ignore edits are known
(`start_settled_of_ignoring_known`).

**Conditions kept.**  If a sequence of edits has its additions before its deletions, a monotone condition that holds
before the first edit and after the last holds after each, whichever items ignore edits
(`holds_of_additions_first`).  Every record of finitely many items is left by such a sequence
(`exists_additions_first`).  A monotone condition holds at a record whichever items ignore edits iff it holds of the
start without the items last deleted (`forall_ignoring_iff`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence.IgnoredEdits

open Withdrawal.Ledgers.EntryLedger (runOps runOps_nil runOps_cons runOps_append)
open NamedEdits (edit mem_edit)

variable {ι : Type*} {J S T : Set ι} {r r₀ x : Set ι × Set ι} {w : List (Bool × ι)} {Q : Set ι → Prop}

/-- One edit of `S`, which the items of `J` ignore. -/
def editOutside (J S : Set ι) (o : Bool × ι) : Set ι := J.ite S (edit S o)

/-- The set present in the case `x` at the record `r`. -/
def after (r x : Set ι × Set ι) : Set ι := (r.1 \ x.2).ite r.2 x.1

theorem mem_editOutside {b : Bool} {i j : ι} :
    i ∈ editOutside J S (b, j) ↔ i ∈ J ∧ i ∈ S ∨ i ∉ J ∧ (i = j ∧ b = true ∨ i ≠ j ∧ i ∈ S) := by
  simp only [editOutside, Set.ite, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, mem_edit]
  tauto

theorem mem_after {i : ι} :
    i ∈ after r x ↔ (i ∈ r.1 ∧ i ∉ x.2) ∧ i ∈ r.2 ∨ ¬ (i ∈ r.1 ∧ i ∉ x.2) ∧ i ∈ x.1 := by
  simp only [after, Set.ite, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
  tauto

theorem after_after (h : r₀.1 ⊆ r.1) : after r (after r₀ x, x.2) = after r x := by
  ext i
  have := @h i
  simp only [mem_after]
  tauto

theorem exists_record (w : List (Bool × ι)) : ∃ r : Set ι × Set ι, (∀ i, i ∈ r.1 ↔ ∃ b, (b, i) ∈ w) ∧
    ∀ x : Set ι × Set ι, runOps (editOutside x.2) x.1 w = after r x := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨(∅, ∅), by simp, fun x => by ext i; simp [mem_after, runOps_nil]⟩
  | append_singleton w o ih =>
    obtain ⟨r, h1, h2⟩ := ih
    obtain ⟨b, j⟩ := o
    refine ⟨(insert j r.1, {i | i = j ∧ b = true ∨ i ≠ j ∧ i ∈ r.2}), fun i => ?_, fun x => ?_⟩
    · simp only [Set.mem_insert_iff, h1, List.mem_append, List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro (rfl | ⟨b', h⟩)
        exacts [⟨b, .inr ⟨rfl, rfl⟩⟩, ⟨b', .inl h⟩]
      · rintro ⟨b', h | h⟩
        exacts [.inr ⟨b', h⟩, .inl h.2]
    · rw [runOps_append, h2, runOps_cons, runOps_nil]
      ext i
      simp only [mem_editOutside, mem_after, Set.mem_insert_iff, Set.mem_ofPred_eq]
      tauto

theorem forall_after_eq_iff (T : Set ι) (x x' : Set ι × Set ι) :
    (∀ r, T ⊆ r.1 → after r x' = after r x) ↔ x'.2 = x.2 ∧ ∀ i, (i ∈ T → i ∈ x.2) → (i ∈ x'.1 ↔ i ∈ x.1) := by
  constructor
  · intro h
    have h0 (i : ι) : i ∈ x'.2 ∧ i ∈ x'.1 ↔ i ∈ x.2 ∧ i ∈ x.1 := by
      simpa [mem_after] using Set.ext_iff.1 (h (Set.univ, ∅) (Set.subset_univ T)) i
    have h1 (i : ι) : i ∉ x'.2 ∨ i ∈ x'.1 ↔ i ∉ x.2 ∨ i ∈ x.1 := by
      have := Set.ext_iff.1 (h (Set.univ, Set.univ) (Set.subset_univ T)) i
      simp only [mem_after, Set.mem_univ] at this
      tauto
    refine ⟨Set.ext fun i => ?_, fun i hi => ?_⟩
    · have := h0 i
      have := h1 i
      tauto
    · by_cases hx : i ∈ x.2
      · have := h0 i
        have := h1 i
        tauto
      · have h2 := Set.ext_iff.1 (h (T, ∅) subset_rfl) i
        simpa [mem_after, mt hi hx] using h2
  · rintro ⟨h, h'⟩ r hr
    ext i
    have := h' i
    have := @hr i
    simp only [mem_after, h]
    tauto

/-! ## The set at the start -/

theorem start_settled_of_ignoring_known (T : Set ι) (x : Set ι × Set ι)
    (h : ∀ x', x'.2 = x.2 → (∀ r, T ⊆ r.1 → after r x' = after r x) → (Q x'.1 ↔ Q x.1)) :
    Q (after (T, ∅) x) ∨ ¬ Q (after (T, Set.univ) x) := by
  by_cases hx : Q x.1
  · exact .inl ((h (after (T, ∅) x, x.2) rfl fun _ hr => after_after hr).2 hx)
  · exact .inr fun h' => hx ((h (after (T, Set.univ) x, x.2) rfl fun _ hr => after_after hr).1 h')

theorem start_settled_tfae (hQ : Monotone Q) (T : Set ι) (x : Set ι × Set ι) : List.TFAE [
    ∀ x', (∀ r, T ⊆ r.1 → after r x' = after r x) → (Q x'.1 ↔ Q x.1),
    ∀ x', (Q (after (T, ∅) x') ↔ Q (after (T, ∅) x)) → (Q (after (T, Set.univ) x') ↔ Q (after (T, Set.univ) x)) →
      (Q x'.1 ↔ Q x.1),
    Q (after (T, ∅) x) ∨ ¬ Q (after (T, Set.univ) x)] := by
  tfae_have 1 → 3 := fun h => start_settled_of_ignoring_known T x fun x' _ => h x'
  tfae_have 3 → 2 := by
    have low (x : Set ι × Set ι) : after (T, ∅) x ⊆ x.1 := fun i hi => by simp [mem_after] at hi; exact hi.2
    have up (x : Set ι × Set ι) : x.1 ⊆ after (T, Set.univ) x := fun i hi => by simp [mem_after, hi]; tauto
    rintro (h | h) x' h0 h1
    · exact iff_of_true (hQ (low x') (h0.2 h)) (hQ (low x) h)
    · exact iff_of_false (fun hq => h (h1.1 (hQ (up x') hq))) fun hq => h (hQ (up x) hq)
  tfae_have 2 → 1 := fun h x' hx' =>
    h x' (by rw [hx' _ subset_rfl]) (by rw [hx' _ subset_rfl])
  tfae_finish

/-! ## Conditions kept -/

theorem forall_ignoring_iff (hQ : Monotone Q) : (∀ J, Q (after r (S, J))) ↔ Q (S \ (r.1 \ r.2)) := by
  constructor
  · refine fun h => hQ (fun i hi => ?_) (h Sᶜ)
    simp only [mem_after, Set.mem_sdiff, Set.mem_compl_iff] at hi ⊢
    tauto
  · refine fun h J => hQ (fun i hi => ?_) h
    simp only [mem_after, Set.mem_sdiff] at hi ⊢
    tauto

private theorem subset_runOps (h : ∀ o ∈ w, o.1 = true) : S ⊆ runOps (editOutside J) S w := by
  induction w generalizing S with
  | nil => exact subset_rfl
  | cons o w ih =>
    obtain ⟨b, j⟩ := o
    obtain rfl : b = true := h (b, j) (by simp)
    refine Set.Subset.trans (fun i hi => ?_) (ih fun o ho => h o (by simp [ho]))
    rw [mem_editOutside]
    tauto

private theorem runOps_subset (h : ∀ o ∈ w, o.1 = false) : runOps (editOutside J) S w ⊆ S := by
  induction w generalizing S with
  | nil => exact subset_rfl
  | cons o w ih =>
    obtain ⟨b, j⟩ := o
    obtain rfl : b = false := h (b, j) (by simp)
    refine (ih fun o ho => h o (by simp [ho])).trans fun i hi => ?_
    rw [mem_editOutside] at hi
    simp at hi
    tauto

theorem holds_of_additions_first (hw : w.Pairwise fun o o' => o'.1 = true → o.1 = true) (hQ : Monotone Q) (h : Q S)
    (h' : Q (runOps (editOutside J) S w)) (k : ℕ) : Q (runOps (editOutside J) S (w.take k)) := by
  by_cases hk : ∀ o ∈ w.take k, o.1 = true
  · exact hQ (subset_runOps hk) h
  · push Not at hk
    obtain ⟨o, ho, hb⟩ := hk
    rw [← List.take_append_drop k w] at hw h'
    rw [runOps_append] at h'
    exact hQ (runOps_subset fun o' ho' =>
      Bool.eq_false_iff.2 fun hb' => hb ((List.pairwise_append.1 hw).2.2 o ho o' ho' hb')) h'

private theorem runOps_map (b : Bool) (l : List ι) :
    runOps (editOutside J) S (l.map (b, ·)) = after ({i | i ∈ l}, {_i | b = true}) (S, J) := by
  induction l generalizing S with
  | nil => ext i; simp [mem_after, runOps_nil]
  | cons j l ih =>
    rw [List.map_cons, runOps_cons, ih]
    ext i
    simp only [mem_after, mem_editOutside, Set.mem_ofPred_eq, List.mem_cons]
    tauto

theorem exists_additions_first (hr : r.1.Finite) : ∃ w : List (Bool × ι),
    (w.Pairwise fun o o' => o'.1 = true → o.1 = true) ∧
      ∀ x : Set ι × Set ι, runOps (editOutside x.2) x.1 w = after r x := by
  have key {C : Set ι} (hC : C.Finite) : ∃ l : List ι, ∀ i, i ∈ l ↔ i ∈ C := ⟨hC.toFinset.toList, by simp⟩
  obtain ⟨l, hl⟩ := key (hr.subset (Set.inter_subset_left (t := r.2)))
  obtain ⟨l', hl'⟩ := key (hr.subset (Set.sdiff_subset (t := r.2)))
  refine ⟨l.map (true, ·) ++ l'.map (false, ·), List.pairwise_append.2 ⟨?_, ?_, ?_⟩, fun x => ?_⟩
  · exact List.pairwise_map.2 (List.pairwise_of_forall fun _ _ _ => rfl)
  · exact List.pairwise_map.2 (List.pairwise_of_forall fun _ _ h => h)
  · simp only [List.mem_map]
    rintro _ ⟨i, -, rfl⟩ _ - -
    rfl
  · rw [runOps_append, runOps_map, runOps_map]
    ext i
    simp only [mem_after, Set.mem_ofPred_eq, hl, hl', Set.mem_inter_iff, Set.mem_sdiff]
    simp only [Bool.false_eq_true]
    tauto

end Cascade.Dynamics.FutureEquivalence.IgnoredEdits
