import CascadeMemory.Balance.RecordedDifferences.WindowFeasibility

/-!
# Balance records as systems of difference constraints

Finitely many constraints `t (tgt e) ≤ t (src e) + w e` on finitely many unknowns have a solution iff no closed walk
along them has negative weight (`exists_potential_iff`, by the Bellman–Ford recursion). A balance record is such a
system on its cuts and one base vertex: `t i = s i - R r 0 i` keeps to the bands shifted by `R r 0 i`, does not
increase, and drops by at most `cap i`. So with nonnegative caps the window condition says that this graph, whose edges
run from the base `none` to each cut, from each cut to the base, one interval forward and one back, has no negative
closed walk (`windowCondition_iff_walk`).
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.RecordedDifferences

section General

variable {V ι F : Type*} [CommRing F] [LinearOrder F] [IsStrictOrderedRing F] {src tgt : ι → V} {w : ι → F}

/-- `Walk src tgt w u v x`: the edges `e`, from `src e` to `tgt e`, have a walk from `u` to `v` of total weight `x`. -/
inductive Walk (src tgt : ι → V) (w : ι → F) (u : V) : V → F → Prop
  | nil : Walk src tgt w u u 0
  | step {x : F} (e : ι) : Walk src tgt w u (src e) x → Walk src tgt w u (tgt e) (x + w e)

theorem Walk.le {t : V → F} (ht : ∀ e, t (tgt e) ≤ t (src e) + w e) {u v : V} {x : F} (h : Walk src tgt w u v x) :
    t v ≤ t u + x := by
  induction h with
  | nil => simp
  | step e _ ih => linarith [ht e]

theorem exists_potential_iff [Finite V] [Finite ι] :
    (∃ t : V → F, ∀ e, t (tgt e) ≤ t (src e) + w e) ↔ ∀ v x, Walk src tgt w v v x → 0 ≤ x := by
  classical
  refine ⟨fun ⟨t, ht⟩ v x h => by linarith [h.le ht], fun hn => ?_⟩
  cases nonempty_fintype V
  cases nonempty_fintype ι
  -- `d n v` is the least weight of a walk to `v` with at most `n` edges
  let step : (V → F) → V → F := fun d v =>
    (insert (d v) ((univ.filter fun e => tgt e = v).image fun e => d (src e) + w e)).min' (insert_nonempty _ _)
  have step_le : ∀ d v, step d v ≤ d v := fun d v => min'_le _ _ (mem_insert_self _ _)
  have step_edge : ∀ d e, step d (tgt e) ≤ d (src e) + w e := fun d e =>
    min'_le _ _ (mem_insert_of_mem (mem_image.2 ⟨e, by simp, rfl⟩))
  have step_eq : ∀ d v, step d v = d v ∨ ∃ e, tgt e = v ∧ step d v = d (src e) + w e := fun d v => by
    rcases mem_insert.1 (min'_mem _ (insert_nonempty (d v)
      ((univ.filter fun e => tgt e = v).image fun e => d (src e) + w e))) with h | h
    · exact .inl h
    · obtain ⟨e, he, h⟩ := mem_image.1 h
      exact .inr ⟨e, (mem_filter.1 he).2, h.symm⟩
  let d : ℕ → V → F := fun n => step^[n] 0
  have ds : ∀ n, d (n + 1) = step (d n) := fun n => Function.iterate_succ_apply' _ _ _
  have anti : ∀ v, Antitone fun n => d n v := fun v => antitone_nat_of_succ_le fun n => by
    rw [ds]; exact step_le _ _
  by_contra hno
  push Not at hno
  have drop : ∀ n, ∃ v, d (n + 1) v < d n v := fun n => by
    obtain ⟨e, he⟩ := hno (d n)
    exact ⟨tgt e, by rw [ds]; exact (step_edge _ e).trans_lt he⟩
  -- a drop at stage `n` comes along an edge from a drop at the stage before
  have trace : ∀ n v, d (n + 1) v < d n v → ∃ f : ℕ → V, f n = v ∧ (∀ i ≤ n, d (i + 1) (f i) < d i (f i)) ∧
      ∀ i < n, ∃ e, src e = f i ∧ tgt e = f (i + 1) ∧ d (i + 2) (f (i + 1)) = d (i + 1) (f i) + w e := fun n => by
    induction n with
    | zero => exact fun v hv => ⟨fun _ => v, rfl, fun i hi => by obtain rfl : i = 0 := by omega
                                                                 exact hv, fun i hi => by omega⟩
    | succ n ih =>
      intro v hv
      obtain h | ⟨e, rfl, h⟩ := step_eq (d (n + 1)) v
      · exact absurd (ds (n + 1) ▸ h) hv.ne
      rw [← ds] at h
      have hs : d (n + 1) (src e) < d n (src e) := by
        have := step_edge (d n) e
        rw [← ds] at this
        linarith
      obtain ⟨f, hf, h1, h2⟩ := ih _ hs
      refine ⟨fun i => if i ≤ n then f i else tgt e, by simp, fun i hi => ?_, fun i hi => ?_⟩
      · rcases hi.lt_or_eq with hi | rfl
        · simpa [Nat.lt_succ_iff.1 hi] using h1 i (by omega)
        · simpa using hv
      · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
        · simpa [hi.le, Nat.succ_le_of_lt hi] using h2 i hi
        · exact ⟨e, by simp [hf], by simp, by simpa [hf] using h⟩
  obtain ⟨v, hv⟩ := drop (Fintype.card V)
  obtain ⟨f, -, h1, h2⟩ := trace _ v hv
  obtain ⟨i, j, hij, e⟩ : ∃ i j : Fin (Fintype.card V + 1), i < j ∧ f i = f j := by
    obtain ⟨i, j, hne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => f i) (by simp)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, j, h, e⟩
    · exact ⟨j, i, h, e.symm⟩
  have walk : ∀ k, (i : ℕ) ≤ k → k ≤ Fintype.card V →
      Walk src tgt w (f i) (f k) (d (k + 1) (f k) - d (i + 1) (f i)) := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => by simpa using Walk.nil
    | succ k hk ih =>
      intro hk'
      obtain ⟨e, e1, e2, e3⟩ := h2 k (by omega)
      have := (e1 ▸ ih (by omega) : Walk src tgt w (f i) (src e) _).step e
      rw [e2] at this
      convert this using 1
      rw [e3, e1]; ring
  have h3 := hn _ _ (e ▸ walk j hij.le (by omega) : Walk src tgt w (f i) (f i) (d (j + 1) (f i) - d (i + 1) (f i)))
  have h4 := h1 j (by omega)
  rw [← e] at h4
  have h5 := anti (f i) (show (i : ℕ) + 1 ≤ j from hij)
  dsimp only at h5
  linarith

end General

theorem windowCondition_iff_walk {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {m : ℕ}
    {L U r cap : ℕ → F} (hcap : ∀ i, 1 ≤ i → i ≤ m → 0 ≤ cap i) :
    let src : (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Fin m) → Option (Fin (m + 1)) :=
      Sum.elim (Sum.elim (fun _ => none) some) (Sum.elim (fun i => some i.castSucc) fun i => some i.succ)
    let tgt : (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Fin m) → Option (Fin (m + 1)) :=
      Sum.elim (Sum.elim some fun _ => none) (Sum.elim (fun i => some i.succ) fun i => some i.castSucc)
    let w : (Fin (m + 1) ⊕ Fin (m + 1)) ⊕ (Fin m ⊕ Fin m) → F :=
      Sum.elim (Sum.elim (fun i => U i - R r 0 i) fun i => R r 0 i - L i) (Sum.elim (fun _ => 0) fun i => cap (i + 1))
    WindowCondition m L U r cap ↔ ∀ v x, Walk src tgt w v v x → 0 ≤ x := by
  intro src tgt w
  rw [← window_feasibility hcap, ← exists_potential_iff]
  simp only [Sum.forall, src, tgt, w, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨s, h, H⟩
    refine ⟨fun v => v.elim 0 fun i => s i - R r 0 i, ⟨fun i => ?_, fun i => ?_⟩, fun i => ?_, fun i => ?_⟩
    · have := (H.band i (by omega)).2
      simp only [Option.elim]; linarith
    · have := (H.band i (by omega)).1
      simp only [Option.elim]; linarith
    all_goals
      have := H.step (i + 1) (by omega) (by omega)
      have := R_succ (r := r) (Nat.zero_le i)
      simp only [Option.elim, Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel] at *
      linarith
  · rintro ⟨t, ⟨h1, h2⟩, h3, h4⟩
    let p : ℕ → F := fun i => if hi : i < m + 1 then t (some ⟨i, hi⟩) - t none else 0
    refine ⟨fun i => p i + R r 0 i, fun i => p (i - 1) - p i, fun i hi => ?_, fun i hi hm => ?_⟩
    · have a1 := h1 ⟨i, by omega⟩
      have a2 := h2 ⟨i, by omega⟩
      simp only [p, show i < m + 1 by omega, dif_pos]
      constructor <;> linarith
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have a1 := h3 ⟨k, by omega⟩
      have a2 := h4 ⟨k, by omega⟩
      have := R_succ (r := r) (Nat.zero_le k)
      simp only [Fin.succ_mk, Fin.castSucc_mk] at a1 a2
      simp only [p, Nat.add_sub_cancel, show k < m + 1 by omega, show k + 1 < m + 1 by omega, dif_pos]
      refine ⟨by linarith, by linarith, by linarith⟩

end Cascade.Balance.RecordedDifferences
