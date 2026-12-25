import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Histories.JointReturns.OrderedCuts
import CascadeMemory.Histories.JointReturns.PossibleRecords

/-!
# Records as windows onto one order of occurrences

A history says, of every two occurrences, whether both happened and in which order (`order`).  An observer
sees this table through the window of pairs of kinds they watch (`window`).  For the class of all such tables:

* `pairs_suffice_iff_jd`: records that agree in pairs always have a common history exactly when this class
  satisfies the join dependency;
* `possiblePairsSuffice_iff_glue`: possible records that agree in pairs always combine exactly when it glues.

For finitely many observers the shape of the windows decides both (`jd_orders_iff`, `glue_orders_iff`).  Running
intersection is not needed for gluing in every class: `Form.Glue.Windows.JoinDependency.Triangle.diag` glues without it
(`diag_glue`, `not_running`).  For the windows of `PossibleRecords.Examples.FourRecords` the join dependency holds and
gluing fails (`jd_not_glue`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.PrecedenceWindows

open CommonHistory PossibleRecords OrderedCuts Form.Glue.Windows.JoinDependency

variable {L ι : Type} [DecidableEq L]

/-- The order of occurrences in `w`, as a relation on all conceivable occurrences: both are in `w`, and they are
the same or the first comes before the second. -/
def order (w : List L) (p : (L × ℕ) × (L × ℕ)) : Prop :=
  (p.1 = p.2 ∧ p.1.2 < w.count p.1.1) ∨ Before w p.1 p.2

/-- The orders of all histories. -/
def orders (L : Type) [DecidableEq L] : Set ((L × ℕ) × (L × ℕ) → Prop) := Set.range order

/-- What observer `i` sees: the pairs of occurrences of kinds they watch. -/
def window (A : ι → L → Prop) (i : ι) : Set ((L × ℕ) × (L × ℕ)) := {p | A i p.1.1 ∧ A i p.2.1}

theorem order_eq_on_iff (P : L → Prop) [DecidablePred P] {u v : List L} :
    (∀ p : (L × ℕ) × (L × ℕ), P p.1.1 → P p.2.1 → order u p = order v p) ↔ proj P u = proj P v := by
  have hproj : ∀ (w : List L) {p : (L × ℕ) × (L × ℕ)}, P p.1.1 → P p.2.1 →
      (order (proj P w) p ↔ order w p) := fun w p h1 h2 => by
    unfold order; rw [count_proj w h1, before_proj h1 h2]
  constructor
  · intro h
    have hc : ∀ x, P x → u.count x = v.count x := fun x hx => by
      have key : ∀ n, n < u.count x ↔ n < v.count x := fun n => by
        simpa [order, not_before_self] using h ((x, n), (x, n)) hx hx
      exact le_antisymm (not_lt.1 fun h => lt_irrefl _ ((key _).1 h))
        (not_lt.1 fun h => lt_irrefl _ ((key _).2 h))
    refine eq_of_count_of_before [] (fun x => ?_) (fun p q h1 h2 => ?_)
    · by_cases hx : P x
      · simpa [count_proj _ hx] using hc x hx
      · simp only [List.nil_append]
        rw [List.count_eq_zero.2 fun h => hx ((mem_proj _).1 h).2,
          List.count_eq_zero.2 fun h => hx ((mem_proj _).1 h).2]
    · simp only [List.nil_append] at h1 h2
      have hp := ((mem_proj _).1 (mem_of_lt_count h1.left)).2
      have hq := ((mem_proj _).1 (mem_of_lt_count h1.right)).2
      rw [before_proj hp hq] at h1
      rw [before_proj hq hp] at h2
      have : order v (p, q) := h (p, q) hp hq ▸ Or.inr h1
      rcases this with ⟨e, -⟩ | h3
      · obtain rfl : p = q := e
        exact not_before_self h1
      · exact not_before_self (h3.trans h2)
  · intro h p h1 h2
    rw [← eq_iff_iff.2 (hproj u h1 h2), h, eq_iff_iff.2 (hproj v h1 h2)]

section
variable {A : ι → L → Prop} [∀ i, DecidablePred (A i)]

theorem res_order_iff {i : ι} {u v : List L} :
    res (window A i) (order u) = res (window A i) (order v) ↔ proj (A i) u = proj (A i) v := by
  rw [← order_eq_on_iff]
  exact ⟨fun h p h1 h2 => congrFun h ⟨p, h1, h2⟩, fun h => funext fun p => h p.1 p.2.1 p.2.2⟩

theorem order_eq_on_overlap_iff {i j : ι} {u v : List L} (hu : ∀ x ∈ u, A i x) (hv : ∀ x ∈ v, A j x) :
    (∀ p ∈ window A i ∩ window A j, order u p = order v p) ↔ proj (A j) u = proj (A i) v := by
  rw [← shared_eq_proj_right (A i) (A j) hu, ← shared_eq_proj_left (A i) (A j) hv, ← order_eq_on_iff]
  exact ⟨fun h p h1 h2 => h p ⟨⟨h1.1, h2.1⟩, h1.2, h2.2⟩, fun h p hp => h p ⟨hp.1.1, hp.2.1⟩ ⟨hp.1.2, hp.2.2⟩⟩

omit [DecidableEq L] in
theorem proj_within {i : ι} (w : List L) : ∀ x ∈ proj (A i) w, A i x := fun _ hx => ((mem_proj _).1 hx).2

theorem res_order_proj {i : ι} (w : List L) :
    res (window A i) (order (proj (A i) w)) = res (window A i) (order w) :=
  res_order_iff.2 (proj_of_all _ (proj_within w))

theorem pairs_suffice_iff_jd :
    (∀ u, RecordsWithin A u → PairwiseAgree A u → HasCommonHistory A u Set.univ) ↔
      JD (orders L) (window A) := by
  constructor
  · intro h g hg
    have hg' : ∀ i, ∃ w, res (window A i) (order w) = res (window A i) g := fun i => by
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := hg i
      exact ⟨w, hw⟩
    choose w hw using hg'
    have hu : ∀ i, ∀ p ∈ window A i, order (proj (A i) (w i)) p = g p := fun i p hp =>
      congrFun ((res_order_proj (w i)).trans (hw i)) ⟨p, hp⟩
    obtain ⟨v, hv⟩ := h (fun i => proj (A i) (w i)) (fun i => proj_within (w i)) fun i j =>
      (order_eq_on_overlap_iff (proj_within _) (proj_within _)).1 fun p hp =>
        (hu i p hp.1).trans (hu j p hp.2).symm
    refine ⟨_, ⟨v, rfl⟩, fun p ⟨i, hi⟩ => ?_⟩
    rw [← hu i p hi, show proj (A i) (w i) = proj (A i) v from (hv i trivial).symm]
    exact (congrFun (res_order_proj v) ⟨p, hi⟩).symm
  · intro h u hu ha
    let g : (L × ℕ) × (L × ℕ) → Prop := fun p => ∃ i, p ∈ window A i ∧ order (u i) p
    have hg : ∀ i, ∀ p ∈ window A i, g p = order (u i) p := fun i p hp => propext
      ⟨fun ⟨j, hj, h⟩ => (order_eq_on_overlap_iff (hu i) (hu j)).2 (ha i j) p ⟨hp, hj⟩ ▸ h,
        fun h => ⟨i, hp, h⟩⟩
    obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h g fun i =>
      ⟨_, ⟨u i, rfl⟩, funext fun p => (hg i p.1 p.2).symm⟩
    refine ⟨w, fun i _ => ?_⟩
    rw [← proj_of_all (A i) (hu i), ← res_order_iff]
    exact funext fun p => (hw p.1 ⟨i, p.2⟩).trans (hg i p.1 p.2)

theorem possiblePairsSuffice_iff_glue : PossiblePairsSuffice A ↔ Glue (orders L) (window A) := by
  constructor
  · intro h e hA hc
    let R : ι → Set (List L) := fun i => {u | (∀ x ∈ u, A i x) ∧ res (window A i) (order u) ∈ e i}
    -- what a window may show is the order of a possible record
    have hR : ∀ i, ∀ x ∈ e i, ∃ u ∈ R i, res (window A i) (order u) = x := fun i x hx => by
      obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hA i hx
      exact ⟨proj (A i) w, ⟨proj_within w, by rwa [res_order_proj]⟩, res_order_proj w⟩
    have hcomb := h R (fun i u hu => hu.1) fun i j u hu => by
      obtain ⟨y, hy, hyu⟩ := (hc i j).subset ⟨_, hu.2, rfl⟩
      obtain ⟨v, hv, rfl⟩ := hR j y hy
      exact ⟨v, hv, (order_eq_on_overlap_iff hu.1 hv.1).1 fun p hp => (congrFun hyu ⟨p, hp⟩).symm⟩
    refine ⟨canon (orders L) (window A) e, fun s hs => hs.1, fun i => Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨s, hs, rfl⟩; exact hs.2 i
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := hR i x hx
      obtain ⟨w, hwu, hw⟩ := hcomb i u hu
      exact ⟨order w, ⟨⟨w, rfl⟩, fun j => show res (window A j) (order w) ∈ e j by
        rw [← res_order_proj w]; exact (hw j).2⟩, by rw [← hwu, res_order_proj]⟩
  · intro h R hR hp
    let e : ∀ i, Set (∀ _ : window A i, Prop) := fun i => (fun u => res (window A i) (order u)) '' R i
    have hov : ∀ i j, ∀ u ∈ R i, ∃ v ∈ R j, ∀ p ∈ window A i ∩ window A j, order u p = order v p :=
      fun i j u hu =>
        let ⟨v, hv, huv⟩ := hp i j u hu
        ⟨v, hv, (order_eq_on_overlap_iff (hR i u hu) (hR j v hv)).2 huv⟩
    obtain ⟨G, hG, hGe⟩ := h e (by rintro i _ ⟨u, -, rfl⟩; exact ⟨_, ⟨u, rfl⟩, rfl⟩) fun i j => by
      apply Set.Subset.antisymm
      · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        obtain ⟨v, hv, huv⟩ := hov i j u hu
        exact ⟨_, ⟨v, hv, rfl⟩, funext fun p => (huv p.1 p.2).symm⟩
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        obtain ⟨u, hu, huv⟩ := hov j i v hv
        exact ⟨_, ⟨u, hu, rfl⟩, funext fun p => (huv p.1 p.2.symm).symm⟩
    intro i u hu
    obtain ⟨s, hs, hsu⟩ := (hGe i).superset ⟨u, hu, rfl⟩
    obtain ⟨w, rfl⟩ := hG hs
    refine ⟨w, (res_order_iff.1 hsu).trans (proj_of_all _ (hR i u hu)), fun j => ?_⟩
    obtain ⟨v, hv, hvw⟩ : res (window A j) (order w) ∈ e j := hGe j ▸ ⟨_, hs, rfl⟩
    rw [← res_order_iff.1 hvw, proj_of_all _ (hR j v hv)]
    exact hv

theorem jd_orders_iff [Finite ι] : JD (orders L) (window A) ↔
    (∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g Together A)) ∧
    ∀ x y z, (Together A).Adj x y → (Together A).Adj y z → (Together A).Adj z x →
      ∃ i, A i x ∧ A i y ∧ A i z :=
  pairs_suffice_iff_jd.symm.trans pairwise_suffices_iff

omit [DecidableEq L] [∀ i, DecidablePred (A i)] in
theorem runningIntersection_window_iff {n : ℕ} (σ : Fin n → ι) :
    RunningIntersection (fun k => window A (σ k)) ↔ RunningIntersection fun k => watched A (σ k) := by
  constructor
  · intro h k hk
    obtain ⟨m, hm, H⟩ := h k hk
    exact ⟨m, hm, fun x hx ⟨j, hj, hjx⟩ => (H ((x, 0), (x, 0)) ⟨hx, hx⟩ ⟨j, hj, hjx, hjx⟩).1⟩
  · intro h k hk
    obtain ⟨m, hm, H⟩ := h k hk
    exact ⟨m, hm, fun p hp ⟨j, hj, hjp⟩ => ⟨H _ hp.1 ⟨j, hj, hjp.1⟩, H _ hp.2 ⟨j, hj, hjp.2⟩⟩⟩

theorem glue_orders_iff [Finite ι] : Glue (orders L) (window A) ↔
    ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => window A (σ k) := by
  simp only [runningIntersection_window_iff]
  exact possiblePairsSuffice_iff_glue.symm.trans possiblePairsSuffice_iff_exists_order

end

open PossibleRecords.Examples.FourRecords in
theorem jd_not_glue : JD (orders (Fin 4)) (window Watches) ∧ ¬ Glue (orders (Fin 4)) (window Watches) := by
  refine ⟨pairs_suffice_iff_jd.1 (PossibleRecords.Examples.pairwise_suffices_missing_one le_rfl), fun h => ?_⟩
  obtain ⟨hw, hp, hno⟩ := middle_pairwise_no_history
  obtain ⟨w, -, h⟩ := possiblePairsSuffice_iff_glue.2 h _ hw hp 0 [1, 2, 3] (by simp [middle])
  exact hno ⟨w, h⟩

end Cascade.Histories.JointReturns.PrecedenceWindows
