import CascadeMemory.Histories.RunGrouping.GapSets
import Cascade.Answer.Field

/-!
# Runs over any order of times, and what the gap set says about them

A history is given by the set `U` of times at which it is on, over any linear order of times (slots or an
interval of reals).  Its runs are the order-connected components of `U`.  For increasing observations, all on,
the interrupted gaps decide which observations share a run (`mem_run_iff`), and the runs number one, plus the
interrupted gaps, plus the runs no observation meets (`encard_runs`).  `coe_gapSet_ofFn` identifies the listed
`gapSet` with these gaps.
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

open Set

variable {T : Type*} [LinearOrder T] {n : ℕ} {U : Set T} {t : Fin (n + 1) → T}

/-- The runs of a history on exactly at `U`: the maximal intervals of times contained in `U`.  A single off
instant ends a run, also in continuous time; under a convention that ignores such instants, take `U` with them
filled in. -/
def runs (U : Set T) : Set (Set T) := U.ordConnectedComponent '' U

/-- The runs that contain an observation, when `U` holds at every observation `t i`. -/
def met (U : Set T) (t : Fin (n + 1) → T) : Set (Set T) := U.ordConnectedComponent '' range t

/-- The interrupted gaps: those `i` with an off time strictly between observations `i` and `i + 1`. -/
def gaps (U : Set T) (t : Fin (n + 1) → T) : Set (Fin n) := {i | ∃ x ∈ Ioo (t i.castSucc) (t i.succ), x ∉ U}

theorem exists_gap {x : T} (h0 : t 0 < x) (hx : x ∉ range t) (j : Fin (n + 1)) (hj : x < t j) :
    ∃ g : Fin n, x ∈ Ioo (t g.castSucc) (t g.succ) := by
  induction j using Fin.induction with
  | zero => exact absurd hj h0.not_gt
  | succ j ih =>
    rcases lt_trichotomy x (t j.castSucc) with h | h | h
    exacts [ih h, absurd ⟨_, h.symm⟩ hx, ⟨j, h, hj⟩]

theorem mem_run_iff (ht : StrictMono t) (hU : ∀ i, t i ∈ U) {i j : Fin (n + 1)} (hij : i ≤ j) :
    t j ∈ U.ordConnectedComponent (t i) ↔ ∀ g ∈ gaps U t, ¬(i ≤ g.castSucc ∧ g.succ ≤ j) := by
  rw [mem_ordConnectedComponent, uIcc_of_le (ht.monotone hij)]
  constructor
  · rintro h g ⟨x, hx, hxU⟩ ⟨h1, h2⟩
    exact hxU (h ⟨(ht.monotone h1).trans hx.1.le, hx.2.le.trans (ht.monotone h2)⟩)
  · intro h x hx
    by_contra hxU
    have hr : x ∉ range t := by rintro ⟨k, rfl⟩; exact hxU (hU k)
    have hi : t i < x := hx.1.lt_of_ne fun e => hr ⟨i, e⟩
    have hj : x < t j := hx.2.lt_of_ne fun e => hr ⟨j, e.symm⟩
    obtain ⟨g, hg⟩ := exists_gap ((ht.monotone (Fin.zero_le i)).trans_lt hi) hr j hj
    exact h g ⟨x, hg, hxU⟩ ⟨Fin.le_castSucc_iff.2 (ht.lt_iff_lt.1 (hi.trans hg.2)),
      Fin.castSucc_lt_iff_succ_le.1 (ht.lt_iff_lt.1 (hg.1.trans hj))⟩

theorem encard_met (ht : StrictMono t) (hU : ∀ i, t i ∈ U) : (met U t).encard = 1 + (gaps U t).encard := by
  have hm : met U t = (fun i => U.ordConnectedComponent (t i)) '' insert 0 (Fin.succ '' gaps U t) := by
    refine Subset.antisymm ?_ (by rintro _ ⟨i, -, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    induction i using Fin.induction with
    | zero => exact ⟨0, mem_insert _ _, rfl⟩
    | succ i ih =>
      by_cases hi : i ∈ gaps U t
      · exact ⟨i.succ, Or.inr ⟨i, hi, rfl⟩, rfl⟩
      · rwa [← ordConnectedComponent_eq ((mem_run_iff ht hU i.castSucc_lt_succ.le).2 fun g hg h => hi ?_)]
        rwa [← le_antisymm (Fin.succ_le_succ_iff.1 h.2) (Fin.castSucc_le_castSucc_iff.1 h.1)]
  have key : ∀ a b, b ∈ insert 0 (Fin.succ '' gaps U t) → a < b →
      U.ordConnectedComponent (t a) ≠ U.ordConnectedComponent (t b) := by
    rintro a _ (rfl | ⟨g, hg, rfl⟩) hab e
    · exact absurd hab (Fin.not_lt_zero a)
    · have := self_mem_ordConnectedComponent.2 (hU g.succ)
      rw [← e] at this
      exact (mem_run_iff ht hU hab.le).1 this g hg ⟨Fin.le_castSucc_iff.2 hab, le_rfl⟩
  rw [hm, InjOn.encard_image, encard_insert_of_notMem, (Fin.succ_injective n).encard_image, add_comm]
  · rintro ⟨g, -, h⟩; exact Fin.succ_ne_zero g h
  · intro a ha b hb e
    rcases lt_trichotomy a b with h | h | h
    exacts [absurd e (key a b hb h), h, absurd e.symm (key b a ha h)]

theorem encard_runs (ht : StrictMono t) (hU : ∀ i, t i ∈ U) :
    (runs U).encard = 1 + (gaps U t).encard + (runs U \ met U t).encard := by
  rw [← encard_met ht hU, add_comm, encard_diff_add_encard_of_subset]
  exact image_mono (by rintro _ ⟨i, rfl⟩; exact hU i)

theorem unmet_run_subset {r : Set T} (hr : r ∈ runs U \ met U t) :
    r ⊆ Iio (t 0) ∨ r ⊆ Ioi (t (Fin.last n)) ∨ ∃ i : Fin n, r ⊆ Ioo (t i.castSucc) (t i.succ) := by
  obtain ⟨⟨x, hx, rfl⟩, hm⟩ := hr
  have hn : ∀ i, t i ∉ U.ordConnectedComponent x := fun i hi =>
    hm ⟨t i, ⟨i, rfl⟩, (ordConnectedComponent_eq hi).symm⟩
  have up : ∀ i, t i < x → U.ordConnectedComponent x ⊆ Ioi (t i) := fun i hi y hy => by
    by_contra h
    exact hn i (fun z hz => hy ((uIcc_subset_uIcc_left (mem_uIcc.2 (Or.inr ⟨not_lt.1 h, hi.le⟩))) hz))
  have dn : ∀ i, x < t i → U.ordConnectedComponent x ⊆ Iio (t i) := fun i hi y hy => by
    by_contra h
    exact hn i (fun z hz => hy ((uIcc_subset_uIcc_left (mem_uIcc.2 (Or.inl ⟨hi.le, not_lt.1 h⟩))) hz))
  have hxr : x ∉ range t := by rintro ⟨i, rfl⟩; exact hn i (self_mem_ordConnectedComponent.2 hx)
  rcases lt_or_gt_of_ne (fun e => hxr ⟨0, e⟩ : t 0 ≠ x) with h0 | h0
  · rcases lt_or_gt_of_ne (fun e => hxr ⟨_, e⟩ : t (Fin.last n) ≠ x) with h1 | h1
    · exact Or.inr (Or.inl (up _ h1))
    · obtain ⟨g, hg⟩ := exists_gap h0 hxr _ h1
      exact Or.inr (Or.inr ⟨g, fun y hy => ⟨up _ hg.1 hy, dn _ hg.2 hy⟩⟩)
  · exact Or.inl (dn _ h0)

theorem coe_gapSet_ofFn (h : History) (t : Fin (n + 1) → ℕ) :
    (gapSet h (List.ofFn t) : Set ℕ) = Fin.val '' gaps {x | h x = true} t := by
  have ht : ∀ k (hk : k < n + 1), (List.ofFn t).getD k 0 = t ⟨k, hk⟩ := fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
  ext i
  rw [gapSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, List.length_ofFn, Nat.add_sub_cancel]
  simp only [interrupted, List.any_eq_true, List.mem_range'_1, gaps, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨hi, x, hx, hh⟩
    rw [ht i (by omega), ht (i + 1) (by omega)] at hx
    exact ⟨⟨i, hi⟩, ⟨x, ⟨by simp only [Fin.castSucc_mk]; omega, by simp only [Fin.succ_mk]; omega⟩,
      by simpa using hh⟩, rfl⟩
  · rintro ⟨⟨i, hi⟩, ⟨x, ⟨h1, h2⟩, hh⟩, rfl⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at h1 h2
    refine ⟨hi, x, ?_, by simpa using hh⟩
    rw [ht i (by omega), ht (i + 1) (by omega)]
    omega

end Cascade.Histories.RunGrouping
