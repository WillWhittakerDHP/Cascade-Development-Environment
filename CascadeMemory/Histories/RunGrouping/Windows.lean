import CascadeMemory.Histories.RunGrouping.Runs

/-!
# Runs of a history recorded only within a window

Within an interval `I` of times the record shows the traces `r ∩ I` of the runs that meet `I` (`runs_inter`), one for
each such run (`encard_runs_inter`).  The runs met by observations inside `I` are unchanged by the cut (`gaps_inter`,
with `encard_met`).  The runs that meet a window `[a, b]` are those that begin after `a` and, if the history is on at
`a`, one more, already under way (`encard_runs_window`).  A history on at slots 0, 2 and 4 of a window of five and
observed at slot 2 has one run met, three that meet the window and two that begin after its first slot (`three_counts`).
In slots there are as many runs as onsets, the slots where the history is on and was not on just before, the first slot
counting if it is on (`encard_runs_eq_onsets`).
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

open Set

variable {T : Type*} [LinearOrder T] {n : ℕ} {U I : Set T}

theorem runs_inter (hI : I.OrdConnected) : runs (U ∩ I) = (· ∩ I) '' {r ∈ runs U | (r ∩ I).Nonempty} := by
  have h : ∀ x ∈ I, (U ∩ I).ordConnectedComponent x = U.ordConnectedComponent x ∩ I := fun x hx => by
    ext y
    exact ⟨fun hy => ⟨fun z hz => (hy hz).1, (hy right_mem_uIcc).2⟩,
      fun hy => subset_inter hy.1 (hI.uIcc_subset hx hy.2)⟩
  ext s
  constructor
  · rintro ⟨x, ⟨hx, hxI⟩, rfl⟩
    exact ⟨_, ⟨⟨x, hx, rfl⟩, x, self_mem_ordConnectedComponent.2 hx, hxI⟩, (h x hxI).symm⟩
  · rintro ⟨_, ⟨⟨x, -, rfl⟩, y, hy, hyI⟩, rfl⟩
    refine ⟨y, ⟨ordConnectedComponent_subset hy, hyI⟩, ?_⟩
    rw [h y hyI, ordConnectedComponent_eq hy]

theorem encard_runs_inter (hI : I.OrdConnected) :
    (runs (U ∩ I)).encard = {r ∈ runs U | (r ∩ I).Nonempty}.encard := by
  rw [runs_inter hI, InjOn.encard_image]
  rintro _ ⟨⟨x, -, rfl⟩, z, hz, hzI⟩ _ ⟨⟨y, -, rfl⟩, -⟩ e
  have hz' : z ∈ U.ordConnectedComponent y := ((Set.ext_iff.1 e z).1 ⟨hz, hzI⟩).1
  exact (ordConnectedComponent_eq hz).trans (ordConnectedComponent_eq hz').symm

theorem gaps_inter (hI : I.OrdConnected) {t : Fin (n + 1) → T} (ht : ∀ i, t i ∈ I) : gaps (U ∩ I) t = gaps U t := by
  ext i
  refine exists_congr fun x => and_congr_right fun hx => not_congr (and_iff_left ?_)
  exact hI.out (ht _) (ht _) ⟨hx.1.le, hx.2.le⟩

theorem encard_runs_window {a b : T} (hab : a ≤ b) [Decidable (a ∈ U)] :
    (runs (U ∩ Icc a b)).encard =
      {r ∈ runs U | r ⊆ Ioi a ∧ (r ∩ Icc a b).Nonempty}.encard + if a ∈ U then 1 else 0 := by
  have key : ∀ r ∈ runs U, (r ∩ Icc a b).Nonempty → (r ⊆ Ioi a ↔ a ∉ r) := by
    rintro _ ⟨x, -, rfl⟩ ⟨y, hy, hay, -⟩
    refine ⟨fun h ha => lt_irrefl a (h ha), fun ha z hz => not_le.1 fun hza => ha ?_⟩
    exact (inferInstance : OrdConnected (U.ordConnectedComponent x)).out hz hy ⟨hza, hay⟩
  rw [encard_runs_inter ordConnected_Icc]
  split_ifs with ha
  · have hn : U.ordConnectedComponent a ∉ {r ∈ runs U | r ⊆ Ioi a ∧ (r ∩ Icc a b).Nonempty} := fun h =>
      lt_irrefl a (h.2.1 (self_mem_ordConnectedComponent.2 ha))
    rw [← encard_insert_of_notMem hn]
    congr 1
    ext r
    constructor
    · rintro ⟨hr, hm⟩
      by_cases har : a ∈ r
      · obtain ⟨x, -, rfl⟩ := hr
        exact .inl (ordConnectedComponent_eq har)
      · exact .inr ⟨hr, (key r hr hm).2 har, hm⟩
    · rintro (rfl | h)
      exacts [⟨⟨a, ha, rfl⟩, a, self_mem_ordConnectedComponent.2 ha, le_rfl, hab⟩, ⟨h.1, h.2.2⟩]
  · rw [add_zero]
    congr 1
    ext r
    refine and_congr_right fun hr => ⟨fun hm => ⟨(key r hr hm).2 fun har => ha ?_, hm⟩, fun h => h.2⟩
    obtain ⟨x, -, rfl⟩ := hr
    exact ordConnectedComponent_subset har

theorem encard_runs_eq_onsets [WellFoundedLT T] [LocallyFiniteOrder T] (U : Set T) :
    (runs U).encard = {x ∈ U | ∀ y, y ⋖ x → y ∉ U}.encard := by
  rw [← InjOn.encard_image (f := U.ordConnectedComponent)]
  · congr 1
    refine Subset.antisymm ?_ (image_mono fun x hx => hx.1)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min _ ⟨x, self_mem_ordConnectedComponent.2 hx⟩
    refine ⟨m, ⟨ordConnectedComponent_subset hm, fun y hy hyU => hmin y ?_ hy.lt⟩, (ordConnectedComponent_eq hm).symm⟩
    rw [ordConnectedComponent_eq hm]
    intro z hz
    rw [uIcc_of_ge hy.le] at hz
    rcases hz.1.eq_or_lt with rfl | h
    exacts [hyU, (hz.2.eq_or_lt.resolve_right (hy.2 h)) ▸ ordConnectedComponent_subset hm]
  · have : ∀ x y, x < y → (∀ z, z ⋖ y → z ∉ U) → y ∉ U.ordConnectedComponent x := fun x y h hy hxy => by
      obtain ⟨z, hz, hzy⟩ := exists_le_covBy_of_lt h
      exact hy z hzy (hxy (mem_uIcc.2 (.inl ⟨hz, hzy.le⟩)))
    intro x hx y hy e
    rcases lt_trichotomy x y with h | h | h
    exacts [absurd (e ▸ self_mem_ordConnectedComponent.2 hy.1) (this x y h hy.2), h,
      absurd (e ▸ self_mem_ordConnectedComponent.2 hx.1) (this y x h hx.2)]

theorem three_counts : (met ({0, 2, 4} : Set (Fin 5)) ![2]).encard = 1 ∧ (runs ({0, 2, 4} : Set (Fin 5))).encard = 3 ∧
    {r ∈ runs ({0, 2, 4} : Set (Fin 5)) | r ⊆ Ioi 0}.encard = 2 := by
  have h3 : (runs ({0, 2, 4} : Set (Fin 5))).encard = 3 := by
    rw [encard_runs_eq_onsets, show {x ∈ ({0, 2, 4} : Set (Fin 5)) | ∀ y, y ⋖ x → y ∉ ({0, 2, 4} : Set (Fin 5))} =
      (({0, 2, 4} : Finset (Fin 5)) : Set (Fin 5)) from ?_, encard_coe_eq_coe_finsetCard]
    · rfl
    · ext x
      simp only [Fin.covBy_iff]
      revert x
      simp
      decide
  refine ⟨by simp [met], h3, ?_⟩
  classical
  have h := encard_runs_window (U := ({0, 2, 4} : Set (Fin 5))) (Fin.zero_le 4)
  have hu : Icc (0 : Fin 5) 4 = univ := eq_univ_of_forall fun x => ⟨Fin.zero_le x, Fin.le_last x⟩
  rw [hu, inter_univ, h3, if_pos (by simp), show (3 : ℕ∞) = 2 + 1 from rfl] at h
  rw [WithTop.add_right_cancel WithTop.one_ne_top h]
  congr 1
  ext r
  refine and_congr_right fun ⟨x, hx, e⟩ => (and_iff_left ?_).symm
  exact ⟨x, e ▸ self_mem_ordConnectedComponent.2 hx, trivial⟩

end Cascade.Histories.RunGrouping
