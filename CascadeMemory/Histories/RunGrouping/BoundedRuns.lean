import CascadeMemory.Histories.RunGrouping.SeparatingSlots
import CascadeMemory.Inquiry.Wanted

/-!
# Gap sets left by a maximum duration together with other limits

Time is slots.  In a history whose runs last at least `m ≤ D` slots, each run can be shortened to at most `D` around its
observations, if those span no more than `D`.  This changes neither the gap set nor the number of runs, and the history
stays in its window.  So a maximum duration adds to a window, a total and a minimum duration only the condition it
imposes alone (`exists_bounded_runs_iff`).  A maximum off-time can restrict further: with observations at 0 and 3, runs
and off stretches cannot both be at most one slot long (`no_single_slots`).  `totals_interval` states that with a
maximum off-time the totals possible for one gap set have no holes.
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

open Set

variable {n : ℕ} {t : Fin (n + 1) → ℤ}

theorem encard_Icc_int {c d : ℤ} : (Icc c d).encard = ((d + 1 - c).toNat : ℕ) := by
  rw [← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, Int.card_Icc]

theorem exists_Icc_between {r : Set ℤ} (hr : r.OrdConnected) {a b : ℤ} (hab : a ≤ b) (h : Icc a b ⊆ r) {m D : ℕ}
    (hD : b - a + 1 ≤ D) (hmD : m ≤ D) (hm : (m : ℕ∞) ≤ r.encard) :
    ∃ c d, c ≤ a ∧ b ≤ d ∧ Icc c d ⊆ r ∧ (m : ℤ) ≤ d - c + 1 ∧ d - c + 1 ≤ D := by
  induction m with
  | zero => exact ⟨a, b, le_rfl, le_rfl, h, by push_cast; omega, hD⟩
  | succ m ih =>
    obtain ⟨c, d, hc, hd, hs, h1, h2⟩ := ih (by omega) (le_trans (by exact_mod_cast m.le_succ) hm)
    by_cases hlt : (m : ℤ) + 1 ≤ d - c + 1
    · exact ⟨c, d, hc, hd, hs, by push_cast; omega, h2⟩
    obtain ⟨y, hy, hyn⟩ : ∃ y ∈ r, y ∉ Icc c d := by
      by_contra hh
      push Not at hh
      have := hm.trans (encard_le_encard hh)
      rw [encard_Icc_int] at this
      have := ENat.natCast_le_natCast.1 this
      omega
    rw [mem_Icc] at hyn
    have hcr := hs ⟨le_rfl, by omega⟩
    have hdr := hs ⟨(by omega : c ≤ d), le_rfl⟩
    by_cases hyc : y < c
    · exact ⟨c - 1, d, by omega, hd, fun z hz => hr.out hy hdr ⟨by have := hz.1; omega, hz.2⟩,
        by push_cast; omega, by omega⟩
    · exact ⟨c, d + 1, hc, by omega, fun z hz => hr.out hcr hy ⟨hz.1, by have := hz.2; omega⟩,
        by push_cast; omega, by omega⟩

theorem exists_bounded_runs_iff (ht : StrictMono t) {I : Set ℤ} {m D : ℕ} (hmD : m ≤ D) (G : Set (Fin n)) (N : ℕ∞) :
    (∃ U ⊆ I, (∀ i, t i ∈ U) ∧ gaps U t = G ∧ (runs U).encard = N ∧
        ∀ r ∈ runs U, (m : ℕ∞) ≤ r.encard ∧ r.encard ≤ D) ↔
      (∃ U ⊆ I, (∀ i, t i ∈ U) ∧ gaps U t = G ∧ (runs U).encard = N ∧ ∀ r ∈ runs U, (m : ℕ∞) ≤ r.encard) ∧
        ∀ i j, i ≤ j → (∀ g ∈ G, ¬(i ≤ g.castSucc ∧ g.succ ≤ j)) → t j - t i + 1 ≤ D := by
  constructor
  · rintro ⟨U, hI, hU, rfl, hN, hr⟩
    refine ⟨⟨U, hI, hU, rfl, hN, fun r h => (hr r h).1⟩, fun i j hij h => ?_⟩
    have h1 := (mem_run_iff ht hU hij).2 h
    rw [mem_ordConnectedComponent, uIcc_of_le (ht.monotone hij)] at h1
    have h2 : Icc (t i) (t j) ⊆ U.ordConnectedComponent (t i) := fun y hy => by
      rw [mem_ordConnectedComponent, uIcc_of_le hy.1]
      exact (Icc_subset_Icc_right hy.2).trans h1
    have h3 := (encard_le_encard h2).trans (hr _ ⟨_, hU i, rfl⟩).2
    rw [encard_Icc_int] at h3
    have := ENat.natCast_le_natCast.1 h3
    omega
  rintro ⟨⟨U, hI, hU, rfl, rfl, hr⟩, hD⟩
  have key : ∀ r ∈ runs U, ∃ c d, c ≤ d ∧ Icc c d ⊆ r ∧ (∀ i, t i ∈ r → t i ∈ Icc c d) ∧
      (m : ℤ) ≤ d - c + 1 ∧ d - c + 1 ≤ D := by
    intro r hrU
    have hm := hr r hrU
    obtain ⟨x, hx, rfl⟩ := hrU
    have hoc : (U.ordConnectedComponent x).OrdConnected := inferInstance
    let S : Set (Fin (n + 1)) := {i | t i ∈ U.ordConnectedComponent x}
    by_cases hS : S.Nonempty
    · obtain ⟨i, hi, hil⟩ := S.toFinite.exists_minimal hS
      obtain ⟨j, hj, hjl⟩ := S.toFinite.exists_maximal hS
      have lo : ∀ k ∈ S, i ≤ k := fun k hk => (le_total i k).elim id (hil hk)
      have hi' : ∀ k ∈ S, k ≤ j := fun k hk => (le_total k j).elim id (hjl hk)
      have hij := lo j hj
      obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := exists_Icc_between hoc (ht.monotone hij) (hoc.out hi hj)
        (hD i j hij ((mem_run_iff ht hU hij).1 (ordConnectedComponent_eq hi ▸ hj))) hmD hm
      exact ⟨c, d, h1.trans ((ht.monotone hij).trans h2), h3, fun k hk =>
        ⟨h1.trans (ht.monotone (lo k hk)), (ht.monotone (hi' k hk)).trans h2⟩, h4, h5⟩
    · have hx' := self_mem_ordConnectedComponent.2 hx
      have := hD 0 0 le_rfl fun g _ h => (h.1.trans_lt g.castSucc_lt_succ).not_ge h.2
      obtain ⟨c, d, h1, h2, h3, h4, h5⟩ := exists_Icc_between hoc (le_refl x) (by simpa using hx')
        (by omega) hmD hm
      exact ⟨c, d, h1.trans h2, h3, fun k hk => absurd ⟨k, hk⟩ hS, h4, h5⟩
  choose! c d hcd hs hobs h1 h2 using key
  let V : Set ℤ := {x | x ∈ U ∧ x ∈ Icc (c (U.ordConnectedComponent x)) (d (U.ordConnectedComponent x))}
  have hrun : ∀ x ∈ U, U.ordConnectedComponent x ∈ runs U := fun x hx => ⟨x, hx, rfl⟩
  have hVU : V ⊆ U := fun x hx => hx.1
  have hmem : ∀ r ∈ runs U, ∀ x ∈ Icc (c r) (d r), x ∈ V ∧ U.ordConnectedComponent x = r := by
    intro r hrU x hx
    have hxr := hs r hrU hx
    obtain ⟨y, hy, rfl⟩ := hrU
    have e := ordConnectedComponent_eq hxr
    exact ⟨⟨ordConnectedComponent_subset hxr, by rwa [← e]⟩, e.symm⟩
  have hcomp : ∀ x ∈ V, V.ordConnectedComponent x =
      Icc (c (U.ordConnectedComponent x)) (d (U.ordConnectedComponent x)) := by
    intro x hx
    ext y
    constructor
    · intro hy
      have hyU : y ∈ U.ordConnectedComponent x := hy.trans hVU
      have hyV := ordConnectedComponent_subset hy
      rw [ordConnectedComponent_eq hyU]
      exact hyV.2
    · intro hy z hz
      exact (hmem _ (hrun x hx.1) z (ordConnected_Icc.uIcc_subset hx.2 hy hz)).1
  have hruns : runs V = (fun r => Icc (c r) (d r)) '' runs U := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hrun x hx.1, (hcomp x hx).symm⟩
    · rintro ⟨r, hrU, rfl⟩
      obtain ⟨h3, h4⟩ := hmem r hrU (c r) ⟨le_rfl, hcd r hrU⟩
      exact ⟨c r, h3, by rw [hcomp _ h3, h4]⟩
  have hV : ∀ i, t i ∈ V := fun i => ⟨hU i, hobs _ (hrun _ (hU i)) i (self_mem_ordConnectedComponent.2 (hU i))⟩
  refine ⟨V, hVU.trans hI, hV, Subset.antisymm ?_ ?_, ?_, ?_⟩
  · rintro i ⟨x, hx, hxV⟩
    by_contra hi
    have hle : t i.castSucc ≤ t i.succ := ht.monotone i.castSucc_lt_succ.le
    have : t i.succ ∈ U.ordConnectedComponent (t i.castSucc) := by
      rw [mem_run_iff ht hU i.castSucc_lt_succ.le]
      intro g hg h
      exact hi (by rwa [← le_antisymm (Fin.succ_le_succ_iff.1 h.2) (Fin.castSucc_le_castSucc_iff.1 h.1)])
    exact hxV (hmem _ (hrun _ (hU i.castSucc)) x (ordConnected_Icc.out (hV i.castSucc).2
      (hobs _ (hrun _ (hU i.castSucc)) _ this) ⟨hx.1.le, hx.2.le⟩)).1
  · exact fun i ⟨x, hx, hxU⟩ => ⟨x, hx, fun h => hxU (hVU h)⟩
  · rw [hruns, InjOn.encard_image]
    intro r hrU s hsU e
    have h3 : c r ∈ Icc (c s) (d s) := by
      have : c r ∈ Icc (c r) (d r) := ⟨le_rfl, hcd r hrU⟩
      exact (Set.ext_iff.1 e (c r)).1 this
    rw [← (hmem r hrU _ ⟨le_rfl, hcd r hrU⟩).2, (hmem s hsU _ h3).2]
  · rw [hruns]
    rintro _ ⟨r, hrU, rfl⟩
    have := h1 r hrU
    have := h2 r hrU
    simp only [encard_Icc_int, Nat.cast_le]
    omega

theorem no_single_slots : ¬∃ U : Set ℤ, 0 ∈ U ∧ 3 ∈ U ∧ (∀ r ∈ runs U, r.encard ≤ 1) ∧
    ∀ a b, Icc a b ⊆ Uᶜ → (Icc a b).encard ≤ 1 := by
  rintro ⟨U, h0, h3, hr, ho⟩
  have key : ∀ x : ℤ, x ∈ U → x + 1 ∉ U := fun x hx hx' => by
    have h := encard_le_one_iff.1 (hr _ ⟨x, hx, rfl⟩) x (x + 1) (self_mem_ordConnectedComponent.2 hx)
      (mem_ordConnectedComponent.2 fun y hy => by
        rw [uIcc_of_le (by omega)] at hy
        obtain rfl | rfl : y = x ∨ y = x + 1 := by have := hy.1; have := hy.2; omega
        exacts [hx, hx'])
    omega
  have h := encard_le_one_iff.1 (ho 1 2 fun y hy hyU => by
    obtain rfl | rfl : y = 1 ∨ y = 2 := by have := hy.1; have := hy.2; omega
    exacts [key 0 h0 hyU, key 2 hyU h3]) 1 2 (by simp) (by simp)
  omega

def totals_interval : Cascade.Wanted :=
  ⟨∀ (n : ℕ) (t : Fin (n + 1) → ℤ) (A B : ℤ) (m D M : ℕ) (G : Set (Fin n)), StrictMono t → 1 ≤ m → m ≤ D → 1 ≤ M →
    {N : ℕ | ∃ U ⊆ Icc A B, (∀ i, t i ∈ U) ∧ gaps U t = G ∧ (runs U).encard = N ∧
      (∀ r ∈ runs U, (m : ℕ∞) ≤ r.encard ∧ r.encard ≤ D) ∧
      ∀ a b, Icc a b ⊆ Icc A B \ U → (Icc a b).encard ≤ M}.OrdConnected⟩

end Cascade.Histories.RunGrouping
