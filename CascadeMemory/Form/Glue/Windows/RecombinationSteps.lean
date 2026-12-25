import CascadeMemory.Form.Glue.Windows.JoinDependency

/-!
# The join dependency, one window at a time

On a nonempty running-intersection order of windows the join dependency is one binary dependency for each added
window: two admissible conditions that agree where the window meets the earlier ones recombine across it
(`jd_iff_steps`).  Without the order it fails (`jd_without_steps`).  Two cases:

* on singleton windows, one for each coordinate, gluing says that the carrier is the full product of its images
  (`glue_singletons_iff`);
* on windows of two consecutive times gluing says that the histories are those of a law on single steps, which may
  depend on the time (`glue_consecutive_iff`).  The observed part of such histories need not glue
  (`observed_part_not_glue`).

Suppose also that the steps allowed from one time on are allowed a fixed delay later.  Then, when a value returns
after that delay, whatever some history has after it the first time, some history with the same past has after the
return (`exists_continuation_of_return`).  A given history need not repeat, even if every step allows everything
(`return_without_repeat`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.RecombinationSteps

open Cascade.Answer JoinDependency

variable {P : Type} {V : P → Type} {n : ℕ}

theorem mem_field_iff {S : Set (∀ p, V p)} {A : Set P} {g : ∀ p, V p} :
    res A g ∈ Field S (res A) ↔ ∃ s ∈ S, ∀ p ∈ A, s p = g p :=
  exists_congr fun _ => and_congr_right fun _ => ⟨fun h p hp => congrFun h ⟨p, hp⟩, fun h => funext fun p => h p p.2⟩

theorem jd_iff_steps [NeZero n] {S : Set (∀ p, V p)} {U : Fin n → Set P} (hU : RunningIntersection U) :
    JD S U ↔ ∀ k, 0 < k.val → ∀ s ∈ S, ∀ t ∈ S, (∀ p ∈ U k, (∃ j < k, p ∈ U j) → s p = t p) →
      ∃ w ∈ S, (∀ j < k, ∀ p ∈ U j, w p = s p) ∧ ∀ p ∈ U k, w p = t p := by
  classical
  constructor
  · intro h k hk s hs t ht hst
    -- readings attained up to the window `l`, with those of `s` before `k` and that of `t` at `k`
    have step : ∀ l, k.val < l → l ≤ n → ∃ g : ∀ p, V p, (∀ j < k, ∀ p ∈ U j, g p = s p) ∧ (∀ p ∈ U k, g p = t p) ∧
        ∀ j : Fin n, j.val < l → ∃ r ∈ S, ∀ p ∈ U j, r p = g p := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base =>
        intro _
        refine ⟨fun p => if p ∈ U k then t p else s p, fun j hj p hp => ?_, fun p hp => if_pos hp, fun j hj => ?_⟩
        · by_cases h : p ∈ U k
          exacts [(if_pos h).trans (hst p h ⟨j, hj, hp⟩).symm, if_neg h]
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · refine ⟨s, hs, fun p hp => ?_⟩
            by_cases h : p ∈ U k
            exacts [(hst p h ⟨j, hj, hp⟩).trans (if_pos h).symm, (if_neg h).symm]
          · obtain rfl := Fin.ext hj
            exact ⟨t, ht, fun p hp => (if_pos hp).symm⟩
      | succ l hl ih =>
        intro hln
        obtain ⟨g, hs, ht, hg⟩ := ih (by omega)
        obtain ⟨m, hm, hml⟩ := hU ⟨l, hln⟩ (by simp; omega)
        obtain ⟨r, hr, hrg⟩ := hg m hm
        have same : ∀ j : Fin n, j.val < l → ∀ p ∈ U j, (if p ∈ U ⟨l, hln⟩ then r p else g p) = g p := by
          intro j hj p hp
          by_cases h : p ∈ U ⟨l, hln⟩
          exacts [(if_pos h).trans (hrg p (hml p h ⟨j, hj, hp⟩)), if_neg h]
        refine ⟨fun p => if p ∈ U ⟨l, hln⟩ then r p else g p, fun j hj p hp => ?_, fun p hp => ?_, fun j hj => ?_⟩
        · exact (same j (by have : j.val < k.val := hj; omega) p hp).trans (hs j hj p hp)
        · exact (same k (by omega) p hp).trans (ht p hp)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · obtain ⟨q, hq, hqg⟩ := hg j hj
            exact ⟨q, hq, fun p hp => (hqg p hp).trans (same j hj p hp).symm⟩
          · obtain rfl : j = ⟨l, hln⟩ := Fin.ext hj
            exact ⟨r, hr, fun p hp => (if_pos hp).symm⟩
    obtain ⟨g, hs, ht, hg⟩ := step n k.isLt le_rfl
    obtain ⟨w, hw, hwg⟩ := h g fun j => mem_field_iff.2 (hg j j.isLt)
    exact ⟨w, hw, fun j hj p hp => (hwg p ⟨j, hp⟩).trans (hs j hj p hp),
      fun p hp => (hwg p ⟨k, hp⟩).trans (ht p hp)⟩
  · intro h g hg
    have step : ∀ l, 0 < l → l ≤ n → ∃ s ∈ S, ∀ j : Fin n, j.val < l → ∀ p ∈ U j, s p = g p := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base =>
        intro hn
        obtain ⟨s, hs, h⟩ := mem_field_iff.1 (hg ⟨0, hn⟩)
        refine ⟨s, hs, fun j hj => ?_⟩
        obtain rfl : j = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.1 hj)
        exact h
      | succ l hl ih =>
        intro hln
        obtain ⟨s, hs, hsg⟩ := ih (by omega)
        obtain ⟨t, ht, htg⟩ := mem_field_iff.1 (hg ⟨l, hln⟩)
        obtain ⟨w, hw, hws, hwt⟩ := h ⟨l, hln⟩ hl s hs t ht fun p hp ⟨j, hj, hpj⟩ =>
          (hsg j hj p hpj).trans (htg p hp).symm
        refine ⟨w, hw, fun j hj p hp => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · exact (hws j hj p hp).trans (hsg j hj p hp)
        · obtain rfl : j = ⟨l, hln⟩ := Fin.ext hj
          exact (hwt p hp).trans (htg p hp)
    obtain ⟨s, hs, h⟩ := step n (Nat.pos_of_neZero n) le_rfl
    exact ⟨s, hs, fun p ⟨i, hi⟩ => h i i.isLt p hi⟩

theorem jd_without_steps :
    let U := JoinDependency.Examples.NoRunningIntersection.U
    let S : Set (Fin 3 → Bool) := {s | ∀ p q, s p = true → s q = true → p = q}
    JD (V := fun _ => Bool) S U ∧ ∃ s ∈ S, ∃ t ∈ S, (∀ p, p ∈ U 0 → p ∈ U 1 → s p = t p) ∧
      ¬ ∃ w ∈ S, (∀ p ∈ U 0, w p = s p) ∧ ∀ p ∈ U 1, w p = t p := by
  intro U S
  refine ⟨fun g hg => ⟨g, fun p q hp hq => ?_, fun _ _ => rfl⟩, ![false, true, false], ?_, ![true, false, false], ?_,
    ?_, ?_⟩
  · obtain ⟨r, hr, hr'⟩ := JoinDependency.Examples.NoRunningIntersection.third p q
    obtain ⟨s, hs, h⟩ := mem_field_iff.1 (hg r)
    exact hs p q ((h p hr.symm).trans hp) ((h q hr'.symm).trans hq)
  · exact (by decide : ∀ p q : Fin 3, ![false, true, false] p = true → ![false, true, false] q = true → p = q)
  · exact (by decide : ∀ p q : Fin 3, ![true, false, false] p = true → ![true, false, false] q = true → p = q)
  · exact (by decide : ∀ p : Fin 3, p ≠ 0 → p ≠ 1 → ![false, true, false] p = ![true, false, false] p)
  · rintro ⟨w, hw, h0, h1⟩
    exact zero_ne_one (hw 0 1 (h1 0 zero_ne_one) (h0 1 one_ne_zero))

theorem glue_singletons_iff [NeZero n] {L : Fin n → Type} (S : Set (∀ i, L i)) :
    Glue S (fun i => {i}) ↔ ∀ g : ∀ i, L i, (∀ i, ∃ s ∈ S, s i = g i) → g ∈ S := by
  have hU : RunningIntersection fun i : Fin n => ({i} : Set (Fin n)) := fun k hk =>
    ⟨⟨0, Nat.pos_of_neZero n⟩, hk, fun p hp ⟨j, hj, hpj⟩ => by
      obtain rfl : p = k := hp
      obtain rfl : p = j := hpj
      exact absurd hj (lt_irrefl _)⟩
  rw [glue_iff_jd hU, jd_iff_rectangle fun p => ⟨p, rfl⟩]
  simp [mem_field_iff]

theorem glue_consecutive_iff {X : Fin (n + 2) → Type} (S : Set (∀ t, X t)) :
    Glue S (fun t : Fin (n + 1) => {t.castSucc, t.succ}) ↔ ∀ h : ∀ t, X t,
      (∀ t : Fin (n + 1), ∃ s ∈ S, s t.castSucc = h t.castSucc ∧ s t.succ = h t.succ) → h ∈ S := by
  have hU : RunningIntersection fun t : Fin (n + 1) => ({t.castSucc, t.succ} : Set (Fin (n + 2))) := fun k hk => by
    refine ⟨⟨k.val - 1, by omega⟩, Nat.sub_lt hk one_pos, fun p hp ⟨j, hj, hpj⟩ => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at *
    omega
  rw [glue_iff_jd hU, jd_iff_rectangle fun p => ?_]
  · simp [mem_field_iff]
  · refine Fin.cases ⟨0, by simp⟩ (fun t => ⟨t, by simp⟩) p

theorem observed_part_not_glue : ∃ T : Set (Fin 3 → Bool × Bool),
    Glue (V := fun _ => Bool × Bool) T (fun t : Fin 2 => {t.castSucc, t.succ}) ∧
      ¬ Glue (V := fun _ => Bool) ((fun s t => (s t).1) '' T) (fun t : Fin 2 => {t.castSucc, t.succ}) := by
  let c : Bool → Fin 3 → Bool × Bool := fun b => ![(b, b), (false, b), (b, b)]
  refine ⟨Set.range c, (glue_consecutive_iff _).2 fun h hh => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨a, rfl⟩, h0, h1⟩ := hh 0
    obtain ⟨_, ⟨b, rfl⟩, h1', h2⟩ := hh 1
    obtain rfl : a = b := congrArg Prod.snd (h1.trans h1'.symm)
    exact ⟨a, funext fun t => by fin_cases t; exacts [h0, h1, h2]⟩
  · obtain ⟨_, ⟨a, rfl⟩, ha⟩ := (glue_consecutive_iff _).1 h ![false, false, true] (Fin.forall_fin_two.2
      ⟨⟨_, ⟨_, ⟨false, rfl⟩, rfl⟩, rfl, rfl⟩, _, ⟨_, ⟨true, rfl⟩, rfl⟩, rfl, rfl⟩)
    have h0 := congrFun ha 0
    have h2 := congrFun ha 2
    exact absurd ((show a = false from h0).symm.trans (show a = true from h2)) (by decide)

theorem exists_continuation_of_return {X : Type} {S : Set (Fin (n + 2) → X)}
    (hS : Glue (V := fun _ => X) S (fun t : Fin (n + 1) => {t.castSucc, t.succ})) {i j : Fin (n + 2)} {d : ℕ}
    (hd : j.val = i.val + d)
    (hstep : ∀ a b : Fin (n + 1), i.val ≤ a.val → b.val = a.val + d → ∀ t ∈ S,
      ∃ r ∈ S, r b.castSucc = t a.castSucc ∧ r b.succ = t a.succ)
    {s t : Fin (n + 2) → X} (hs : s ∈ S) (ht : t ∈ S) (hst : t i = s j) :
    ∃ h ∈ S, (∀ q ≤ j, h q = s q) ∧ ∀ p q : Fin (n + 2), i ≤ p → q.val = p.val + d → h q = t p := by
  let h : Fin (n + 2) → X := fun q => if q ≤ j then s q else t ⟨q.val - d, by omega⟩
  have early : ∀ q ≤ j, h q = s q := fun q hq => if_pos hq
  have late : ∀ p q : Fin (n + 2), i ≤ p → q.val = p.val + d → h q = t p := fun p q hp hq => by
    have hp' : i.val ≤ p.val := hp
    by_cases hj : q ≤ j
    · have hj' : q.val ≤ j.val := hj
      obtain rfl : p = i := Fin.ext (by omega)
      obtain rfl : q = j := Fin.ext (by omega)
      exact (early q le_rfl).trans hst.symm
    · exact (if_neg hj).trans (congrArg t (Fin.ext (by simp; omega)))
  refine ⟨h, (glue_consecutive_iff S).1 hS h fun b => ?_, early, late⟩
  by_cases hb : b.val + 1 ≤ j.val
  · exact ⟨s, hs, (early _ (Fin.le_def.2 (by simp; omega))).symm, (early _ (Fin.le_def.2 (by simpa using hb))).symm⟩
  · obtain ⟨r, hr, h0, h1⟩ := hstep ⟨b.val - d, by omega⟩ b (by simp; omega) (by simp; omega) t ht
    exact ⟨r, hr, h0.trans (late _ _ (Fin.le_def.2 (by simp; omega)) (by simp; omega)).symm,
      h1.trans (late _ _ (Fin.le_def.2 (by simp; omega)) (by simp; omega)).symm⟩

theorem return_without_repeat :
    Glue (V := fun _ => Bool) Set.univ (fun t : Fin 3 => {t.castSucc, t.succ}) ∧
      ∃ s : Fin 4 → Bool, s 0 = s 2 ∧ s 1 ≠ s 3 :=
  ⟨(glue_consecutive_iff _).2 fun _ _ => trivial, ![false, true, false, false], rfl, by decide⟩

end Cascade.Form.Glue.Windows.RecombinationSteps
