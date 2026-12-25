import CascadeMemory.Dynamics.Breaking.Damage
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Set.Finite.List

/-!
# What a history of demands tells about something that breaks

A sequence of demands `ds 1, ds 2, …` on parts that break (`Breaking`) gives a growing sequence of losses
(`Breaking.history`).

**Which sequences of losses are possible** (`realizable_iff`).  A growing sequence `F` is that of some `Breaking`
exactly when a demand no greater than one already met breaks nothing as long as nothing was lost since (`NoRelapse`).  Of
those with this sequence, `lo` takes the least damage from every demand in every state (`lo_damage_le`) and `hi` the most
(`damage_le_hi`).  What `e` alone would do to the intact thing is bounded by the sequence in two ways: demands not above
`e` at the start have broken only what `e` would (`run_forced`), and what survived a demand not below `e` survives `e`
(`survival_caps`).  Losses can occur only at the epochs, the steps whose demand is not covered by that of the last epoch
(`history_epoch`).

**What findings tell.**  Let `W` be a set of courses `A 0 ⊇ A 1 ⊇ …`, the things there at each time, and let findings say
of some things whether they were there at some times.  What is lost is lost under the demands by some `Breaking` that
nobody has described (`Under`).  Suppose that `W` has room: besides any finite number of things there can be others that
show a loss at every epoch (`Room`).  Then the demands matter only through their epochs.

* Findings fit under the demands exactly when, moved to the epochs of their times, they fit a course in `W`
  (`fits_under_iff`).
* They settle that a thing is there at first and would survive `e` alone exactly when they settle that it is there after
  some demand not below `e` (`survives_iff`).  Findings made before the first demand never do, if everything might be lost
  at once (`nothing_untested`).
* They settle the opposite exactly when they settle that it is absent by some time up to which no demand exceeds `e`, if
  courses can stop changing (`not_survives_iff`); where the demands do at some time exceed `e`, no such condition is
  needed (`not_survives_iff_of_stop`).  So if the first demand is not below `e`, findings never settle that `e` would
  break something that was there.

All shrinking courses of an infinite set of unrelated things have room (`antitone_room`).  With one thing only there is no
room, and findings can fit a course at their epochs and no `Breaking` (`no_room`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Breaking.Histories

/-! ## 1. Which sequences of losses are possible -/

variable {Dm P : Type*} [Preorder Dm]

/-- The demands of steps `1 … n`. -/
def past (ds : ℕ → Dm) (n : ℕ) : List Dm := (List.range n).map fun i => ds (i + 1)

theorem history_past (T : Breaking Dm P) (ds : ℕ → Dm) (n : ℕ) :
    T.history ∅ (past ds (n + 1)) = T.damage (ds (n + 1)) (T.history ∅ (past ds n)) := by
  simp [past, Breaking.history, List.range_succ, List.foldl_append]

/-- `T` goes through the broken sets `F 0, F 1, …` under the demands `ds 1, ds 2, …`. -/
def Realizes (T : Breaking Dm P) (ds : ℕ → Dm) (F : ℕ → Set P) : Prop := ∀ n, T.damage (ds (n + 1)) (F n) = F (n + 1)

theorem realizes_iff_history {T : Breaking Dm P} {ds : ℕ → Dm} {F : ℕ → Set P} (h0 : F 0 = ∅) :
    Realizes T ds F ↔ ∀ n, T.history ∅ (past ds n) = F n := by
  constructor
  · intro h n
    induction n with
    | zero => exact h0.symm
    | succ n ih => rw [history_past, ih, h]
  · intro h n
    rw [← h n, ← h (n + 1), history_past]

/-- A demand no greater than one already withstood in the present condition breaks nothing. -/
def NoRelapse (ds : ℕ → Dm) (F : ℕ → Set P) : Prop :=
  ∀ k j, 0 < k → k ≤ j → ds (j + 1) ≤ ds k → F j = F k → F (j + 1) = F k

/-- Breaks only what the observed history forces. -/
def lo (ds : ℕ → Dm) (F : ℕ → Set P) : Breaking Dm P where
  breaks d G := {p | ∃ k, ds (k + 1) ≤ d ∧ F k ⊆ G ∧ p ∈ F (k + 1)}
  mono_demand _ _ h _ _ := fun ⟨k, a, b, c⟩ => ⟨k, a.trans h, b, c⟩
  mono_loss _ _ _ h _ := fun ⟨k, a, b, c⟩ => Or.inr ⟨k, a, b.trans h, c⟩

/-- Breaks everything the observed history does not protect. -/
def hi (ds : ℕ → Dm) (F : ℕ → Set P) : Breaking Dm P where
  breaks d G := {p | ∀ k, d ≤ ds (k + 1) → G ⊆ F (k + 1) → p ∈ F (k + 1)}
  mono_demand _ _ h _ _ hp k a b := hp k (h.trans a) b
  mono_loss _ _ _ h _ hp := Or.inr fun k a b => hp k a (h.trans b)

variable {ds : ℕ → Dm} {F : ℕ → Set P}

theorem realizes_lo (mono : Monotone F) (h : NoRelapse ds F) : Realizes (lo ds F) ds F := by
  intro n
  have st : (lo ds F).Stable (ds (n + 1)) (F (n + 1)) := by
    rintro p ⟨k, a, b, c⟩
    rcases le_or_gt k n with hk | hk
    · exact mono (Nat.succ_le_succ hk) c
    · rw [h (n + 1) k (Nat.succ_pos _) hk a (b.antisymm (mono hk))] at c; exact c
  refine ((lo ds F).damage_subset (mono n.le_succ) st).antisymm fun p hp => ?_
  exact (lo ds F).stable_damage _ _ ⟨n, le_rfl, (lo ds F).subset_damage _ _, hp⟩

theorem realizes_hi (mono : Monotone F) (h : NoRelapse ds F) : Realizes (hi ds F) ds F := by
  intro n
  have st : (hi ds F).Stable (ds (n + 1)) (F (n + 1)) := fun p hp => hp n le_rfl subset_rfl
  refine ((hi ds F).damage_subset (mono n.le_succ) st).antisymm fun p hp => ?_
  refine (hi ds F).stable_damage _ _ fun k a b => ?_
  have hn : F n ⊆ F (k + 1) := ((hi ds F).subset_damage (ds (n + 1)) (F n)).trans b
  rcases le_or_gt n k with hk | hk
  · exact mono (Nat.succ_le_succ hk) hp
  · rwa [h (k + 1) n (Nat.succ_pos _) hk a (hn.antisymm (mono hk))] at hp

theorem lo_damage_le {T : Breaking Dm P} (hT : Realizes T ds F) (e : Dm) (G : Set P) :
    (lo ds F).damage e G ⊆ T.damage e G := by
  refine (lo ds F).damage_subset (T.subset_damage _ _) ?_
  rintro p ⟨k, a, b, c⟩
  rw [← hT k] at c
  exact T.damage_subset b (Breaking.Stable.of_le T a (T.stable_damage e G)) c

theorem damage_le_hi {T : Breaking Dm P} (hT : Realizes T ds F) (e : Dm) (G : Set P) :
    T.damage e G ⊆ (hi ds F).damage e G := by
  refine T.damage_subset ((hi ds F).subset_damage _ _) fun p hp => (hi ds F).stable_damage e G fun k a b => ?_
  have st : T.Stable (ds (k + 1)) (F (k + 1)) := hT k ▸ T.stable_damage _ _
  exact (T.mono_loss e b hp).elim id fun h => Breaking.Stable.of_le T a st h

theorem noRelapse_of_realizes {T : Breaking Dm P} (hT : Realizes T ds F) : NoRelapse ds F := by
  intro k j hk _ hd e
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have st : T.Stable (ds (k + 1)) (F (k + 1)) := hT k ▸ T.stable_damage _ _
  rw [← hT j, e]; exact T.damage_eq_self (Breaking.Stable.of_le T hd st)

theorem realizable_iff (mono : Monotone F) : (∃ T : Breaking Dm P, Realizes T ds F) ↔ NoRelapse ds F :=
  ⟨fun ⟨_, h⟩ => noRelapse_of_realizes h, fun h => ⟨lo ds F, realizes_lo mono h⟩⟩

theorem run_forced {T : Breaking Dm P} (hT : Realizes T ds F) (h0 : F 0 = ∅) {e : Dm} {j : ℕ}
    (h : ∀ i, 0 < i → i ≤ j → ds i ≤ e) : F j ⊆ T.damage e ∅ := by
  rw [← (realizes_iff_history h0).1 hT j]
  refine T.history_subset_damage (fun d hd => ?_) ∅
  simp only [past, List.mem_map, List.mem_range] at hd
  obtain ⟨i, hi, rfl⟩ := hd; exact h _ (Nat.succ_pos _) hi

theorem survival_caps {T : Breaking Dm P} (hT : Realizes T ds F) {e : Dm} {j : ℕ} (hj : 0 < j) (h : e ≤ ds j) :
    T.damage e ∅ ⊆ F j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.succ_eq_add_one, ← hT k]
  exact (T.damage_mono_demand h ∅).trans ((T.damage _).monotone (Set.empty_subset _))

theorem hi_damage (mono : Monotone F) (h : NoRelapse ds F) (e : Dm) :
    (hi ds F).damage e ∅ = {p | ∀ k, e ≤ ds (k + 1) → p ∈ F (k + 1)} := by
  refine Set.Subset.antisymm (fun p hp k hk => survival_caps (realizes_hi mono h) (Nat.succ_pos k) hk hp) fun p hp => ?_
  exact (hi ds F).stable_damage e ∅ fun k a _ => hp k a

theorem lo_damage_subset {e : Dm} {G : Set P} (hG : ∀ k, ds (k + 1) ≤ e → F k ⊆ G → F (k + 1) ⊆ G) :
    (lo ds F).damage e ∅ ⊆ G :=
  (lo ds F).damage_subset (Set.empty_subset _) fun _ ⟨k, a, b, c⟩ => hG k a b c

open Classical in
/-- The last step at or before `n` whose demand was not covered by the last such step. -/
noncomputable def epoch (ds : ℕ → Dm) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if epoch ds n ≠ 0 ∧ ds (n + 1) ≤ ds (epoch ds n) then epoch ds n else n + 1

theorem epoch_idle {n : ℕ} (h : epoch ds n ≠ 0 ∧ ds (n + 1) ≤ ds (epoch ds n)) : epoch ds (n + 1) = epoch ds n := by
  rw [epoch]; exact ite_eq_left h

theorem epoch_live {n : ℕ} (h : ¬ (epoch ds n ≠ 0 ∧ ds (n + 1) ≤ ds (epoch ds n))) : epoch ds (n + 1) = n + 1 := by
  rw [epoch]; exact ite_eq_right h

theorem epoch_le (ds : ℕ → Dm) (n : ℕ) : epoch ds n ≤ n := by
  induction n with
  | zero => simp [epoch]
  | succ n ih =>
    by_cases h : epoch ds n ≠ 0 ∧ ds (n + 1) ≤ ds (epoch ds n)
    · rw [epoch_idle h]; omega
    · rw [epoch_live h]

theorem epoch_mono (ds : ℕ → Dm) : Monotone (epoch ds) := monotone_nat_of_le_succ fun n => by
  by_cases h : epoch ds n ≠ 0 ∧ ds (n + 1) ≤ ds (epoch ds n)
  · rw [epoch_idle h]
  · rw [epoch_live h]; exact (epoch_le ds n).trans n.le_succ

theorem epoch_pos {n : ℕ} (hn : 0 < n) : 0 < epoch ds n := by
  have h1 : epoch ds 1 = 1 := epoch_live fun h => h.1 rfl
  have := epoch_mono ds (show 1 ≤ n by omega)
  omega

theorem le_epoch_demand {n : ℕ} (hn : 0 < n) : ds n ≤ ds (epoch ds n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  by_cases h : epoch ds m ≠ 0 ∧ ds (m + 1) ≤ ds (epoch ds m)
  · rw [Nat.succ_eq_add_one, epoch_idle h]; exact h.2
  · rw [Nat.succ_eq_add_one, epoch_live h]

theorem epoch_epoch (ds : ℕ → Dm) (n : ℕ) : epoch ds (epoch ds n) = epoch ds n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : epoch ds n ≠ 0 ∧ ds (n + 1) ≤ ds (epoch ds n)
    · rw [epoch_idle h, ih]
    · rw [epoch_live h, epoch_live h]

theorem history_epoch (T : Breaking Dm P) (ds : ℕ → Dm) (n : ℕ) :
    T.history ∅ (past ds n) = T.history ∅ (past ds (epoch ds n)) := by
  induction n with
  | zero => simp [epoch]
  | succ n ih =>
    by_cases h : epoch ds n ≠ 0 ∧ ds (n + 1) ≤ ds (epoch ds n)
    · have st : T.Stable (ds (epoch ds n)) (T.history ∅ (past ds (epoch ds n))) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.1
        rw [hm, Nat.succ_eq_add_one, history_past]; exact T.stable_damage _ _
      rw [epoch_idle h, history_past, ih]
      exact T.damage_eq_self (Breaking.Stable.of_le T h.2 st)
    · rw [epoch_live h]

/-! ## 2. What findings tell -/

/-- The things in `P` that were there at the beginning and are not there at `n`. -/
def lostBy (A : ℕ → Set P) (n : ℕ) : Set P := A 0 \ A n

/-- `A` gives the findings, each saying of a time and a thing whether it is there. -/
def Fit (A : ℕ → Set P) (r : List (ℕ × P × Bool)) : Prop := ∀ e ∈ r, (e.2.1 ∈ A e.1 ↔ e.2.2 = true)

/-- The findings moved to the epochs of their times. -/
noncomputable def retime (ds : ℕ → Dm) (r : List (ℕ × P × Bool)) : List (ℕ × P × Bool) :=
  r.map fun e => (epoch ds e.1, e.2)

/-- `A` is a course in `W`, and what is lost by each time is what `T` loses under the demands up to it. -/
def Under (W : Set (ℕ → Set P)) (ds : ℕ → Dm) (A : ℕ → Set P) (T : Breaking Dm P) : Prop :=
  A ∈ W ∧ ∀ n, T.history ∅ (past ds n) = lostBy A n

/-- The findings settle, over `W`, whether `p` is there at `t`. -/
def Fixes (W : Set (ℕ → Set P)) (r : List (ℕ × P × Bool)) (t : ℕ) (p : P) (v : Bool) : Prop :=
  ∀ A ∈ W, Fit A r → (p ∈ A t ↔ v = true)

/-- In `W` things only get lost, and each course can be followed from epoch to epoch at finitely many things by one that
loses something, elsewhere, at every new epoch. -/
structure Room (W : Set (ℕ → Set P)) (ds : ℕ → Dm) : Prop where
  anti : ∀ A ∈ W, Antitone A
  room : ∀ A' ∈ W, ∀ S : Set P, S.Finite → ∃ A ∈ W, (∀ n, A n = A (epoch ds n)) ∧
    (∀ n, ∀ p ∈ S, (p ∈ A n ↔ p ∈ A' (epoch ds n))) ∧ ∀ j k, j ≤ k → A j ⊆ A k → epoch ds k = epoch ds j

variable {W : Set (ℕ → Set P)}

theorem lostBy_zero (A : ℕ → Set P) : lostBy A 0 = ∅ := Set.sdiff_self

theorem lostBy_mono {A : ℕ → Set P} (h : Antitone A) : Monotone (lostBy A) := fun _ _ hst =>
  Set.sdiff_subset_sdiff_right (h hst)

theorem subset_of_lostBy {A : ℕ → Set P} (h : Antitone A) {j k : ℕ} (hs : lostBy A k ⊆ lostBy A j) : A j ⊆ A k :=
  fun _ hp => by_contra fun hn => (hs ⟨h (Nat.zero_le j) hp, hn⟩).2 hp

theorem noRelapse_of_distinct {A : ℕ → Set P} (h : Antitone A) (idle : ∀ n, A n = A (epoch ds n))
    (dis : ∀ j k, j ≤ k → A j ⊆ A k → epoch ds k = epoch ds j) : NoRelapse ds (lostBy A) := fun k j hk hkj hd e => by
  have ej := dis k j hkj (subset_of_lostBy h e.subset)
  have : epoch ds (j + 1) = epoch ds j :=
    epoch_idle ⟨(epoch_pos (hk.trans_le hkj)).ne', ej ▸ hd.trans (le_epoch_demand hk)⟩
  have s : A (j + 1) = A j := by rw [idle (j + 1), this, ← idle]
  rw [← e, lostBy, lostBy, s]

theorem Under.realizes {A : ℕ → Set P} {T : Breaking Dm P} (u : Under W ds A T) : Realizes T ds (lostBy A) :=
  (realizes_iff_history (lostBy_zero A)).2 u.2

theorem Under.idle (h : Room W ds) {A : ℕ → Set P} {T : Breaking Dm P} (u : Under W ds A T) (n : ℕ) :
    A n = A (epoch ds n) := by
  have e : lostBy A n = lostBy A (epoch ds n) := by rw [← u.2, ← u.2, ← history_epoch]
  have a := h.anti A u.1
  exact (subset_of_lostBy a e.symm.subset).antisymm' (subset_of_lostBy a e.subset) |>.symm

theorem Under.retimed (h : Room W ds) {A : ℕ → Set P} {T : Breaking Dm P} (u : Under W ds A T)
    {r : List (ℕ × P × Bool)} (hm : Fit A r) : Fit A (retime ds r) := fun q hq => by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
  show _ ∈ A (epoch ds e.1) ↔ _
  rw [← u.idle h]; exact hm e he

theorem under_of {A : ℕ → Set P} (hA : A ∈ W) {T : Breaking Dm P} (hT : Realizes T ds (lostBy A)) : Under W ds A T :=
  ⟨hA, (realizes_iff_history (lostBy_zero A)).1 hT⟩

theorem Room.exists_course (h : Room W ds) (r : List (ℕ × P × Bool)) (p : P) {A' : ℕ → Set P} (hA : A' ∈ W)
    (hm : Fit A' (retime ds r)) : ∃ A ∈ W, Antitone A ∧ NoRelapse ds (lostBy A) ∧ Fit A r ∧
      (∀ n, p ∈ A n ↔ p ∈ A' (epoch ds n)) ∧ ∀ j k, j ≤ k → A j ⊆ A k → epoch ds k = epoch ds j := by
  obtain ⟨A, hAW, idle, low, dis⟩ := h.room A' hA {q | q ∈ p :: r.map fun e => e.2.1} (List.finite_toSet _)
  have a := h.anti _ hAW
  exact ⟨A, hAW, a, noRelapse_of_distinct a idle dis, fun e he =>
    (low _ _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun e : ℕ × P × Bool => e.2.1) he))).trans
      (hm _ (List.mem_map_of_mem (f := fun e : ℕ × P × Bool => (epoch ds e.1, e.2)) he)),
    fun n => low n p List.mem_cons_self, dis⟩

theorem fits_under_iff (h : Room W ds) (r : List (ℕ × P × Bool)) :
    (∃ A T, Under W ds A T ∧ Fit A r) ↔ ∃ A ∈ W, Fit A (retime ds r) := by
  constructor
  · rintro ⟨A, T, u, hm⟩; exact ⟨A, u.1, u.retimed h hm⟩
  · rintro ⟨A', hA, hm⟩
    rcases r with _ | ⟨x, r⟩
    · obtain ⟨A, hAW, idle, -, dis⟩ := h.room A' hA ∅ Set.finite_empty
      have a := h.anti _ hAW
      exact ⟨A, _, under_of hAW (realizes_lo (lostBy_mono a) (noRelapse_of_distinct a idle dis)), by simp [Fit]⟩
    obtain ⟨A, hAW, a, nr, fit, -⟩ := h.exists_course (x :: r) x.2.1 hA hm
    exact ⟨A, _, under_of hAW (realizes_lo (lostBy_mono a) nr), fit⟩

theorem not_fixes_iff (r : List (ℕ × P × Bool)) (t : ℕ) (p : P) (v : Bool) :
    ¬ Fixes W r t p v ↔ ∃ A ∈ W, Fit A r ∧ (p ∈ A t ↔ v = false) := by
  simp only [Fixes, not_forall, exists_prop]
  refine exists_congr fun A => and_congr_right fun _ => and_congr_right fun _ => ?_
  cases v <;> simp

theorem survives_iff (h : Room W ds) (r : List (ℕ × P × Bool)) (hacc : ∃ A T, Under W ds A T ∧ Fit A r) (e : Dm)
    (p : P) : (∀ A T, Under W ds A T → Fit A r → p ∈ A 0 ∧ p ∉ T.damage e ∅) ↔
      ∃ j, 0 < j ∧ e ≤ ds j ∧ Fixes W (retime ds r) (epoch ds j) p true := by
  constructor
  swap
  · rintro ⟨j, hj, hle, hs⟩ A T u hm
    have a : p ∈ A j := by rw [u.idle h]; exact (hs A u.1 (u.retimed h hm)).2 rfl
    exact ⟨h.anti A u.1 (Nat.zero_le j) a, fun m => (survival_caps u.realizes hj hle m).2 a⟩
  · intro all
    by_contra hn
    by_cases hex : ∃ j, 0 < j ∧ e ≤ ds j
    · classical
      obtain ⟨hj, hle⟩ := Nat.find_spec hex
      obtain ⟨A', hA, hm, hp⟩ := (not_fixes_iff _ _ _ _).1 fun s => hn ⟨_, hj, hle, s⟩
      obtain ⟨A, hAW, a, nr, fit, low, -⟩ := h.exists_course r p hA hm
      have af := all _ _ (under_of hAW (realizes_hi (lostBy_mono a) nr)) fit
      have absent : p ∉ A (Nat.find hex) := fun m => Bool.noConfusion (hp.1 ((low _).1 m))
      refine af.2 ?_
      rw [hi_damage (lostBy_mono a) nr]
      exact fun k hk => lostBy_mono a (Nat.find_min' hex ⟨Nat.succ_pos k, hk⟩) ⟨af.1, absent⟩
    · obtain ⟨A', hA, hm⟩ := (fits_under_iff h r).1 hacc
      obtain ⟨A, hAW, a, nr, fit, -⟩ := h.exists_course r p hA hm
      have af := all _ _ (under_of hAW (realizes_hi (lostBy_mono a) nr)) fit
      refine af.2 ?_
      rw [hi_damage (lostBy_mono a) nr]
      exact fun k hk => absurd ⟨k + 1, Nat.succ_pos k, hk⟩ hex

theorem not_survives_of_fixes (h : Room W ds) {r : List (ℕ × P × Bool)} {e : Dm} {p : P} {j : ℕ}
    (run : ∀ i, 0 < i → i ≤ j → ds i ≤ e) (hs : Fixes W (retime ds r) (epoch ds j) p false) {A : ℕ → Set P}
    {T : Breaking Dm P} (u : Under W ds A T) (hm : Fit A r) : ¬ (p ∈ A 0 ∧ p ∉ T.damage e ∅) := fun af => by
  have absent : p ∉ A j := by
    rw [u.idle h]; exact fun a => Bool.false_ne_true ((hs A u.1 (u.retimed h hm)).1 a)
  exact af.2 (run_forced u.realizes (lostBy_zero A) run ⟨af.1, absent⟩)

theorem not_survives_iff_of_stop (h : Room W ds) (r : List (ℕ × P × Bool)) (e : Dm) (p : P) (j₀ : ℕ)
    (run : ∀ i, 0 < i → i ≤ j₀ → ds i ≤ e) (stop : ¬ ds (j₀ + 1) ≤ e) :
    (∀ A T, Under W ds A T → Fit A r → ¬ (p ∈ A 0 ∧ p ∉ T.damage e ∅)) ↔
      Fixes W (retime ds r) (epoch ds j₀) p false := by
  refine ⟨fun all => by_contra fun ns => ?_, fun hs A T u hm => not_survives_of_fixes h run hs u hm⟩
  obtain ⟨A', hA, hm, hp⟩ := (not_fixes_iff _ _ _ _).1 ns
  obtain ⟨A, hAW, a, nr, fit, low, dis⟩ := h.exists_course r p hA hm
  have present : p ∈ A j₀ := (low _).2 (hp.2 rfl)
  refine all _ _ (under_of hAW (realizes_lo (lostBy_mono a) nr)) fit ⟨a (Nat.zero_le _) present, fun m => ?_⟩
  refine (lo_damage_subset (G := lostBy A j₀) (fun k hk hsub => ?_) m).2 present
  rcases lt_trichotomy k j₀ with h | h | h
  · exact lostBy_mono a h
  · exact absurd (h ▸ hk) stop
  · have eq := dis j₀ k h.le (subset_of_lostBy a hsub)
    have live : epoch ds (j₀ + 1) = j₀ + 1 := epoch_live fun x =>
      stop (x.2.trans (run _ (Nat.pos_of_ne_zero x.1) (epoch_le ds j₀)))
    have := epoch_mono ds (show j₀ + 1 ≤ k from h)
    have := epoch_le ds j₀
    omega

theorem not_survives_iff (h : Room W ds) (stay : ∀ A ∈ W, ∀ N, (fun t => A (min t N)) ∈ W)
    (r : List (ℕ × P × Bool)) (e : Dm) (p : P) :
    (∀ A T, Under W ds A T → Fit A r → ¬ (p ∈ A 0 ∧ p ∉ T.damage e ∅)) ↔
      ∃ j, (∀ i, 0 < i → i ≤ j → ds i ≤ e) ∧ Fixes W (retime ds r) (epoch ds j) p false := by
  refine ⟨fun all => ?_, fun ⟨j, run, hs⟩ A T u hm => not_survives_of_fixes h run hs u hm⟩
  classical
  by_cases ends : ∃ j, ¬ ds (j + 1) ≤ e
  · have run : ∀ i, 0 < i → i ≤ Nat.find ends → ds i ≤ e := fun i hi hle => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      exact not_not.1 (Nat.find_min ends (show m < Nat.find ends by omega))
    exact ⟨_, run, (not_survives_iff_of_stop h r e p _ run (Nat.find_spec ends)).1 all⟩
  set N := (r.map fun x => x.1).sum with hN
  refine ⟨N, fun i hi _ => ?_, by_contra fun ns => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact by_contra fun c => ends ⟨m, c⟩
  obtain ⟨A', hA, hm, hp⟩ := (not_fixes_iff _ _ _ _).1 ns
  have fit' : Fit (fun t => A' (min t (epoch ds N))) (retime ds r) := fun q hq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    have le : x.1 ≤ N := hN ▸ List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : ℕ × P × Bool => x.1) hx)
    show x.2.1 ∈ A' (min (epoch ds x.1) (epoch ds N)) ↔ _
    rw [min_eq_left (epoch_mono ds le)]
    exact hm _ hq
  obtain ⟨A, hAW, a, nr, fit, low, -⟩ := h.exists_course r p (stay A' hA _) fit'
  have present : ∀ n, p ∈ A n := fun n => (low n).2 (h.anti _ hA (min_le_right _ _) (hp.2 rfl))
  refine all _ _ (under_of hAW (realizes_lo (lostBy_mono a) nr)) fit ⟨present 0, fun mem => ?_⟩
  have sub := lo_damage_subset (ds := ds) (F := lostBy A) (e := e) (G := {q | ∃ n, q ∈ lostBy A n})
    (fun k _ _ q hq => ⟨k + 1, hq⟩)
  obtain ⟨n, hn⟩ := sub mem
  exact hn.2 (present n)

theorem nothing_untested (h : Room W ds) (ruin : ∀ A ∈ W, (fun t => if t = 0 then A 0 else ∅) ∈ W)
    (r : List (ℕ × P × Bool)) (before : ∀ x ∈ r, x.1 = 0) (hacc : ∃ A T, Under W ds A T ∧ Fit A r) (e : Dm) (p : P) :
    ¬ ∀ A T, Under W ds A T → Fit A r → p ∈ A 0 ∧ p ∉ T.damage e ∅ := by
  rw [survives_iff h r hacc]
  rintro ⟨j, hj, -, hs⟩
  obtain ⟨A, hA, hm⟩ := (fits_under_iff h r).1 hacc
  have := (hs _ (ruin A hA) fun q hq => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    have z : epoch ds x.1 = 0 := by rw [before x hx, epoch]
    have := hm _ hq
    simp only [z, ite_true] at this ⊢; exact this).2 rfl
  simp [(epoch_pos (ds := ds) hj).ne'] at this

theorem retime_rising (h : ∀ n, 0 < n → ¬ ds (n + 1) ≤ ds n) (r : List (ℕ × P × Bool)) : retime ds r = r := by
  have id' : ∀ n, epoch ds n = n := fun n => by
    induction n with
    | zero => simp [epoch]
    | succ n ih =>
      refine epoch_live fun a => ?_
      rw [ih] at a; exact h n (Nat.pos_of_ne_zero a.1) a.2
  simp [retime, id']

/-! ## 3. Unrelated things -/

theorem antitone_room {P : Type*} [Infinite P] (ds : ℕ → Dm) : Room {A : ℕ → Set P | Antitone A} ds := by
  classical
  refine ⟨fun _ h => h, fun A' hA S hS => ?_⟩
  have inf : Infinite (Sᶜ : Set P) := hS.infinite_compl.to_subtype
  let g : ℕ ↪ P := (Infinite.natEmbedding (Sᶜ : Set P)).trans (Function.Embedding.subtype _)
  have gS : ∀ m, g m ∉ S := fun m => (Infinite.natEmbedding (Sᶜ : Set P) m).2
  let A : ℕ → Set P := fun n => {p | (p ∈ S ∧ p ∈ A' (epoch ds n)) ∨ ∃ m, p = g m ∧ epoch ds n < m + 1}
  have fresh : ∀ n m, g m ∈ A n ↔ epoch ds n < m + 1 := fun n m =>
    ⟨fun h => h.elim (fun h => absurd h.1 (gS m)) fun ⟨m', e, h⟩ => g.injective e ▸ h, fun h => .inr ⟨m, rfl, h⟩⟩
  have twice : ∀ n, epoch ds (epoch ds n) = epoch ds n := epoch_epoch ds
  refine ⟨A, fun s t hst p hp => ?_, fun n => by simp only [A, twice], fun n p hp => ?_, fun j k hjk hsub => ?_⟩
  · have le := epoch_mono ds hst
    exact hp.imp (And.imp id fun h => hA le h) fun ⟨m, e, h⟩ => ⟨m, e, by omega⟩
  · exact ⟨fun h => h.elim And.right fun ⟨m, e, _⟩ => absurd (e ▸ hp) (gS m), fun h => .inl ⟨hp, h⟩⟩
  · have := (fresh k _).1 (hsub ((fresh j (epoch ds j)).2 (by omega)))
    have := epoch_mono ds hjk
    omega

theorem no_room : ∃ (ds : ℕ → ℕ × ℕ) (r : List (ℕ × Unit × Bool)),
    (∃ A ∈ {A : ℕ → Set Unit | Antitone A}, Fit A (retime ds r)) ∧
      ¬ ∃ A T, Under {A : ℕ → Set Unit | Antitone A} ds A T ∧ Fit A r := by
  classical
  let ds : ℕ → ℕ × ℕ := fun n => if n = 2 then (0, 1) else (1, 0)
  have e1 : epoch ds 1 = 1 := epoch_live fun h => h.1 rfl
  have e2 : epoch ds 2 = 2 := epoch_live fun h => by rw [e1] at h; exact absurd h.2 (by simp [ds])
  have e3 : epoch ds 3 = 3 := epoch_live fun h => by rw [e2] at h; exact absurd h.2 (by simp [ds])
  refine ⟨ds, [(2, (), true), (3, (), false)], ⟨fun n => {_p | n < 3}, fun s t hst p hp => lt_of_le_of_lt hst hp, ?_⟩, ?_⟩
  · simp [Fit, retime, e2, e3]
  · rintro ⟨A, T, ⟨anti, hh⟩, hm⟩
    have h2 : () ∈ A 2 := (hm (2, (), true) (by simp)).2 rfl
    have h3 : () ∉ A 3 := fun h => Bool.false_ne_true ((hm (3, (), false) (by simp)).1 h)
    have nr := noRelapse_of_realizes ((realizes_iff_history (lostBy_zero A)).2 hh)
    have none : ∀ n ≤ 2, lostBy A n = ∅ := fun n hn => by
      ext ⟨⟩; exact ⟨fun h => h.2 (anti hn h2), False.elim⟩
    have := nr 1 2 one_pos (by omega) (by simp [ds]) ((none 2 le_rfl).trans (none 1 (by omega)).symm)
    rw [none 1 (by omega)] at this
    exact Set.notMem_empty () (this ▸ (⟨anti (Nat.zero_le 2) h2, h3⟩ : () ∈ lostBy A 3))

end Cascade.Dynamics.Breaking.Histories
