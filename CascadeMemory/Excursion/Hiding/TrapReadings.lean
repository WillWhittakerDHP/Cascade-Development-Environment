import CascadeMemory.Excursion.Hiding.Counterexamples
import Mathlib.Data.ENat.Basic

/-!
# Which trap depths a list of readings distinguishes

A trap of unknown depth loses water step by step and is read as dry or wet at the dates of `N`.  With unit loss and
exact readings the horizon `h` leaves `h + 2` classes of depths (`horizon_classes`), so no number of steps suffices to
distinguish all depths.  When each step may lose any amount from `l` to `u`, two depths `d ≤ e` never give the same
exact readings exactly when at some date of `N` depth `d` is certainly dry and depth `e` certainly wet
(`always_distinguished_iff`).

When the loss depends on the depth in any way that keeps a dry trap dry, an exact record, with `W` the set of dates
that read dry, is a cut of `N` at the first dry date, which may be infinite (`exact_reading_iff`), and the possible
first dry dates follow the law step by step (`firstDry_zero`, `firstDry_succ`).  So two depths can share a record
exactly when they have possible first dry dates that no date of `N` separates (`share_reading_iff`).  The criterion by
a single date is for the uniform range from `l` to `u`: in general two depths may share no record although at no date
is one certainly dry and the other certainly wet (`no_single_date`).

One-sided errors (`same_readings_iff_of_one_sided`): let the law keep a dry trap dry and let every depth go on.  If a
wet trap may read dry, two depths have the same possible readings at finitely many dates exactly when at each date
either both or neither can still be wet; there `W` is the set of dates that read wet and `P` is `· ≠ 0`.  If a dry
trap may read wet, exactly when at each date either both or neither can already be dry; there `W` is the set of dates
that read dry and `P` is `· = 0`.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.TrapReadings

open Interfaces.Examples.EvaporatingTrap Withdrawal.Ledgers.EntryLedger Counterexamples.TrapTime

theorem horizon_classes (h : ℕ) :
    (∀ d e, (∀ w : List Unit, w.length ≤ h → passes (runOps evaporate d w) = passes (runOps evaporate e w)) ↔
        min d (h + 1) = min e (h + 1)) ∧
      (Set.range fun d (w : {w : List Unit // w.length ≤ h}) => passes (runOps evaporate d w.1)).ncard = h + 2 := by
  have key : ∀ d e, (∀ w : List Unit, w.length ≤ h →
      passes (runOps evaporate d w) = passes (runOps evaporate e w)) ↔ min d (h + 1) = min e (h + 1) := by
    refine fun d e => ⟨fun H => ?_, fun H w hw => ?_⟩
    · have agree n (hn : n ≤ h) := H (List.replicate n ()) (by simpa using hn)
      simp only [run_evap, passes, decide_eq_decide] at agree
      have := agree h le_rfl
      by_cases hd : d ≤ h
      · have := agree d hd
        by_cases he : e ≤ h
        · have := agree e he
          omega
        · omega
      · omega
    · rw [List.eq_replicate_of_mem (a := ()) (l := w) fun _ _ => rfl]
      simp only [run_evap, passes, decide_eq_decide]
      omega
  refine ⟨key, ?_⟩
  have hr : (Set.range fun d (w : {w : List Unit // w.length ≤ h}) => passes (runOps evaporate d w.1)) =
      (fun d (w : {w : List Unit // w.length ≤ h}) => passes (runOps evaporate d w.1)) '' Set.Iic (h + 1) :=
    subset_antisymm (Set.range_subset_iff.2 fun d => ⟨min d (h + 1), Set.mem_Iic.2 (min_le_right ..), funext fun w =>
      (key _ _).2 (by omega) w.1 w.2⟩) (Set.image_subset_range ..)
  rw [hr, Set.InjOn.ncard_image, Set.ncard_eq_toFinset_card']
  · simp
  · intro d hd e he hde
    have := (key d e).1 fun w hw => congrFun hde ⟨w, hw⟩
    simp only [Set.mem_Iic] at hd he
    omega

/-- The depths at the successive dates, starting from `d`, when `R` says which depth may follow which. -/
def Course (R : ℕ → ℕ → Prop) (d : ℕ) (c : ℕ → ℕ) : Prop := c 0 = d ∧ ∀ n, R (c n) (c (n + 1))

/-- One step loses some amount from `l` to `u`, as far as there is water. -/
def Loses (l u d d' : ℕ) : Prop := ∃ a, l ≤ a ∧ a ≤ u ∧ d' = d - a

theorem Course.dry {R : ℕ → ℕ → Prop} (h0 : ∀ m, R 0 m → m = 0) {d : ℕ} {c : ℕ → ℕ} (hc : Course R d c)
    {m n : ℕ} (hm : c m = 0) (hmn : m ≤ n) : c n = 0 := by
  induction n, hmn using Nat.le_induction with
  | base => exact hm
  | succ n _ ih => exact h0 _ (ih ▸ hc.2 n)

theorem Course.bounds {l u d : ℕ} {c : ℕ → ℕ} (hc : Course (Loses l u) d c) (n : ℕ) :
    d ≤ c n + n * u ∧ c n ≤ d - n * l := by
  induction n with
  | zero => simp [hc.1]
  | succ n ih =>
    obtain ⟨a, h1, h2, h3⟩ := hc.2 n
    rw [h3, Nat.succ_mul, Nat.succ_mul]
    omega

theorem course_const {l u a : ℕ} (h1 : l ≤ a) (h2 : a ≤ u) (d : ℕ) : Course (Loses l u) d fun n => d - n * a :=
  ⟨by simp, fun n => ⟨a, h1, h2, by simp only [Nat.succ_mul]; omega⟩⟩

theorem first_dry_iff {l u : ℕ} (hlu : l ≤ u) (d t : ℕ) :
    (∃ c, Course (Loses l u) d c ∧ ∀ n, c n = 0 ↔ t ≤ n) ↔ d ≤ t * u ∧ ∀ m < t, m * l < d := by
  constructor
  · rintro ⟨c, hc, h⟩
    have := hc.bounds t
    rw [(h t).2 le_rfl] at this
    refine ⟨by omega, fun m hm => ?_⟩
    have := hc.bounds m
    have := mt (h m).1 (by omega)
    omega
  · rintro ⟨h1, h2⟩
    induction t generalizing d with
    | zero => exact ⟨_, course_const le_rfl hlu d, by simp_all⟩
    | succ t ih =>
      have h0 := h2 0 (by omega)
      have ht := h2 t (by omega)
      rw [Nat.succ_mul] at h1
      have hlu' := Nat.mul_le_mul_left t hlu
      obtain ⟨a, ha1, ha2, ha3, ha4⟩ : ∃ a, l ≤ a ∧ a ≤ u ∧ d - a ≤ t * u ∧ ∀ m < t, m * l < d - a := by
        refine ⟨max l (d - t * u), le_max_left .., by omega, by omega, fun m hm => ?_⟩
        have h3 := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hm)
        rw [Nat.succ_mul] at h3
        have h4 : d - t * u = 0 ∨ m * l < t * u := by
          rcases Nat.eq_zero_or_pos u with rfl | hu
          · omega
          · exact .inr ((Nat.mul_le_mul_left m hlu).trans_lt (Nat.mul_lt_mul_of_pos_right hm hu))
        omega
      obtain ⟨c, ⟨hc0, hc⟩, h⟩ := ih (d - a) ha3 ha4
      refine ⟨fun n => n.casesOn d c, ⟨rfl, fun n => ?_⟩, fun n => ?_⟩
      · cases n with
        | zero => exact ⟨a, ha1, ha2, hc0⟩
        | succ n => exact hc n
      · cases n with
        | zero => simp; omega
        | succ n => simp [h]

theorem always_distinguished_iff {l u : ℕ} (hlu : l ≤ u) {d e : ℕ} (hde : d ≤ e) (N : Set ℕ) :
    (¬ ∃ c c', Course (Loses l u) d c ∧ Course (Loses l u) e c' ∧ ∀ n ∈ N, c n = 0 ↔ c' n = 0) ↔
      ∃ n ∈ N, d ≤ n * l ∧ n * u < e := by
  constructor
  · intro h
    by_contra hN
    push Not at hN
    by_cases hx : ∃ n, n * l < d ∧ e ≤ n * u
    · obtain ⟨n, h1, h2⟩ := hx
      classical
      have hex : ∃ n, e ≤ n * u := ⟨n, h2⟩
      have ht : ∀ m < Nat.find hex, m * l < d := fun m hm =>
        (Nat.mul_le_mul_right l (hm.le.trans (Nat.find_min' hex h2))).trans_lt h1
      obtain ⟨c, hc, h3⟩ := (first_dry_iff hlu d _).2 ⟨hde.trans (Nat.find_spec hex), ht⟩
      obtain ⟨c', hc', h4⟩ := (first_dry_iff hlu e _).2 ⟨Nat.find_spec hex, fun m hm => (ht m hm).trans_le hde⟩
      exact h ⟨c, c', hc, hc', fun n _ => (h3 n).trans (h4 n).symm⟩
    · push Not at hx
      refine h ⟨_, _, course_const le_rfl hlu d, course_const hlu le_rfl e, fun n hn => ?_⟩
      have := hN n hn
      have := hx n
      simp only [Nat.sub_eq_zero_iff_le]
      constructor
      · assumption
      · intro h5; by_contra h6; omega
  · rintro ⟨n, hn, h1, h2⟩ ⟨c, c', hc, hc', h⟩
    have := hc.bounds n
    have := hc'.bounds n
    have := (h n hn).1 (by omega)
    omega

/-- Some course from `d` is dry exactly from the date `t` on, or never if `t` is infinite. -/
def FirstDry (R : ℕ → ℕ → Prop) (d : ℕ) (t : ℕ∞) : Prop := ∃ c, Course R d c ∧ ∀ n : ℕ, c n = 0 ↔ t ≤ n

theorem Course.exists_firstDry {R : ℕ → ℕ → Prop} (h0 : ∀ m, R 0 m → m = 0) {d : ℕ} {c : ℕ → ℕ} (hc : Course R d c) :
    ∃ t : ℕ∞, ∀ n : ℕ, c n = 0 ↔ t ≤ n := by
  classical
  by_cases h : ∃ n, c n = 0
  · exact ⟨(Nat.find h : ℕ), fun n => ⟨fun hn => Nat.cast_le.2 (Nat.find_min' h hn),
      fun hn => hc.dry h0 (Nat.find_spec h) (Nat.cast_le.1 hn)⟩⟩
  · exact ⟨⊤, fun n => ⟨fun hn => (h ⟨n, hn⟩).elim, fun hn => (ENat.coe_ne_top n (top_le_iff.1 hn)).elim⟩⟩

theorem firstDry_zero {R : ℕ → ℕ → Prop} (d : ℕ) : FirstDry R d 0 ↔ d = 0 ∧ R 0 0 := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 : ∀ n, c n = 0 := fun n => (h n).2 (by simp)
    exact ⟨hc.1 ▸ h1 0, by simpa only [h1] using hc.2 0⟩
  · rintro ⟨rfl, h⟩
    exact ⟨fun _ => 0, ⟨rfl, fun _ => h⟩, by simp⟩

theorem firstDry_succ {R : ℕ → ℕ → Prop} (d : ℕ) (t : ℕ∞) :
    FirstDry R d (t + 1) ↔ d ≠ 0 ∧ ∃ d', R d d' ∧ FirstDry R d' t := by
  have hs : ∀ n : ℕ, t + 1 ≤ ((n + 1 : ℕ) : ℕ∞) ↔ t ≤ n := fun n => by
    rw [Nat.cast_add, Nat.cast_one]; exact WithTop.add_le_add_iff_right ENat.one_ne_top
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨fun hd => ?_, c 1, hc.1 ▸ hc.2 0, fun n => c (n + 1), ⟨rfl, fun n => hc.2 _⟩, fun n =>
      (h (n + 1)).trans (hs n)⟩
    simpa using (h 0).1 (hc.1.trans hd)
  · rintro ⟨hd, d', hR, c, hc, h⟩
    refine ⟨fun n => n.casesOn d c, ⟨rfl, fun n => ?_⟩, fun n => ?_⟩
    · cases n with
      | zero => change R d (c 0); rw [hc.1]; exact hR
      | succ n => exact hc.2 n
    · cases n with
      | zero => simpa using hd
      | succ n => exact (h n).trans (hs n).symm

theorem exact_reading_iff {R : ℕ → ℕ → Prop} (h0 : ∀ m, R 0 m → m = 0) (d : ℕ) (N W : Set ℕ) :
    (∃ c, Course R d c ∧ ∀ n ∈ N, n ∈ W ↔ c n = 0) ↔ ∃ t, FirstDry R d t ∧ ∀ n ∈ N, n ∈ W ↔ t ≤ (n : ℕ∞) := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨t, ht⟩ := hc.exists_firstDry h0
    exact ⟨t, ⟨c, hc, ht⟩, fun n hn => (h n hn).trans (ht n)⟩
  · rintro ⟨t, ⟨c, hc, ht⟩, h⟩
    exact ⟨c, hc, fun n hn => (h n hn).trans (ht n).symm⟩

theorem share_reading_iff {R : ℕ → ℕ → Prop} (h0 : ∀ m, R 0 m → m = 0) (d e : ℕ) (N : Set ℕ) :
    (∃ c c', Course R d c ∧ Course R e c' ∧ ∀ n ∈ N, c n = 0 ↔ c' n = 0) ↔
      ∃ t t', FirstDry R d t ∧ FirstDry R e t' ∧ ∀ n ∈ N, t ≤ (n : ℕ∞) ↔ t' ≤ (n : ℕ∞) := by
  constructor
  · rintro ⟨c, c', hc, hc', h⟩
    obtain ⟨t, ht⟩ := hc.exists_firstDry h0
    obtain ⟨t', ht'⟩ := hc'.exists_firstDry h0
    exact ⟨t, t', ⟨c, hc, ht⟩, ⟨c', hc', ht'⟩, fun n hn => (ht n).symm.trans ((h n hn).trans (ht' n))⟩
  · rintro ⟨t, t', ⟨c, hc, ht⟩, ⟨c', hc', ht'⟩, h⟩
    exact ⟨c, c', hc, hc', fun n hn => (ht n).trans ((h n hn).trans (ht' n).symm)⟩

theorem no_single_date : ∃ R : ℕ → ℕ → Prop, (∀ a b, R a b → b ≤ a) ∧ (∀ d, ∃ c, Course R d c) ∧
    (¬ ∃ c c', Course R 3 c ∧ Course R 4 c' ∧ ∀ n ∈ ({1, 2} : Set ℕ), c n = 0 ↔ c' n = 0) ∧
    ∀ n, ¬ ((∀ c, Course R 3 c → c n = 0) ∧ ∀ c, Course R 4 c → c n ≠ 0) ∧
      ¬ ((∀ c, Course R 3 c → c n ≠ 0) ∧ ∀ c, Course R 4 c → c n = 0) := by
  let R : ℕ → ℕ → Prop := fun a b => (a = 3 ∧ b = 2) ∨ ((a = 2 ∨ a = 4) ∧ b = 1) ∨ (a ≠ 2 ∧ a ≠ 4 ∧ b = 0)
  have h4 : Course R 4 fun n => if n = 0 then 4 else if n = 1 then 1 else 0 :=
    ⟨rfl, by rintro (_ | _ | n) <;> simp [R]⟩
  have h1 : Course R 3 fun n => if n = 0 then 3 else 0 := ⟨rfl, by rintro (_ | n) <;> simp [R]⟩
  have h3 : Course R 3 fun n => 3 - n := ⟨rfl, by rintro (_ | _ | _ | n) <;> simp [R]⟩
  refine ⟨R, fun a b h => by simp only [R] at h; omega, fun d => ?_, ?_, fun n => ⟨fun h => ?_, fun h => ?_⟩⟩
  · let f : ℕ → ℕ := fun a => if a = 2 ∨ a = 4 then 1 else 0
    refine ⟨fun n => f^[n] d, rfl, fun n => ?_⟩
    simp only [Function.iterate_succ_apply', R, f]
    split_ifs <;> omega
  · rintro ⟨c, c', ⟨c0, hc⟩, ⟨c0', hc'⟩, h⟩
    have := hc 0; have := hc 1; have := hc' 0; have := hc' 1
    have := h 1 (by simp); have := h 2 (by simp)
    simp only [R, zero_add, Nat.reduceAdd, c0, c0'] at *
    omega
  · have := h.1 _ h3
    have := h.2 _ h4
    grind
  · have := h.1 _ h1
    have := h.2 _ h4
    grind

theorem same_readings_iff_of_one_sided {R : ℕ → ℕ → Prop} (h0 : ∀ m, R 0 m → m = 0) (hR : ∀ d, ∃ c, Course R d c)
    {P : ℕ → Prop} (hP : P = (· ≠ 0) ∨ P = (· = 0)) (d e : ℕ) (N : Finset ℕ) :
    (∀ W : Set ℕ, (∃ c, Course R d c ∧ ∀ n ∈ N, n ∈ W → P (c n)) ↔ ∃ c, Course R e c ∧ ∀ n ∈ N, n ∈ W → P (c n)) ↔
      ∀ n ∈ N, (∃ c, Course R d c ∧ P (c n)) ↔ ∃ c, Course R e c ∧ P (c n) := by
  classical
  constructor
  · intro h n hn
    have hs : ∀ c : ℕ → ℕ, (∀ m ∈ N, m ∈ ({n} : Set ℕ) → P (c m)) ↔ P (c n) := fun c =>
      ⟨fun H => H n hn rfl, fun H m _ hm => Set.mem_singleton_iff.1 hm ▸ H⟩
    simpa only [hs] using h {n}
  · intro h W
    have key : ∀ d e, (∀ n ∈ N, (∃ c, Course R d c ∧ P (c n)) → ∃ c, Course R e c ∧ P (c n)) →
        (∃ c, Course R d c ∧ ∀ n ∈ N, n ∈ W → P (c n)) → ∃ c, Course R e c ∧ ∀ n ∈ N, n ∈ W → P (c n) := by
      rintro d e h ⟨c, hc, hW⟩
      rcases (N.filter (· ∈ W)).eq_empty_or_nonempty with hS | hS
      · obtain ⟨c', hc'⟩ := hR e
        exact ⟨c', hc', fun n hn hw => absurd (Finset.mem_filter.2 ⟨hn, hw⟩) (hS ▸ Finset.notMem_empty n)⟩
      · obtain ⟨k, hk, hext⟩ : ∃ k ∈ N.filter (· ∈ W), ∀ c, Course R e c → P (c k) →
            ∀ n ∈ N.filter (· ∈ W), P (c n) := by
          rcases hP with rfl | rfl
          · exact ⟨_, Finset.max'_mem _ hS, fun c hc h n hn hz => h (hc.dry h0 hz (Finset.le_max' _ n hn))⟩
          · exact ⟨_, Finset.min'_mem _ hS, fun c hc h n hn => hc.dry h0 h (Finset.min'_le _ n hn)⟩
        have hk' := Finset.mem_filter.1 hk
        obtain ⟨c', hc', h'⟩ := h k hk'.1 ⟨c, hc, hW k hk'.1 hk'.2⟩
        exact ⟨c', hc', fun n hn hw => hext c' hc' h' n (Finset.mem_filter.2 ⟨hn, hw⟩)⟩
    exact ⟨key d e fun n hn => (h n hn).1, key e d fun n hn => (h n hn).2⟩

end Cascade.Excursion.Hiding.TrapReadings
