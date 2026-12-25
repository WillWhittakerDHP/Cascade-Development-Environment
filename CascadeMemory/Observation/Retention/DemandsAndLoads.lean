import CascadeMemory.Observation.Retention.DeclaredQuestions
import CascadeMemory.Assembly.Ports.ConstantPowerLoads

/-!
# What to keep of a supply when the demand and a further load can change

The supply `v = E - R * i` feeds a load of constant power `P` and, beside it, a proportional load of conductance `g`.
The question is whether there is an operating state; the operations replace the demand or the proportional load, and
the present demand and conductance are known.  Throughout `E, R, P > 0` and `g ≥ 0`.

There is an operating state iff `4 * R * P * (1 + R * g) ≤ E ^ 2` (`obs_iff`).  Two supplies answer alike

* under all changes of the demand iff `E ^ 2 / (R * (1 + R * g))`, four times the greatest power at the present
  conductance, is the same for both (`fut_demands_iff`);
* under all changes of the proportional load iff `(E ^ 2 - 4 * R * P) / R ^ 2`, which is `4 * P` times the greatest
  conductance when it is not negative, is the same for both or negative for both (`fut_loads_iff`);
* under all changes of the demand and a change to one other conductance iff they are the same supply
  (`fut_demands_loads_iff`), since the greatest powers at two conductances determine it (`supply_eq`).

**Finite menus.**  Under changes to the demands in `D` and the conductances in `L`, two supplies answer alike iff they
do at every pair of a demand and a conductance, the present ones included (`fut_menu_iff`).  If `D` and `L` are finite,
every supply has the same answers as another with the same `R` and a larger `E` (`finite_menu`), so its answers do not
determine it.

**Combined uses.**  Two supplies can answer alike under each kind of change separately and differ after one change of
each kind.  In `separate_not_joint` both meet the present demand with a strict margin and agree under all changes of the
demand and under a change to the conductance `2`; each kind of change leaves both answers possible; and they differ at
the demand `1 / 2` with the conductance `2`.  All this uses only the demands `1 / 2` and `3` and the conductance `2`, a
finite menu.  What fails is the condition of `Cascade.Observation.Retention.fut_union_iff` that a change of either kind preserves both
agreements: after the change to the demand `1 / 2` the supplies no longer agree under the change of conductance.

If all demands `> 0` and all conductances `≥ 0` may be proposed, two different supplies answer alike under each kind of
change separately iff the greatest power at the present conductance is the same for both and either the present demand
is exactly that power, or neither supply meets the present demand at any conductance (`separate_iff`).  So if one of
them meets the present demand with a strict margin, separate agreement already gives the same supply
(`supply_eq_of_margin`).  In `separate_not_joint_boundary` the present demand is the greatest power, and the same
condition of `fut_union_iff` fails, again at the demand `1 / 2`.
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention.DemandsAndLoads

open Withdrawal.Ledgers.EntryLedger (runOps Fut le_fut fut_act fut_mono)
open Assembly.Ports (Admits affine_admits_iff affine_same_demands_iff)

/-- A supply `(E, R)`, the demand and the conductance beside it. -/
abbrev State := (ℝ × ℝ) × ℝ × ℝ

/-- `inl P` sets the demand to `P`, and `inr g` sets the conductance to `g`. -/
def act (s : State) : ℝ ⊕ ℝ → State
  | .inl P => (s.1, P, s.2.2)
  | .inr g => (s.1, s.2.1, g)

/-- Some flow `i > 0` into the demand and value `v` balance the supply with both loads. -/
def obs (s : State) : Prop := ∃ i v, 0 < i ∧ v = s.1.1 - s.1.2 * (i + s.2.2 * v) ∧ v * i = s.2.1

def demands : Set (ℝ ⊕ ℝ) := Sum.inl '' Set.Ioi 0
def loads : Set (ℝ ⊕ ℝ) := Sum.inr '' Set.Ici 0

variable {E R E' R' P g g' : ℝ}

theorem obs_iff_admits (hk : 1 + R * g ≠ 0) :
    obs ((E, R), P, g) ↔ Admits (fun i => E / (1 + R * g) - R / (1 + R * g) * i) P := by
  have key (i v : ℝ) : v = E - R * (i + g * v) ↔ v = E / (1 + R * g) - R / (1 + R * g) * i := by
    rw [div_mul_eq_mul_div, ← sub_div, eq_div_iff hk]
    constructor <;> intro h <;> linear_combination h
  exact ⟨fun ⟨i, v, hi, h, he⟩ => ⟨(v, i), (key i v).1 h, hi, he⟩,
    fun ⟨⟨v, i⟩, h, hi, he⟩ => ⟨i, v, hi, (key i v).2 h, he⟩⟩

theorem obs_iff (hE : 0 < E) (hR : 0 < R) (hP : 0 < P) (hg : 0 ≤ g) :
    obs ((E, R), P, g) ↔ 4 * R * P * (1 + R * g) ≤ E ^ 2 := by
  have hk : 0 < 1 + R * g := by positivity
  rw [obs_iff_admits hk.ne', affine_admits_iff (div_pos hR hk) hP (div_pos hE hk), div_pow,
    le_div_iff₀ (by positivity)]
  rw [show 4 * (R / (1 + R * g)) * P * (1 + R * g) ^ 2 = 4 * R * P * (1 + R * g) by field_simp]

theorem fut_menu_iff {D L : Set ℝ} :
    Fut act obs (Sum.inl '' D ∪ Sum.inr '' L) ((E, R), P, g) ((E', R'), P, g) ↔
      ∀ Q ∈ insert P D, ∀ x ∈ insert g L, (obs ((E, R), Q, x) ↔ obs ((E', R'), Q, x)) := by
  constructor
  · intro h Q hQ x hx
    rcases hQ with rfl | hQ <;> rcases hx with rfl | hx
    · exact iff_of_eq (h [] (by simp))
    · exact iff_of_eq (h [.inr x] (by simpa using hx))
    · exact iff_of_eq (h [.inl Q] (by simpa using hQ))
    · exact iff_of_eq (h [.inl Q, .inr x] (by simpa using ⟨hQ, hx⟩))
  · intro h
    refine le_fut (fun s s' => (s.2.1 ∈ insert P D ∧ s.2.2 ∈ insert g L) ∧ s = ((E, R), s.2) ∧ s' = ((E', R'), s.2))
      ?_ ?_ ⟨⟨.inl rfl, .inl rfl⟩, rfl, rfl⟩
    · rintro s s' ⟨⟨h0, h1⟩, h2, h3⟩
      rw [h2, h3]
      exact propext (h _ h0 _ h1)
    · rintro s s' _ (⟨Q, hQ, rfl⟩ | ⟨x, hx, rfl⟩) ⟨⟨h0, h1⟩, h2, h3⟩ <;> rw [h2, h3]
      · exact ⟨⟨.inr hQ, h1⟩, rfl, rfl⟩
      · exact ⟨⟨h0, .inr hx⟩, rfl, rfl⟩

theorem fut_demands_iff (hE : 0 < E) (hR : 0 < R) (hE' : 0 < E') (hR' : 0 < R') (hP : 0 < P) (hg : 0 ≤ g) :
    Fut act obs demands ((E, R), P, g) ((E', R'), P, g) ↔
      E ^ 2 / (R * (1 + R * g)) = E' ^ 2 / (R' * (1 + R' * g)) := by
  have hk : 0 < 1 + R * g := by positivity
  have hk' : 0 < 1 + R' * g := by positivity
  -- beside the present conductance each supply acts on the demand as a reduced affine supply
  have e {E R : ℝ} (hR : 0 < R) (hk : 0 < 1 + R * g) :
      (E / (1 + R * g)) ^ 2 / (R / (1 + R * g)) = E ^ 2 / (R * (1 + R * g)) := by field_simp
  rw [← e hR hk, ← e hR' hk', ← affine_same_demands_iff (div_pos hE hk) (div_pos hR hk) (div_pos hE' hk')
    (div_pos hR' hk'), ← Set.union_empty demands, ← Set.image_empty Sum.inr, demands, fut_menu_iff,
    Set.insert_eq_of_mem (Set.mem_Ioi.2 hP)]
  simp only [insert_empty_eq, Set.mem_singleton_iff, forall_eq, obs_iff_admits hk.ne', obs_iff_admits hk'.ne',
    Set.mem_Ioi]

theorem fut_loads_iff (hE : 0 < E) (hR : 0 < R) (hE' : 0 < E') (hR' : 0 < R') (hP : 0 < P) (hg : 0 ≤ g) :
    Fut act obs loads ((E, R), P, g) ((E', R'), P, g) ↔
      (E ^ 2 - 4 * R * P) / R ^ 2 = (E' ^ 2 - 4 * R' * P) / R' ^ 2 ∨ E ^ 2 < 4 * R * P ∧ E' ^ 2 < 4 * R' * P := by
  have key {E R x : ℝ} (hE : 0 < E) (hR : 0 < R) (hx : 0 ≤ x) :
      obs ((E, R), P, x) ↔ 4 * P * x ≤ (E ^ 2 - 4 * R * P) / R ^ 2 := by
    rw [obs_iff hE hR hP hx, le_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  have neg {E R : ℝ} (hR : 0 < R) : (E ^ 2 - 4 * R * P) / R ^ 2 < 0 ↔ E ^ 2 < 4 * R * P := by
    rw [div_lt_iff₀ (by positivity), zero_mul, sub_neg]
  rw [← neg hR, ← neg hR', ← Set.empty_union loads, ← Set.image_empty Sum.inl, loads, fut_menu_iff,
    Set.insert_eq_of_mem (Set.mem_Ici.2 hg)]
  simp only [insert_empty_eq, Set.mem_singleton_iff, forall_eq, Set.mem_Ici]
  have key₁ {x : ℝ} := key (x := x) hE hR
  have key₂ {x : ℝ} := key (x := x) hE' hR'
  generalize (E ^ 2 - 4 * R * P) / R ^ 2 = T at *
  generalize (E' ^ 2 - 4 * R' * P) / R' ^ 2 = T' at *
  constructor
  · intro h
    have h' (x : ℝ) (hx : 0 ≤ x) : 4 * P * x ≤ T ↔ 4 * P * x ≤ T' := by
      rw [← key₁ hx, ← key₂ hx]
      exact h x hx
    have e (t : ℝ) : 4 * P * (t / (4 * P)) = t := by field_simp
    have h₁ (ht : 0 ≤ T) : T ≤ T' := by simpa only [e, le_refl, true_iff] using h' (T / (4 * P)) (by positivity)
    have h₂ (ht : 0 ≤ T') : T' ≤ T := by simpa only [e, le_refl, iff_true] using h' (T' / (4 * P)) (by positivity)
    rcases lt_or_ge T 0 with ht | ht
    · exact .inr ⟨ht, lt_of_not_ge fun ht' => absurd (h₂ ht') (by linarith)⟩
    · exact .inl (le_antisymm (h₁ ht) (h₂ (ht.trans (h₁ ht))))
  · intro h x hx
    rw [key₁ hx, key₂ hx]
    rcases h with rfl | ⟨h, h'⟩
    · rfl
    · have := mul_nonneg (mul_pos four_pos hP).le hx
      exact iff_of_false (by linarith) (by linarith)

theorem supply_eq (hE : 0 < E) (hR : 0 < R) (hE' : 0 < E') (hR' : 0 < R') (hg : 0 ≤ g) (hg' : 0 ≤ g') (hne : g' ≠ g)
    (h : E ^ 2 / (R * (1 + R * g)) = E' ^ 2 / (R' * (1 + R' * g)))
    (h' : E ^ 2 / (R * (1 + R * g')) = E' ^ 2 / (R' * (1 + R' * g'))) : E = E' ∧ R = R' := by
  rw [div_eq_div_iff (by positivity) (by positivity)] at h h'
  have h₁ : E ^ 2 * R' * R' = E' ^ 2 * R * R :=
    mul_right_cancel₀ (sub_ne_zero.2 hne) (by linear_combination h' - h)
  have h₂ : E ^ 2 * R' = E' ^ 2 * R := by linear_combination h - g * h₁
  have hRR : R' = R := mul_left_cancel₀ (show E ^ 2 * R' ≠ 0 by positivity) (by linear_combination h₁ - R * h₂)
  subst hRR
  exact ⟨(pow_left_inj₀ hE.le hE'.le two_ne_zero).1 (mul_right_cancel₀ hR.ne' h₂), rfl⟩

theorem fut_demands_loads_iff {L : Set ℝ} (hE : 0 < E) (hR : 0 < R) (hE' : 0 < E') (hR' : 0 < R') (hP : 0 < P)
    (hg : 0 ≤ g) (hg' : 0 ≤ g') (hne : g' ≠ g) (hL : g' ∈ L) :
    Fut act obs (demands ∪ Sum.inr '' L) ((E, R), P, g) ((E', R'), P, g) ↔ E = E' ∧ R = R' := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩ _ _; rfl⟩
  exact supply_eq hE hR hE' hR' hg hg' hne
    ((fut_demands_iff hE hR hE' hR' hP hg).1 (fut_mono Set.subset_union_left h))
    ((fut_demands_iff hE hR hE' hR' hP hg').1
      (fut_mono Set.subset_union_left (fut_act h (o := .inr g') (.inr ⟨g', hL, rfl⟩))))

theorem separate_iff (hE : 0 < E) (hR : 0 < R) (hE' : 0 < E') (hR' : 0 < R') (hP : 0 < P) (hg : 0 ≤ g)
    (hne : ¬ (E = E' ∧ R = R')) :
    Fut act obs demands ((E, R), P, g) ((E', R'), P, g) ∧ Fut act obs loads ((E, R), P, g) ((E', R'), P, g) ↔
      E ^ 2 / (R * (1 + R * g)) = E' ^ 2 / (R' * (1 + R' * g)) ∧
        (4 * P = E ^ 2 / (R * (1 + R * g)) ∨ E ^ 2 < 4 * R * P ∧ E' ^ 2 < 4 * R' * P) := by
  rw [fut_demands_iff hE hR hE' hR' hP hg, fut_loads_iff hE hR hE' hR' hP hg]
  have key {E R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) :
      4 * P = E ^ 2 / (R * (1 + R * x)) ↔ (E ^ 2 - 4 * R * P) / R ^ 2 = 4 * P * x := by
    rw [eq_div_iff (by positivity), div_eq_iff (by positivity)]
    constructor <;> intro h <;> linear_combination -h
  refine and_congr_right fun h => ⟨?_, ?_⟩
  · rintro (ht | ht)
    · rcases lt_or_ge (E ^ 2) (4 * R * P) with hn | hn
      · refine .inr ⟨hn, ?_⟩
        have : (E' ^ 2 - 4 * R' * P) / R' ^ 2 < 0 := ht ▸ div_neg_of_neg_of_pos (by linarith) (by positivity)
        rw [div_lt_iff₀ (by positivity)] at this
        linarith
      · have hx : 0 ≤ (E ^ 2 - 4 * R * P) / R ^ 2 / (4 * P) := by
          have := sub_nonneg.2 hn
          positivity
        have e : (E ^ 2 - 4 * R * P) / R ^ 2 = 4 * P * ((E ^ 2 - 4 * R * P) / R ^ 2 / (4 * P)) := by
          rw [mul_div_cancel₀ _ (by positivity)]
        have h₁ := (key hR hx).2 e
        have h₂ := (key (E := E') hR' hx).2 (ht.symm.trans e)
        by_cases hxg : (E ^ 2 - 4 * R * P) / R ^ 2 / (4 * P) = g
        · exact .inl (hxg ▸ h₁)
        · exact absurd (supply_eq hE hR hE' hR' hg hx hxg h (h₁.symm.trans h₂)) hne
    · exact .inr ht
  · rintro (h₁ | h₁)
    · exact .inl (((key hR hg).1 h₁).trans ((key hR' hg).1 (h₁.trans h)).symm)
    · exact .inr h₁

theorem supply_eq_of_margin (hE : 0 < E) (hR : 0 < R) (hE' : 0 < E') (hR' : 0 < R') (hP : 0 < P) (hg : 0 ≤ g)
    (h : 4 * R * P * (1 + R * g) < E ^ 2) (hd : Fut act obs demands ((E, R), P, g) ((E', R'), P, g))
    (hl : Fut act obs loads ((E, R), P, g) ((E', R'), P, g)) : E = E' ∧ R = R' := by
  by_contra hne
  rcases ((separate_iff hE hR hE' hR' hP hg hne).1 ⟨hd, hl⟩).2 with h1 | ⟨h1, -⟩
  · rw [eq_div_iff (by positivity)] at h1
    linarith
  · nlinarith [mul_nonneg (mul_pos hR hP).le (mul_nonneg hR.le hg)]

theorem finite_menu {D L : Set ℝ} (hD : D.Finite) (hL : L.Finite) (hD0 : ∀ Q ∈ D, 0 < Q) (hL0 : ∀ x ∈ L, 0 ≤ x)
    (hE : 0 < E) (hR : 0 < R) (hP : 0 < P) (hg : 0 ≤ g) :
    ∃ E' > E, Fut act obs (Sum.inl '' D ∪ Sum.inr '' L) ((E, R), P, g) ((E', R), P, g) := by
  have h : ∀ᶠ y in nhdsWithin E (Set.Ioi E), ∀ p ∈ insert P D ×ˢ insert g L,
      (4 * R * p.1 * (1 + R * p.2) ≤ E ^ 2 ↔ 4 * R * p.1 * (1 + R * p.2) ≤ y ^ 2) := by
    refine (Filter.eventually_all_finite ((hD.insert P).prod (hL.insert g))).2 fun p _ => ?_
    rcases le_or_gt (4 * R * p.1 * (1 + R * p.2)) (E ^ 2) with h | h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact iff_of_true h (h.trans (pow_le_pow_left₀ hE.le (le_of_lt hy) 2))
    · have : ∀ᶠ y in nhds E, y ^ 2 < 4 * R * p.1 * (1 + R * p.2) :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds h
      filter_upwards [nhdsWithin_le_nhds this] with y hy
      exact iff_of_false h.not_ge hy.not_ge
  obtain ⟨E', h, hlt⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨E', hlt, fut_menu_iff.2 fun Q hQ x hx => ?_⟩
  have hQ0 : 0 < Q := hQ.elim (fun h => h ▸ hP) (hD0 Q)
  have hx0 : 0 ≤ x := hx.elim (fun h => h ▸ hg) (hL0 x)
  rw [obs_iff hE hR hQ0 hx0, obs_iff (hE.trans hlt) hR hQ0 hx0]
  exact h (Q, x) ⟨hQ, hx⟩

theorem separate_not_joint :
    let s : State := ((3, 1), 1, 0)
    let s' : State := ((6, 4), 1, 0)
    (4 * 1 * 1 * (1 + 1 * 0) < (3 : ℝ) ^ 2 ∧ 4 * 4 * 1 * (1 + 4 * 0) < (6 : ℝ) ^ 2) ∧
      (Fut act obs demands s s' ∧ obs s ∧ ¬ obs (act s (.inl 3))) ∧
      (Fut act obs {.inr 2} s s' ∧ ¬ obs (act s (.inr 2))) ∧
      obs (runOps act s [.inl (1 / 2), .inr 2]) ∧ ¬ obs (runOps act s' [.inl (1 / 2), .inr 2]) := by
  have key {E R P g : ℝ} := obs_iff (E := E) (R := R) (P := P) (g := g)
  have n₁ : ¬ obs ((3, 1), 1, 2) := fun h =>
    absurd ((key (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)
  have n₂ : ¬ obs ((6, 4), 1, 2) := fun h =>
    absurd ((key (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)
  have o₁ : obs ((3, 1), 1, 0) := (key (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  have o₂ : obs ((6, 4), 1, 0) := (key (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  refine ⟨by norm_num, ⟨(fut_demands_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl).2
    (by norm_num), o₁, fun h => ?_⟩, ⟨?_, n₁⟩, ?_, fun h => ?_⟩
  · exact absurd ((key (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)
  · rw [← Set.empty_union {_}, ← Set.image_empty Sum.inl, ← Set.image_singleton, fut_menu_iff]
    simp only [insert_empty_eq, Set.mem_singleton_iff, forall_eq, Set.mem_insert_iff, forall_eq_or_imp]
    exact ⟨iff_of_true o₁ o₂, iff_of_false n₁ n₂⟩
  · exact (key (P := 1 / 2) (g := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  · exact absurd ((key (E := 6) (R := 4) (P := 1 / 2) (g := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 h) (by norm_num)

theorem separate_not_joint_boundary :
    let s : State := ((2, 1), 1, 0)
    let s' : State := ((4, 4), 1, 0)
    (Fut act obs demands s s' ∧ obs s ∧ ¬ obs (act s (.inl 2))) ∧ (Fut act obs loads s s' ∧ ¬ obs (act s (.inr 1))) ∧
      obs (runOps act s [.inl (1 / 2), .inr 1]) ∧ ¬ obs (runOps act s' [.inl (1 / 2), .inr 1]) := by
  have key {E R P g : ℝ} := obs_iff (E := E) (R := R) (P := P) (g := g)
  obtain ⟨h₁, h₂⟩ := (separate_iff (E := 2) (R := 1) (E' := 4) (R' := 4) (P := 1) (g := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)).2 ⟨by norm_num, .inl (by norm_num)⟩
  refine ⟨⟨h₁, ?_, fun h => ?_⟩, ⟨h₂, fun h => ?_⟩, ?_, fun h => ?_⟩
  · exact (key (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  · exact absurd ((key (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)
  · exact absurd ((key (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)
  · exact (key (P := 1 / 2) (g := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  · exact absurd ((key (E := 4) (R := 4) (P := 1 / 2) (g := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).1 h) (by norm_num)

end Cascade.Observation.Retention.DemandsAndLoads
