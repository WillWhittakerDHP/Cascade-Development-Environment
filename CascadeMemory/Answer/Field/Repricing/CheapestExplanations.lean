import Mathlib
import CascadeMemory.RankedRuns.Field.Basic

/-!
# Answer fields of cheapest explanations under repricing one report

Finitely many explanations `e : E`, each with a fixed cost `c e : ℕ∞`, a set of
rejected reports `D e : Finset ι` and an answer `q e : α`.  Prices `w : ι → ℕ∞`.
The cost of `e` is `K w e = c e + ∑ i ∈ D e, w i`; the answer field `F w` is the set of
answers of explanations of finite, minimal cost (empty if every cost is `⊤`).  It is the field
`RankedRuns.Field.field` of the question `q` for the ranking `K w`, and for finitely many explanations the cheapest cost
`M w` of an answer is the fibre minimum `RankedRuns.Field.projCost` (`M_eq_projCost`).

* `F_update_interval`: repricing one report, the set of prices giving a fixed field is
  order-convex (an interval of `ℕ∞`).
* `F_update_threshold`: above the finite cost of an explanation rejecting nothing, the price of a
  report no longer matters; at that cost it still can (`Examples.SharpSeparation.threshold_strict_needed`).
* `overwrite_all_iff`: with finitely many reports, two price lists give the same field after every overwrite, by any
  prices on any set of reports (`Finset.piecewise`), iff their prices of each report are interchangeable (`Equiv`).
* `card_lt_of_separating`: an overwrite that separates two price lists misses a report.  In `Examples.SharpSeparation`,
  with `n + 1` reports, no overwrite of fewer than `n` separates the two lists (`agree`) and one of `n` does
  (`separate`).
-/

namespace Cascade.Answer.Field.Repricing

open Finset Function

/-- A field of explanations: fixed cost, rejected reports, answer. -/
structure Field (ι E α : Type*) where
  c : E → ℕ∞
  D : E → Finset ι
  q : E → α

variable {ι E α : Type*}

namespace Field

variable (P : Repricing.Field ι E α)

/-- Cost of explanation `e` at prices `w`. -/
def K (w : ι → ℕ∞) (e : E) : ℕ∞ := P.c e + ∑ i ∈ P.D e, w i

/-- The answer field: answers of explanations of finite minimal cost. -/
def F (w : ι → ℕ∞) : Set α := RankedRuns.Field.field (P.K w) P.q

/-- Cheapest cost of answer `x` (`⊤` if no explanation gives `x`). -/
noncomputable def M [Fintype E] [DecidableEq α] (w : ι → ℕ∞) (x : α) : ℕ∞ :=
  (univ.filter (fun e => P.q e = x)).inf (P.K w)

theorem M_eq_projCost [Fintype E] [DecidableEq α] (w : ι → ℕ∞) :
    P.M w = RankedRuns.Field.projCost (P.K w) P.q := by
  funext x
  simp [M, RankedRuns.Field.projCost, Finset.inf_eq_iInf]

theorem mem_F_iff [Fintype E] [DecidableEq α] (w : ι → ℕ∞) (x : α) :
    x ∈ P.F w ↔ P.M w x < ⊤ ∧ ∀ y, P.M w x ≤ P.M w y := by
  rw [M_eq_projCost]; exact RankedRuns.Field.mem_field_iff

theorem F_eq_empty_iff [Fintype E] (w : ι → ℕ∞) : P.F w = ∅ ↔ ∀ e, P.K w e = ⊤ := by
  constructor
  · intro h e
    by_contra hne
    have hnon : (univ : Finset E).Nonempty := ⟨e, mem_univ _⟩
    obtain ⟨e0, -, he0⟩ := Finset.exists_min_image univ (P.K w) hnon
    have : P.q e0 ∈ P.F w :=
      ⟨e0, ⟨lt_of_le_of_lt (he0 e (mem_univ _)) (lt_top_iff_ne_top.mpr hne),
        fun f => he0 f (mem_univ _)⟩, rfl⟩
    simp [h] at this
  · intro h
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨e, ⟨hlt, -⟩, -⟩
    simp [RankedRuns.Field.Feasible, h e] at hlt

end Field

/-! ## Curves `t ↦ min (a + t) b` -/

/-- A function of the price that has the shape `min (a + t) b`. -/
def IsCurve (f : ℕ∞ → ℕ∞) : Prop := ∃ a b : ℕ∞, ∀ t, f t = min (a + t) b

lemma isCurve_const (b : ℕ∞) : IsCurve (fun _ => b) := ⟨⊤, b, fun t => by simp⟩

lemma isCurve_add (a : ℕ∞) : IsCurve (fun t => a + t) := ⟨a, ⊤, fun t => by simp⟩

lemma IsCurve.inf {f g : ℕ∞ → ℕ∞} (hf : IsCurve f) (hg : IsCurve g) :
    IsCurve (fun t => f t ⊓ g t) := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨a', b', hg⟩ := hg
  refine ⟨min a a', min b b', fun t => ?_⟩
  show min (f t) (g t) = _
  rw [hf, hg, ← min_add_add_right]
  exact min_min_min_comm _ _ _ _

lemma IsCurve.mono {f : ℕ∞ → ℕ∞} (hf : IsCurve f) : Monotone f := by
  obtain ⟨a, b, hf⟩ := hf
  intro s t hst
  rw [hf, hf]
  exact min_le_min_right _ (by gcongr)

lemma isCurve_finset_inf {β : Type*} (s : Finset β) (g : β → ℕ∞ → ℕ∞)
    (hg : ∀ e ∈ s, IsCurve (g e)) : IsCurve (fun t => s.inf (fun e => g e t)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCurve_const ⊤
  | insert e s he ih =>
    simp only [Finset.inf_insert]
    exact (hg e (mem_insert_self _ _)).inf (ih fun e' h => hg e' (mem_insert_of_mem h))

lemma curve_le_convex {a b a' b' t1 t2 t3 : ℕ∞} (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    (h1 : min (a + t1) b ≤ min (a' + t1) b') (h3 : min (a + t3) b ≤ min (a' + t3) b') :
    min (a + t2) b ≤ min (a' + t2) b' := by
  refine le_min ?_ ?_
  · rcases eq_or_ne t1 ⊤ with rfl | ht1
    · have : t2 = ⊤ := top_le_iff.mp h12
      simp [this]
    · rcases le_total b (a + t1) with hb | hb
      · rw [min_eq_right hb] at h1
        calc min (a + t2) b ≤ b := min_le_right _ _
          _ ≤ a' + t1 := h1.trans (min_le_left _ _)
          _ ≤ a' + t2 := by gcongr
      · rw [min_eq_left hb] at h1
        have : a ≤ a' := (WithTop.add_le_add_iff_right ht1).mp (h1.trans (min_le_left _ _))
        exact (min_le_left _ _).trans (by gcongr)
  · calc min (a + t2) b ≤ min (a + t3) b := min_le_min_right _ (by gcongr)
      _ ≤ min (a' + t3) b' := h3
      _ ≤ b' := min_le_right _ _

lemma curve_lt_convex {a b a' b' t1 t2 t3 : ℕ∞} (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    (h1 : min (a + t1) b < min (a' + t1) b') (h3 : min (a + t3) b < min (a' + t3) b') :
    min (a + t2) b < min (a' + t2) b' := by
  refine lt_min ?_ ?_
  · rcases eq_or_ne t2 ⊤ with ht2 | ht2
    · have : t3 = ⊤ := top_le_iff.mp (ht2 ▸ h23)
      subst ht2; subst this
      exact h3.trans_le (min_le_left _ _)
    · have ht1 : t1 ≠ ⊤ := ne_top_of_le_ne_top ht2 h12
      rcases le_total b (a + t1) with hb | hb
      · rw [min_eq_right hb] at h1
        exact (min_le_right _ _).trans_lt
          ((h1.trans_le (min_le_left _ _)).trans_le (by gcongr))
      · rw [min_eq_left hb] at h1
        have : a < a' := (WithTop.add_lt_add_iff_right ht1).mp (h1.trans_le (min_le_left _ _))
        exact (min_le_left _ _).trans_lt ((WithTop.add_lt_add_iff_right ht2).mpr this)
  · calc min (a + t2) b ≤ min (a + t3) b := min_le_min_right _ (by gcongr)
      _ < min (a' + t3) b' := h3
      _ ≤ b' := min_le_right _ _

lemma IsCurve.le_convex {f g : ℕ∞ → ℕ∞} (hf : IsCurve f) (hg : IsCurve g)
    {t1 t2 t3 : ℕ∞} (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    (h1 : f t1 ≤ g t1) (h3 : f t3 ≤ g t3) : f t2 ≤ g t2 := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨a', b', hg⟩ := hg
  rw [hf, hg] at *
  exact curve_le_convex h12 h23 h1 h3

lemma IsCurve.lt_convex {f g : ℕ∞ → ℕ∞} (hf : IsCurve f) (hg : IsCurve g)
    {t1 t2 t3 : ℕ∞} (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    (h1 : f t1 < g t1) (h3 : f t3 < g t3) : f t2 < g t2 := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨a', b', hg⟩ := hg
  rw [hf, hg] at *
  exact curve_lt_convex h12 h23 h1 h3

namespace Field

variable (P : Repricing.Field ι E α) [DecidableEq ι]

lemma K_update_of_mem (w : ι → ℕ∞) {i : ι} {e : E} (h : i ∈ P.D e) (t : ℕ∞) :
    P.K (update w i t) e = (P.c e + ∑ j ∈ (P.D e).erase i, w j) + t := by
  unfold K
  rw [← Finset.add_sum_erase _ _ h, update_self, add_comm t, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

lemma K_update_of_not_mem (w : ι → ℕ∞) {i : ι} {e : E} (h : i ∉ P.D e) (t : ℕ∞) :
    P.K (update w i t) e = P.K w e := by
  unfold K
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [update_of_ne (by rintro rfl; exact h hj)]

lemma isCurve_K (w : ι → ℕ∞) (i : ι) (e : E) : IsCurve (fun t => P.K (update w i t) e) := by
  by_cases h : i ∈ P.D e
  · simpa only [P.K_update_of_mem w h] using isCurve_add _
  · simpa only [P.K_update_of_not_mem w h] using isCurve_const _

lemma le_K_update_of_mem (w : ι → ℕ∞) {i : ι} {e : E} (h : i ∈ P.D e) (t : ℕ∞) :
    t ≤ P.K (update w i t) e := by
  rw [P.K_update_of_mem w h]
  exact le_add_self

lemma isCurve_M [Fintype E] [DecidableEq α] (w : ι → ℕ∞) (i : ι) (x : α) :
    IsCurve (fun t => P.M (update w i t) x) :=
  isCurve_finset_inf _ (fun e t => P.K (update w i t) e) (fun e _ => P.isCurve_K w i e)

theorem F_update_interval [Fintype E] (w : ι → ℕ∞) (i : ι) {t1 t2 t3 : ℕ∞}
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    (h : P.F (update w i t1) = P.F (update w i t3)) :
    P.F (update w i t2) = P.F (update w i t1) := by
  classical
  -- the field at `t2` contains the common field
  have sub : ∀ x, x ∈ P.F (update w i t1) → x ∈ P.F (update w i t2) := by
    intro x hx1
    have hx3 : x ∈ P.F (update w i t3) := h ▸ hx1
    rw [mem_F_iff] at hx1 hx3 ⊢
    refine ⟨lt_of_le_of_lt ((P.isCurve_M w i x).mono h23) hx3.1, fun y => ?_⟩
    exact (P.isCurve_M w i x).le_convex (P.isCurve_M w i y) h12 h23 (hx1.2 y) (hx3.2 y)
  ext x
  refine ⟨fun hx2 => ?_, sub x⟩
  by_contra hx1
  have hx3 : x ∉ P.F (update w i t3) := h ▸ hx1
  by_cases hne : (P.F (update w i t1)).Nonempty
  · obtain ⟨z, hz1⟩ := hne
    have hz3 : z ∈ P.F (update w i t3) := h ▸ hz1
    -- strict comparison z < x at t1 and t3
    have strict : ∀ t, z ∈ P.F (update w i t) → x ∉ P.F (update w i t) →
        P.M (update w i t) z < P.M (update w i t) x := by
      intro t hz hx
      rw [mem_F_iff] at hz hx
      refine lt_of_le_of_ne (hz.2 x) fun heq => hx ⟨heq ▸ hz.1, fun y => heq ▸ hz.2 y⟩
    have hlt := (P.isCurve_M w i z).lt_convex (P.isCurve_M w i x) h12 h23
      (strict t1 hz1 hx1) (strict t3 hz3 hx3)
    rw [mem_F_iff] at hx2
    exact absurd (hx2.2 z) (not_le.mpr hlt)
  · rw [Set.not_nonempty_iff_eq_empty, F_eq_empty_iff] at hne
    have : P.F (update w i t2) = ∅ := by
      rw [F_eq_empty_iff]
      intro e
      exact top_le_iff.mp ((hne e) ▸ (P.isCurve_K w i e).mono h12)
    simp [this] at hx2

theorem F_update_threshold (w : ι → ℕ∞) (i : ι) {f : E} (hf : P.D f = ∅)
    {t t' : ℕ∞} (ht : P.c f < t) (ht' : P.c f < t') :
    P.F (update w i t) = P.F (update w i t') := by
  have hKf : ∀ u : ι → ℕ∞, P.K u f = P.c f := fun u => by simp [K, hf]
  -- one inclusion, for any pair of prices above `c f`
  have key : ∀ s s' : ℕ∞, P.c f < s → P.c f < s' →
      P.F (update w i s) ⊆ P.F (update w i s') := by
    intro s s' hs hs' x hx
    obtain ⟨e, hq, hlt, hmin⟩ := RankedRuns.Field.mem_field_iff_exists.1 hx
    have he : i ∉ P.D e := by
      intro hmem
      have h1 := P.le_K_update_of_mem w hmem s
      have h2 := hmin f
      rw [hKf] at h2
      exact absurd (h1.trans h2) (not_le.mpr hs)
    rw [P.K_update_of_not_mem w he] at hlt hmin
    refine RankedRuns.Field.mem_field_iff_exists.2 ⟨e, hq, by rwa [P.K_update_of_not_mem w he], fun g => ?_⟩
    rw [P.K_update_of_not_mem w he]
    by_cases hg : i ∈ P.D g
    · have := hmin f
      rw [hKf] at this
      exact this.trans (hs'.le.trans (P.le_K_update_of_mem w hg s'))
    · have := hmin g
      rw [P.K_update_of_not_mem w hg] at this ⊢
      exact this
  exact Set.Subset.antisymm (key t t' ht ht') (key t' t ht' ht)

/-! ## The product record under overwrites -/

/-- `a ~ᵢ b`: prices `a` and `b` of report `i` give the same field whatever the other prices. -/
def Equiv (i : ι) (a b : ℕ∞) : Prop := ∀ w : ι → ℕ∞, P.F (update w i a) = P.F (update w i b)

lemma equiv_refl (i : ι) (a : ℕ∞) : P.Equiv i a a := fun _ => rfl

lemma Equiv.symm {i : ι} {a b : ℕ∞} (h : P.Equiv i a b) : P.Equiv i b a :=
  fun w => (h w).symm

lemma Equiv.trans {i : ι} {a b c : ℕ∞} (h : P.Equiv i a b) (h' : P.Equiv i b c) :
    P.Equiv i a c := fun w => (h w).trans (h' w)

theorem F_eq_of_forall_equiv [Fintype ι] {w w' : ι → ℕ∞} (h : ∀ i, P.Equiv i (w i) (w' i)) :
    P.F w = P.F w' := by
  have step : ∀ s : Finset ι, P.F (s.piecewise w' w) = P.F w := by
    intro s
    induction s using Finset.induction_on with
    | empty => congr 1
    | insert j s hj ih =>
      have e2 : s.piecewise w' w = update (s.piecewise w' w) j (w j) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [Finset.piecewise, hj]
        · simp [update_of_ne hk]
      rw [piecewise_insert, ← (h j) (s.piecewise w' w), ← e2, ih]
  have := step univ
  rw [piecewise_univ] at this
  exact this.symm

theorem F_overwrite_eq_of_forall_equiv [Fintype ι] {w w' : ι → ℕ∞}
    (h : ∀ i, P.Equiv i (w i) (w' i)) (S : Finset ι) (v : ι → ℕ∞) :
    P.F (S.piecewise v w) = P.F (S.piecewise v w') := by
  refine P.F_eq_of_forall_equiv fun j => ?_
  by_cases hj : j ∈ S
  · simp only [Finset.piecewise, hj, ite_true]; exact P.equiv_refl j _
  · simp only [Finset.piecewise, hj, ite_false]; exact h j

theorem equiv_iff_overwrite_erase [Fintype ι] (w w' : ι → ℕ∞) (i : ι) :
    P.Equiv i (w i) (w' i) ↔
      ∀ v, P.F ((univ.erase i).piecewise v w) = P.F ((univ.erase i).piecewise v w') := by
  simp only [piecewise_erase_univ]
  rfl

theorem overwrite_all_iff [Fintype ι] (w w' : ι → ℕ∞) :
    (∀ (S : Finset ι) v, P.F (S.piecewise v w) = P.F (S.piecewise v w')) ↔ ∀ i, P.Equiv i (w i) (w' i) :=
  ⟨fun h i => (P.equiv_iff_overwrite_erase w w' i).mpr fun v => h _ v,
    fun h S v => P.F_overwrite_eq_of_forall_equiv h S v⟩

/-! ## The size of a separating overwrite -/

theorem card_lt_of_separating [Fintype ι] {w w' : ι → ℕ∞} {S : Finset ι} {v : ι → ℕ∞}
    (h : P.F (S.piecewise v w) ≠ P.F (S.piecewise v w')) : S.card < Fintype.card ι := by
  rw [← Finset.card_univ]
  refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hS => h ?_)
  rw [hS, piecewise_univ, piecewise_univ]

end Field

/-! ## A sharp example: reports `Fin (n+1)`, explanations `Bool`
`true`  = "A": fixed cost 1, rejects nothing, answer `true`;
`false` = "B": fixed cost 0, rejects every report, answer `false`. -/
namespace Examples.SharpSeparation

def P (n : ℕ) : Repricing.Field (Fin (n + 1)) Bool Bool where
  c := fun e => if e then 1 else 0
  D := fun e => if e then ∅ else univ
  q := id

/-- `w₁ = (1, 2, …, 2)`. -/
def w₁ (n : ℕ) : Fin (n + 1) → ℕ∞ := fun j => if j = 0 then 1 else 2
/-- `w₂ = (2, 2, …, 2)`. -/
def w₂ (n : ℕ) : Fin (n + 1) → ℕ∞ := fun _ => 2

lemma K_true (n : ℕ) (w : Fin (n + 1) → ℕ∞) : (P n).K w true = 1 := by
  simp [Field.K, P]

lemma K_false (n : ℕ) (w : Fin (n + 1) → ℕ∞) : (P n).K w false = ∑ j, w j := by
  simp [Field.K, P]

lemma F_eq (n : ℕ) (w : Fin (n + 1) → ℕ∞) :
    (P n).F w = {x | (x = true ∧ 1 ≤ ∑ j, w j) ∨ (x = false ∧ ∑ j, w j ≤ 1)} := by
  ext x
  constructor
  · rintro ⟨e, ⟨-, hmin⟩, rfl⟩
    have h1 := hmin true
    have h2 := hmin false
    cases e
    · rw [K_true, K_false] at h1
      simpa [P] using h1
    · rw [K_true, K_false] at h2
      simpa [P] using h2
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · refine RankedRuns.Field.mem_field_iff_exists.2 ⟨true, rfl, by simp [K_true], fun f => ?_⟩
      cases f <;> simp [K_true, K_false, h]
    · refine RankedRuns.Field.mem_field_iff_exists.2
        ⟨false, rfl, by rw [K_false]; exact lt_of_le_of_lt h ENat.one_lt_top, fun f => ?_⟩
      cases f <;> simp [K_true, K_false, h]

theorem agree (n : ℕ) (S : Finset (Fin (n + 1))) (hS : S.card < n) (v : Fin (n + 1) → ℕ∞) :
    (P n).F (S.piecewise v (w₁ n)) = (P n).F (S.piecewise v (w₂ n)) := by
  -- some coordinate `j ≠ 0` is not overwritten
  have : ∃ j, j ≠ 0 ∧ j ∉ S := by
    by_contra hcon
    push Not at hcon
    have hsub : univ.erase (0 : Fin (n + 1)) ⊆ S := fun j hj => hcon j (ne_of_mem_erase hj)
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨j, hj0, hjS⟩ := this
  have big : ∀ w : Fin (n + 1) → ℕ∞, w j = 2 → 2 ≤ ∑ k, w k := fun w hw =>
    hw ▸ Finset.single_le_sum (fun _ _ => zero_le) (mem_univ j)
  have b1 := big (S.piecewise v (w₁ n)) (by simp [Finset.piecewise, hjS, w₁, hj0])
  have b2 := big (S.piecewise v (w₂ n)) (by simp [Finset.piecewise, hjS, w₂])
  have e : ∀ s : ℕ∞, 2 ≤ s → {x : Bool | (x = true ∧ 1 ≤ s) ∨ (x = false ∧ s ≤ 1)} = {true} := by
    intro s hs
    have h1 : (1 : ℕ∞) ≤ s := le_trans (by norm_num) hs
    have h2 : ¬ s ≤ 1 := fun h => absurd (hs.trans h) (by norm_num)
    ext x; cases x <;> simp [h1, h2]
  rw [F_eq, F_eq, e _ b1, e _ b2]

theorem separate (n : ℕ) :
    (P n).F ((univ.erase 0).piecewise 0 (w₁ n)) ≠
      (P n).F ((univ.erase 0).piecewise 0 (w₂ n)) := by
  rw [F_eq, F_eq, piecewise_erase_univ, piecewise_erase_univ]
  intro h
  have hmem := congrArg (fun s : Set Bool => false ∈ s) h
  simp [Finset.sum_update_of_mem, w₁, w₂] at hmem

theorem threshold_strict_needed :
    (P 0).F (update (0 : Fin 1 → ℕ∞) 0 1) ≠ (P 0).F (update (0 : Fin 1 → ℕ∞) 0 2) := by
  rw [F_eq, F_eq]
  intro h
  have hmem := congrArg (fun s : Set Bool => false ∈ s) h
  simp at hmem

end Examples.SharpSeparation

end Cascade.Answer.Field.Repricing
