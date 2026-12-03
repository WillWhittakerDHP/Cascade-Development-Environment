import Cascade.Assembly
import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Order.Lattice

/-!
# Independent critic's probes for B3-A08 `organized/` (on N-r2)

Nothing here is adopted.  The investigator's modules are not a Lake package, so the definitions needed
are restated verbatim (same names, same bodies) inside `B3A08.Critic`.

* **A. Relative splitting has a canonical test and a positive meet theorem.**
  `relSplits_iff_hull`: `C` splits along `blk` relative to `Γ` iff the *product hull* of `C ∩ Γ` (the
  product of its block projections) meets `Γ` only inside `C`.  `relSplits_iff_splits_inter`: if `Γ`
  itself splits along `blk`, relative splitting is ordinary splitting of `C ∩ Γ`.
  `relSplits_meet_of_splits`: among groupings along which `Γ` splits, the meet theorem returns.
  `Correlated.Γ_not_splits_g₁/g₂`: the investigator's two incomparable answers both cut `Γ`'s own
  correlation — which is exactly where the meet theorem may fail.
* **B. Finiteness is essential to the finest splitting.**  `Infinite.no_finest`: on `ℕ → Bool`, the
  finitely-supported configurations split along every grouping with finitely many blocks yet have no
  finest splitting grouping.  (Kourousias–Makinson's infinite-language theorem does not transfer to
  arbitrary configuration sets; it relies on logical closure / compactness.)
* **C. Conjunctive atoms do not distinguish redundancy from interaction.**  `Atoms.route_atom`,
  `Atoms.parity_atom`: the series route `¬t ∨ ¬v` and the parity `t ≠ v` are both conjunctively
  prime; `Atoms.route_compl_splits` vs `Atoms.parity_compl_not_splits`: the route is a *disjunction* of
  unary conditions, parity is neither.
* **D. One well-posedness theorem contains both feedback routes.**  `unified_exists_unique`: a pooled
  slope `m`, a target whose *downward* slope is at most `c`, gain `h ≥ 0` and `c h < m` give a unique
  loop solution.  `monotone_route` (`c = 0`) and `small_gain_route` (Lipschitz `Λ`, linear pool) are
  corollaries; the small-gain route no longer needs a linear pool (`small_gain_nonlinear_pool`).
* **E. `PivotalUnder` is not Halpern–Pearl actual causation.**  `pivotalUnder_reads_only_value`: it
  depends on the actual configuration only through `x i` (and `x ∈ Γ ∩ C`).  `Redundant`: in
  `x₁ ∨ (x₀ ∧ x₂)` at `(1,1,0)`, `x₀` is `PivotalUnder`, yet every witnessing contingency violates
  HP's AC2(b) for the sub-contingency `{x₁}` (`no_hp_contingency`), and `x₀` is not but-for.
* **F. Kernels.**  `Kernels.inv_not_aubin`: the investigator's `Inv` (∀ input ∃ response) is
  Cardaliaguet's discriminating-kernel pattern, not Aubin's invariance kernel (∀ responses).
  `Kernels.root_formed_not_viab`: without finiteness the viability kernel can be strictly smaller than
  `⋂ n, formedN n` (a root formed to every finite depth, not viable).
-/

set_option autoImplicit false

namespace B3A08.Critic

/-! ## Restated definitions (verbatim from `Grouping.lean`) -/

section Defs
variable {ι : Type} {X : ι → Type}

def glue {κ : Type} (blk : ι → κ) (y : κ → ∀ i, X i) : ∀ i, X i := fun i => y (blk i) i

def Splits {κ : Type} (blk : ι → κ) (C : Set (∀ i, X i)) : Prop :=
  ∀ y : κ → ∀ i, X i, (∀ k, y k ∈ C) → glue blk y ∈ C

def Agree {κ : Type} (blk : ι → κ) (k : κ) (x y : ∀ i, X i) : Prop := ∀ i, blk i = k → x i = y i

def Local {κ : Type} (blk : ι → κ) (k : κ) (P : (∀ i, X i) → Prop) : Prop :=
  ∀ x y, Agree blk k x y → (P x ↔ P y)

def RelSplits {κ : Type} (blk : ι → κ) (Γ C : Set (∀ i, X i)) : Prop :=
  ∃ P : κ → (∀ i, X i) → Prop, (∀ k, Local blk k (P k)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∀ k, P k x

def SplitsS (r : Setoid ι) (C : Set (∀ i, X i)) : Prop := Splits (Quotient.mk r) C

theorem splits_meet {κ₁ κ₂ : Type} (b₁ : ι → κ₁) (b₂ : ι → κ₂) {C : Set (∀ i, X i)}
    (h₁ : Splits b₁ C) (h₂ : Splits b₂ C) : Splits (fun i => (b₁ i, b₂ i)) C := by
  intro y hy
  have hw : ∀ k₁, glue b₂ (fun k₂ => y (k₁, k₂)) ∈ C := fun k₁ => h₂ _ fun k₂ => hy (k₁, k₂)
  exact h₁ _ hw

end Defs

/-! ## A. The product hull: a canonical test for relative splitting -/

section Hull
variable {ι : Type} {X : ι → Type} {κ : Type}

/-- The product hull of `D` along `blk`: configurations whose every block agrees with some member. -/
def hull (blk : ι → κ) (D : Set (∀ i, X i)) : Set (∀ i, X i) :=
  {x | ∀ k, ∃ z ∈ D, Agree blk k x z}

theorem sub_hull (blk : ι → κ) (D : Set (∀ i, X i)) : D ⊆ hull blk D :=
  fun x hx _ => ⟨x, hx, fun _ _ => rfl⟩

theorem splits_hull (blk : ι → κ) (D : Set (∀ i, X i)) : Splits blk (hull blk D) := by
  intro y hy k
  obtain ⟨z, hz, hyz⟩ := hy k k
  exact ⟨z, hz, fun i hi => by simp only [glue, hi]; exact hyz i hi⟩

/-- **The hull is the least splitting superset.** -/
theorem hull_min (blk : ι → κ) {D E : Set (∀ i, X i)} (hE : Splits blk E) (hDE : D ⊆ E) :
    hull blk D ⊆ E := by
  intro x hx
  choose z hz hxz using hx
  have e : glue blk z = x := funext fun i => ((hxz (blk i)) i rfl).symm
  exact e ▸ hE z fun k => hDE (hz k)

theorem splits_of_local {blk : ι → κ} {P : κ → (∀ i, X i) → Prop} (hl : ∀ k, Local blk k (P k)) :
    Splits blk {x | ∀ k, P k x} := by
  intro y hy k
  exact ((hl k) _ _ (fun i hi => by simp [glue, hi])).2 (hy k k)

/-- **Canonical test.**  Relative splitting holds iff the product hull of `C ∩ Γ` adds no admitted
configuration outside `C`. -/
theorem relSplits_iff_hull (blk : ι → κ) (Γ C : Set (∀ i, X i)) :
    RelSplits blk Γ C ↔ ∀ x ∈ Γ, x ∈ hull blk (C ∩ Γ) → x ∈ C := by
  constructor
  · rintro ⟨P, hl, h⟩ x hx hh
    have hsub : C ∩ Γ ⊆ {x | ∀ k, P k x} := fun z ⟨hzC, hzΓ⟩ => (h z hzΓ).1 hzC
    exact (h x hx).2 (hull_min blk (splits_of_local hl) hsub hh)
  · intro h
    refine ⟨fun k x => ∃ z ∈ C ∩ Γ, Agree blk k x z, ?_, fun x hx => ⟨?_, fun hk => h x hx hk⟩⟩
    · intro k x y hxy
      constructor
      · rintro ⟨z, hz, hxz⟩; exact ⟨z, hz, fun i hi => (hxy i hi).symm.trans (hxz i hi)⟩
      · rintro ⟨z, hz, hyz⟩; exact ⟨z, hz, fun i hi => (hxy i hi).trans (hyz i hi)⟩
    · intro hxC k; exact ⟨x, ⟨hxC, hx⟩, fun _ _ => rfl⟩

/-- **When the admitted family itself splits, relative splitting is splitting of `C ∩ Γ`.** -/
theorem relSplits_iff_splits_inter {blk : ι → κ} {Γ C : Set (∀ i, X i)} (hΓ : Splits blk Γ) :
    RelSplits blk Γ C ↔ Splits blk (C ∩ Γ) := by
  rw [relSplits_iff_hull]
  constructor
  · intro h y hy
    have hg : glue blk y ∈ Γ := hΓ y fun k => (hy k).2
    have hh : glue blk y ∈ hull blk (C ∩ Γ) :=
      splits_hull blk _ y fun k => sub_hull blk _ (hy k)
    exact ⟨h _ hg hh, hg⟩
  · intro h x _ hh
    exact (hull_min blk h subset_rfl hh).1

/-- **The meet theorem returns relative to an admitted family that splits along both groupings.** -/
theorem relSplits_meet_of_splits {κ₁ κ₂ : Type} {b₁ : ι → κ₁} {b₂ : ι → κ₂} {Γ C : Set (∀ i, X i)}
    (hΓ₁ : Splits b₁ Γ) (hΓ₂ : Splits b₂ Γ) (h₁ : RelSplits b₁ Γ C) (h₂ : RelSplits b₂ Γ C) :
    RelSplits (fun i => (b₁ i, b₂ i)) Γ C :=
  (relSplits_iff_splits_inter (splits_meet b₁ b₂ hΓ₁ hΓ₂)).2
    (splits_meet b₁ b₂ ((relSplits_iff_splits_inter hΓ₁).1 h₁) ((relSplits_iff_splits_inter hΓ₂).1 h₂))

end Hull

namespace Correlated

abbrev Cfg := Fin 3 → Bool
def Γ : Set Cfg := {x | x 0 = x 1}
def g₁ : Fin 3 → Bool := fun i => decide (i = 1)
def g₂ : Fin 3 → Bool := fun i => decide (i = 0)

/-- The investigator's first answer cuts the correlation that defines `Γ`. -/
theorem Γ_not_splits_g₁ : ¬ Splits g₁ Γ := by
  intro h
  have := h (fun k => if k then ![true, true, true] else ![false, false, false]) (by
    intro k; cases k <;> simp [Γ])
  simp [Γ, glue, g₁] at this

/-- So does the second. -/
theorem Γ_not_splits_g₂ : ¬ Splits g₂ Γ := by
  intro h
  have := h (fun k => if k then ![true, true, true] else ![false, false, false]) (by
    intro k; cases k <;> simp [Γ])
  simp [Γ, glue, g₂] at this

end Correlated

/-! ## B. Without finitely many coordinates there need be no finest splitting -/

namespace Infinite

abbrev Cfg := ℕ → Bool

/-- Finitely supported configurations. -/
def C : Set Cfg := {x | {i | x i = true}.Finite}

theorem splits_of_finite {κ : Type} [Finite κ] (blk : ℕ → κ) : Splits blk C := by
  intro y hy
  refine (Set.finite_iUnion hy).subset ?_
  intro i hi
  exact Set.mem_iUnion.2 ⟨blk i, hi⟩

open Classical in
/-- A grouping whose blocks are all singletons-or-smaller cannot split `C`. -/
theorem not_splits_of_discrete (r : Setoid ℕ) (hr : ∀ {i j}, r i j → i = j) :
    ¬ SplitsS r C := by
  intro h
  have := h (fun q i => decide (Quotient.mk r i = q)) (by
    intro q
    refine Set.Subsingleton.finite ?_
    intro i hi j hj
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hi hj
    exact hr (Quotient.exact (hi.trans hj.symm)))
  apply Set.infinite_univ (α := ℕ)
  refine this.subset fun i _ => ?_
  simp [glue]

/-- **No finest splitting on infinitely many coordinates.** -/
theorem no_finest : ¬ ∃ r : Setoid ℕ, SplitsS r C ∧ ∀ s : Setoid ℕ, SplitsS s C → r ≤ s := by
  rintro ⟨r, hr, hmin⟩
  apply not_splits_of_discrete r _ hr
  intro i j hij
  let f : ℕ → Bool := fun k => decide (k = i)
  have : Finite (Quotient (Setoid.ker f)) := Finite.of_injective _ (Setoid.kerLift_injective f)
  have hs : SplitsS (Setoid.ker f) C := splits_of_finite _
  have := Setoid.le_def.1 (hmin _ hs) hij
  rw [Setoid.ker_def] at this
  simp only [f, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

end Infinite

/-! ## C. Conjunctive atoms: redundancy and interaction look alike -/

namespace Atoms

abbrev Cfg := Fin 2 → Bool

/-- A series route of two interrupters is interrupted (`false` = interrupts). -/
def route : Set Cfg := {x | x 0 = false ∨ x 1 = false}

/-- A balance-like parity coupling. -/
def parity : Set Cfg := {x | x 0 ≠ x 1}

theorem route_atom : ¬ Splits (id : Fin 2 → Fin 2) route := by
  intro h
  have := h (fun k => if k = 0 then ![true, false] else ![false, true]) (by
    intro k; fin_cases k <;> simp [route])
  simp [route, glue] at this

theorem parity_atom : ¬ Splits (id : Fin 2 → Fin 2) parity := by
  intro h
  have := h (fun k => if k = 0 then ![true, false] else ![false, true]) (by
    intro k; fin_cases k <;> simp [parity])
  simp [parity, glue] at this

/-- **The route's complement is a product**: the route is a disjunction of unary conditions. -/
theorem route_compl_splits : Splits (id : Fin 2 → Fin 2) routeᶜ := by
  intro y hy
  have h0 := hy 0
  have h1 := hy 1
  simp only [route, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, Bool.not_eq_false] at h0 h1 ⊢
  exact ⟨h0.1, h1.2⟩

/-- **Parity is neither a conjunction nor a disjunction of unary conditions.** -/
theorem parity_compl_not_splits : ¬ Splits (id : Fin 2 → Fin 2) parityᶜ := by
  intro h
  have := h (fun k => if k = 0 then ![true, true] else ![false, false]) (by
    intro k; fin_cases k <;> simp [parity])
  simp [parity, glue] at this

end Atoms

/-! ## D. One strong-monotonicity theorem for both feedback routes -/

section Feedback

/-- Verbatim from `Feedback.lean`. -/
structure SlopeAgg (F : ℝ → ℝ) (m : ℝ) : Prop where
  pos : 0 < m
  cont : Continuous F
  slope : ∀ s t : ℝ, s ≤ t → m * (t - s) ≤ F t - F s

namespace SlopeAgg
variable {F : ℝ → ℝ} {m : ℝ}

theorem injective (h : SlopeAgg F m) : Function.Injective F := by
  intro s t hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h.slope s t hlt.le; have := mul_pos h.pos (sub_pos.2 hlt); linarith
  · have := h.slope t s hlt.le; have := mul_pos h.pos (sub_pos.2 hlt); linarith

theorem surjective (h : SlopeAgg F m) : Function.Surjective F := by
  intro y
  have hm := h.pos
  set lo := -(|y - F 0| / m) - 1
  set hi := |y - F 0| / m + 1
  have hlo : lo ≤ 0 := by have := div_nonneg (abs_nonneg (y - F 0)) hm.le; linarith
  have hhi : 0 ≤ hi := by have := div_nonneg (abs_nonneg (y - F 0)) hm.le; linarith
  have e1 : m * (0 - lo) = |y - F 0| + m := by
    simp only [lo]; field_simp; ring
  have e2 : m * (hi - 0) = |y - F 0| + m := by
    simp only [hi]; field_simp; ring
  have a1 := h.slope lo 0 hlo
  have a2 := h.slope 0 hi hhi
  have b1 := neg_abs_le (y - F 0)
  have b2 := le_abs_self (y - F 0)
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith) h.cont.continuousOn
    (⟨by linarith, by linarith⟩ : y ∈ Set.Icc (F lo) (F hi))
  exact ⟨s, hs⟩

end SlopeAgg

variable {pool tgt : ℝ → ℝ} {m c h : ℝ}

/-- **Unified well-posedness.**  A target whose downward slope is at most `c` (`c = 0`: monotone;
`c = Λ`: any `Λ`-Lipschitz target) and `c h < m`. -/
theorem unified_exists_unique (hS : SlopeAgg pool m) (hc : Continuous tgt)
    (hdown : ∀ y y', y' ≤ y → -(c * (y - y')) ≤ tgt y - tgt y') (hh : 0 ≤ h) (hgain : c * h < m)
    (u : ℝ) : ∃! s, pool s = tgt (u - h * s) := by
  have hG : SlopeAgg (fun s => pool s - tgt (u - h * s)) (m - c * h) := by
    refine ⟨by linarith, hS.cont.sub (hc.comp (continuous_const.sub
      (continuous_const.mul continuous_id))), fun s t hst => ?_⟩
    have h1 := hS.slope s t hst
    have h2 := hdown (u - h * s) (u - h * t) (by nlinarith)
    have e : c * (u - h * s - (u - h * t)) = c * h * (t - s) := by ring
    rw [e] at h2
    nlinarith
  obtain ⟨s, hs⟩ := hG.surjective 0
  refine ⟨s, by simp only at hs; linarith, fun t ht => hG.injective ?_⟩
  simp only at hs ⊢
  linarith

/-- The investigator's monotone route is the case `c = 0`. -/
theorem monotone_route (hS : SlopeAgg pool m) (hm : Monotone tgt) (hc : Continuous tgt) (hh : 0 ≤ h)
    (u : ℝ) : ∃! s, pool s = tgt (u - h * s) :=
  unified_exists_unique (c := 0) hS hc (fun y y' hyy => by
    have := hm hyy; simp; linarith) hh (by simpa using hS.pos) u

theorem down_of_lip {Λ : ℝ} (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) :
    ∀ y y', y' ≤ y → -(Λ * (y - y')) ≤ tgt y - tgt y' := by
  intro y y' hyy
  have := hL y y'
  rw [abs_of_nonneg (sub_nonneg.2 hyy)] at this
  linarith [neg_abs_le (tgt y - tgt y')]

/-- **Small gain without a linear pool**: any pooled slope `m`, any `Λ`-Lipschitz target, `Λ h < m`. -/
theorem small_gain_nonlinear_pool {Λ : ℝ} (hS : SlopeAgg pool m)
    (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|) (hh : 0 ≤ h) (hgain : Λ * h < m) (u : ℝ) :
    ∃! s, pool s = tgt (u - h * s) := by
  have hc : Continuous tgt := by
    rcases le_or_gt Λ 0 with hΛ | hΛ
    · have : ∀ x y, tgt x = tgt y := fun x y => by
        have := hL x y
        have := abs_nonneg (tgt x - tgt y)
        have := mul_nonpos_of_nonpos_of_nonneg hΛ (abs_nonneg (x - y))
        exact sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))
      have e : tgt = fun _ => tgt 0 := funext fun x => this x 0
      rw [e]; exact continuous_const
    · refine Metric.continuous_iff.2 fun b ε hε => ⟨ε / Λ, div_pos hε hΛ, fun a ha => ?_⟩
      rw [Real.dist_eq] at ha ⊢
      calc |tgt a - tgt b| ≤ Λ * |a - b| := hL a b
        _ < Λ * (ε / Λ) := mul_lt_mul_of_pos_left ha hΛ
        _ = ε := by field_simp
  exact unified_exists_unique hS hc (down_of_lip hL) hh hgain u

/-- The investigator's small-gain route (linear pool `k s`) is a special case. -/
theorem small_gain_route {Λ k : ℝ} (hk : 0 < k) (hL : ∀ x y, |tgt x - tgt y| ≤ Λ * |x - y|)
    (hh : 0 ≤ h) (hgain : Λ * h < k) (u : ℝ) : ∃! s, k * s = tgt (u - h * s) :=
  small_gain_nonlinear_pool (pool := fun s => k * s)
    ⟨hk, continuous_const.mul continuous_id, fun s t _ => by ring_nf; rfl⟩ hL hh hgain u

end Feedback

/-! ## E. `PivotalUnder` versus Halpern–Pearl -/

section Contribution
variable {ι : Type} {X : ι → Type}

def OnlyAt (i : ι) (x x' : ∀ i, X i) : Prop := ∀ j, j ≠ i → x j = x' j

def Pivotal (Γ C : Set (∀ i, X i)) (i : ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ x' ∈ Γ, OnlyAt i x x' ∧ x' ∉ C

def PivotalUnder (Γ C : Set (∀ i, X i)) (i : ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ w, w i = x i ∧ Pivotal Γ C i w

/-- **`PivotalUnder` reads the actual configuration only through the value `x i`.** -/
theorem pivotalUnder_reads_only_value {Γ C : Set (∀ i, X i)} {i : ι} {x x' : ∀ i, X i}
    (hx : x ∈ Γ ∩ C) (hx' : x' ∈ Γ ∩ C) (e : x i = x' i) :
    PivotalUnder Γ C i x ↔ PivotalUnder Γ C i x' := by
  constructor
  · rintro ⟨-, -, w, hw, hp⟩; exact ⟨hx'.1, hx'.2, w, hw.trans e, hp⟩
  · rintro ⟨-, -, w, hw, hp⟩; exact ⟨hx.1, hx.2, w, hw.trans e.symm, hp⟩

end Contribution

namespace Redundant

abbrev Cfg := Fin 3 → Bool
def Γ : Set Cfg := Set.univ
/-- `x₁ ∨ (x₀ ∧ x₂)`. -/
def C : Set Cfg := {x | x 1 = true ∨ (x 0 = true ∧ x 2 = true)}
/-- Actual: `x₀ = 1, x₁ = 1, x₂ = 0` — `C` holds because of `x₁`; the `x₀ ∧ x₂` disjunct is idle. -/
def act : Cfg := ![true, true, false]

theorem under : PivotalUnder Γ C 0 act := by
  refine ⟨trivial, Or.inl rfl, ![true, false, true], rfl, trivial, Or.inr ⟨rfl, rfl⟩,
    ![false, false, true], trivial, ?_, ?_⟩
  · intro j hj; fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
  · simp [C]

theorem not_butfor : ¬ Pivotal Γ C 0 act := by
  rintro ⟨-, -, x', -, hx', hn⟩
  exact hn (Or.inl ((hx' 1 (by decide)).symm))

/-- **Every witnessing contingency fails HP's AC2(b)**: restoring the actual value of `x₂` while
keeping the contingency on `x₁` (the sub-contingency `W' = {x₁}`) breaks `C` with `x₀` at its actual
value.  So `x₀ = 1` is not an HP actual cause (original or updated), though it is `PivotalUnder`. -/
theorem no_hp_contingency (w : Cfg) (_h0 : w 0 = act 0) (_hw : w ∈ C)
    (hflip : Function.update w 0 false ∉ C) :
    (fun j => if j = 1 then w 1 else act j) ∉ C := by
  have h1 : w 1 = false := by
    by_contra h1
    apply hflip
    left; simpa [Function.update] using h1
  simp [C, act, h1]

end Redundant

/-! ## F. Kernels -/

namespace Kernels

structure Sys (S X : Type) where
  adm : Set S
  step : S → X → S → Prop

variable {S X : Type} (T : Sys S X)

def pre (K : Set S) : Set S := {s | s ∈ T.adm ∧ ∃ x s', T.step s x s' ∧ s' ∈ K}

def formedN : ℕ → Set S
  | 0 => T.adm
  | n + 1 => pre T (formedN n)

def ViabDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∃ x s', T.step s x s' ∧ s' ∈ D
def Viab : Set S := ⋃₀ {D | ViabDomain T D}

/-- The investigator's `InvDomain`: every input has *some* admissible response. -/
def InvDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∀ x, ∃ s', T.step s x s' ∧ s' ∈ D

/-- Aubin's invariance: *every* response to every input stays inside. -/
def AubinInvDomain (D : Set S) : Prop := D ⊆ T.adm ∧ ∀ s ∈ D, ∀ x s', T.step s x s' → s' ∈ D

/-- One admitted condition with an admissible and an inadmissible response. -/
def T₀ : Sys Bool Unit := ⟨{true}, fun _ _ _ => True⟩

theorem inv_not_aubin : InvDomain T₀ {true} ∧ ¬ ∃ D, AubinInvDomain T₀ D ∧ true ∈ D := by
  refine ⟨⟨subset_rfl, fun s hs _ => ⟨true, trivial, rfl⟩⟩, ?_⟩
  rintro ⟨D, hD, ht⟩
  have := hD.1 (hD.2 true ht () false trivial)
  simp [T₀] at this

/-- A root that can choose any countdown length; `some 0` is deadlocked. -/
def stepI : Option ℕ → Unit → Option ℕ → Prop
  | none, _, some _ => True
  | some (n + 1), _, some m => m = n
  | _, _, _ => False

def T₁ : Sys (Option ℕ) Unit := ⟨Set.univ, stepI⟩

theorem some_formed : ∀ k n, k ≤ n → some n ∈ formedN T₁ k
  | 0, _, _ => trivial
  | k + 1, n, h => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨trivial, (), some m, rfl, some_formed k m (by omega)⟩

theorem root_formed : ∀ k, (none : Option ℕ) ∈ formedN T₁ k
  | 0 => trivial
  | k + 1 => ⟨trivial, (), some k, trivial, some_formed k k le_rfl⟩

theorem not_viab_some {D : Set (Option ℕ)} (hD : ViabDomain T₁ D) : ∀ n, some n ∉ D
  | 0, h => by
    obtain ⟨_, s', hs, -⟩ := hD.2 _ h
    cases s' <;> exact hs
  | n + 1, h => by
    obtain ⟨_, s', hs, hs'⟩ := hD.2 _ h
    cases s' with
    | none => exact hs
    | some m => exact not_viab_some hD n (by rw [show n = m from hs.symm]; exact hs')

/-- **Formed to every finite depth, yet not viable**: `Viab ⊊ ⋂ formedN` without finiteness. -/
theorem root_formed_not_viab :
    (none : Option ℕ) ∈ ⋂ n, formedN T₁ n ∧ (none : Option ℕ) ∉ Viab T₁ := by
  refine ⟨Set.mem_iInter.2 root_formed, ?_⟩
  rintro ⟨D, hD, hn⟩
  obtain ⟨_, s', hs, hs'⟩ := hD.2 _ hn
  cases s' with
  | none => exact hs
  | some m => exact not_viab_some hD m hs'

end Kernels

end B3A08.Critic
