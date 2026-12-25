import Mathlib
import CascadeMemory.Form.Splits.RelativeSplits
import CascadeMemory.Form.Splits.CrossedCuts
import CascadeMemory.Form.Splits.Hull.ProductHull

open Cascade.Form.Splits (Agree RelSplits)


/-!
# Deciding between rival AND and OR roots

Configurations form a type `Ω`; a two-block cut is given by two *views*
`π₁ : Ω → U`, `π₂ : Ω → V` (for a product `U × V`, the projections; for configurations
`∀ i, X i` and a cut `blk : ι → Bool`, the restrictions to the two blocks).
An *AND completion* of a partial verdict `(Γ, T)` is a pair `f : U → Bool`, `g : V → Bool`
with `T y = f (π₁ y) && g (π₂ y)` for every admitted `y`; an *OR completion* uses `||`.

1. Forced verdicts: `and_forced_pass`, `and_forced_fail`, `or_forced_fail`, `or_forced_pass`.  For the projections of
   a product the hull is a rectangle (`TwoBlock.hull_eq`).
2. The one-case criterion: `decides_single_iff_forced`, `decides_single_iff`, and in the
   vocabulary of `RelSplits` and `ProductHull` for cuts given by a cell map,
   `Blocks.cell_decides_single_iff`. Suppose AND and OR completions both exist. A hole `x` (`x ∉ Γ`) is of
   *type I* if every AND completion passes it and every OR completion fails it, of *type II* if every AND
   completion fails it and every OR completion passes it, and *forced-opposite* if it is of one of these types;
   `x` decides alone iff it is forced-opposite (`decides_single_iff_forced`).
3. Equivalences: with a hull test (`andRoot_iff_hull`); with `RelSplits` and `Cascade.Form.Splits.ProductHull.hull`
   (`Blocks.andRoot_iff_relSplits`, `Blocks.orRoot_iff_relSplits`, `Blocks.hull_iff`); with
   `Cascade.Form.Splits.RelativeSplit.AndSplit1` and `OrSplit2` (`ThreeCoords.andSplit1_iff`,
   `ThreeCoords.orSplit2_iff`).
4. Given one admitted change of verdict that keeps the second OR view and one that keeps the first, the three
   configurations that mix them decide, if they fit together along the AND views (`triple_decides`).  Two cuts with
   nonempty blocks have two nonempty cells diagonally opposite (`Blocks.diagonal_step`).
5. If the two views determine the configuration, an AND completion exists, some change of verdict keeps the second view,
   and a hole lies in the hull of the admitted successes, then the first view takes three values (`three_values_fst`).
   On `X1 × X2 × X3` with AND along `1 | 23` and OR along `2 | 13`, a type I hole and flips at coordinates 1 and 2 force
   three values in `X1` and in `X2` (`EmptyCell.three_values_of_typeI`).
6. Examples: `Examples.Pump.hole_1001_decides` (a type I hole decides alone);
   `Examples.Sharpness.no_pair_decides`, `no_forced_opposite`, `triple_decides` (ternary rival:
   no pair decides, no hole is forced-opposite, a triple decides).
-/

namespace Cascade.Form.Splits.RivalRoots

open Classical

section Views

variable {Ω U V : Type*}

/-- Admitted successes. -/
def Yes (Γ : Set Ω) (T : Ω → Bool) : Set Ω := {y | y ∈ Γ ∧ T y = true}

/-- Admitted failures. -/
def No (Γ : Set Ω) (T : Ω → Bool) : Set Ω := {y | y ∈ Γ ∧ T y = false}

theorem yes_not (Γ : Set Ω) (T : Ω → Bool) : Yes Γ (fun y => !T y) = No Γ T := by
  ext y; simp [Yes, No]

theorem no_not (Γ : Set Ω) (T : Ω → Bool) : No Γ (fun y => !T y) = Yes Γ T := by
  ext y; simp [Yes, No]

variable (π₁ : Ω → U) (π₂ : Ω → V)

/-- Two-view hull of `D`: the configurations whose first view is the first view of a
member of `D` and whose second view is the second view of a (possibly different) member. -/
def hull (D : Set Ω) : Set Ω := {x | (∃ z ∈ D, π₁ z = π₁ x) ∧ ∃ z ∈ D, π₂ z = π₂ x}

theorem subset_hull (D : Set Ω) : D ⊆ hull π₁ π₂ D := fun x hx => ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩

/-- `(f, g)` is an AND completion of `(Γ, T)` along the views. -/
def AndFits (Γ : Set Ω) (T : Ω → Bool) (f : U → Bool) (g : V → Bool) : Prop :=
  ∀ y ∈ Γ, T y = (f (π₁ y) && g (π₂ y))

/-- `(p, q)` is an OR completion of `(Γ, T)` along the views. -/
def OrFits (Γ : Set Ω) (T : Ω → Bool) (p : U → Bool) (q : V → Bool) : Prop :=
  ∀ y ∈ Γ, T y = (p (π₁ y) || q (π₂ y))

/-- Some AND completion exists (relative AND split). -/
def AndRoot (Γ : Set Ω) (T : Ω → Bool) : Prop := ∃ f g, AndFits π₁ π₂ Γ T f g

/-- Some OR completion exists (relative OR split). -/
def OrRoot (Γ : Set Ω) (T : Ω → Bool) : Prop := ∃ p q, OrFits π₁ π₂ Γ T p q

/-- `K1`: first views of admitted failures whose second view is the second view of an
admitted success. -/
def K1 (Γ : Set Ω) (T : Ω → Bool) : Set U :=
  {u | ∃ z ∈ No Γ T, π₁ z = u ∧ ∃ y ∈ Yes Γ T, π₂ y = π₂ z}

/-- `K2`: symmetric to `K1`. -/
def K2 (Γ : Set Ω) (T : Ω → Bool) : Set V :=
  {v | ∃ z ∈ No Γ T, π₂ z = v ∧ ∃ y ∈ Yes Γ T, π₁ y = π₁ z}

/-- `L1`: first views of admitted successes whose second view is the second view of an
admitted failure (the OR dual of `K1`). -/
def L1 (Γ : Set Ω) (T : Ω → Bool) : Set U :=
  {u | ∃ z ∈ Yes Γ T, π₁ z = u ∧ ∃ y ∈ No Γ T, π₂ y = π₂ z}

/-- `L2`: symmetric to `L1`. -/
def L2 (Γ : Set Ω) (T : Ω → Bool) : Set V :=
  {v | ∃ z ∈ Yes Γ T, π₂ z = v ∧ ∃ y ∈ No Γ T, π₁ y = π₁ z}

/-- The two views determine the configuration. -/
def JointlyInjective : Prop := ∀ x y : Ω, π₁ x = π₁ y → π₂ x = π₂ y → x = y

variable {π₁ π₂}

theorem L1_eq (Γ : Set Ω) (T : Ω → Bool) : L1 π₁ π₂ Γ T = K1 π₁ π₂ Γ (fun y => !T y) := by
  simp only [L1, K1, yes_not, no_not]

theorem L2_eq (Γ : Set Ω) (T : Ω → Bool) : L2 π₁ π₂ Γ T = K2 π₁ π₂ Γ (fun y => !T y) := by
  simp only [L2, K2, yes_not, no_not]

theorem orFits_iff {Γ : Set Ω} {T : Ω → Bool} {p : U → Bool} {q : V → Bool} :
    OrFits π₁ π₂ Γ T p q ↔ AndFits π₁ π₂ Γ (fun y => !T y) (fun u => !p u) (fun v => !q v) := by
  constructor
  · intro h y hy
    have := h y hy
    show (!T y) = (!p (π₁ y) && !q (π₂ y))
    cases hT : T y <;> cases hp : p (π₁ y) <;> cases hq : q (π₂ y) <;> simp_all
  · intro h y hy
    have : (!T y) = (!p (π₁ y) && !q (π₂ y)) := h y hy
    cases hT : T y <;> cases hp : p (π₁ y) <;> cases hq : q (π₂ y) <;> simp_all

theorem orRoot_iff {Γ : Set Ω} {T : Ω → Bool} :
    OrRoot π₁ π₂ Γ T ↔ AndRoot π₁ π₂ Γ (fun y => !T y) := by
  constructor
  · rintro ⟨p, q, h⟩; exact ⟨_, _, orFits_iff.1 h⟩
  · rintro ⟨f, g, h⟩
    refine ⟨fun u => !f u, fun v => !g v, orFits_iff.2 ?_⟩
    simpa using h

/-! ### The two-view hull test -/

theorem andRoot_iff_hull {Γ : Set Ω} {T : Ω → Bool} :
    AndRoot π₁ π₂ Γ T ↔ ∀ x ∈ Γ, x ∈ hull π₁ π₂ (Yes Γ T) → T x = «true» := by
  constructor
  · rintro ⟨f, g, h⟩ x hx ⟨⟨z, ⟨hzΓ, hzT⟩, hz⟩, ⟨w, ⟨hwΓ, hwT⟩, hw⟩⟩
    have e1 := h z hzΓ
    have e2 := h w hwΓ
    rw [hzT, hz] at e1
    rw [hwT, hw] at e2
    rw [h x hx]
    have a : f (π₁ x) = «true» := by
      revert e1; cases f (π₁ x) <;> simp
    have b : g (π₂ x) = «true» := by
      revert e2; cases g (π₂ x) <;> simp
    rw [a, b]; rfl
  · intro h
    refine ⟨fun u => decide (∃ z ∈ Yes Γ T, π₁ z = u),
      fun v => decide (∃ z ∈ Yes Γ T, π₂ z = v), fun y hy => ?_⟩
    cases hT : T y
    · symm
      rw [Bool.and_eq_false_iff]
      by_contra hc
      push_neg at hc
      simp only [ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hc
      have := h y hy ⟨hc.1, hc.2⟩
      rw [hT] at this; exact Bool.false_ne_true this
    · symm
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨y, ⟨hy, hT⟩, rfl⟩, ⟨y, ⟨hy, hT⟩, rfl⟩⟩

theorem orRoot_iff_hull {Γ : Set Ω} {T : Ω → Bool} :
    OrRoot π₁ π₂ Γ T ↔ ∀ x ∈ Γ, x ∈ hull π₁ π₂ (No Γ T) → T x = «false» := by
  rw [orRoot_iff, andRoot_iff_hull, yes_not]
  simp

/-! ### 1. Forced verdicts -/

theorem and_forced_pass {Γ : Set Ω} {T : Ω → Bool} (hA : AndRoot π₁ π₂ Γ T) (x : Ω) :
    (∀ f g, AndFits π₁ π₂ Γ T f g → (f (π₁ x) && g (π₂ x)) = true) ↔
      x ∈ hull π₁ π₂ (Yes Γ T) := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := hA
    have hfit : AndFits π₁ π₂ Γ T (fun u => f u && decide (∃ z ∈ Yes Γ T, π₁ z = u))
        (fun v => g v && decide (∃ z ∈ Yes Γ T, π₂ z = v)) := by
      intro y hy
      cases hT : T y
      · have e := hfg y hy
        rw [hT] at e
        have h0 : (f (π₁ y) && g (π₂ y)) = «false» := e.symm
        rw [Bool.and_eq_false_iff] at h0
        rcases h0 with h1 | h1 <;> simp [h1]
      · have e := hfg y hy
        rw [hT] at e
        have d1 : decide (∃ z ∈ Yes Γ T, π₁ z = π₁ y) = «true» :=
          decide_eq_true ⟨y, ⟨hy, hT⟩, rfl⟩
        have d2 : decide (∃ z ∈ Yes Γ T, π₂ z = π₂ y) = «true» :=
          decide_eq_true ⟨y, ⟨hy, hT⟩, rfl⟩
        simp only [d1, d2, Bool.and_true]; exact e
    have := h _ _ hfit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.2, this.2.2⟩
  · intro hx f g hfg
    obtain ⟨⟨z, ⟨hzΓ, hzT⟩, hz⟩, ⟨w, ⟨hwΓ, hwT⟩, hw⟩⟩ := hx
    have e1 := hfg z hzΓ
    have e2 := hfg w hwΓ
    rw [hzT, hz] at e1
    rw [hwT, hw] at e2
    have a : f (π₁ x) = «true» := by revert e1; cases f (π₁ x) <;> simp
    have b : g (π₂ x) = «true» := by revert e2; cases g (π₂ x) <;> simp
    rw [a, b]; rfl

theorem and_forced_fail {Γ : Set Ω} {T : Ω → Bool} (hinj : JointlyInjective π₁ π₂)
    (hA : AndRoot π₁ π₂ Γ T) {x : Ω} (hx : x ∉ Γ) :
    (∀ f g, AndFits π₁ π₂ Γ T f g → (f (π₁ x) && g (π₂ x)) = false) ↔
      π₁ x ∈ K1 π₁ π₂ Γ T ∨ π₂ x ∈ K2 π₁ π₂ Γ T := by
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    have hfit : AndFits π₁ π₂ Γ T (fun u => decide ((∃ z ∈ Yes Γ T, π₁ z = u) ∨ u = π₁ x))
        (fun v => decide ((∃ z ∈ Yes Γ T, π₂ z = v) ∨ v = π₂ x)) := by
      intro y hy
      cases hT : T y
      · symm
        rw [Bool.and_eq_false_iff]
        by_contra hc
        push_neg at hc
        simp only [ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hc
        obtain ⟨c1 | c1, c2 | c2⟩ := hc
        · have := andRoot_iff_hull.1 hA y hy ⟨c1, c2⟩
          rw [hT] at this; exact Bool.false_ne_true this
        · obtain ⟨w, hw, hw'⟩ := c1
          exact h2 ⟨y, ⟨hy, hT⟩, c2, w, hw, hw'⟩
        · obtain ⟨w, hw, hw'⟩ := c2
          exact h1 ⟨y, ⟨hy, hT⟩, c1, w, hw, hw'⟩
        · exact hx (hinj y x c1 c2 ▸ hy)
      · symm
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Or.inl ⟨y, ⟨hy, hT⟩, rfl⟩, Or.inl ⟨y, ⟨hy, hT⟩, rfl⟩⟩
    have := h _ _ hfit
    simp at this
  · rintro (⟨z, ⟨hzΓ, hzT⟩, hz, y, ⟨hyΓ, hyT⟩, hy⟩ | ⟨z, ⟨hzΓ, hzT⟩, hz, y, ⟨hyΓ, hyT⟩, hy⟩)
      f g hfg
    · have e1 := hfg z hzΓ
      have e2 := hfg y hyΓ
      rw [hzT, hz] at e1
      rw [hyT, hy] at e2
      have b : g (π₂ z) = «true» := by revert e2; cases g (π₂ z) <;> simp
      rw [b, Bool.and_true] at e1
      rw [← e1]; simp
    · have e1 := hfg z hzΓ
      have e2 := hfg y hyΓ
      rw [hzT, hz] at e1
      rw [hyT, hy] at e2
      have a : f (π₁ z) = «true» := by revert e2; cases f (π₁ z) <;> simp
      rw [a, Bool.true_and] at e1
      rw [← e1]; simp

theorem or_forced_fail {Γ : Set Ω} {T : Ω → Bool} (hO : OrRoot π₁ π₂ Γ T) (x : Ω) :
    (∀ p q, OrFits π₁ π₂ Γ T p q → (p (π₁ x) || q (π₂ x)) = false) ↔
      x ∈ hull π₁ π₂ (No Γ T) := by
  rw [← yes_not, ← and_forced_pass (orRoot_iff.1 hO)]
  constructor
  · intro h f g hfg
    have := h (fun u => !f u) (fun v => !g v) (orFits_iff.2 (by simpa using hfg))
    revert this; cases f (π₁ x) <;> cases g (π₂ x) <;> simp
  · intro h p q hpq
    have := h _ _ (orFits_iff.1 hpq)
    revert this; cases p (π₁ x) <;> cases q (π₂ x) <;> simp

theorem or_forced_pass {Γ : Set Ω} {T : Ω → Bool} (hinj : JointlyInjective π₁ π₂)
    (hO : OrRoot π₁ π₂ Γ T) {x : Ω} (hx : x ∉ Γ) :
    (∀ p q, OrFits π₁ π₂ Γ T p q → (p (π₁ x) || q (π₂ x)) = true) ↔
      π₁ x ∈ L1 π₁ π₂ Γ T ∨ π₂ x ∈ L2 π₁ π₂ Γ T := by
  rw [L1_eq, L2_eq, ← and_forced_fail hinj (orRoot_iff.1 hO) hx]
  constructor
  · intro h f g hfg
    have := h (fun u => !f u) (fun v => !g v) (orFits_iff.2 (by simpa using hfg))
    revert this; cases f (π₁ x) <;> cases g (π₂ x) <;> simp
  · intro h p q hpq
    have := h _ _ (orFits_iff.1 hpq)
    revert this; cases p (π₁ x) <;> cases q (π₂ x) <;> simp

/-! ### Values of the first view that a completion needs -/

theorem AndFits.accepts_two {Γ : Set Ω} {T : Ω → Bool} {f : U → Bool} {g : V → Bool} (hA : AndFits π₁ π₂ Γ T f g)
    (hinj : JointlyInjective π₁ π₂) {x : Ω} (hx : x ∉ Γ) (hH : x ∈ hull π₁ π₂ (Yes Γ T)) :
    ∃ u v, u ≠ v ∧ f u = true ∧ f v = «true» := by
  obtain ⟨⟨y, ⟨hy, ty⟩, e⟩, ⟨z, ⟨hz, tz⟩, e'⟩⟩ := hH
  have a := hA y hy
  have b := hA z hz
  rw [ty, eq_comm, Bool.and_eq_true] at a
  rw [tz, eq_comm, Bool.and_eq_true] at b
  exact ⟨π₁ x, π₁ z, fun h => hx (hinj z x h.symm e' ▸ hz), e ▸ a.1, b.1⟩

theorem AndFits.rejects_one {Γ : Set Ω} {T : Ω → Bool} {f : U → Bool} {g : V → Bool} (hA : AndFits π₁ π₂ Γ T f g)
    (hF : ∃ y ∈ Γ, ∃ z ∈ Γ, π₂ y = π₂ z ∧ T y ≠ T z) : ∃ w, f w = «false» := by
  obtain ⟨y, hy, z, hz, e, hne⟩ := hF
  by_contra! hc
  exact hne (by rw [hA y hy, hA z hz, e, Bool.eq_true_of_not_eq_false (hc _), Bool.eq_true_of_not_eq_false (hc _)])

theorem three_values_fst {Γ : Set Ω} {T : Ω → Bool} (hinj : JointlyInjective π₁ π₂) (hA : AndRoot π₁ π₂ Γ T)
    (hF : ∃ y ∈ Γ, ∃ z ∈ Γ, π₂ y = π₂ z ∧ T y ≠ T z) {x : Ω} (hx : x ∉ Γ) (hH : x ∈ hull π₁ π₂ (Yes Γ T)) :
    ∃ u v w : U, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨f, g, hA⟩ := hA
  obtain ⟨u, v, huv, hu, hv⟩ := hA.accepts_two hinj hx hH
  obtain ⟨w, hw⟩ := hA.rejects_one hF
  exact ⟨u, v, w, huv, by rintro rfl; simp_all, by rintro rfl; simp_all⟩

end Views

/-! ### The projections of a product -/

namespace TwoBlock

variable {U V : Type*}

theorem hull_eq (D : Set (U × V)) :
    hull Prod.fst Prod.snd D = (Prod.fst '' D) ×ˢ (Prod.snd '' D) := by
  ext x; simp [hull, Set.mem_prod]

theorem jointlyInjective : JointlyInjective (Prod.fst : U × V → U) Prod.snd :=
  fun _ _ h1 h2 => Prod.ext h1 h2

end TwoBlock

/-! ### 2. Decision by one new case -/

section Decision

variable {Ω U V U' V' : Type*} (π₁ : Ω → U) (π₂ : Ω → V) (ρ₁ : Ω → U') (ρ₂ : Ω → V')

/-- `S` *decides* between an AND root along `(π₁, π₂)` and an OR root along `(ρ₁, ρ₂)`:
no total verdict agreeing with `T` on `Γ` keeps both roots on `Γ ∪ S`. -/
def Decides (Γ : Set Ω) (T : Ω → Bool) (S : Set Ω) : Prop :=
  ∀ T' : Ω → Bool, (∀ y ∈ Γ, T' y = T y) →
    ¬ (AndRoot π₁ π₂ (Γ ∪ S) T' ∧ OrRoot ρ₁ ρ₂ (Γ ∪ S) T')

variable {π₁ π₂ ρ₁ ρ₂}

theorem andFits_union {Γ S : Set Ω} {T T' : Ω → Bool} (hT : ∀ y ∈ Γ, T' y = T y)
    {f : U → Bool} {g : V → Bool} :
    AndFits π₁ π₂ (Γ ∪ S) T' f g ↔
      AndFits π₁ π₂ Γ T f g ∧ ∀ s ∈ S, T' s = (f (π₁ s) && g (π₂ s)) := by
  constructor
  · intro h
    exact ⟨fun y hy => (hT y hy).symm.trans (h y (Or.inl hy)), fun s hs => h s (Or.inr hs)⟩
  · rintro ⟨h1, h2⟩ y (hy | hy)
    · exact (hT y hy).trans (h1 y hy)
    · exact h2 y hy

theorem orFits_union {Γ S : Set Ω} {T T' : Ω → Bool} (hT : ∀ y ∈ Γ, T' y = T y)
    {p : U' → Bool} {q : V' → Bool} :
    OrFits ρ₁ ρ₂ (Γ ∪ S) T' p q ↔
      OrFits ρ₁ ρ₂ Γ T p q ∧ ∀ s ∈ S, T' s = (p (ρ₁ s) || q (ρ₂ s)) := by
  constructor
  · intro h
    exact ⟨fun y hy => (hT y hy).symm.trans (h y (Or.inl hy)), fun s hs => h s (Or.inr hs)⟩
  · rintro ⟨h1, h2⟩ y (hy | hy)
    · exact (hT y hy).trans (h1 y hy)
    · exact h2 y hy

theorem decides_single_iff_forced {Γ : Set Ω} {T : Ω → Bool} (hA : AndRoot π₁ π₂ Γ T)
    (hO : OrRoot ρ₁ ρ₂ Γ T) {x : Ω} (hx : x ∉ Γ) :
    Decides π₁ π₂ ρ₁ ρ₂ Γ T {x} ↔
      ((∀ f g, AndFits π₁ π₂ Γ T f g → (f (π₁ x) && g (π₂ x)) = true) ∧
        (∀ p q, OrFits ρ₁ ρ₂ Γ T p q → (p (ρ₁ x) || q (ρ₂ x)) = false)) ∨
      ((∀ f g, AndFits π₁ π₂ Γ T f g → (f (π₁ x) && g (π₂ x)) = false) ∧
        (∀ p q, OrFits ρ₁ ρ₂ Γ T p q → (p (ρ₁ x) || q (ρ₂ x)) = true)) := by
  constructor
  · intro hD
    have key : ∀ b : Bool, ¬ ((∃ f g, AndFits π₁ π₂ Γ T f g ∧ (f (π₁ x) && g (π₂ x)) = b) ∧
        (∃ p q, OrFits ρ₁ ρ₂ Γ T p q ∧ (p (ρ₁ x) || q (ρ₂ x)) = b)) := by
      rintro b ⟨⟨f, g, hf, hfb⟩, ⟨p, q, hp, hpb⟩⟩
      have hT : ∀ y ∈ Γ, (fun y => if y = x then b else T y) y = T y := by
        intro y hy
        have : y ≠ x := fun h => hx (h ▸ hy)
        simp [this]
      refine hD _ hT ⟨⟨f, g, (andFits_union hT).2 ⟨hf, ?_⟩⟩, ⟨p, q, (orFits_union hT).2 ⟨hp, ?_⟩⟩⟩
      · intro s hs; rw [Set.mem_singleton_iff] at hs; subst hs; simp [hfb]
      · intro s hs; rw [Set.mem_singleton_iff] at hs; subst hs; simp [hpb]
    obtain ⟨f0, g0, hf0⟩ := hA
    obtain ⟨p0, q0, hp0⟩ := hO
    by_cases hAP : ∀ f g, AndFits π₁ π₂ Γ T f g → (f (π₁ x) && g (π₂ x)) = true
    · left
      refine ⟨hAP, fun p q hp => ?_⟩
      by_contra hne
      exact key true ⟨⟨f0, g0, hf0, hAP _ _ hf0⟩,
        ⟨p, q, hp, by revert hne; cases (p (ρ₁ x) || q (ρ₂ x)) <;> simp⟩⟩
    · right
      simp only [not_forall, Bool.not_eq_true] at hAP
      obtain ⟨f1, g1, hf1, hv1⟩ := hAP
      have hOP : ∀ p q, OrFits ρ₁ ρ₂ Γ T p q → (p (ρ₁ x) || q (ρ₂ x)) = «true» := by
        intro p q hp
        by_contra hne
        exact key false ⟨⟨f1, g1, hf1, hv1⟩, ⟨p, q, hp, by simpa using hne⟩⟩
      refine ⟨fun f g hf => ?_, hOP⟩
      by_contra hne
      exact key true ⟨⟨f, g, hf, by simpa using hne⟩, ⟨p0, q0, hp0, hOP _ _ hp0⟩⟩
  · rintro (⟨hAP, hOF⟩ | ⟨hAF, hOP⟩) T' hT' ⟨⟨f, g, hfg⟩, ⟨p, q, hpq⟩⟩ <;>
    · obtain ⟨hf, hf'⟩ := (andFits_union hT').1 hfg
      obtain ⟨hp, hp'⟩ := (orFits_union hT').1 hpq
      have e1 := hf' x rfl
      have e2 := hp' x rfl
      first
        | (rw [hAP f g hf] at e1; rw [hOF p q hp] at e2; rw [e1] at e2; exact Bool.noConfusion e2)
        | (rw [hAF f g hf] at e1; rw [hOP p q hp] at e2; rw [e1] at e2; exact Bool.noConfusion e2)

theorem decides_single_iff {Γ : Set Ω} {T : Ω → Bool} (hP : JointlyInjective π₁ π₂)
    (hQ : JointlyInjective ρ₁ ρ₂) (hA : AndRoot π₁ π₂ Γ T) (hO : OrRoot ρ₁ ρ₂ Γ T)
    {x : Ω} (hx : x ∉ Γ) :
    Decides π₁ π₂ ρ₁ ρ₂ Γ T {x} ↔
      (x ∈ hull π₁ π₂ (Yes Γ T) ∧ x ∈ hull ρ₁ ρ₂ (No Γ T)) ∨
      ((π₁ x ∈ K1 π₁ π₂ Γ T ∨ π₂ x ∈ K2 π₁ π₂ Γ T) ∧
        (ρ₁ x ∈ L1 ρ₁ ρ₂ Γ T ∨ ρ₂ x ∈ L2 ρ₁ ρ₂ Γ T)) := by
  rw [decides_single_iff_forced hA hO hx, and_forced_pass hA, or_forced_fail hO,
    and_forced_fail hP hA hx, or_forced_pass hQ hO hx]

theorem triple_decides {Γ : Set Ω} {T : Ω → Bool} {n y n' y' u v w : Ω}
    (hn : n ∈ Γ) (hy : y ∈ Γ) (hn' : n' ∈ Γ) (hy' : y' ∈ Γ)
    (tn : T n = false) (ty : T y = true) (tn' : T n' = false) (ty' : T y' = true)
    (e : ρ₂ y = ρ₂ n) (e' : ρ₁ y' = ρ₁ n')
    (hw : ρ₁ w = ρ₁ n ∧ ρ₂ w = ρ₂ n') (hu : ρ₁ u = ρ₁ n ∧ ρ₂ u = ρ₂ y') (hv : ρ₁ v = ρ₁ y ∧ ρ₂ v = ρ₂ n')
    (h₁ : π₁ w = π₁ u) (h₂ : π₂ w = π₂ v) : Decides π₁ π₂ ρ₁ ρ₂ Γ T {w, u, v} := by
  rintro T' hT ⟨⟨f, g, hf⟩, p, q, hp⟩
  have a1 := (hT n hn).symm.trans (hp n (.inl hn))
  have a2 := (hT y hy).symm.trans (hp y (.inl hy))
  have a3 := (hT n' hn').symm.trans (hp n' (.inl hn'))
  have a4 := (hT y' hy').symm.trans (hp y' (.inl hy'))
  have b1 := (hf w (by simp)).symm.trans (hp w (by simp))
  have b2 := (hf u (by simp)).symm.trans (hp u (by simp))
  have b3 := (hf v (by simp)).symm.trans (hp v (by simp))
  rw [tn] at a1; rw [ty, e] at a2; rw [tn'] at a3; rw [ty', e'] at a4
  rw [hw.1, hw.2, h₁, h₂] at b1; rw [hu.1, hu.2] at b2; rw [hv.1, hv.2] at b3
  generalize f (π₁ u) = x1 at *; generalize g (π₂ u) = x2 at *
  generalize f (π₁ v) = x3 at *; generalize g (π₂ v) = x4 at *
  generalize p (ρ₁ n) = x5 at *; generalize q (ρ₂ n) = x6 at *; generalize p (ρ₁ y) = x7 at *
  generalize p (ρ₁ n') = x8 at *; generalize q (ρ₂ n') = x9 at *; generalize q (ρ₂ y') = x10 at *
  clear * - a1 a2 a3 a4 b1 b2 b3
  grind

end Decision

/-! ### Equivalence with `RelSplits` and `ProductHull` (cuts of `∀ i, X i` as block maps) -/

namespace Blocks

open ProductHull

variable {ι : Type} {X : ι → Type} (blk : ι → Bool)

/-- Restriction of a configuration to the block `b` of the cut `blk`. -/
def res (b : Bool) (x : ∀ i, X i) : ∀ i : {i // blk i = b}, X i.1 := fun i => x i.1

theorem agree_iff (b : Bool) (x z : ∀ i, X i) : Agree blk b x z ↔ res blk b x = res blk b z := by
  constructor
  · intro h; funext i; exact h i.1 i.2
  · intro h i hi; exact congrFun h ⟨i, hi⟩

theorem jointlyInjective : JointlyInjective (res (X := X) blk true) (res blk false) := by
  intro x y h1 h2
  funext i
  cases hb : blk i
  · exact congrFun h2 ⟨i, hb⟩
  · exact congrFun h1 ⟨i, hb⟩

theorem hull_iff (D : Set (∀ i, X i)) (x : ∀ i, X i) :
    x ∈ Splits.ProductHull.hull blk D ↔ x ∈ RivalRoots.hull (res blk true) (res blk false) D := by
  change (∀ k, ∃ z ∈ D, Agree blk k x z) ↔ _
  simp only [RivalRoots.hull, Set.mem_setOf_eq, agree_iff]
  constructor
  · intro h
    obtain ⟨z, hz, e⟩ := h true
    obtain ⟨w, hw, e'⟩ := h false
    exact ⟨⟨z, hz, e.symm⟩, ⟨w, hw, e'.symm⟩⟩
  · rintro ⟨⟨z, hz, e⟩, ⟨w, hw, e'⟩⟩ k
    cases k
    · exact ⟨w, hw, e'.symm⟩
    · exact ⟨z, hz, e.symm⟩

theorem andRoot_iff_relSplits (Γ : Set (∀ i, X i)) (T : (∀ i, X i) → Bool) :
    AndRoot (res blk true) (res blk false) Γ T ↔ RelSplits blk Γ {x | T x = true} := by
  rw [relSplits_iff_hull, andRoot_iff_hull]
  have e : {x | T x = true} ∩ Γ = Yes Γ T := by ext; simp [Yes, and_comm]
  rw [e]
  simp only [hull_iff, Set.mem_setOf_eq]

theorem orRoot_iff_relSplits (Γ : Set (∀ i, X i)) (T : (∀ i, X i) → Bool) :
    OrRoot (res blk true) (res blk false) Γ T ↔ RelSplits blk Γ {x | T x = false} := by
  rw [orRoot_iff, andRoot_iff_relSplits]
  have e : {x | (!T x) = true} = {x | T x = false} := by ext; simp
  rw [e]

variable (cell : ι → Bool × Bool)

/-- Decision between relative splits, for two cuts given by a cell map: the AND cut is the first component,
the OR cut the second. -/
def CellDecides (Γ : Set (∀ i, X i)) (T : (∀ i, X i) → Bool) (S : Set (∀ i, X i)) : Prop :=
  ∀ T' : (∀ i, X i) → Bool, (∀ y ∈ Γ, T' y = T y) →
    ¬ (RelSplits (fun i => (cell i).1) (Γ ∪ S) {x | T' x = true} ∧
      RelSplits (fun i => (cell i).2) (Γ ∪ S) {x | T' x = false})

theorem cellDecides_iff (Γ : Set (∀ i, X i)) (T : (∀ i, X i) → Bool) (S : Set (∀ i, X i)) :
    CellDecides cell Γ T S ↔
      Decides (res (fun i => (cell i).1) true) (res (fun i => (cell i).1) false)
        (res (fun i => (cell i).2) true) (res (fun i => (cell i).2) false) Γ T S := by
  simp only [CellDecides, Decides, andRoot_iff_relSplits, orRoot_iff_relSplits]

theorem cell_decides_single_iff {Γ : Set (∀ i, X i)} {T : (∀ i, X i) → Bool}
    (hA : RelSplits (fun i => (cell i).1) Γ {x | T x = true})
    (hO : RelSplits (fun i => (cell i).2) Γ {x | T x = false})
    {x : ∀ i, X i} (hx : x ∉ Γ) :
    CellDecides cell Γ T {x} ↔
      (x ∈ Splits.ProductHull.hull (fun i => (cell i).1) (Yes Γ T) ∧
        x ∈ Splits.ProductHull.hull (fun i => (cell i).2) (No Γ T)) ∨
      ((res (fun i => (cell i).1) true x ∈
            K1 (res (fun i => (cell i).1) true) (res (fun i => (cell i).1) false) Γ T ∨
          res (fun i => (cell i).1) false x ∈
            K2 (res (fun i => (cell i).1) true) (res (fun i => (cell i).1) false) Γ T) ∧
        (res (fun i => (cell i).2) true x ∈
            L1 (res (fun i => (cell i).2) true) (res (fun i => (cell i).2) false) Γ T ∨
          res (fun i => (cell i).2) false x ∈
            L2 (res (fun i => (cell i).2) true) (res (fun i => (cell i).2) false) Γ T)) := by
  rw [cellDecides_iff, hull_iff, hull_iff]
  exact decides_single_iff (jointlyInjective _) (jointlyInjective _)
    ((andRoot_iff_relSplits _ _ _).2 hA) ((orRoot_iff_relSplits _ _ _).2 hO) hx

theorem diagonal_step (hP : ∃ i, (cell i).1 = true) (hP' : ∃ i, (cell i).1 = false)
    (hQ : ∃ i, (cell i).2 = true) (hQ' : ∃ i, (cell i).2 = false) :
    ((∃ i, cell i = (true, true)) ∧ ∃ j, cell j = (false, false)) ∨
      ((∃ i, cell i = (true, false)) ∧ ∃ j, cell j = (false, true)) := by
  have aux : ∀ c : Bool × Bool, ∀ b₁ b₂ : Bool, c ≠ (b₁, b₂) →
      (c.1 = b₁ → c = (b₁, !b₂)) ∧ (c.2 = b₂ → c = (!b₁, b₂)) := by decide
  by_cases ha : ∃ i, cell i = (true, true)
  · by_cases hd : ∃ j, cell j = (false, false)
    · exact Or.inl ⟨ha, hd⟩
    · push Not at hd
      obtain ⟨i, hi⟩ := hP'
      obtain ⟨j, hj⟩ := hQ'
      exact Or.inr ⟨⟨j, (aux _ _ _ (hd j)).2 hj⟩, ⟨i, (aux _ _ _ (hd i)).1 hi⟩⟩
  · push Not at ha
    obtain ⟨i, hi⟩ := hP
    obtain ⟨j, hj⟩ := hQ
    exact Or.inr ⟨⟨i, (aux _ _ _ (ha i)).1 hi⟩, ⟨j, (aux _ _ _ (ha j)).2 hj⟩⟩

end Blocks

/-! ### Equivalence with `RelativeSplit` -/

namespace ThreeCoords

variable {X1 X2 X3 : Type*} {Γ : Set (X1 × X2 × X3)} {Q : X1 × X2 × X3 → Bool}

/-- View for the OR cut `{2} | {1,3}`: the first block. -/
def v2 (x : X1 × X2 × X3) : X2 := x.2.1

/-- View for the OR cut `{2} | {1,3}`: the second block. -/
def v13 (x : X1 × X2 × X3) : X1 × X3 := (x.1, x.2.2)

theorem andSplit1_iff : RelativeSplit.AndSplit1 Γ Q ↔ AndRoot Prod.fst Prod.snd Γ Q := by
  constructor
  · rintro ⟨L, g, h⟩; exact ⟨L, fun p => g p.1 p.2, h⟩
  · rintro ⟨f, g, h⟩; exact ⟨f, fun a b => g (a, b), h⟩

theorem orSplit2_iff : RelativeSplit.OrSplit2 Γ Q ↔ OrRoot v2 v13 Γ Q := by
  constructor
  · rintro ⟨P, q, h⟩; exact ⟨P, fun p => q p.1 p.2, h⟩
  · rintro ⟨p, q, h⟩; exact ⟨p, fun a c => q (a, c), h⟩

theorem jointlyInjective_2_13 : JointlyInjective (v2 : X1 × X2 × X3 → X2) v13 := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h1 h2
  simp only [v2, v13, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h2
  subst h1; rfl

end ThreeCoords

/-! ### 3. Two cuts of a fourfold product -/

namespace Square

variable {A B C D : Type}

/-- AND cut `ab | cd`, first block. -/
def row1 (x : A × B × C × D) : A × B := (x.1, x.2.1)
/-- AND cut `ab | cd`, second block. -/
def row2 (x : A × B × C × D) : C × D := (x.2.2.1, x.2.2.2)
/-- OR cut `ac | bd`, first block. -/
def col1 (x : A × B × C × D) : A × C := (x.1, x.2.2.1)
/-- OR cut `ac | bd`, second block. -/
def col2 (x : A × B × C × D) : B × D := (x.2.1, x.2.2.2)

end Square

/-! ### 4. The empty-cell lemma on `X1 × X2 × X3` (AND along `1 | 23`, OR along `2 | 13`) -/

namespace EmptyCell

open RelativeSplit ThreeCoords

variable {X1 X2 X3 : Type*} {Γ : Set (X1 × X2 × X3)} {Q : X1 × X2 × X3 → Bool}

/-- A type I hole for AND along `{1} | {2,3}` and OR along `{2} | {1,3}`: a non-admitted
configuration in the hull of the admitted successes along the AND cut and in the hull of the admitted failures
along the OR cut. -/
def TypeIHole (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) (x : X1 × X2 × X3) :
    Prop :=
  x ∉ Γ ∧ x ∈ hull Prod.fst Prod.snd (Yes Γ Q) ∧ x ∈ hull v2 v13 (No Γ Q)

theorem three_values_X1 (hA : AndSplit1 Γ Q) (hF : Flip1 Γ Q) {x : X1 × X2 × X3}
    (hx : x ∉ Γ) (hH : x ∈ hull Prod.fst Prod.snd (Yes Γ Q)) :
    ∃ u v w : X1, u ≠ v ∧ u ≠ w ∧ v ≠ w :=
  let ⟨_, _, _, _, h1, h2, hne⟩ := hF
  three_values_fst TwoBlock.jointlyInjective (andSplit1_iff.1 hA) ⟨_, h1, _, h2, rfl, hne⟩ hx hH

theorem three_values_X2 (hO : OrSplit2 Γ Q) (hF : Flip2 Γ Q) {x : X1 × X2 × X3}
    (hx : x ∉ Γ) (hN : x ∈ hull v2 v13 (No Γ Q)) :
    ∃ u v w : X2, u ≠ v ∧ u ≠ w ∧ v ≠ w :=
  let ⟨_, _, _, _, h1, h2, hne⟩ := hF
  three_values_fst jointlyInjective_2_13 (orRoot_iff.1 (orSplit2_iff.1 hO)) ⟨_, h1, _, h2, rfl, by simpa using hne⟩ hx
    (by rwa [yes_not])

theorem three_values_of_typeI (hA : AndSplit1 Γ Q) (hO : OrSplit2 Γ Q) (hF1 : Flip1 Γ Q)
    (hF2 : Flip2 Γ Q) {x : X1 × X2 × X3} (hx : TypeIHole Γ Q x) :
    (∃ u v w : X1, u ≠ v ∧ u ≠ w ∧ v ≠ w) ∧ (∃ u v w : X2, u ≠ v ∧ u ≠ w ∧ v ≠ w) :=
  ⟨three_values_X1 hA hF1 hx.1 hx.2.1, three_values_X2 hO hF2 hx.1 hx.2.2⟩

end EmptyCell

/-! ### Examples: a single type I case decides (pump); no single case or pair decides (ternary) -/

namespace Examples.Pump

open Square

abbrev B4 := Bool × Bool × Bool × Bool

/-- AND root `(A ∨ B) ∧ (C ∨ D)` along `AB | CD`. -/
def F (y : B4) : Bool := (y.1 || y.2.1) && (y.2.2.1 || y.2.2.2)

/-- OR root `(A ∧ C) ∨ (B ∧ D)` along `AC | BD`. -/
def G (y : B4) : Bool := (y.1 && y.2.2.1) || (y.2.1 && y.2.2.2)

/-- The agreement set of `F` and `G`. -/
def Γp : Set B4 := {y | F y = Pump.G y}

theorem andRoot : AndRoot row1 row2 Γp F :=
  ⟨fun ab => ab.1 || ab.2, fun cd => cd.1 || cd.2, fun _ _ => rfl⟩

theorem orRoot : OrRoot col1 col2 Γp F :=
  ⟨fun ac => ac.1 && ac.2, fun bd => bd.1 && bd.2, fun _ hy => hy⟩

theorem hole_1001_decides : Decides row1 row2 col1 col2 Γp F {(true, false, false, true)} := by
  have hx : (true, false, false, true) ∉ Γp := fun h =>
    (by decide : ¬ F (true, false, false, true) = Pump.G (true, false, false, true)) h
  rw [decides_single_iff_forced andRoot orRoot hx]
  left
  rw [and_forced_pass andRoot, or_forced_fail orRoot]
  exact ⟨⟨⟨(true, false, true, true), ⟨rfl, rfl⟩, rfl⟩, ⟨(true, true, false, true), ⟨rfl, rfl⟩, rfl⟩⟩,
    ⟨⟨(true, false, false, false), ⟨rfl, rfl⟩, rfl⟩, ⟨(false, false, false, true), ⟨rfl, rfl⟩, rfl⟩⟩⟩

end Examples.Pump

namespace Examples.Sharpness

open CrossedCuts CrossedCuts.Sharp Square

/-- The six admitted rows of `CrossedCuts.Sharp`. -/
def Γ6 : Set Row := {(0,0,2,2), (2,2,0,0), (1,0,2,2), (0,1,2,2), (2,2,1,0), (2,2,0,1)}

/-- Their verdicts: `0022`, `2200` fail, the other four pass. -/
def T6 (y : Row) : Bool :=
  decide (y = (1,0,2,2) ∨ y = (0,1,2,2) ∨ y = (2,2,1,0) ∨ y = (2,2,0,1))

theorem agrees_of_fits {F : Sharp.Verdict} (h : Fits F) : ∀ y ∈ Γ6, readAt F y = T6 y := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  intro y hy
  simp only [Γ6, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0.trans (by decide)
  · exact h1.trans (by decide)
  · exact h2.trans (by decide)
  · exact h3.trans (by decide)
  · exact h4.trans (by decide)
  · exact h5.trans (by decide)

theorem rival : AndRoot row1 row2 Γ6 T6 ∧ OrRoot col1 col2 Γ6 T6 := by
  obtain ⟨f, g, p, q, hf, hp, -, -⟩ := two_insufficient (0,0,0,0) (0,0,0,0)
  exact ⟨⟨Function.uncurry f, Function.uncurry g, fun y hy => (agrees_of_fits hf y hy).symm⟩,
    ⟨Function.uncurry p, Function.uncurry q, fun y hy => (agrees_of_fits hp y hy).symm⟩⟩

theorem no_pair_decides (x y : Row) : ¬ Decides row1 row2 col1 col2 Γ6 T6 {x, y} := by
  intro hD
  obtain ⟨f, g, p, q, hf, hp, ex, ey⟩ := two_insufficient x y
  apply hD (readAt (rowAnd f g)) (agrees_of_fits hf)
  refine ⟨⟨Function.uncurry f, Function.uncurry g, fun z _ => rfl⟩,
    ⟨Function.uncurry p, Function.uncurry q, ?_⟩⟩
  rintro z (hz | hz)
  · exact (agrees_of_fits hf z hz).trans (agrees_of_fits hp z hz).symm
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ex
    · exact ey

theorem no_single_decides (x : Row) : ¬ Decides row1 row2 col1 col2 Γ6 T6 {x} := by
  have := no_pair_decides x x
  rwa [Set.pair_eq_singleton] at this

theorem no_forced_opposite (x : Row) (hx : x ∉ Γ6) :
    ¬ ((x ∈ hull row1 row2 (Yes Γ6 T6) ∧ x ∈ hull col1 col2 (No Γ6 T6)) ∨
      ((row1 x ∈ K1 row1 row2 Γ6 T6 ∨ row2 x ∈ K2 row1 row2 Γ6 T6) ∧
        (col1 x ∈ L1 col1 col2 Γ6 T6 ∨ col2 x ∈ L2 col1 col2 Γ6 T6))) := by
  have hP : JointlyInjective (row1 : Row → _) row2 := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h1 h2
    simp only [row1, row2, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2; rfl
  have hQ : JointlyInjective (col1 : Row → _) col2 := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h1 h2
    simp only [col1, col2, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2; rfl
  rw [← decides_single_iff hP hQ rival.1 rival.2 hx]
  exact no_single_decides x

theorem triple_decides :
    Decides row1 row2 col1 col2 Γ6 T6 {(0,2,2,0), (0,2,2,1), (1,2,2,0)} :=
  RivalRoots.triple_decides (n := (0,0,2,2)) (y := (1,0,2,2)) (n' := (2,2,0,0)) (y' := (2,2,0,1))
    (by simp [Γ6]) (by simp [Γ6]) (by simp [Γ6]) (by simp [Γ6]) (by decide) (by decide) (by decide) (by decide)
    rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl

end Examples.Sharpness

end Cascade.Form.Splits.RivalRoots
