import Mathlib
import Research.RelativeSplitThreeCoords
import Research.CrossedCuts
import COMMISSIONS.«B3-A08».organized.CriticProbe

open RR18.SplittingClosure (Agree RelSplits)


/-!
# Deciding between rival AND and OR roots (card vtv682xs)

Configurations form a type `Ω`; a two-block cut is given by two *views*
`π₁ : Ω → U`, `π₂ : Ω → V` (for a product `U × V`, the projections; for configurations
`∀ i, X i` and a cut `blk : ι → Bool`, the restrictions to the two blocks).
An *AND completion* of a partial verdict `(Γ, T)` is a pair `f : U → Bool`, `g : V → Bool`
with `T y = f (π₁ y) && g (π₂ y)` for every admitted `y`; an *OR completion* uses `||`.

1. Forced verdicts (§2 of vtv682xs): `and_forced_pass`, `and_forced_fail`,
   `or_forced_fail`, `or_forced_pass`, and their `U × V` forms `TwoBlock.*`.
2. The one-case criterion: `decides_single_iff_forced`, `decides_single_iff`, and in the
   `B3A08.Critic` vocabulary for cuts given by a cell map, `Blocks.cell_decides_single_iff`.
3. Bridges: `andRoot_iff_hull`; to `B3A08.Critic.relSplits_iff_hull`
   (`Blocks.andRoot_iff_relSplits`, `Blocks.orRoot_iff_relSplits`, `Blocks.hull_iff`);
   to `RelativeSplit.AndSplit1`, `OrSplit2`.
4. `CrossedCuts.three_cases` in this vocabulary: `Square.diagonal_triple_disjoint`,
   `Square.diagonal_triple_decides`, the anti-diagonal versions, `diagonal_step`.
5. The empty-cell lemma on `X1 × X2 × X3`: `EmptyCell.*`.
6. Examples: `Pump.hole_1001_decides` (a type I hole decides alone);
   `SharpExample.no_pair_decides`, `no_forced_opposite`, `triple_decides` (ternary rival:
   no pair decides, no hole is forced-opposite, the diagonal triple decides).

B061, formalizer-1. Nothing here is adopted.
-/

namespace AndOrDecision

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

/-- Duality: OR completions of `T` are the negations of AND completions of `!T`. -/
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

/-- **Two-block hull test.** An AND completion exists iff no admitted failure lies in the
hull of the admitted successes. -/
theorem andRoot_iff_hull {Γ : Set Ω} {T : Ω → Bool} :
    AndRoot π₁ π₂ Γ T ↔ ∀ x ∈ Γ, x ∈ hull π₁ π₂ (Yes Γ T) → T x = true := by
  constructor
  · rintro ⟨f, g, h⟩ x hx ⟨⟨z, ⟨hzΓ, hzT⟩, hz⟩, ⟨w, ⟨hwΓ, hwT⟩, hw⟩⟩
    have e1 := h z hzΓ
    have e2 := h w hwΓ
    rw [hzT, hz] at e1
    rw [hwT, hw] at e2
    rw [h x hx]
    have a : f (π₁ x) = true := by
      revert e1; cases f (π₁ x) <;> simp
    have b : g (π₂ x) = true := by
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

/-- Dual hull test: an OR completion exists iff no admitted success lies in the hull of
the admitted failures. -/
theorem orRoot_iff_hull {Γ : Set Ω} {T : Ω → Bool} :
    OrRoot π₁ π₂ Γ T ↔ ∀ x ∈ Γ, x ∈ hull π₁ π₂ (No Γ T) → T x = false := by
  rw [orRoot_iff, andRoot_iff_hull, yes_not]
  simp

/-! ### 1. Forced verdicts -/

/-- **(a) Forced pass under AND.** If some AND completion exists, every AND completion passes
`x` iff `x` lies in the hull of the admitted successes. (No hypothesis `x ∉ Γ` is needed.) -/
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
        have h0 : (f (π₁ y) && g (π₂ y)) = false := e.symm
        rw [Bool.and_eq_false_iff] at h0
        rcases h0 with h1 | h1 <;> simp [h1]
      · have e := hfg y hy
        rw [hT] at e
        have d1 : decide (∃ z ∈ Yes Γ T, π₁ z = π₁ y) = true :=
          decide_eq_true ⟨y, ⟨hy, hT⟩, rfl⟩
        have d2 : decide (∃ z ∈ Yes Γ T, π₂ z = π₂ y) = true :=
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
    have a : f (π₁ x) = true := by revert e1; cases f (π₁ x) <;> simp
    have b : g (π₂ x) = true := by revert e2; cases g (π₂ x) <;> simp
    rw [a, b]; rfl

/-- **(b) Forced fail under AND.** If some AND completion exists, the views determine the
configuration and `x` is not admitted, then every AND completion fails `x` iff
`π₁ x ∈ K1` or `π₂ x ∈ K2`. -/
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
      have b : g (π₂ z) = true := by revert e2; cases g (π₂ z) <;> simp
      rw [b, Bool.and_true] at e1
      rw [← e1]; simp
    · have e1 := hfg z hzΓ
      have e2 := hfg y hyΓ
      rw [hzT, hz] at e1
      rw [hyT, hy] at e2
      have a : f (π₁ z) = true := by revert e2; cases f (π₁ z) <;> simp
      rw [a, Bool.true_and] at e1
      rw [← e1]; simp

/-- Forced fail under OR: if some OR completion exists, every OR completion fails `x` iff
`x` lies in the hull of the admitted failures. -/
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

/-- Forced pass under OR: if some OR completion exists, the views determine the
configuration and `x ∉ Γ`, every OR completion passes `x` iff `π₁ x ∈ L1` or `π₂ x ∈ L2`. -/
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

end Views

/-! ### `U × V` forms of the forced-verdict theorems -/

namespace TwoBlock

variable {U V : Type*}

theorem hull_eq (D : Set (U × V)) :
    hull Prod.fst Prod.snd D = (Prod.fst '' D) ×ˢ (Prod.snd '' D) := by
  ext x; simp [hull, Set.mem_prod]

theorem jointlyInjective : JointlyInjective (Prod.fst : U × V → U) Prod.snd :=
  fun _ _ h1 h2 => Prod.ext h1 h2

theorem K1_eq (Γ : Set (U × V)) (T : U × V → Bool) :
    K1 Prod.fst Prod.snd Γ T = {u | ∃ v ∈ Prod.snd '' Yes Γ T, (u, v) ∈ No Γ T} := by
  ext u
  constructor
  · rintro ⟨z, hz, rfl, y, hy, e⟩
    exact ⟨z.2, ⟨y, hy, e⟩, hz⟩
  · rintro ⟨v, ⟨y, hy, e⟩, hn⟩
    exact ⟨(u, v), hn, rfl, y, hy, e⟩

theorem K2_eq (Γ : Set (U × V)) (T : U × V → Bool) :
    K2 Prod.fst Prod.snd Γ T = {v | ∃ u ∈ Prod.fst '' Yes Γ T, (u, v) ∈ No Γ T} := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl, y, hy, e⟩
    exact ⟨z.1, ⟨y, hy, e⟩, hz⟩
  · rintro ⟨u, ⟨y, hy, e⟩, hn⟩
    exact ⟨(u, v), hn, rfl, y, hy, e⟩

/-- **Goal 1(a) on `U × V`.** If some AND `f u && g v` agrees with `T` on `Γ`, every such AND
passes `x` iff `x ∈ Y|U × Y|V`. -/
theorem and_forced_pass {Γ : Set (U × V)} {T : U × V → Bool}
    (hA : ∃ (f : U → Bool) (g : V → Bool), ∀ y ∈ Γ, T y = (f y.1 && g y.2)) (x : U × V) :
    (∀ (f : U → Bool) (g : V → Bool), (∀ y ∈ Γ, T y = (f y.1 && g y.2)) →
        (f x.1 && g x.2) = true) ↔
      x ∈ (Prod.fst '' Yes Γ T) ×ˢ (Prod.snd '' Yes Γ T) := by
  rw [← hull_eq]; exact AndOrDecision.and_forced_pass hA x

/-- **Goal 1(b) on `U × V`.** If some AND agrees with `T` on `Γ` and `x ∉ Γ`, every such AND
fails `x` iff `x.1 ∈ K1` or `x.2 ∈ K2`, with
`K1 = {u | ∃ v ∈ Y|V, (u, v) ∈ N}`, `K2 = {v | ∃ u ∈ Y|U, (u, v) ∈ N}`. -/
theorem and_forced_fail {Γ : Set (U × V)} {T : U × V → Bool}
    (hA : ∃ (f : U → Bool) (g : V → Bool), ∀ y ∈ Γ, T y = (f y.1 && g y.2))
    {x : U × V} (hx : x ∉ Γ) :
    (∀ (f : U → Bool) (g : V → Bool), (∀ y ∈ Γ, T y = (f y.1 && g y.2)) →
        (f x.1 && g x.2) = false) ↔
      x.1 ∈ {u | ∃ v ∈ Prod.snd '' Yes Γ T, (u, v) ∈ No Γ T} ∨
      x.2 ∈ {v | ∃ u ∈ Prod.fst '' Yes Γ T, (u, v) ∈ No Γ T} := by
  rw [← K1_eq, ← K2_eq]; exact AndOrDecision.and_forced_fail jointlyInjective hA hx

/-- OR version of 1(a) on `U × V` (forced fail): `x ∈ N|U × N|V`. -/
theorem or_forced_fail {Γ : Set (U × V)} {T : U × V → Bool}
    (hO : ∃ (p : U → Bool) (q : V → Bool), ∀ y ∈ Γ, T y = (p y.1 || q y.2)) (x : U × V) :
    (∀ (p : U → Bool) (q : V → Bool), (∀ y ∈ Γ, T y = (p y.1 || q y.2)) →
        (p x.1 || q x.2) = false) ↔
      x ∈ (Prod.fst '' No Γ T) ×ˢ (Prod.snd '' No Γ T) := by
  rw [← hull_eq]; exact AndOrDecision.or_forced_fail hO x

/-- OR version of 1(b) on `U × V` (forced pass). -/
theorem or_forced_pass {Γ : Set (U × V)} {T : U × V → Bool}
    (hO : ∃ (p : U → Bool) (q : V → Bool), ∀ y ∈ Γ, T y = (p y.1 || q y.2))
    {x : U × V} (hx : x ∉ Γ) :
    (∀ (p : U → Bool) (q : V → Bool), (∀ y ∈ Γ, T y = (p y.1 || q y.2)) →
        (p x.1 || q x.2) = true) ↔
      x.1 ∈ {u | ∃ v ∈ Prod.snd '' No Γ T, (u, v) ∈ Yes Γ T} ∨
      x.2 ∈ {v | ∃ u ∈ Prod.fst '' No Γ T, (u, v) ∈ Yes Γ T} := by
  have e1 : {u | ∃ v ∈ Prod.snd '' No Γ T, (u, v) ∈ Yes Γ T} =
      K1 Prod.fst Prod.snd Γ (fun y => !T y) := by
    rw [K1_eq, yes_not, no_not]
  have e2 : {v | ∃ u ∈ Prod.fst '' No Γ T, (u, v) ∈ Yes Γ T} =
      K2 Prod.fst Prod.snd Γ (fun y => !T y) := by
    rw [K2_eq, yes_not, no_not]
  rw [e1, e2, ← L1_eq, ← L2_eq]
  exact AndOrDecision.or_forced_pass jointlyInjective hO hx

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

/-- **One new case decides iff its forced verdicts are opposite** (forced-verdict form).
Given rival roots on `(Γ, T)` and `x ∉ Γ`: `{x}` decides iff every AND completion passes
`x` and every OR completion fails it (type I), or every AND completion fails `x` and every
OR completion passes it (type II). -/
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
      have hOP : ∀ p q, OrFits ρ₁ ρ₂ Γ T p q → (p (ρ₁ x) || q (ρ₂ x)) = true := by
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

/-- **Goal 2: the one-case criterion.** Given rival roots (an AND completion along
`(π₁, π₂)` and an OR completion along `(ρ₁, ρ₂)`), views that determine configurations,
and a new configuration `x ∉ Γ`, the single case `x` decides iff `x` is forced-opposite:
type I (`x ∈ H_P(Y) ∩ H_Q(N)`) or type II (`π₁ x ∈ K1 ∨ π₂ x ∈ K2`, and
`ρ₁ x ∈ L1 ∨ ρ₂ x ∈ L2`). -/
theorem decides_single_iff {Γ : Set Ω} {T : Ω → Bool} (hP : JointlyInjective π₁ π₂)
    (hQ : JointlyInjective ρ₁ ρ₂) (hA : AndRoot π₁ π₂ Γ T) (hO : OrRoot ρ₁ ρ₂ Γ T)
    {x : Ω} (hx : x ∉ Γ) :
    Decides π₁ π₂ ρ₁ ρ₂ Γ T {x} ↔
      (x ∈ hull π₁ π₂ (Yes Γ T) ∧ x ∈ hull ρ₁ ρ₂ (No Γ T)) ∨
      ((π₁ x ∈ K1 π₁ π₂ Γ T ∨ π₂ x ∈ K2 π₁ π₂ Γ T) ∧
        (ρ₁ x ∈ L1 ρ₁ ρ₂ Γ T ∨ ρ₂ x ∈ L2 ρ₁ ρ₂ Γ T)) := by
  rw [decides_single_iff_forced hA hO hx, and_forced_pass hA, or_forced_fail hO,
    and_forced_fail hP hA hx, or_forced_pass hQ hO hx]

end Decision

/-! ### Bridge to `B3A08.Critic` (cuts of `∀ i, X i` as block maps) -/

namespace Blocks

open B3A08.Critic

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

/-- `B3A08.Critic.hull` along a two-block cut is the two-view hull of the restrictions. -/
theorem hull_iff (D : Set (∀ i, X i)) (x : ∀ i, X i) :
    x ∈ B3A08.Critic.hull blk D ↔ x ∈ AndOrDecision.hull (res blk true) (res blk false) D := by
  simp only [B3A08.Critic.hull, AndOrDecision.hull, Set.mem_setOf_eq, agree_iff]
  constructor
  · intro h
    obtain ⟨z, hz, e⟩ := h true
    obtain ⟨w, hw, e'⟩ := h false
    exact ⟨⟨z, hz, e.symm⟩, ⟨w, hw, e'.symm⟩⟩
  · rintro ⟨⟨z, hz, e⟩, ⟨w, hw, e'⟩⟩ k
    cases k
    · exact ⟨w, hw, e'.symm⟩
    · exact ⟨z, hz, e.symm⟩

/-- An AND completion along the restrictions exists iff the passing set relatively splits
along `blk` (`RR18.SplittingClosure.RelSplits`). -/
theorem andRoot_iff_relSplits (Γ : Set (∀ i, X i)) (T : (∀ i, X i) → Bool) :
    AndRoot (res blk true) (res blk false) Γ T ↔ RelSplits blk Γ {x | T x = true} := by
  rw [relSplits_iff_hull, andRoot_iff_hull]
  have e : {x | T x = true} ∩ Γ = Yes Γ T := by ext; simp [Yes, and_comm]
  rw [e]
  simp only [hull_iff, Set.mem_setOf_eq]

/-- An OR completion along the restrictions exists iff the failing set relatively splits
along `blk`. -/
theorem orRoot_iff_relSplits (Γ : Set (∀ i, X i)) (T : (∀ i, X i) → Bool) :
    OrRoot (res blk true) (res blk false) Γ T ↔ RelSplits blk Γ {x | T x = false} := by
  rw [orRoot_iff, andRoot_iff_relSplits]
  have e : {x | (!T x) = true} = {x | T x = false} := by ext; simp
  rw [e]

variable (cell : ι → Bool × Bool)

/-- Decision in the `B3A08.Critic` vocabulary, for two cuts given by a cell map: the AND cut
is the first component, the OR cut the second. -/
def CellDecides (Γ : Set (∀ i, X i)) (T : (∀ i, X i) → Bool) (S : Set (∀ i, X i)) : Prop :=
  ∀ T' : (∀ i, X i) → Bool, (∀ y ∈ Γ, T' y = T y) →
    ¬ (RelSplits (fun i => (cell i).1) (Γ ∪ S) {x | T' x = true} ∧
      RelSplits (fun i => (cell i).2) (Γ ∪ S) {x | T' x = false})

theorem cellDecides_iff (Γ : Set (∀ i, X i)) (T : (∀ i, X i) → Bool) (S : Set (∀ i, X i)) :
    CellDecides cell Γ T S ↔
      Decides (res (fun i => (cell i).1) true) (res (fun i => (cell i).1) false)
        (res (fun i => (cell i).2) true) (res (fun i => (cell i).2) false) Γ T S := by
  simp only [CellDecides, Decides, andRoot_iff_relSplits, orRoot_iff_relSplits]

/-- **Goal 2 in the `B3A08.Critic` vocabulary.** For two cuts given by a cell map
`cell : ι → Bool × Bool` (AND along the first component, OR along the second), rival relative
splits on `(Γ, T)` and a new configuration `x ∉ Γ`: `x` alone decides iff it is type I
(in the product hull of the successes along the AND cut and in that of the failures along the
OR cut) or type II. -/
theorem cell_decides_single_iff {Γ : Set (∀ i, X i)} {T : (∀ i, X i) → Bool}
    (hA : RelSplits (fun i => (cell i).1) Γ {x | T x = true})
    (hO : RelSplits (fun i => (cell i).2) Γ {x | T x = false})
    {x : ∀ i, X i} (hx : x ∉ Γ) :
    CellDecides cell Γ T {x} ↔
      (x ∈ B3A08.Critic.hull (fun i => (cell i).1) (Yes Γ T) ∧
        x ∈ B3A08.Critic.hull (fun i => (cell i).2) (No Γ T)) ∨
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

/-- **Diagonal step (goal 3).** Two proper bipartitions, given by a cell map, have a nonempty
diagonal cell pair `{(t,t), (f,f)}` or a nonempty anti-diagonal pair `{(t,f), (f,t)}`. -/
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

/-! ### Bridge to `RelativeSplit` (card e6e3cbqd) -/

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

theorem jointlyInjective_12 : JointlyInjective (Prod.fst : X1 × X2 × X3 → X1) Prod.snd :=
  fun _ _ h1 h2 => Prod.ext h1 h2

theorem jointlyInjective_2_13 : JointlyInjective (v2 : X1 × X2 × X3 → X2) v13 := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h1 h2
  simp only [v2, v13, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, rfl⟩ := h2
  subst h1; rfl

end ThreeCoords

/-! ### 3. `CrossedCuts.three_cases` in this vocabulary -/

namespace Square

open CrossedCuts

variable {A B C D : Type}

/-- AND cut `ab | cd`, first block. -/
def row1 (x : A × B × C × D) : A × B := (x.1, x.2.1)
/-- AND cut `ab | cd`, second block. -/
def row2 (x : A × B × C × D) : C × D := (x.2.2.1, x.2.2.2)
/-- OR cut `ac | bd`, first block. -/
def col1 (x : A × B × C × D) : A × C := (x.1, x.2.2.1)
/-- OR cut `ac | bd`, second block. -/
def col2 (x : A × B × C × D) : B × D := (x.2.1, x.2.2.2)

/-- **`three_cases` as disjointness of completions on a triple.** If `Γ` admits verdict-changing
flips in the diagonal cells `a` (at `(·,b₀,c₁,d₂)`) and `d` (at `(a₂,b₁,c₀,·)`), then on the
triple `(a₀,b₁,c₁,d₀), (a₀,b₁,c₁,d₁), (a₁,b₁,c₁,d₀)` no AND completion along `ab | cd`
has the same answers as any OR completion along `ac | bd`. -/
theorem diagonal_triple_disjoint {Γ : Set (A × B × C × D)} {T : A × B × C × D → Bool}
    {a₀ a₁ a₂ : A} {b₀ b₁ : B} {c₀ c₁ : C} {d₀ d₁ d₂ : D}
    (h₀ : (a₀, b₀, c₁, d₂) ∈ Γ) (h₁ : (a₁, b₀, c₁, d₂) ∈ Γ)
    (h₂ : (a₂, b₁, c₀, d₀) ∈ Γ) (h₃ : (a₂, b₁, c₀, d₁) ∈ Γ)
    (t₀ : T (a₀, b₀, c₁, d₂) = false) (t₁ : T (a₁, b₀, c₁, d₂) = true)
    (t₂ : T (a₂, b₁, c₀, d₀) = false) (t₃ : T (a₂, b₁, c₀, d₁) = true)
    {f : A × B → Bool} {g : C × D → Bool} {p : A × C → Bool} {q : B × D → Bool}
    (_hf : AndFits row1 row2 Γ T f g) (hp : OrFits col1 col2 Γ T p q) :
    (f (a₀, b₁) && g (c₁, d₀), f (a₀, b₁) && g (c₁, d₁), f (a₁, b₁) && g (c₁, d₀)) ≠
      (p (a₀, c₁) || q (b₁, d₀), p (a₀, c₁) || q (b₁, d₁), p (a₁, c₁) || q (b₁, d₀)) := by
  have hD : Diagonal (colOr (Function.curry p) (Function.curry q)) a₀ a₁ a₂ b₀ b₁ c₀ c₁ d₀ d₁ d₂ :=
    ⟨(hp _ h₀).symm.trans t₀, (hp _ h₁).symm.trans t₁, (hp _ h₂).symm.trans t₂,
      (hp _ h₃).symm.trans t₃⟩
  obtain ⟨e1, e2⟩ := three_cases (Function.curry f) (Function.curry g) (Function.curry p)
    (Function.curry q) a₀ a₁ a₂ b₀ b₁ c₀ c₁ d₀ d₁ d₂ hD
  intro h
  apply e2
  refine Eq.trans ?_ e1
  exact h

/-- **The diagonal triple decides.** Under the hypotheses of `diagonal_triple_disjoint`, the
three cases decide between the AND root along `ab | cd` and the OR root along `ac | bd`: no
verdict on them keeps both roots. -/
theorem diagonal_triple_decides {Γ : Set (A × B × C × D)} {T : A × B × C × D → Bool}
    {a₀ a₁ a₂ : A} {b₀ b₁ : B} {c₀ c₁ : C} {d₀ d₁ d₂ : D}
    (h₀ : (a₀, b₀, c₁, d₂) ∈ Γ) (h₁ : (a₁, b₀, c₁, d₂) ∈ Γ)
    (h₂ : (a₂, b₁, c₀, d₀) ∈ Γ) (h₃ : (a₂, b₁, c₀, d₁) ∈ Γ)
    (t₀ : T (a₀, b₀, c₁, d₂) = false) (t₁ : T (a₁, b₀, c₁, d₂) = true)
    (t₂ : T (a₂, b₁, c₀, d₀) = false) (t₃ : T (a₂, b₁, c₀, d₁) = true) :
    Decides row1 row2 col1 col2 Γ T
      {(a₀, b₁, c₁, d₀), (a₀, b₁, c₁, d₁), (a₁, b₁, c₁, d₀)} := by
  rintro T' hT' ⟨⟨f, g, hfg⟩, ⟨p, q, hpq⟩⟩
  obtain ⟨hf, hf'⟩ := (andFits_union hT').1 hfg
  obtain ⟨hp, hp'⟩ := (orFits_union hT').1 hpq
  apply diagonal_triple_disjoint h₀ h₁ h₂ h₃ t₀ t₁ t₂ t₃ hf hp
  have e : ∀ s ∈ ({(a₀, b₁, c₁, d₀), (a₀, b₁, c₁, d₁), (a₁, b₁, c₁, d₀)} :
      Set (A × B × C × D)), (f (row1 s) && g (row2 s)) = (p (col1 s) || q (col2 s)) :=
    fun s hs => (hf' s hs).symm.trans (hp' s hs)
  have e1 := e (a₀, b₁, c₁, d₀) (by simp)
  have e2 := e (a₀, b₁, c₁, d₁) (by simp)
  have e3 := e (a₁, b₁, c₁, d₀) (by simp)
  simp only [row1, row2, col1, col2] at e1 e2 e3
  rw [e1, e2, e3]

/-- **Anti-diagonal version** (flips in cells `b` and `c`), as a corollary of `three_cases`
after swapping `a ↔ b`, `c ↔ d`. -/
theorem antidiagonal_triple_disjoint {Γ : Set (A × B × C × D)} {T : A × B × C × D → Bool}
    {α₀ α₁ : A} {β₀ β₁ β₂ : B} {γ₀ γ₁ γ₂ : C} {δ₀ δ₁ : D}
    (h₀ : (α₀, β₀, γ₂, δ₁) ∈ Γ) (h₁ : (α₀, β₁, γ₂, δ₁) ∈ Γ)
    (h₂ : (α₁, β₂, γ₀, δ₀) ∈ Γ) (h₃ : (α₁, β₂, γ₁, δ₀) ∈ Γ)
    (t₀ : T (α₀, β₀, γ₂, δ₁) = false) (t₁ : T (α₀, β₁, γ₂, δ₁) = true)
    (t₂ : T (α₁, β₂, γ₀, δ₀) = false) (t₃ : T (α₁, β₂, γ₁, δ₀) = true)
    {f : A × B → Bool} {g : C × D → Bool} {p : A × C → Bool} {q : B × D → Bool}
    (_hf : AndFits row1 row2 Γ T f g) (hp : OrFits col1 col2 Γ T p q) :
    (f (α₁, β₀) && g (γ₀, δ₁), f (α₁, β₀) && g (γ₁, δ₁), f (α₁, β₁) && g (γ₀, δ₁)) ≠
      (p (α₁, γ₀) || q (β₀, δ₁), p (α₁, γ₁) || q (β₀, δ₁), p (α₁, γ₀) || q (β₁, δ₁)) := by
  have hD : Diagonal (colOr (fun b d => q (b, d)) (fun a c => p (a, c)))
      β₀ β₁ β₂ α₀ α₁ δ₀ δ₁ γ₀ γ₁ γ₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := (hp _ h₀).symm.trans t₀
      simp only [col1, col2] at this; simp only [colOr]; rw [Bool.or_comm]; exact this
    · have := (hp _ h₁).symm.trans t₁
      simp only [col1, col2] at this; simp only [colOr]; rw [Bool.or_comm]; exact this
    · have := (hp _ h₂).symm.trans t₂
      simp only [col1, col2] at this; simp only [colOr]; rw [Bool.or_comm]; exact this
    · have := (hp _ h₃).symm.trans t₃
      simp only [col1, col2] at this; simp only [colOr]; rw [Bool.or_comm]; exact this
  obtain ⟨e1, e2⟩ := three_cases (fun b a => f (a, b)) (fun d c => g (c, d))
    (fun b d => q (b, d)) (fun a c => p (a, c)) β₀ β₁ β₂ α₀ α₁ δ₀ δ₁ γ₀ γ₁ γ₂ hD
  simp only [Triple, colOr, rowAnd] at e1 e2
  intro h
  apply e2
  rw [← e1]
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨k1, k2, k3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [k1, Bool.or_comm]
  · rw [k2, Bool.or_comm]
  · rw [k3, Bool.or_comm]

end Square

/-! ### 4. The empty-cell lemma on `X1 × X2 × X3` (AND along `1 | 23`, OR along `2 | 13`) -/

namespace EmptyCell

open RelativeSplit ThreeCoords

variable {X1 X2 X3 : Type*} {Γ : Set (X1 × X2 × X3)} {Q : X1 × X2 × X3 → Bool}

/-- A type I hole for AND along `{1} | {2,3}` and OR along `{2} | {1,3}`: a non-admitted
configuration in `H_P(Y) ∩ H_Q(N)`. -/
def TypeIHole (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) (x : X1 × X2 × X3) :
    Prop :=
  x ∉ Γ ∧ x ∈ hull Prod.fst Prod.snd (Yes Γ Q) ∧ x ∈ hull v2 v13 (No Γ Q)

/-- Any AND presentation `L x.1 && g x.2.1 x.2.2` accepts two distinct values of `X1` when a
non-admitted point lies in `H_P(Y)`. -/
theorem and_accepts_two {L : X1 → Bool} {g : X2 → X3 → Bool}
    (hA : ∀ x ∈ Γ, Q x = (L x.1 && g x.2.1 x.2.2)) {x : X1 × X2 × X3} (hx : x ∉ Γ)
    (hH : x ∈ hull Prod.fst Prod.snd (Yes Γ Q)) :
    ∃ u v, u ≠ v ∧ L u = true ∧ L v = true := by
  obtain ⟨⟨y1, ⟨hy1, ty1⟩, e1⟩, ⟨y2, ⟨hy2, ty2⟩, e2⟩⟩ := hH
  have a1 := hA y1 hy1
  have a2 := hA y2 hy2
  rw [ty1] at a1
  rw [ty2] at a2
  refine ⟨x.1, y2.1, fun h => hx ?_, ?_, ?_⟩
  · have : y2 = x := Prod.ext h.symm e2
    exact this ▸ hy2
  · rw [← e1]; revert a1; cases L y1.1 <;> simp
  · revert a2; cases L y2.1 <;> simp

/-- A flip at coordinate 1 makes any AND presentation along `{1} | {2,3}` reject a value. -/
theorem and_rejects_one {L : X1 → Bool} {g : X2 → X3 → Bool}
    (hA : ∀ x ∈ Γ, Q x = (L x.1 && g x.2.1 x.2.2)) (hF : Flip1 Γ Q) : ∃ w, L w = false := by
  obtain ⟨a, a', b, c, h1, h2, hne⟩ := hF
  rw [hA _ h1, hA _ h2] at hne
  by_contra hc
  push Not at hc
  simp only [ne_eq, Bool.not_eq_false] at hc
  exact hne (by simp [hc a, hc a'])

/-- **Goal 4, AND side.** Under an AND split along `{1} | {2,3}` with a flip at coordinate 1,
a non-admitted point of `H_P(Y)` makes every AND presentation accept two distinct values of
`X1` and reject a third. -/
theorem and_two_accept_one_reject {L : X1 → Bool} {g : X2 → X3 → Bool}
    (hA : ∀ x ∈ Γ, Q x = (L x.1 && g x.2.1 x.2.2)) (hF : Flip1 Γ Q) {x : X1 × X2 × X3}
    (hx : x ∉ Γ) (hH : x ∈ hull Prod.fst Prod.snd (Yes Γ Q)) :
    ∃ u v w, u ≠ v ∧ L u = true ∧ L v = true ∧ L w = false := by
  obtain ⟨u, v, huv, hu, hv⟩ := and_accepts_two hA hx hH
  obtain ⟨w, hw⟩ := and_rejects_one hA hF
  exact ⟨u, v, w, huv, hu, hv, hw⟩

theorem three_of_two_one {Y : Type*} {L : Y → Bool} {b : Bool}
    (h : ∃ u v w, u ≠ v ∧ L u = b ∧ L v = b ∧ L w = !b) :
    ∃ u v w : Y, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨u, v, w, huv, hu, hv, hw⟩ := h
  refine ⟨u, v, w, huv, ?_, ?_⟩ <;> rintro rfl <;> cases b <;> simp_all

/-- **Goal 4, `X1` has three values.** -/
theorem three_values_X1 (hA : AndSplit1 Γ Q) (hF : Flip1 Γ Q) {x : X1 × X2 × X3}
    (hx : x ∉ Γ) (hH : x ∈ hull Prod.fst Prod.snd (Yes Γ Q)) :
    ∃ u v w : X1, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨L, g, hA⟩ := hA
  exact three_of_two_one (L := L) (b := true) (and_two_accept_one_reject hA hF hx hH)

/-- Any OR presentation `H x.2.1 || q x.1 x.2.2` rejects two distinct values of `X2` when a
non-admitted point lies in `H_Q(N)`. -/
theorem or_rejects_two {H : X2 → Bool} {q : X1 → X3 → Bool}
    (hO : ∀ x ∈ Γ, Q x = (H x.2.1 || q x.1 x.2.2)) {x : X1 × X2 × X3} (hx : x ∉ Γ)
    (hN : x ∈ hull v2 v13 (No Γ Q)) :
    ∃ u v, u ≠ v ∧ H u = false ∧ H v = false := by
  obtain ⟨⟨n1, ⟨hn1, tn1⟩, e1⟩, ⟨n2, ⟨hn2, tn2⟩, e2⟩⟩ := hN
  have o1 := hO n1 hn1
  have o2 := hO n2 hn2
  rw [tn1] at o1
  rw [tn2] at o2
  refine ⟨x.2.1, n2.2.1, fun h => hx ?_, ?_, ?_⟩
  · have : n2 = x := jointlyInjective_2_13 n2 x h.symm e2
    exact this ▸ hn2
  · have e1' : n1.2.1 = x.2.1 := e1
    rw [← e1']; revert o1; cases H n1.2.1 <;> simp
  · revert o2; cases H n2.2.1 <;> simp

/-- A flip at coordinate 2 makes any OR presentation along `{2} | {1,3}` accept a value. -/
theorem or_accepts_one {H : X2 → Bool} {q : X1 → X3 → Bool}
    (hO : ∀ x ∈ Γ, Q x = (H x.2.1 || q x.1 x.2.2)) (hF : Flip2 Γ Q) : ∃ w, H w = true := by
  obtain ⟨a, b, b', c, h1, h2, hne⟩ := hF
  rw [hO _ h1, hO _ h2] at hne
  by_contra hc
  push Not at hc
  simp only [ne_eq, Bool.not_eq_true] at hc
  exact hne (by simp [hc b, hc b'])

/-- **Goal 4, OR side.** -/
theorem or_two_reject_one_accept {H : X2 → Bool} {q : X1 → X3 → Bool}
    (hO : ∀ x ∈ Γ, Q x = (H x.2.1 || q x.1 x.2.2)) (hF : Flip2 Γ Q) {x : X1 × X2 × X3}
    (hx : x ∉ Γ) (hN : x ∈ hull v2 v13 (No Γ Q)) :
    ∃ u v w, u ≠ v ∧ H u = false ∧ H v = false ∧ H w = true := by
  obtain ⟨u, v, huv, hu, hv⟩ := or_rejects_two hO hx hN
  obtain ⟨w, hw⟩ := or_accepts_one hO hF
  exact ⟨u, v, w, huv, hu, hv, hw⟩

/-- **Goal 4, `X2` has three values.** -/
theorem three_values_X2 (hO : OrSplit2 Γ Q) (hF : Flip2 Γ Q) {x : X1 × X2 × X3}
    (hx : x ∉ Γ) (hN : x ∈ hull v2 v13 (No Γ Q)) :
    ∃ u v w : X2, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨H, q, hO⟩ := hO
  exact three_of_two_one (L := H) (b := false) (or_two_reject_one_accept hO hF hx hN)

/-- **Goal 4 (combined).** Rival AND along `{1} | {2,3}` and OR along `{2} | {1,3}`, flips at
coordinates 1 and 2, and a type I hole force three distinct values in `X1` and in `X2`. -/
theorem three_values_of_typeI (hA : AndSplit1 Γ Q) (hO : OrSplit2 Γ Q) (hF1 : Flip1 Γ Q)
    (hF2 : Flip2 Γ Q) {x : X1 × X2 × X3} (hx : TypeIHole Γ Q x) :
    (∃ u v w : X1, u ≠ v ∧ u ≠ w ∧ v ≠ w) ∧ (∃ u v w : X2, u ≠ v ∧ u ≠ w ∧ v ≠ w) :=
  ⟨three_values_X1 hA hF1 hx.1 hx.2.1, three_values_X2 hO hF2 hx.1 hx.2.2⟩

theorem bool_no_three : ¬ ∃ u v w : Bool, u ≠ v ∧ u ≠ w ∧ v ≠ w := by decide

/-- **Corollary: `X1 = Bool` admits no type I hole** (only the AND split and the flip at
coordinate 1 are needed). -/
theorem no_typeI_of_bool_X1 {Γ : Set (Bool × X2 × X3)} {Q : Bool × X2 × X3 → Bool}
    (hA : AndSplit1 Γ Q) (hF : Flip1 Γ Q) : ¬ ∃ x, TypeIHole Γ Q x := by
  rintro ⟨x, hx⟩
  exact bool_no_three (three_values_X1 hA hF hx.1 hx.2.1)

/-- **Corollary: `X2 = Bool` admits no type I hole** (only the OR split and the flip at
coordinate 2 are needed). -/
theorem no_typeI_of_bool_X2 {Γ : Set (X1 × Bool × X3)} {Q : X1 × Bool × X3 → Bool}
    (hO : OrSplit2 Γ Q) (hF : Flip2 Γ Q) : ¬ ∃ x, TypeIHole Γ Q x := by
  rintro ⟨x, hx⟩
  exact bool_no_three (three_values_X2 hO hF hx.1 hx.2.2)

end EmptyCell

/-! ### Examples: a single type I case decides (pump); no single case or pair decides (ternary) -/

namespace Pump

open Square

abbrev B4 := Bool × Bool × Bool × Bool

/-- AND root `(A ∨ B) ∧ (C ∨ D)` along `AB | CD`. -/
def F (y : B4) : Bool := (y.1 || y.2.1) && (y.2.2.1 || y.2.2.2)

/-- OR root `(A ∧ C) ∨ (B ∧ D)` along `AC | BD`. -/
def G (y : B4) : Bool := (y.1 && y.2.2.1) || (y.2.1 && y.2.2.2)

/-- The agreement set of `F` and `G`. -/
def Γp : Set B4 := {y | F y = G y}

theorem andRoot : AndRoot row1 row2 Γp F :=
  ⟨fun ab => ab.1 || ab.2, fun cd => cd.1 || cd.2, fun _ _ => rfl⟩

theorem orRoot : OrRoot col1 col2 Γp F :=
  ⟨fun ac => ac.1 && ac.2, fun bd => bd.1 && bd.2, fun _ hy => hy⟩

/-- The hole `1001` alone decides; it is type I. -/
theorem hole_1001_decides : Decides row1 row2 col1 col2 Γp F {(true, false, false, true)} := by
  have hx : (true, false, false, true) ∉ Γp := fun h =>
    (by decide : ¬ F (true, false, false, true) = G (true, false, false, true)) h
  rw [decides_single_iff_forced andRoot orRoot hx]
  left
  rw [and_forced_pass andRoot, or_forced_fail orRoot]
  exact ⟨⟨⟨(true, false, true, true), ⟨rfl, rfl⟩, rfl⟩, ⟨(true, true, false, true), ⟨rfl, rfl⟩, rfl⟩⟩,
    ⟨⟨(true, false, false, false), ⟨rfl, rfl⟩, rfl⟩, ⟨(false, false, false, true), ⟨rfl, rfl⟩, rfl⟩⟩⟩

end Pump

namespace SharpExample

open CrossedCuts CrossedCuts.Sharp Square

/-- The six admitted rows of `CrossedCuts.Sharp`. -/
def Γ6 : Set Row := {(0,0,2,2), (2,2,0,0), (1,0,2,2), (0,1,2,2), (2,2,1,0), (2,2,0,1)}

/-- Their verdicts: `0022`, `2200` fail, the other four pass. -/
def T6 (y : Row) : Bool :=
  decide (y = (1,0,2,2) ∨ y = (0,1,2,2) ∨ y = (2,2,1,0) ∨ y = (2,2,0,1))

theorem agrees_of_fits {F : Verdict} (h : Fits F) : ∀ y ∈ Γ6, readAt F y = T6 y := by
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

/-- The ternary family is a rival (AND along `AB | CD`, OR along `AC | BD`). -/
theorem rival : AndRoot row1 row2 Γ6 T6 ∧ OrRoot col1 col2 Γ6 T6 := by
  obtain ⟨f, g, p, q, hf, hp, -, -⟩ := two_insufficient (0,0,0,0) (0,0,0,0)
  exact ⟨⟨Function.uncurry f, Function.uncurry g, fun y hy => (agrees_of_fits hf y hy).symm⟩,
    ⟨Function.uncurry p, Function.uncurry q, fun y hy => (agrees_of_fits hp y hy).symm⟩⟩

/-- **No pair of cases decides** (from `CrossedCuts.Sharp.two_insufficient`). -/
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

/-- Hence, by `decides_single_iff`, no hole of the ternary rival is forced-opposite. -/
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

/-- **The diagonal triple `0220, 0221, 1220` decides** (from `Square.diagonal_triple_decides`). -/
theorem triple_decides :
    Decides row1 row2 col1 col2 Γ6 T6 {(0,2,2,0), (0,2,2,1), (1,2,2,0)} :=
  diagonal_triple_decides (a₂ := 2) (b₀ := 0) (c₀ := 0) (d₂ := 2)
    (by simp [Γ6]) (by simp [Γ6]) (by simp [Γ6]) (by simp [Γ6])
    (by decide) (by decide) (by decide) (by decide)

end SharpExample

end AndOrDecision
