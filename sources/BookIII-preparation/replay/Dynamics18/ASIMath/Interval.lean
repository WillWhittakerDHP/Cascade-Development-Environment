/-!
# ASIMath.Interval — behaviours over a linear order, interval laws, gluing, joins

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Core Lean only.  Generic over a time order `T` (no arithmetic here) and a type `V` of presents.

## What this file supplies

* `ILaw T V`: a *local interval law* — a predicate on closed intervals `[a,b]` and behaviours
  `p : T → V` that depends only on the values on `[a,b]` (`ext`), restricts to subintervals (`mono`)
  and glues at a shared endpoint (`glue`).  This is the order-only core of the R04 `Law` shape
  (`loc_ext/reg_ext/reg_glue/reg_mono`), stated for any linear order instead of Mathlib `ℝ`.
  It does **not** include R04's `reg_pt` (a law is not required to hold vacuously at a point): a
  formation law constrains the present at a single instant.
* `Throughout Φ`: formation holds at every instant of the interval — an `ILaw` that is *not*
  vacuous at a point (`throughout_pt`).  Contrast `CellOnlyAdm`, which is silent at a zero-length
  interval (`cellOnly_pt`): formation must not depend on represented change.
* `ILaw.inf`: conjunction of laws is a law.
* `join p q c`: concatenation of behaviours at a boundary `c`; `ILaw.join_adm_iff` is the gluing
  theorem (interface condition `p c = q c`).  `join_assoc` is literal equality; the unit laws and
  the congruence hold only up to agreement on the closed interval (`Agree`), so a *quotient* by
  agreement is a separate construction, not claimed here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

universe u v

/-! ## Order helpers (class fields only; no lemma-name dependence) -/

section OrderHelpers
variable {T : Type u} [LE T] [Std.IsLinearOrder T]

theorem tle_refl (a : T) : a ≤ a := Std.IsPreorder.le_refl a
theorem tle_trans {a b c : T} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := Std.IsPreorder.le_trans a b c h₁ h₂
theorem tle_total (a b : T) : a ≤ b ∨ b ≤ a := Std.IsLinearPreorder.le_total a b
theorem tle_antisymm {a b : T} (h₁ : a ≤ b) (h₂ : b ≤ a) : a = b := Std.IsPartialOrder.le_antisymm a b h₁ h₂
theorem tle_of_not {a b : T} (h : ¬ a ≤ b) : b ≤ a := (tle_total a b).resolve_left h

end OrderHelpers

/-! ## 1. Interval laws -/

/-- A local interval law on behaviours `T → V`. -/
structure ILaw (T : Type u) (V : Type v) [LE T] where
  Adm : T → T → (T → V) → Prop
  ext : ∀ {a b : T} {p q : T → V}, (∀ t, a ≤ t → t ≤ b → p t = q t) → Adm a b p → Adm a b q
  glue : ∀ {a b c : T} {p : T → V}, a ≤ b → b ≤ c → Adm a b p → Adm b c p → Adm a c p
  mono : ∀ {a b a' b' : T} {p : T → V}, a ≤ a' → a' ≤ b' → b' ≤ b → Adm a b p → Adm a' b' p

section Laws
variable {T : Type u} {V : Type v} [LE T] [Std.IsLinearOrder T]

/-- **Formation throughout.**  The present `p t` satisfies `Φ` at every instant of `[a,b]`,
endpoints included. -/
def Throughout (Φ : V → Prop) : ILaw T V where
  Adm a b p := ∀ t, a ≤ t → t ≤ b → Φ (p t)
  ext := by
    intro a b p q h hp t h1 h2
    rw [← h t h1 h2]
    exact hp t h1 h2
  glue := by
    intro a b c p hab hbc h₁ h₂ t h1 h2
    by_cases h : t ≤ b
    · exact h₁ t h1 h
    · exact h₂ t (tle_of_not h) h2
  mono := by
    intro a b a' b' p h1 h2 h3 hp t ht1 ht2
    exact hp t (tle_trans h1 ht1) (tle_trans ht2 h3)

/-- Conjunction of two interval laws is an interval law. -/
def ILaw.inf (L₁ L₂ : ILaw T V) : ILaw T V where
  Adm a b p := L₁.Adm a b p ∧ L₂.Adm a b p
  ext := fun h hp => ⟨L₁.ext h hp.1, L₂.ext h hp.2⟩
  glue := fun hab hbc h₁ h₂ => ⟨L₁.glue hab hbc h₁.1 h₂.1, L₂.glue hab hbc h₁.2 h₂.2⟩
  mono := fun h1 h2 h3 hp => ⟨L₁.mono h1 h2 h3 hp.1, L₂.mono h1 h2 h3 hp.2⟩

/-- **Zero-length constitution.**  Formation at a single instant is exactly formation of the
present at that instant: a present with no interval must still meet its constitutive conditions. -/
theorem throughout_pt (Φ : V → Prop) (a : T) (p : T → V) :
    (Throughout Φ : ILaw T V).Adm a a p ↔ Φ (p a) := by
  constructor
  · intro h
    exact h a (tle_refl a) (tle_refl a)
  · intro h t h1 h2
    have : t = a := tle_antisymm h2 h1
    subst this
    exact h

/-- A *cell-only* condition: it constrains pairs of *distinct* instants (steps).  This is the shape
of a law that reads changes but not presents. -/
def CellOnlyAdm (C : V → V → Prop) (a b : T) (p : T → V) : Prop :=
  ∀ s t, a ≤ s → s ≤ t → t ≤ b → s ≠ t → C (p s) (p t)

/-- **A cell-only law is silent at a zero-length interval**: every behaviour satisfies it, whether or
not the present at that instant is formed. -/
theorem cellOnly_pt (C : V → V → Prop) (a : T) (p : T → V) : CellOnlyAdm C a a p := by
  intro s t h1 h2 h3 hne
  exact absurd (tle_antisymm h2 (tle_trans h3 h1)) hne

end Laws

/-! ## 2. Joins of behaviours -/

section Join
variable {T : Type u} {V : Type v} [LE T] [Std.IsLinearOrder T]

open Classical in
/-- Concatenation at the boundary `c`: the left behaviour up to and including `c`, the right after. -/
noncomputable def join (p q : T → V) (c : T) : T → V := fun t => if t ≤ c then p t else q t

/-- Agreement of two behaviours on the closed interval `[a,b]`. -/
def Agree (a b : T) (p q : T → V) : Prop := ∀ t, a ≤ t → t ≤ b → p t = q t

theorem join_le {p q : T → V} {c t : T} (h : t ≤ c) : join p q c t = p t := by
  unfold join
  exact if_pos h

theorem join_gt {p q : T → V} {c t : T} (h : ¬ t ≤ c) : join p q c t = q t := by
  unfold join
  exact if_neg h

/-- At or after the boundary the join is the right behaviour, provided the interface condition. -/
theorem join_ge {p q : T → V} {c t : T} (hfit : p c = q c) (h : c ≤ t) : join p q c t = q t := by
  by_cases ht : t ≤ c
  · have e : t = c := tle_antisymm ht h
    subst e
    rw [join_le ht]
    exact hfit
  · exact join_gt ht

/-- **Gluing.**  Under the interface condition `p c = q c`, a join is admissible on `[a,b]` iff its
pieces are admissible on `[a,c]` and `[c,b]`.  Hypotheses used: exactly `ext`, `mono`, `glue`. -/
theorem ILaw.join_adm_iff (L : ILaw T V) {a c b : T} {p q : T → V}
    (hac : a ≤ c) (hcb : c ≤ b) (hfit : p c = q c) :
    L.Adm a b (join p q c) ↔ L.Adm a c p ∧ L.Adm c b q := by
  constructor
  · intro h
    have h₁ : L.Adm a c (join p q c) := L.mono (tle_refl a) hac hcb h
    have h₂ : L.Adm c b (join p q c) := L.mono hac hcb (tle_refl b) h
    exact ⟨L.ext (fun t _ h2 => join_le h2) h₁, L.ext (fun t h1 _ => join_ge hfit h1) h₂⟩
  · rintro ⟨h₁, h₂⟩
    have e₁ : L.Adm a c (join p q c) := L.ext (fun t _ h2 => (join_le h2).symm) h₁
    have e₂ : L.Adm c b (join p q c) := L.ext (fun t h1 _ => (join_ge hfit h1).symm) h₂
    exact L.glue hac hcb e₁ e₂

/-- The join respects agreement on the two closed pieces (no interface hypothesis needed). -/
theorem join_congr {a c b : T} {p p' q q' : T → V}
    (hp : Agree a c p p') (hq : Agree c b q q') : Agree a b (join p q c) (join p' q' c) := by
  intro t h1 h2
  by_cases ht : t ≤ c
  · rw [join_le ht, join_le ht]
    exact hp t h1 ht
  · rw [join_gt ht, join_gt ht]
    exact hq t (tle_of_not ht) h2

/-- **Associativity of concatenation** (literal equality of behaviours) when the boundaries are
ordered. -/
theorem join_assoc {b c : T} (hbc : b ≤ c) (p q r : T → V) :
    join (join p q b) r c = join p (join q r c) b := by
  funext t
  by_cases h1 : t ≤ b
  · have h2 : t ≤ c := tle_trans h1 hbc
    rw [join_le h2, join_le h1, join_le h1]
  · by_cases h2 : t ≤ c
    · rw [join_le h2, join_gt h1, join_gt h1, join_le h2]
    · rw [join_gt h2, join_gt h1, join_gt h2]

/-- Right unit up to agreement: appending a constant tail changes nothing on `[a,b]`. -/
theorem join_unit_right {a b : T} (p : T → V) (y : V) :
    Agree a b (join p (fun _ => y) b) p := by
  intro t _ h2
  exact join_le h2

/-- Left unit up to agreement: prepending the constant present `x = q a` changes nothing on `[a,b]`.
Equality is only on the closed interval, not literal. -/
theorem join_unit_left {a b : T} (q : T → V) (x : V) (hx : x = q a) :
    Agree a b (join (fun _ => x) q a) q := by
  intro t h1 _
  by_cases ht : t ≤ a
  · have e : t = a := tle_antisymm ht h1
    subst e
    rw [join_le ht]
    exact hx
  · exact join_gt ht

end Join

end ASIMath
