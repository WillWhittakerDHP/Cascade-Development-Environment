import ASIMath.Run

/-!
# BookIII.Time — joining two interval descriptions; a law that does not glue (core Lean only)

Book III first draft, NEW statements.  Elaborated with Lean 4.35.0, no Mathlib, against the unchanged source
modules `ASIMath.Interval`, `ASIMath.Run`.

1. `glue_two_exists`, `glue_two_necessary`, `glue_two_unique`: the gluing theorem of Book II 3.1 for the cover of
   `[a, b]` by the two blocks `[a, c]`, `[c, b]`, whose overlap is the single instant `c`.  The glued description is
   the source's `join`.  Only the order is used.
2. `OscAdm`: "the profile never moves by more than one unit between two instants of the interval".  It has the
   source's `ext` and `mono` and FAILS `glue` (`osc_not_glue`), so it is not the admissibility of any `ILaw`
   (`osc_not_ilaw`).  This isolates the one field of `ILaw` that is not a consequence of "a law is a family of
   alternatives supported on its block": a law must not constrain a pair of instants on opposite sides of a cut
   except through the present at the cut.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BookIII.Time

open ASIMath

universe u v

section Glue
variable {T : Type u} {V : Type v} [LE T] [Std.IsLinearOrder T]

/-- Existence: under agreement at the shared instant, the join restricts to both pieces. -/
theorem glue_two_exists {a c b : T} {p q : T → V} (hfit : p c = q c) :
    Agree a c (join p q c) p ∧ Agree c b (join p q c) q :=
  ⟨fun _ _ h2 => join_le h2, fun _ h1 _ => join_ge hfit h1⟩

/-- Necessity: if any one description restricts to `p` on `[a, c]` and to `q` on `[c, b]`, the two agree at `c`. -/
theorem glue_two_necessary {a c b : T} {p q r : T → V} (hac : a ≤ c) (hcb : c ≤ b)
    (hp : Agree a c r p) (hq : Agree c b r q) : p c = q c :=
  (hp c hac (tle_refl c)).symm.trans (hq c (tle_refl c) hcb)

/-- Uniqueness on the union: any such description agrees with the join on `[a, b]`. -/
theorem glue_two_unique {a c b : T} {p q r : T → V} (hp : Agree a c r p) (hq : Agree c b r q) :
    Agree a b r (join p q c) := by
  intro t h1 h2
  by_cases ht : t ≤ c
  · rw [join_le ht]
    exact hp t h1 ht
  · rw [join_gt ht]
    exact hq t (tle_of_not ht) h2

/-- The law half, restated from the source for reference: with the descriptions glued, admissibility of the whole
is admissibility of the two pieces.  This is `ILaw.join_adm_iff`; it is where `glue` and `mono` are used. -/
theorem law_two (L : ILaw T V) {a c b : T} {p q : T → V} (hac : a ≤ c) (hcb : c ≤ b) (hfit : p c = q c) :
    L.Adm a b (join p q c) ↔ L.Adm a c p ∧ L.Adm c b q :=
  L.join_adm_iff hac hcb hfit

end Glue

/-! ## A condition supported on its interval, restricting to subintervals, that does not glue -/

/-- Between any two instants of `[a, b]` the profile moves by at most one unit. -/
def OscAdm (a b : Nat) (p : Nat → Nat) : Prop :=
  ∀ s t, a ≤ s → s ≤ t → t ≤ b → p t ≤ p s + 1 ∧ p s ≤ p t + 1

theorem osc_ext {a b : Nat} {p q : Nat → Nat} (h : ∀ t, a ≤ t → t ≤ b → p t = q t) (hp : OscAdm a b p) :
    OscAdm a b q := by
  intro s t h1 h2 h3
  rw [← h s h1 (Nat.le_trans h2 h3), ← h t (Nat.le_trans h1 h2) h3]
  exact hp s t h1 h2 h3

theorem osc_mono {a b a' b' : Nat} {p : Nat → Nat} (h1 : a ≤ a') (_h2 : a' ≤ b') (h3 : b' ≤ b)
    (hp : OscAdm a b p) : OscAdm a' b' p :=
  fun s t hs hst ht => hp s t (Nat.le_trans h1 hs) hst (Nat.le_trans ht h3)

/-- Vacuous at an instant, like a cell-only law (`ASIMath.cellOnly_pt`). -/
theorem osc_pt (a : Nat) (p : Nat → Nat) : OscAdm a a p := by
  intro s t h1 h2 h3
  have e : s = t := Nat.le_antisymm h2 (Nat.le_trans h3 h1)
  subst e
  exact ⟨Nat.le_succ _, Nat.le_succ _⟩

/-- **It does not glue**: the identity profile is admissible on `[0, 1]` and on `[1, 2]`, not on `[0, 2]`. -/
theorem osc_not_glue :
    OscAdm 0 1 (fun t => t) ∧ OscAdm 1 2 (fun t => t) ∧ ¬ OscAdm 0 2 (fun t => t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t h1 h2 h3
    show t ≤ s + 1 ∧ s ≤ t + 1
    constructor <;> omega
  · intro s t h1 h2 h3
    show t ≤ s + 1 ∧ s ≤ t + 1
    constructor <;> omega
  · intro h
    have h' : (2 : Nat) ≤ 0 + 1 := (h 0 2 (Nat.le_refl 0) (by decide) (Nat.le_refl 2)).1
    omega

/-- Hence it is the admissibility predicate of no interval law. -/
theorem osc_not_ilaw : ¬ ∃ L : ILaw Nat Nat, ∀ a b p, L.Adm a b p ↔ OscAdm a b p := by
  rintro ⟨L, hL⟩
  obtain ⟨h1, h2, h3⟩ := osc_not_glue
  exact h3 ((hL 0 2 _).1 (L.glue (by decide) (by decide) ((hL 0 1 _).2 h1) ((hL 1 2 _).2 h2)))

/-- **Repair by enlarging the present.**  Carry the running minimum and maximum since the start with the value;
the condition becomes pointwise (`max ≤ min + 1`) and therefore glues.  Stated here only as the pointwise law of
the enlarged present; that the enlarged profile is the running extremum of the original is a regularity premise of
the profile and is not part of this statement. -/
def OscPointwise : ILaw Nat (Nat × Nat × Nat) := Throughout (fun v => v.2.2 ≤ v.2.1 + 1)

end BookIII.Time
