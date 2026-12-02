import ASIMath.Run
import ASIMath.Assembly

/-!
# ASIMath.Interface — boundary run relations, continuation-sufficient interfaces, temporal replacement

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Verification and review scope of this version: the MathDev-05 account; earlier review evidence is in custody.
Core Lean only.  Generic over a time order `T`, presents `V` and a type `K` of boundary descriptions.

## Why this file exists

`ASIMath.Assembly` proves a *static* replacement theorem: an outer context that reads an inner
account only through its boundary image `Img b` cannot tell two inner accounts apart exactly when the
images agree.  That statement says nothing about **time**.  An outer context that composes the inner
account's behaviour with its own (segment ; event ; segment) reads the inner account through the
*boundary run relation* `BRun`, and composition through a boundary value needs more than static
image equality; a **continuation-sufficient interface** (`ContSufficient`: formed presents with the
same boundary have the same boundary-level continuations) is a *sufficient* condition for it.

* `BRun D b a c k l` — some run of `D` from time `a` to `c` starts at a present with boundary `k` and
  ends at a present with boundary `l`.
* `BRun.cut` — **always**: a boundary run can be cut at any time through *some* intermediate boundary
  value (restriction; it rests on the actual shared witness of `Run.cut`).
* `bRun_comp_of_sufficient` — **only under `ContSufficient`**: two boundary runs that meet at a
  boundary value compose to one boundary run.  Without it composition of boundary relations
  over-approximates (`not_bRun_comp`): the visible boundary value `1` is reached by a run that
  leaves the hidden part unable to continue, and by one that can.
* `bRun_replace_iff` — temporal analogue of `replace_exact_iff_image_eq` (it is that theorem applied to
  the relation `BRun`; it needs no sufficiency hypothesis): over outer contexts that read the inner
  account through its boundary run relation, exact replacement is *equivalent* to equality of
  boundary run relations.
* `static_image_not_run_image` — equality of static boundary images does **not** give equality of
  boundary run relations (the counterexample accounts below have identical static boundary images).

A boundary that answers a Boolean question need not be a sufficient composition interface.
`ContSufficient` is shown *sufficient* for composition (`bRun_comp_of_sufficient`); necessity is not
claimed (`ASIMath.Formed`/`ASIInterp.ThermalR.B3_bRun_comp` give a boundary that composes without being
continuation-sufficient).  The counterexamples *in this file* (`hid_not_sufficient`, `not_bRun_comp`,
`static_image_not_run_image`) are one-instant (`[0,0]`, event chains, constant segments) and show that
the hypothesis cannot simply be dropped; positive-duration obstructions and physical instances are in
`ASIMath.Formed` and `ASIInterp.FormedThermal`/`FormedBearing`.  `ContSufficientAll` (unrestricted)
forces formation to be boundary-determined (`ContSufficientAll.sat`) and is exactly Cascade's `StepsLift`
(`ASIMath.contSufficientAll_iff_back`); the formed-relative `ContSufficient` is exactly Cascade's
`RestrictedStepsLift.StepsLiftAtTargets` and exactly anchored route lifting
(`ASIMath.contSufficient_iff_backAtTargets`, `ASIMath.contSufficient_iff_anchoredLifting`), which is
why the formed-relative form is the working one.  `Assembly.Img/Assembled` (static) is the no-time
analogue of `BRun/AssembledRun`; the time order is a point order with no hidden-dynamics claim.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

universe u v w

section BRun
variable {T : Type u} {V : Type v} {K : Type w} [LE T] [Std.IsLinearOrder T]

/-- Boundary run relation of a dynamics `D` through the boundary map `b`. -/
def BRun (D : Dyn T V) (b : V → K) (a c : T) (k l : K) : Prop :=
  ∃ x y, b x = k ∧ b y = l ∧ Run D a c x y

/-- **Boundary-level restriction.**  A boundary run can be cut at any time of its span through some
intermediate boundary value (the boundary of the actual witness present of `Run.cut`). -/
theorem BRun.cut {D : Dyn T V} {b : V → K} {a c : T} {k m : K} (h : BRun D b a c k m)
    {t : T} (h₁ : a ≤ t) (h₂ : t ≤ c) : ∃ l, BRun D b a t k l ∧ BRun D b t c l m := by
  obtain ⟨x, z, hx, hz, r⟩ := h
  obtain ⟨w, r₁, r₂⟩ := r.cut t h₁ h₂
  exact ⟨b w, ⟨x, w, hx, rfl, r₁⟩, ⟨w, z, rfl, hz, r₂⟩⟩

/-- **Continuation-sufficient boundary (unrestricted form).**  Presents with the same boundary have the
same boundary-level continuations, for *every* `x'` with the same boundary, formed or not.  Because a
run only starts at a formed present, this unrestricted form forces formation to be determined by the
boundary (`ContSufficientAll.sat`), so it is a strong condition; it is exactly Cascade's `StepsLift` on
`T × V` (`CascadeLink.contSufficientAll_iff_back`).  The formed-relative `ContSufficient` below is the
one used for composition. -/
def ContSufficientAll (D : Dyn T V) (b : V → K) : Prop :=
  ∀ (a c : T) (x x' y : V), b x = b x' → Run D a c x y → ∃ y', Run D a c x' y' ∧ b y' = b y

/-- **Continuation-sufficient boundary (formed-relative).**  Among *formed* presents, presents with the
same boundary have the same boundary-level continuations: whatever boundary value a run from `x` can
reach, a run from any formed `x'` with the same boundary can reach too.  Not implied by the boundary
answering a Boolean question, and not a property of the static boundary image.  `contSufficient_id` is
the trivial positive case; `ContSufficientAll.sat` shows why the unrestricted form is too strong for any
instance whose formation is not determined by the boundary.  This is exactly Cascade's
`RestrictedStepsLift.StepsLiftAtTargets` for the timed boundary (`ASIMath.contSufficient_iff_backAtTargets`) and
exactly anchored route lifting (`ASIMath.contSufficient_iff_anchoredLifting`); physical instances are
`ASIInterp.ThermalR.thermal_bearer_contSufficient` and the organized-whole bearer
(`ASIMath.orgDyn_contSufficient_bearer`).  It is sufficient, not necessary, for composition of boundary
runs. -/
def ContSufficient (D : Dyn T V) (b : V → K) : Prop :=
  ∀ (a c : T) (x x' y : V), D.Φ x' → b x = b x' → Run D a c x y →
    ∃ y', Run D a c x' y' ∧ b y' = b y

theorem ContSufficientAll.toSufficient {D : Dyn T V} {b : V → K} (h : ContSufficientAll D b) :
    ContSufficient D b := fun a c x x' y _ hb r => h a c x x' y hb r

/-- The unrestricted form saturates formation by the boundary (at any time `a`). -/
theorem ContSufficientAll.sat {D : Dyn T V} {b : V → K} (h : ContSufficientAll D b) (a : T)
    {x x' : V} (hx : D.Φ x) (hb : b x = b x') : D.Φ x' := by
  obtain ⟨y', r', _⟩ := h a a x x' x hb (Run.unit_of_valid hx a)
  exact (Run.valid r').1

/-- The identity boundary is trivially continuation-sufficient. -/
theorem contSufficient_id (D : Dyn T V) : ContSufficient D (fun x => x) := by
  intro a c x x' y _ hb r
  subst hb
  exact ⟨y, r, rfl⟩

/-- **Composition of boundary runs under a continuation-sufficient boundary.**  Two boundary runs
meeting at a boundary value compose to one boundary run. -/
theorem bRun_comp_of_sufficient {D : Dyn T V} {b : V → K} (hs : ContSufficient D b)
    {a t c : T} {k l m : K} (h₁ : BRun D b a t k l) (h₂ : BRun D b t c l m) :
    BRun D b a c k m := by
  obtain ⟨x, y, hx, hy, r₁⟩ := h₁
  obtain ⟨x', z, hx', hz, r₂⟩ := h₂
  obtain ⟨z', r₃, hz'⟩ := hs t c x' y z (Run.valid r₁).2 (hx'.trans hy.symm) r₂
  exact ⟨x, z', hx, hz'.trans hz, Run.seq r₁ r₃⟩

/-- Under a continuation-sufficient boundary, the boundary run relation of a span is *exactly* the
composite of the boundary run relations of its two pieces. -/
theorem bRun_iff_comp {D : Dyn T V} {b : V → K} (hs : ContSufficient D b)
    {a t c : T} (h₁ : a ≤ t) (h₂ : t ≤ c) (k m : K) :
    BRun D b a c k m ↔ ∃ l, BRun D b a t k l ∧ BRun D b t c l m :=
  ⟨fun h => h.cut h₁ h₂, fun ⟨_, h, h'⟩ => bRun_comp_of_sufficient hs h h'⟩

end BRun

/-! ## Temporal replacement: exact over outer contexts reading through the boundary run relation -/

section Replace
variable {T : Type u} [LE T] [Std.IsLinearOrder T] {V : Type v} {V' : Type v} {K : Type w}

/-- An outer context reads an inner account only through its boundary run relation over a span
`[a,c]`: an outer family `Y` with an interface map `cin : Y → K × K` and requirement `Q`. -/
def AssembledRun {Y : Type w} (cin : Y → K × K) (Q : Y → K × K → Prop) (D : Dyn T V) (b : V → K)
    (a c : T) : Prop :=
  ∃ (y : Y) (k l : K), cin y = (k, l) ∧ Q y (k, l) ∧ BRun D b a c k l

/-- **Temporal replacement is exact iff boundary run relations agree** (over the stated class of outer
contexts; necessity uses the one-point outer context selecting a single boundary pair). -/
theorem bRun_replace_iff (D : Dyn T V) (b : V → K) (D' : Dyn T V') (b' : V' → K) (a c : T) :
    (∀ (Y : Type w) (cin : Y → K × K) (Q : Y → K × K → Prop),
        AssembledRun cin Q D b a c ↔ AssembledRun cin Q D' b' a c) ↔
      ∀ k l, BRun D b a c k l ↔ BRun D' b' a c k l := by
  constructor
  · intro h k l
    have h1 := h PUnit (fun _ => (k, l)) (fun _ _ => True)
    constructor
    · intro hk
      obtain ⟨_, k', l', e, _, hr⟩ := h1.1 ⟨PUnit.unit, k, l, rfl, trivial, hk⟩
      have e' : (k, l) = (k', l') := e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      exact hr
    · intro hk
      obtain ⟨_, k', l', e, _, hr⟩ := h1.2 ⟨PUnit.unit, k, l, rfl, trivial, hk⟩
      have e' : (k, l) = (k', l') := e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      exact hr
  · intro h Y cin Q
    constructor
    · rintro ⟨y, k, l, e, q, hr⟩
      exact ⟨y, k, l, e, q, (h k l).1 hr⟩
    · rintro ⟨y, k, l, e, q, hr⟩
      exact ⟨y, k, l, e, q, (h k l).2 hr⟩

end Replace

/-! ## Adverse: boundary-answerable is not continuation-sufficient; static image equality is not run equality

Presents are `(visible, hidden)` with `visible : Fin 3` the boundary.  Events: `0 → 1` sets the
hidden bit to `false`; `1 → 2` needs the hidden bit to be `true`.  Segments are constant.  Time is `Nat`. -/

section Adverse

/-- Presents of the counterexample dynamics: visible value and hidden bit. -/
abbrev HV : Type := Fin 3 × Bool

/-- The events: advance `0 → 1` (hidden bit cleared) and `1 → 2` (only when the hidden bit is set). -/
def hidE (x y : HV) : Prop :=
  (x.1 = 0 ∧ y = (1, false)) ∨ (x.1 = 1 ∧ x.2 = true ∧ y = (2, true))

/-- Dynamics with constant segments and the events `hidE`; formation is vacuous. -/
def hidDyn : Dyn Nat HV where
  L :=
    { Adm := fun a b p => ∀ t, a ≤ t → t ≤ b → p t = p a
      ext := by
        intro a b p q h hp t h1 h2
        rw [← h t h1 h2, ← h a (Nat.le_refl a) (Nat.le_trans h1 h2)]
        exact hp t h1 h2
      glue := by
        intro a b c p hab hbc h₁ h₂ t h1 h2
        by_cases h : t ≤ b
        · exact h₁ t h1 h
        · exact (h₂ t (Nat.le_of_lt (Nat.lt_of_not_le h)) h2).trans (h₁ b hab (Nat.le_refl b))
      mono := by
        intro a b a' b' p h1 h2 h3 hp t ht1 ht2
        exact (hp t (Nat.le_trans h1 ht1) (Nat.le_trans ht2 h3)).trans
          (hp a' h1 (Nat.le_trans h2 h3)).symm }
  Φ := fun _ => True
  E := fun x y => hidE x y
  formed := fun _ _ _ _ => trivial
  unit := fun _ _ _ => fun _ _ _ => rfl
  ev_valid := fun _ => ⟨trivial, trivial⟩

/-- The boundary: the visible value. -/
def hidB : HV → Fin 3 := fun x => x.1

/-- Every run of `hidDyn` from a present with visible value `0` stays at visible value `0`, or is at
`(1, false)`; and `(1,false)` is stuck. -/
theorem hid_run_inv {a c : Nat} {x y : HV} (r : Run hidDyn a c x y) :
    (x.1 = 0 → y.1 = 0 ∨ y = (1, false)) ∧ (x = (1, false) → y = x) := by
  induction r with
  | @seg a b p hab h =>
    have e' : p b = p a := h b hab (Nat.le_refl b)
    refine ⟨fun h0 => Or.inl ?_, fun h1 => ?_⟩
    · rw [e']; exact h0
    · rw [e']
  | ev h =>
    rename_i a x y
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
    · refine ⟨fun _ => Or.inr h1, fun h1' => ?_⟩
      exfalso
      have : (x.1 = (1, false).1) := congrArg Prod.fst h1'
      rw [h0] at this
      exact absurd this (by decide)
    · refine ⟨fun h0' => ?_, fun h1' => ?_⟩
      · exfalso; rw [h0] at h0'; exact absurd h0' (by decide)
      · exfalso
        have : x.2 = (1, false).2 := congrArg Prod.snd h1'
        rw [h1] at this
        exact absurd this (by decide)
  | seq _ _ ih₁ ih₂ =>
    rename_i a b c x y z
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · rcases ih₁.1 h0 with hy | hy
      · exact ih₂.1 hy
      · right
        exact (ih₂.2 hy).trans hy
    · exact (ih₂.2 (ih₁.2 h1 ▸ h1)).trans (ih₁.2 h1)

/-- **A boundary answering the visible question is not a continuation-sufficient interface.**
`(1,true)` and `(1,false)` have the same boundary `1`, but only the first can continue to `2`. -/
theorem hid_not_sufficient : ¬ ContSufficient hidDyn hidB := by
  intro h
  have r : Run hidDyn 0 0 ((1 : Fin 3), true) ((2 : Fin 3), true) :=
    Run.ev (Or.inr ⟨rfl, rfl, rfl⟩)
  obtain ⟨y', r', hy'⟩ := h 0 0 ((1 : Fin 3), true) ((1 : Fin 3), false) ((2 : Fin 3), true) trivial rfl r
  have := (hid_run_inv r').2 rfl
  rw [this] at hy'
  exact absurd hy' (by decide)

/-- **Boundary runs over-approximate composition without sufficiency.**  `0 ⇝ 1` and `1 ⇝ 2` hold at
the boundary over `[0,0]`, but `0 ⇝ 2` does not. -/
theorem not_bRun_comp :
    BRun hidDyn hidB 0 0 (0 : Fin 3) 1 ∧ BRun hidDyn hidB 0 0 (1 : Fin 3) 2 ∧
      ¬ BRun hidDyn hidB 0 0 (0 : Fin 3) 2 := by
  refine ⟨⟨((0 : Fin 3), true), ((1 : Fin 3), false), rfl, rfl, Run.ev (Or.inl ⟨rfl, rfl⟩)⟩,
    ⟨((1 : Fin 3), true), ((2 : Fin 3), true), rfl, rfl, Run.ev (Or.inr ⟨rfl, rfl, rfl⟩)⟩, ?_⟩
  rintro ⟨x, y, hx, hy, r⟩
  have h := (hid_run_inv r).1 hx
  rcases h with h | h
  · rw [show y.1 = 2 from hy] at h
    exact absurd h (by decide)
  · rw [h] at hy
    exact absurd hy (by decide)

/-- A second dynamics with the same static boundary image but a hidden part that always continues:
the hidden bit is ignored by the events. -/
def hidE' (x y : HV) : Prop := (x.1 = 0 ∧ y = (1, true)) ∨ (x.1 = 1 ∧ y = (2, true))

/-- Dynamics `hidDyn'` with always-continuing events (`hidE'`), constant segments. -/
def hidDyn' : Dyn Nat HV where
  L := hidDyn.L
  Φ := fun _ => True
  E := fun x y => hidE' x y
  formed := fun _ _ _ _ => trivial
  unit := fun _ _ _ => fun _ _ _ => rfl
  ev_valid := fun _ => ⟨trivial, trivial⟩

/-- **Static image equality is not run equality.**  Both accounts have the same static boundary image
(`Img hidB` is everything), yet their boundary run relations over `[0,0]` differ at `0 ⇝ 2`. -/
theorem static_image_not_run_image :
    (∀ k : Fin 3, Img (fun x : {x : HV // hidDyn.Φ x} => hidB x.1) k ↔
        Img (fun x : {x : HV // hidDyn'.Φ x} => hidB x.1) k) ∧
    ¬ (∀ k l : Fin 3, BRun hidDyn hidB 0 0 k l ↔ BRun hidDyn' hidB 0 0 k l) := by
  refine ⟨fun k => ⟨fun ⟨x, hx⟩ => ⟨⟨x.1, trivial⟩, hx⟩, fun ⟨x, hx⟩ => ⟨⟨x.1, trivial⟩, hx⟩⟩,
    fun h => ?_⟩
  have h' : BRun hidDyn' hidB 0 0 (0 : Fin 3) 2 := by
    refine ⟨((0 : Fin 3), true), ((2 : Fin 3), true), rfl, rfl, ?_⟩
    exact Run.seq (y := ((1 : Fin 3), true)) (Run.ev (Or.inl ⟨rfl, rfl⟩))
      (Run.ev (Or.inr ⟨rfl, rfl⟩))
  exact not_bRun_comp.2.2 ((h 0 2).2 h')

end Adverse

end ASIMath
