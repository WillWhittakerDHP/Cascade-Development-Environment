/-!
# ASIMath.RMoore — input-indexed accounts, typed cross-read coupling, regrouping and hiding

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev-12 construction (generic part of the shared-formation / input-indexed-change capability).
Core Lean only; no Mathlib; no physical narrative.

## What this file is

A faithful Lean 4.35 adaptation of the generic account algebra of the frozen C30 candidate
(`Cascade.Intrinsic.Acc`, `Acc.couple`, `SimD`, `BackSim`, `BisimD`, `IsoD`, `couple_comm`,
`couple_indep`, `couple3`, `couple3_nested`, `no_pairwise_factoring`, totality/deadlock, `abstrB`,
`abstr_exact`, the limit-switch feedback example).  The frozen source was written against the earlier
toolchain and is *not* imported; each statement below was re-proved here.  Old → new names:

| C30 (frozen) | here |
|---|---|
| `Acc X Y` | `RMoore X Y` (relational Moore account: states, admissibility, input-indexed step relation, readout) |
| `Acc.couple`, `AccAlg.indep`, `AccAlg.ign`, `AccAlg.comap` | `RMoore.couple`, `RMoore.indep`, `RMoore.ign`, `RMoore.comap` |
| `SimD`, `BackSim`, `BisimD`, `IsoD` | `RMoore.Sim`, `RMoore.Back`, `RMoore.Bisim`, `RMoore.Iso` |
| `couple_comm`, `couple_indep`, `couple_proj_fst/snd` | same names in `ASIMath.RMoore` |
| `couple3`, `couple3_nested`, `no_pairwise_factoring` | same names |
| `Acc.Total`, `Acc.Reach` | `RMoore.Total`, `RMoore.Reach` |
| `total_couple_of_closed/stay/trivial`, `not_total_couple`, `deadlock_reachable` | same names |
| `abstrB`, `abstrB_sound`, `abstr_exact`, `abstrB_strict_loss` | same names |

## The mathematics, and what each result does and does not say

* An account has *states*, a set of *admissible* states, a *relational* step indexed by an *input*, and a
  *readout*.  The step is raw: it does not itself require old or new admissibility.  Reachability and
  totality are the places admissibility enters; any invariant of a raw step must be proved separately.
* `couple A B R` is the **synchronous** product in which each member reads the partner's *previous*
  readout through a typed cross-read slot, plus an external input slot per member, with a *joint*
  admissibility `R` on the pair of states.  It is a constructed whole, not an update-order change
  (order changes are a different construction and are not claimed here).
* `couple_comm`: swapping the members is a state isomorphism (bookkeeping), keeping all consumed slots.
* `couple_indep`: if neither member reads the partner (`IgnoresY`) *and* the joint admissibility is
  trivial, the couple is the independent product of the input-forgotten members.  Both hypotheses are
  used; neither can be dropped silently (a nontrivial `R` is exactly what `not_total_couple` exploits).
* `couple3`: a ternary wiring record (each member reads the other two readouts) with a TERNARY joint
  admissibility.  `couple3_nested` regroups it as `couple` of (pair, third) **only through** the fan-out
  of the third readout into both pair members and the regrouped admissibility; the bare binary
  `couple` has no slot for it, so `couple` is not an associative operation.
  `no_pairwise_factoring`: one parity admissibility on three Booleans is not a conjunction of three pairwise
  relations (a scoped obstruction; it does not rule out richer encodings, and the wire-aware nested construction
  `couple3_nested` is positive).
* Totality does not follow from totality of the parts: `not_total_couple`, `deadlock_reachable`.
  Sufficient conditions: `total_couple_of_closed` (R is an invariant of paired admissible steps),
  `total_couple_of_stay`.
* Hiding: `abstrB` makes the partner's readout an opaque input.  It is always sound (`abstrB_sound`),
  exact for a member that ignores the readout when the partner can always accompany it (`abstr_exact`,
  hypothesis `Ext`), and strictly lossy under feedback (`abstrB_strict_loss`).

Not recovered here (kept as C30 history, not claimed): update-order schedules, refinement,
parameter promotion, derivability/independence ties to `Cascade.Determination`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

/-- A relational Moore account: states, admissible states, an input-indexed step relation (raw: no
admissibility is built into it) and a readout. -/
structure RMoore (X Y : Type) where
  S : Type
  adm : S → Prop
  step : S → X → S → Prop
  out : S → Y

namespace RMoore

/-- No deadlock: every admissible state has an admissible successor on every input. -/
def Total {X Y : Type} (A : RMoore X Y) : Prop :=
  ∀ s, A.adm s → ∀ x, ∃ s', A.step s x s' ∧ A.adm s'

/-- Reachable (staying admissible) from initial states `I`. -/
inductive Reach {X Y : Type} (A : RMoore X Y) (I : A.S → Prop) : A.S → Prop
  | init {s} : I s → A.adm s → Reach A I s
  | step {s s'} (x : X) : Reach A I s → A.step s x s' → A.adm s' → Reach A I s'

/-- **Synchronous coupling.**  Each member reads the other's previous readout through a typed
cross-read slot and has its own external input; the pair is constrained by a joint admissibility. -/
def couple {X₁ X₂ Y₁ Y₂ : Type} (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂)
    (R : A.S → B.S → Prop) : RMoore (X₁ × X₂) (Y₁ × Y₂) where
  S := A.S × B.S
  adm := fun s => A.adm s.1 ∧ B.adm s.2 ∧ R s.1 s.2
  step := fun s x s' =>
    A.step s.1 (x.1, B.out s.2) s'.1 ∧ B.step s.2 (x.2, A.out s.1) s'.2
  out := fun s => (A.out s.1, B.out s.2)

/-- Forward simulation of `A` in `B` along a state map, an input translation that may read the source
state, and a readout map. -/
def Sim {X X' Y Y' : Type} (A : RMoore X Y) (B : RMoore X' Y') (f : A.S → B.S)
    (hx : A.S → X → X') (g : Y → Y') : Prop :=
  (∀ s, A.adm s → B.adm (f s)) ∧
  (∀ s x s', A.adm s → A.step s x s' → A.adm s' → B.step (f s) (hx s x) (f s')) ∧
  (∀ s, A.adm s → g (A.out s) = B.out (f s))

/-- Lifting: every admissible target step from the image of an admissible source state is the image
of a source step on an input translating to the target input. -/
def Back {X X' Y Y' : Type} (A : RMoore X Y) (B : RMoore X' Y') (f : A.S → B.S)
    (hx : A.S → X → X') : Prop :=
  ∀ s, A.adm s → ∀ y t, B.step (f s) y t → B.adm t →
    ∃ x s', hx s x = y ∧ A.step s x s' ∧ A.adm s' ∧ f s' = t

/-- Bisimulation along a state map: simulation plus lifting. -/
def Bisim {X X' Y Y' : Type} (A : RMoore X Y) (B : RMoore X' Y') (f : A.S → B.S)
    (hx : A.S → X → X') (g : Y → Y') : Prop :=
  Sim A B f hx g ∧ Back A B f hx

/-- State isomorphism of accounts: simulations both ways with mutually inverse state, input and
readout maps on admissible states. -/
structure Iso {X X' Y Y' : Type} (A : RMoore X Y) (B : RMoore X' Y') where
  f : A.S → B.S
  f' : B.S → A.S
  hx : A.S → X → X'
  hx' : B.S → X' → X
  g : Y → Y'
  g' : Y' → Y
  fwd : Sim A B f hx g
  bwd : Sim B A f' hx' g'
  left_inv : ∀ s, A.adm s → f' (f s) = s
  right_inv : ∀ t, B.adm t → f (f' t) = t
  inp_inv : ∀ s, A.adm s → ∀ x, hx' (f s) (hx s x) = x
  out_inv : ∀ y, g' (g y) = y

theorem reach_adm {X Y : Type} {A : RMoore X Y} {I : A.S → Prop} {s : A.S}
    (h : Reach A I s) : A.adm s := by
  cases h with
  | init _ ha => exact ha
  | step _ _ _ ha' => exact ha'

/-- Simulations carry reachable states to reachable states. -/
theorem reach_sim {X X' Y Y' : Type} {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S}
    {hx : A.S → X → X'} {g : Y → Y'} (h : Sim A B f hx g)
    {I : A.S → Prop} {I' : B.S → Prop} (hI : ∀ s, I s → I' (f s)) {s : A.S}
    (hs : Reach A I s) : Reach B I' (f s) := by
  induction hs with
  | init hi ha => exact Reach.init (hI _ hi) (h.1 _ ha)
  | @step s s' x hr hst ha' ih =>
      exact Reach.step (hx s x) ih (h.2.1 s x s' (reach_adm hr) hst ha') (h.1 _ ha')

/-- Lifting carries reachable target states back to reachable source states. -/
theorem reach_back {X X' Y Y' : Type} {A : RMoore X Y} {B : RMoore X' Y'} {f : A.S → B.S}
    {hx : A.S → X → X'} (h : Back A B f hx)
    {I : A.S → Prop} {I' : B.S → Prop}
    (hI : ∀ t, I' t → B.adm t → ∃ s, I s ∧ A.adm s ∧ f s = t) {t : B.S}
    (ht : Reach B I' t) : ∃ s, Reach A I s ∧ f s = t := by
  induction ht with
  | init hi ha =>
      obtain ⟨s, hs, has, hf⟩ := hI _ hi ha
      exact ⟨s, Reach.init hs has, hf⟩
  | @step t t' y hr hst ha' ih =>
      obtain ⟨s, hrs, hf⟩ := ih
      subst hf
      obtain ⟨x, s', _, hs', has', hf'⟩ := h s (reach_adm hrs) y t' hst ha'
      exact ⟨s', Reach.step x hrs hs' has', hf'⟩

/-- Input-forgetting: fix the value `y` of the second input component. -/
abbrev ign {X Y Z : Type} (A : RMoore (X × Y) Z) (y : Y) : RMoore X Z :=
  ⟨A.S, A.adm, fun s x s' => A.step s (x, y) s', A.out⟩

/-- `A` does not read its second input component. -/
def IgnoresY {X Y Z : Type} (A : RMoore (X × Y) Z) : Prop :=
  ∀ s x y y' s', A.step s (x, y) s' ↔ A.step s (x, y') s'

/-- Input reindexing (precomposition). -/
def comap {X X' Y : Type} (A : RMoore X Y) (h : X' → X) : RMoore X' Y :=
  ⟨A.S, A.adm, fun s x s' => A.step s (h x) s', A.out⟩

/-- Independent (uncoupled) product. -/
def indep {X₁ X₂ Y₁ Y₂ : Type} (A : RMoore X₁ Y₁) (B : RMoore X₂ Y₂) :
    RMoore (X₁ × X₂) (Y₁ × Y₂) where
  S := A.S × B.S
  adm := fun s => A.adm s.1 ∧ B.adm s.2
  step := fun s x s' => A.step s.1 x.1 s'.1 ∧ B.step s.2 x.2 s'.2
  out := fun s => (A.out s.1, B.out s.2)

/-! ## Commutativity, independence, projection -/

section Couple
variable {X₁ X₂ Y₁ Y₂ : Type}

theorem couple_swap_sim (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂)
    (R : A.S → B.S → Prop) :
    Sim (couple A B R) (couple B A (fun b a => R a b)) Prod.swap
      (fun _ x => x.swap) Prod.swap := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨ha, hb, hr⟩; exact ⟨hb, ha, hr⟩
  · intro s x s' _ h _; exact ⟨h.2, h.1⟩
  · intro s _; rfl

/-- **Commutativity of coupling** up to state isomorphism: which member is written first is
bookkeeping; the cross-reads and the joint admissibility are the same. -/
def couple_comm (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (R : A.S → B.S → Prop) :
    Iso (couple A B R) (couple B A (fun b a => R a b)) where
  f := Prod.swap
  f' := Prod.swap
  hx := fun _ x => x.swap
  hx' := fun _ x => x.swap
  g := Prod.swap
  g' := Prod.swap
  fwd := couple_swap_sim A B R
  bwd := couple_swap_sim B A (fun b a => R a b)
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  inp_inv := fun _ _ _ => rfl
  out_inv := fun _ => rfl

/-- **Independence.**  Neither member reads the partner and the joint admissibility is trivial: the
couple is the independent product of the input-forgotten members. -/
def couple_indep (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (y₂ : Y₂) (y₁ : Y₁)
    (hA : IgnoresY A) (hB : IgnoresY B) :
    Iso (couple A B (fun _ _ => True)) (indep (ign A y₂) (ign B y₁)) where
  f := id
  f' := id
  hx := fun _ x => x
  hx' := fun _ x => x
  g := id
  g' := id
  fwd := by
    refine ⟨?_, ?_, ?_⟩
    · intro s ⟨ha, hb, _⟩; exact ⟨ha, hb⟩
    · intro s x s' _ h _
      exact ⟨(hA _ _ _ _ _).1 h.1, (hB _ _ _ _ _).1 h.2⟩
    · intro s _; rfl
  bwd := by
    refine ⟨?_, ?_, ?_⟩
    · intro s ⟨ha, hb⟩; exact ⟨ha, hb, trivial⟩
    · intro s x s' _ h _
      exact ⟨(hA _ _ _ _ _).2 h.1, (hB _ _ _ _ _).2 h.2⟩
    · intro s _; rfl
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  inp_inv := fun _ _ _ => rfl
  out_inv := fun _ => rfl

/-- Projection of ANY couple onto a member that ignores its partner is a simulation (no hypothesis on
`R` or on the partner). -/
theorem couple_proj_fst (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (R : A.S → B.S → Prop)
    (y₂ : Y₂) (hA : IgnoresY A) :
    Sim (couple A B R) (ign A y₂) Prod.fst (fun _ x => x.1) Prod.fst := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨ha, _, _⟩; exact ha
  · intro s x s' _ h _; exact (hA _ _ _ _ _).1 h.1
  · intro s _; rfl

theorem couple_proj_snd (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (R : A.S → B.S → Prop)
    (y₁ : Y₁) (hB : IgnoresY B) :
    Sim (couple A B R) (ign B y₁) Prod.snd (fun _ x => x.2) Prod.snd := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨_, hb, _⟩; exact hb
  · intro s x s' _ h _; exact (hB _ _ _ _ _).1 h.2
  · intro s _; rfl

end Couple

/-! ## Three members: the wiring record -/

section Three
variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type}

/-- **Ternary coupling**: each member reads the other two readouts; the joint admissibility is a
TERNARY condition. -/
def couple3 (A : RMoore (X₁ × Y₂ × Y₃) Y₁) (B : RMoore (X₂ × Y₁ × Y₃) Y₂)
    (C : RMoore (X₃ × Y₁ × Y₂) Y₃) (R : A.S → B.S → C.S → Prop) :
    RMoore (X₁ × X₂ × X₃) (Y₁ × Y₂ × Y₃) where
  S := A.S × B.S × C.S
  adm := fun s => A.adm s.1 ∧ B.adm s.2.1 ∧ C.adm s.2.2 ∧ R s.1 s.2.1 s.2.2
  step := fun s x s' =>
    A.step s.1 (x.1, B.out s.2.1, C.out s.2.2) s'.1 ∧
    B.step s.2.1 (x.2.1, A.out s.1, C.out s.2.2) s'.2.1 ∧
    C.step s.2.2 (x.2.2, A.out s.1, B.out s.2.1) s'.2.2
  out := fun s => (A.out s.1, B.out s.2.1, C.out s.2.2)

/-- The inner pair made ready for nesting: each member gets the third readout as an extra slot. -/
def pairAB (A : RMoore (X₁ × Y₂ × Y₃) Y₁) (B : RMoore (X₂ × Y₁ × Y₃) Y₂) :
    RMoore ((X₁ × X₂) × Y₃) (Y₁ × Y₂) :=
  comap (couple (comap A (fun (p : (X₁ × Y₃) × Y₂) => (p.1.1, p.2, p.1.2)))
              (comap B (fun (p : (X₂ × Y₃) × Y₁) => (p.1.1, p.2, p.1.2)))
              (fun _ _ => True))
    (fun (q : (X₁ × X₂) × Y₃) => ((q.1.1, q.2), (q.1.2, q.2)))

/-- The third member seen from the pair: it reads the pair's joint readout. -/
def kindC (C : RMoore (X₃ × Y₁ × Y₂) Y₃) : RMoore (X₃ × (Y₁ × Y₂)) Y₃ :=
  comap C (fun (p : X₃ × (Y₁ × Y₂)) => (p.1, p.2.1, p.2.2))

/-- **Nesting theorem.**  A ternary coupling is isomorphic to a binary coupling of the pair with the
third member, but only through the wiring record: the third readout is FANNED OUT into both pair
members' slots and the ternary admissibility is REGROUPED as a relation of (pair state, third state).
All consumed input slots and the full ternary condition are preserved. -/
def couple3_nested (A : RMoore (X₁ × Y₂ × Y₃) Y₁) (B : RMoore (X₂ × Y₁ × Y₃) Y₂)
    (C : RMoore (X₃ × Y₁ × Y₂) Y₃) (R : A.S → B.S → C.S → Prop) :
    Iso (couple3 A B C R)
      (couple (pairAB A B) (kindC C) (fun (p : A.S × B.S) (c : C.S) => R p.1 p.2 c)) where
  f := fun s => ((s.1, s.2.1), s.2.2)
  f' := fun t => (t.1.1, t.1.2, t.2)
  hx := fun _ x => ((x.1, x.2.1), x.2.2)
  hx' := fun _ x => (x.1.1, x.1.2, x.2)
  g := fun y => ((y.1, y.2.1), y.2.2)
  g' := fun y => (y.1.1, y.1.2, y.2)
  fwd := by
    refine ⟨?_, ?_, ?_⟩
    · intro s ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, trivial⟩, h3, h4⟩
    · intro s x s' _ h _; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · intro s _; rfl
  bwd := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ⟨⟨h1, h2, _⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
    · intro t x t' _ h _; exact ⟨h.1.1, h.1.2, h.2⟩
    · intro t _; rfl
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  inp_inv := fun _ _ _ => rfl
  out_inv := fun _ => rfl

/-- **No pairwise factoring.**  A three-way admissibility (parity of three Booleans) is not a
conjunction of three pairwise admissibilities. -/
theorem no_pairwise_factoring :
    ¬ ∃ (r₁ r₂ r₃ : Bool → Bool → Prop), ∀ a b c : Bool,
      (xor (xor a b) c = false) ↔ (r₁ a b ∧ r₂ b c ∧ r₃ a c) := by
  rintro ⟨r₁, r₂, r₃, h⟩
  have h1 := (h true true false).1 (by decide)
  have h2 := (h false true true).1 (by decide)
  have h3 := (h true false true).1 (by decide)
  have := (h true true true).2 ⟨h1.1, h2.2.1, h3.2.2⟩
  exact absurd this (by decide)

end Three

/-! ## Totality and deadlock -/

section Totality
variable {X₁ X₂ Y₁ Y₂ : Type}

/-- If the joint admissibility is an invariant of every pair of admissible member steps, two total
members give a total couple. -/
theorem total_couple_of_closed (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂)
    (R : A.S → B.S → Prop) (hA : Total A) (hB : Total B)
    (hR : ∀ a b x₁ x₂ a' b', A.adm a → B.adm b → R a b →
      A.step a (x₁, B.out b) a' → A.adm a' → B.step b (x₂, A.out a) b' → B.adm b' → R a' b') :
    Total (couple A B R) := by
  intro s ⟨ha, hb, hr⟩ x
  obtain ⟨a', ha1, ha2⟩ := hA s.1 ha (x.1, B.out s.2)
  obtain ⟨b', hb1, hb2⟩ := hB s.2 hb (x.2, A.out s.1)
  exact ⟨(a', b'), ⟨ha1, hb1⟩, ha2, hb2, hR _ _ _ _ _ _ ha hb hr ha1 ha2 hb1 hb2⟩

/-- One member can always stay and the partner is total on the `R`-fibre. -/
theorem total_couple_of_stay (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂)
    (R : A.S → B.S → Prop) (hstay : ∀ a y, A.adm a → A.step a y a)
    (hF : ∀ a b x, A.adm a → B.adm b → R a b →
      ∃ b', B.step b x b' ∧ B.adm b' ∧ R a b') :
    Total (couple A B R) := by
  intro s ⟨ha, hb, hr⟩ x
  obtain ⟨b', hb1, hb2, hb3⟩ := hF s.1 s.2 (x.2, A.out s.1) ha hb hr
  exact ⟨(s.1, b'), ⟨hstay _ _ ha, hb1⟩, ha, hb2, hb3⟩

theorem total_couple_trivial (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂)
    (hA : Total A) (hB : Total B) : Total (couple A B (fun _ _ => True)) :=
  total_couple_of_closed A B _ hA hB (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Actuator member: configuration `Bool`; each step drives to the commanded configuration. -/
abbrev actA : RMoore (Bool × Unit) Bool where
  S := Bool
  adm := fun _ => True
  step := fun _ x s' => s' = x.1
  out := id

/-- A stateless partner. -/
abbrev inertB : RMoore (Unit × Bool) Unit where
  S := Unit
  adm := fun _ => True
  step := fun _ _ _ => True
  out := fun _ => ()

/-- Joint admissibility forbidding the extended configuration. -/
def forbidExt : Bool → Unit → Prop := fun a _ => a = false

theorem actA_total : Total actA := fun _ _ x => ⟨x.1, rfl, trivial⟩

theorem inertB_total : Total inertB := fun _ _ _ => ⟨(), trivial, trivial⟩

/-- **Deadlock witness.**  Two total members whose jointly admissible combination is not the product:
the couple has an admissible state with no admissible successor under "drive to extended". -/
theorem not_total_couple : ¬ Total (couple actA inertB forbidExt) := by
  intro h
  obtain ⟨s', hs, _, _, hr⟩ := h (false, ()) ⟨trivial, trivial, rfl⟩ (true, ())
  have : s'.1 = true := hs.1
  exact absurd hr (by simp [forbidExt, this])

/-- The deadlocked state is reachable (initial), so the failure is not an unreachable-corner artifact. -/
theorem deadlock_reachable :
    Reach (couple actA inertB forbidExt) (fun s => s = (false, ())) (false, ()) ∧
    ∃ x, ∀ s', ¬ ((couple actA inertB forbidExt).step (false, ()) x s' ∧
                 (couple actA inertB forbidExt).adm s') := by
  refine ⟨Reach.init rfl ⟨trivial, trivial, rfl⟩, (true, ()), ?_⟩
  rintro s' ⟨hs, _, _, hr⟩
  have : s'.1 = true := hs.1
  exact absurd hr (by simp [forbidExt, this])

end Totality

/-! ## Hiding (abstraction of a member) -/

section Abstraction
variable {X₁ X₂ Y₁ Y₂ : Type}

/-- Abstraction onto `A` forgetting `B`: `B`'s readout becomes an opaque input; the only trace of `B`
kept is the projection of the joint admissibility. -/
abbrev abstrB (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (R : A.S → B.S → Prop) :
    RMoore (X₁ × Y₂) Y₁ :=
  ⟨A.S, fun a => A.adm a ∧ ∃ b, B.adm b ∧ R a b, A.step, A.out⟩

/-- **Soundness**: projection to `A` simulates the couple in the abstraction. -/
theorem abstrB_sound (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (R : A.S → B.S → Prop) :
    Sim (couple A B R) (abstrB A B R) Prod.fst (fun s x => (x.1, B.out s.2)) Prod.fst := by
  refine ⟨?_, ?_, ?_⟩
  · intro s ⟨ha, hb, hr⟩; exact ⟨ha, s.2, hb, hr⟩
  · intro s x s' _ h _; exact h.1
  · intro s _; rfl

theorem abstrB_reach_sound (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂)
    (R : A.S → B.S → Prop) {I : A.S × B.S → Prop} {I' : A.S → Prop}
    (hI : ∀ s, I s → I' s.1) {s : A.S × B.S}
    (hs : Reach (couple A B R) I s) : Reach (abstrB A B R) I' s.1 :=
  reach_sim (abstrB_sound A B R) hI hs

/-- The accompaniment hypothesis: from every admissible joint state, every step of `A` at the fixed
value `y₂` can be accompanied by some partner step staying admissible and `R`-compatible. -/
def Ext (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (R : A.S → B.S → Prop) (y₂ : Y₂) : Prop :=
  ∀ a b x₁ a', A.adm a → B.adm b → R a b → A.step a (x₁, y₂) a' → A.adm a' →
    ∃ x₂ b', B.step b (x₂, A.out a) b' ∧ B.adm b' ∧ R a' b'

theorem ext_of_trivial_total (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (y₂ : Y₂)
    (hB : Total B) (xB : X₂) : Ext A B (fun _ _ => True) y₂ := by
  intro a b x₁ a' _ hb _ _ _
  obtain ⟨b', h1, h2⟩ := hB b hb (xB, A.out a)
  exact ⟨xB, b', h1, h2, trivial⟩

/-- **Exactness.**  If `A` does not read the partner's readout, then under `Ext` the projection of the
couple onto the input-forgotten `A` is a bisimulation. -/
theorem abstr_exact (A : RMoore (X₁ × Y₂) Y₁) (B : RMoore (X₂ × Y₁) Y₂) (R : A.S → B.S → Prop)
    (y₂ : Y₂) (hA : IgnoresY A) (hE : Ext A B R y₂) :
    Bisim (couple A B R) (ign A y₂) Prod.fst (fun _ x => x.1) Prod.fst := by
  refine ⟨couple_proj_fst A B R y₂ hA, ?_⟩
  intro s ⟨ha, hb, hr⟩ y t hst hat
  obtain ⟨x₂, b', hb1, hb2, hb3⟩ := hE s.1 s.2 y t ha hb hr hst hat
  refine ⟨(y, x₂), (t, b'), rfl, ⟨?_, hb1⟩, ⟨hat, hb2, hb3⟩, rfl⟩
  exact (hA _ _ _ _ _).2 hst

/-- Feedback example (limit-switch flavour).  Member A: position `0..3`, advancing one unit per step
when commanded and the limit flag read from the partner is clear. -/
abbrev limA : RMoore (Bool × Bool) Nat where
  S := Nat
  adm := fun p => p ≤ 3
  step := fun p x p' => p' = if x.1 = true ∧ x.2 = false then min (p + 1) 3 else p
  out := id

/-- Member B: a limit switch whose flag is set from the position read one step earlier. -/
abbrev limB : RMoore (Unit × Nat) Bool where
  S := Bool
  adm := fun _ => True
  step := fun _ x f' => f' = decide (1 ≤ x.2)
  out := id

abbrev limC : RMoore (Bool × Unit) (Nat × Bool) := couple limA limB (fun _ _ => True)

/-- Invariant of the coupled limit-switch element: the position never reaches 3. -/
theorem limC_inv {s : limC.S} (h : Reach limC (fun s => s = (0, false)) s) :
    s.1 ≤ 2 ∧ (s.1 = 2 → s.2 = true) := by
  induction h with
  | init hi _ => subst hi; simp
  | @step s s' x hr hst ha' ih =>
      obtain ⟨hA, hB⟩ := hst
      obtain ⟨ih1, ih2⟩ := ih
      have hA' : s'.1 = if x.1 = true ∧ (limB.out s.2) = false then min (s.1 + 1) 3 else s.1 := hA
      have hB' : s'.2 = decide (1 ≤ (limA.out s.1)) := hB
      simp only [limA, limB, id] at hA' hB'
      cases hx : x.1 <;> cases hs2 : s.2 <;> simp_all <;> omega

/-- **Abstraction loses runs under feedback.**  The opaque-partner abstraction reaches position 3; the
real coupled element never does.  Forgetting `B` is sound but inexact when `A` reads `B`. -/
theorem abstrB_strict_loss :
    Reach (abstrB limA limB (fun _ _ => True)) (fun a => a = 0) 3 ∧
    ¬ ∃ b, Reach limC (fun s => s = (0, false)) (3, b) := by
  constructor
  · have h1 : Reach (abstrB limA limB (fun _ _ => True)) (fun a => a = 0) 0 :=
      Reach.init rfl ⟨by decide, false, trivial, trivial⟩
    have step : ∀ p p' : Nat, p ≤ 2 → p' = p + 1 →
        Reach (abstrB limA limB (fun _ _ => True)) (fun a => a = 0) p →
        Reach (abstrB limA limB (fun _ _ => True)) (fun a => a = 0) p' := by
      intro p p' hp hp' hr
      subst hp'
      refine Reach.step (true, false) hr ?_ ⟨by omega, false, trivial, trivial⟩
      show p + 1 = if (true = true ∧ false = false) then min (p + 1) 3 else p
      simp; omega
    exact step 2 3 (by omega) rfl (step 1 2 (by omega) rfl (step 0 1 (by omega) rfl h1))
  · rintro ⟨b, hb⟩
    have := (limC_inv hb).1
    exact absurd this (by simp)

end Abstraction

end RMoore

end ASIMath
