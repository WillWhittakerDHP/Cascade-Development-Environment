import ASIMath.Assembly

/-!
# ASIMath.Components — link-induced sharing: independent completion per component; hiding before pooling

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Constructed in MathDev-04; its MathDev-04 frozen-candidate review (no selected originals or S5; report in the MathDev-04 return)
is preserved in custody.  Verification and review scope of this version: the MathDev-05 account.  Core Lean only.

## Relations to the sources C19 and C28 (selected passages; related constructions, not ports)

**C19 (`Gen8/C19_Collective.lean`, `exists_ojoint_iff`, `vt_coupled`, `tiesHold_iff_const`).**  The
original derives the coupling from an incidence relation (`Wiring.att`, `Tie`, `Coupled` = reflexive–transitive
closure of shared branches), and keeps each branch flow single-valued by choosing the witness at a class
representative (`rep`).  `CWhole`/`CPres` below captures only the *component-completion pattern* with a
**supplied** partition; no instantiation map recovers C19's complete theorem (its gated laws, floating-branch
zero flow, cluster aggregates `ClusterSource`/`ClusterLoad` and per-component flow balance remain original
equipment).  With that qualification: in
`OPres.Valid` (`ASIMath.Organized`) every member's law holds at ONE shared assignment `σ`.  C19 shows
that the shared quantity is *per coupling class*: ties (a branch wired to two sources) make the drop
constant on a class, sources in different classes are not tied, and a collective realization exists
exactly when each class has one, **completed independently** (`exists_ojoint_iff`).  `CWhole`/`CPres` states the pattern generically:
members are partitioned into components by `κ`; one shared assignment per component;
`exists_valid_iff` says a formed present exists iff every component admits its own completion.  A
single shared assignment is the one-component case.  `member_possible_not_component_formed` keeps the
adverse case: members that are each possible alone, tied into one component, have no joint completion
— independent member possibility is not joint formation — while the same members in separate
components are formed (the partition is a modelling commitment, not a consequence of sharing a
global assignment).  The partition `κ` is *supplied*; deriving it from links, gating, floating branches and
the cluster laws are not ported.  No interpreted consumer instantiates `Components`/`OrganizedComponents`
in this candidate (`OPres.valid_iff_compAt` shows organized formation is the one-component case).

**C28 (`Gen8/C28_Heterogeneous.lean`, `Pool`, `Hid`, `HidSum`, `hid_sub_hidSum`, `hidSum_not_hid`).**
Hiding the shared assignment *before* composing is lossy: `SepObs` (each side's observable is
realizable somewhere) contains `JointObs` (one shared assignment realizes both), strictly in general.
`sepObs_iff_reconstructs` states the exact relationship to this extension: hiding-before-pooling is
exact iff the pair of readings *reconstructs* at the trivial key (`ASIMath.Reconstructs` with
`K = Unit`); with the key carried the pair reconstructs automatically
(`ASIMath.reconstructs_sigmaPair`).  `sumJoint_sub_sumSep` / `pinned_sum_not_joint` are the summed
observable of C28 with its pinned counterexample.

Scope.  Everything is generic; no physical premise.  C28's integer node examples are reproduced only
as the pinned pair used for the counterexample; the stored-mode, hysteresis and partial-record parts
of C28 are not addressed here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath

/-! ## 1. Components and independent completion (C19) -/

/-- A whole whose members are partitioned into components; each component has its own shared
assignment (type `S`), members respond heterogeneously (`V b`), and balance is per component. -/
structure CWhole where
  B : Type
  C : Type
  κ : B → C
  X : Type
  St : B → Type
  S : Type
  V : B → Type
  law : ∀ b, St b → X → S → V b → Prop
  bal : ∀ c : C, X → (∀ b, κ b = c → St b) → (∀ b, κ b = c → V b) → Prop

/-- A present: exogenous reference, installed data, one shared assignment per component, responses. -/
structure CPres (W : CWhole) where
  x : W.X
  a : ∀ b, W.St b
  σ : W.C → W.S
  r : ∀ b, W.V b

/-- **Formation.**  Every member's law holds at *its component's* shared assignment, and the
responses balance on every component. -/
def CPres.Valid {W : CWhole} (p : CPres W) : Prop :=
  (∀ b, W.law b (p.a b) p.x (p.σ (W.κ b)) (p.r b)) ∧
    ∀ c, W.bal c p.x (fun b _ => p.a b) (fun b _ => p.r b)

/-- Formation of one component `c` at the shared assignment `s` (only the component's members and
balance are mentioned). -/
def CWhole.CompValid (W : CWhole) (c : W.C) (x : W.X) (a : ∀ b, W.St b) (s : W.S)
    (r : ∀ b, W.V b) : Prop :=
  (∀ b, W.κ b = c → W.law b (a b) x s (r b)) ∧ W.bal c x (fun b _ => a b) (fun b _ => r b)

/-- **Independent completion per component (C19 `exists_ojoint_iff`, generic form).**  For given
exogenous reference and installed data a formed present exists exactly when every component admits its
own completion; the completions of different components are chosen independently. -/
theorem exists_valid_iff (W : CWhole) (x : W.X) (a : ∀ b, W.St b) :
    (∃ p : CPres W, p.x = x ∧ p.a = a ∧ p.Valid) ↔
      ∀ c, ∃ (s : W.S) (r : ∀ b, W.V b), W.CompValid c x a s r := by
  constructor
  · rintro ⟨p, rfl, rfl, hl, hb⟩ c
    refine ⟨p.σ c, p.r, ?_, hb c⟩
    intro b hbc
    subst hbc
    exact hl b
  · intro H
    let s : W.C → W.S := fun c => Classical.choose (H c)
    let r : W.C → ∀ b, W.V b := fun c => Classical.choose (Classical.choose_spec (H c))
    have h : ∀ c, W.CompValid c x a (s c) (r c) := fun c =>
      Classical.choose_spec (Classical.choose_spec (H c))
    refine ⟨⟨x, a, s, fun b => r (W.κ b) b⟩, rfl, rfl, fun b => (h (W.κ b)).1 b rfl, fun c => ?_⟩
    have e : (fun (b : W.B) (_ : W.κ b = c) => r (W.κ b) b) = (fun b _ => r c b) := by
      funext b hb
      subst hb
      rfl
    show W.bal c x (fun b _ => a b) (fun b _ => r (W.κ b) b)
    rw [e]
    exact (h c).2

/-- **Components are completed independently**: the formation of one component does not depend on the
assignments chosen for the others (two presents agreeing on a component's members and on its
assignment are formed on that component together). -/
theorem compValid_of_valid {W : CWhole} {p : CPres W} (hp : p.Valid) (c : W.C) :
    W.CompValid c p.x p.a (p.σ c) p.r := by
  refine ⟨fun b hb => ?_, hp.2 c⟩
  subst hb
  exact hp.1 b

/-- Valid presents restrict to formed components. -/
theorem valid_iff_forall_compValid {W : CWhole} (p : CPres W) :
    p.Valid ↔ ∀ c, W.CompValid c p.x p.a (p.σ c) p.r :=
  ⟨fun h c => compValid_of_valid h c, fun h =>
    ⟨fun b => (h (W.κ b)).1 b rfl, fun c => (h c).2⟩⟩

/-! ### Adverse: independent member possibility is not joint formation; the partition matters

Two members `false`, `true`; the shared assignment is a `Bool`; member `b` requires the shared
assignment to equal `b`.  Each member alone has a completion.  In one component there is none; in
two components there is one. -/

/-- The two-member whole with a given component structure. -/
def pairWhole (C : Type) (κ : Bool → C) : CWhole where
  B := Bool
  C := C
  κ := κ
  X := Unit
  St := fun _ => Unit
  S := Bool
  V := fun _ => Unit
  law := fun b _ _ s _ => s = b
  bal := fun _ _ _ _ => True

/-- **One shared component: no formed present**, although each member's own law is satisfiable. -/
theorem member_possible_not_component_formed :
    (∀ b : Bool, ∃ s : Bool, s = b) ∧
    ¬ ∃ p : CPres (pairWhole Unit (fun _ => ())), p.Valid := by
  refine ⟨fun b => ⟨b, rfl⟩, ?_⟩
  rintro ⟨p, hl, _⟩
  have h1 : p.σ () = false := hl false
  have h2 : p.σ () = true := hl true
  rw [h1] at h2
  cases h2

/-- **Two components: a formed present exists** (each member completes at its own assignment). -/
theorem separate_components_formed :
    ∃ p : CPres (pairWhole Bool (fun b => b)), p.Valid :=
  ⟨⟨(), fun _ => (), fun b => b, fun _ => ()⟩, fun _ => rfl, fun _ => trivial⟩

/-! ## 2. Hiding the shared assignment before composing (C28) -/

section Hiding

variable {Sg O₁ O₂ : Type}

/-- An observable `o` is realizable for the law `R` when some shared assignment gives it. -/
def Realizable (R : Sg → O₁ → Prop) (o : O₁) : Prop := ∃ s, R s o

/-- Pooled: ONE shared assignment realizes both observables. -/
def JointObs (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) (o₁ : O₁) (o₂ : O₂) : Prop :=
  ∃ s, R₁ s o₁ ∧ R₂ s o₂

/-- Hidden separately: each observable is realizable, with its own assignment. -/
def SepObs (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) (o₁ : O₁) (o₂ : O₂) : Prop :=
  Realizable R₁ o₁ ∧ Realizable R₂ o₂

/-- Pooled implies separately realizable (C28 `hid_sub_hidSum`): always sound. -/
theorem sepObs_of_jointObs {R₁ : Sg → O₁ → Prop} {R₂ : Sg → O₂ → Prop} {o₁ : O₁} {o₂ : O₂}
    (h : JointObs R₁ R₂ o₁ o₂) : SepObs R₁ R₂ o₁ o₂ :=
  let ⟨s, h1, h2⟩ := h
  ⟨⟨s, h1⟩, ⟨s, h2⟩⟩

/-- **Hiding before pooling is exact iff the readings reconstruct at the trivial key.**  The
carriers are the realizable observables of each side and the pooled pairs; the key is dropped
(`K = Unit`).  With the shared assignment carried as the key the pair reconstructs automatically
(`ASIMath.reconstructs_sigmaPair`). -/
theorem sepObs_iff_reconstructs (R₁ : Sg → O₁ → Prop) (R₂ : Sg → O₂ → Prop) :
    (∀ o₁ o₂, SepObs R₁ R₂ o₁ o₂ → JointObs R₁ R₂ o₁ o₂) ↔
      Reconstructs (X₁ := {o // Realizable R₁ o}) (X₂ := {o // Realizable R₂ o}) (K := Unit)
        (Wh := {q : O₁ × O₂ // JointObs R₁ R₂ q.1 q.2})
        (fun _ => ()) (fun _ => ())
        (fun w => ⟨w.1.1, (sepObs_of_jointObs w.2).1⟩)
        (fun w => ⟨w.1.2, (sepObs_of_jointObs w.2).2⟩) := by
  constructor
  · intro h x₁ x₂ _
    exact ⟨⟨(x₁.1, x₂.1), h x₁.1 x₂.1 ⟨x₁.2, x₂.2⟩⟩, rfl, rfl⟩
  · intro h o₁ o₂ hs
    obtain ⟨w, h1, h2⟩ := h ⟨o₁, hs.1⟩ ⟨o₂, hs.2⟩ rfl
    have e1 : w.1.1 = o₁ := congrArg Subtype.val h1
    have e2 : w.1.2 = o₂ := congrArg Subtype.val h2
    have hw := w.2
    rw [e1, e2] at hw
    exact hw

/-- **Pinned counterexample** (C28 `hidSum_not_hid`): one member pinned at assignment `1` with
observable `5`, the other at assignment `2` with observable `-5`.  Each observable is realizable;
no single assignment realizes both. -/
theorem pinned_not_joint :
    SepObs (Sg := Int) (O₁ := Int) (O₂ := Int) (fun s o => s = 1 ∧ o = 5)
      (fun s o => s = 2 ∧ o = -5) 5 (-5) ∧
    ¬ JointObs (Sg := Int) (O₁ := Int) (O₂ := Int) (fun s o => s = 1 ∧ o = 5)
      (fun s o => s = 2 ∧ o = -5) 5 (-5) := by
  refine ⟨⟨⟨1, rfl, rfl⟩, ⟨2, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨s, ⟨h1, _⟩, ⟨h2, _⟩⟩
  omega

/-- Hiding before pooling is therefore not exact in general: the pinned laws do not reconstruct at
the trivial key. -/
theorem pinned_not_reconstructs :
    ¬ (∀ o₁ o₂ : Int, SepObs (Sg := Int) (fun s o => s = 1 ∧ o = 5) (fun s o => s = 2 ∧ o = -5)
        o₁ o₂ → JointObs (Sg := Int) (fun s o => s = 1 ∧ o = 5) (fun s o => s = 2 ∧ o = -5) o₁ o₂) :=
  fun h => pinned_not_joint.2 (h 5 (-5) pinned_not_joint.1)

end Hiding

section SumHiding

variable {Sg : Type}

/-- The summed observable of one shared assignment (C28 `Hid` of a pooled node). -/
def SumJoint (R₁ R₂ : Sg → Int → Prop) (o : Int) : Prop :=
  ∃ s o₁ o₂, R₁ s o₁ ∧ R₂ s o₂ ∧ o = o₁ + o₂

/-- The summed observable with the assignments hidden separately (C28 `HidSum`). -/
def SumSep (R₁ R₂ : Sg → Int → Prop) (o : Int) : Prop :=
  ∃ o₁ o₂, o = o₁ + o₂ ∧ Realizable R₁ o₁ ∧ Realizable R₂ o₂

theorem sumJoint_sub_sumSep {R₁ R₂ : Sg → Int → Prop} {o : Int} (h : SumJoint R₁ R₂ o) :
    SumSep R₁ R₂ o :=
  let ⟨s, o₁, o₂, h1, h2, e⟩ := h
  ⟨o₁, o₂, e, ⟨s, h1⟩, ⟨s, h2⟩⟩

/-- The pinned pair: total `0` is reachable with separately hidden assignments but not with one. -/
theorem pinned_sum_not_joint :
    SumSep (Sg := Int) (fun s o => s = 1 ∧ o = 5) (fun s o => s = 2 ∧ o = -5) 0 ∧
    ¬ SumJoint (Sg := Int) (fun s o => s = 1 ∧ o = 5) (fun s o => s = 2 ∧ o = -5) 0 := by
  refine ⟨⟨5, -5, by omega, ⟨1, rfl, rfl⟩, ⟨2, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨s, o₁, o₂, ⟨h1, _⟩, ⟨h2, _⟩, _⟩
  omega

end SumHiding

end ASIMath
