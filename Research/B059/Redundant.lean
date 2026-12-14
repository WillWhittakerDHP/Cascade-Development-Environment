import Cascade.Assembly
import Cascade.Abstraction
import Mathlib.Data.Fintype.Prod

/-!
**Provenance (B059, formalizer-2).**  Verbatim copy of
`COMMISSIONS/B3-A05/exterior/Redundant.lean` at experimental commit
exp:3559da1cc73d3a95e9812e4c0c7be7614f429560 (sha256 03981276969c4ef1…), the source of card
mf6y7y54.  Only this provenance paragraph is added; every declaration below is unchanged and is
re-elaborated here on the 1.0.1+lean4.36.0 build.
-/

/-!
# Revised model after critique: a seal and a check valve in series (B3-A05, on N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.  `Drain.lean`
keeps the first construction; this file answers the critic's findings 1, 3, 4 and 5 (see
`CRITIC.md` and the README).

**Change of model.**  The fixture route now holds two members in series: the trap (a retained
water seal, a *quantity* `Depth = Fin 4`) and a backwater check valve (a *directional passage
constraint*, named modes `closes` / `stuck`).  Gas reaches the room through the fixture route only
if both pass it; a loose cleanout plug is a parallel route.  The vent is kept for the
organization comparison.  Context: whether the sewer side carries gas on the occasion.

* Local passage meanings (supplied static laws, sewer-to-room direction only): the trap passes
  gas iff `depth = 0`; the valve passes iff `stuck`; the plug iff `loose`; the vent iff `clear`.
* Organization (supplied route enumeration): `orgOut = [[trap, check], [cleanout]]` (vent
  terminates outdoors); `orgIn` adds `[vent]`.
* Whole condition `isolates org x`: every route contains a member that does not pass.  Under
  `orgOut` it is `(trap sealed ∨ valve closes) ∧ plug seated`, which no conjunction of separately
  stated part predicates expresses (`isolates_not_partwise`).
* Readout `odor`, test act `test`, interface `gasAtFixture`, the two laws and the tolerance
  criterion as in `Drain.lean`, with a valve criterion `closes`.

**Fault classes.**  Every part fault and combination is admitted (`every_inside_admitted`).
Excluded by supply, and named as such: a failed test charge (charge law), a missed odor (exact
detection; weakened in `limit_*`), dynamic seal loss during the test (static passage laws), and,
until §6, change of the parts between the evidence's occasion and the question's.
-/

namespace B3A05.Redundant

open Cascade.Answer Cascade.Family Cascade.Assembly

abbrev Depth := Fin 4

inductive Check | closes | stuck
  deriving DecidableEq, Repr
inductive Plug | seated | loose
  deriving DecidableEq, Repr
inductive Vent | clear | blocked
  deriving DecidableEq, Repr
inductive Sewer | charged | quiet
  deriving DecidableEq, Repr

instance : Fintype Check := ⟨{.closes, .stuck}, by intro x; cases x <;> simp⟩
instance : Fintype Plug := ⟨{.seated, .loose}, by intro x; cases x <;> simp⟩
instance : Fintype Vent := ⟨{.clear, .blocked}, by intro x; cases x <;> simp⟩
instance : Fintype Sewer := ⟨{.charged, .quiet}, by intro x; cases x <;> simp⟩

structure Inside where
  depth : Depth
  check : Check
  plug : Plug
  vent : Vent
  sewer : Sewer
  deriving DecidableEq, Repr

def Inside.equiv : Inside ≃ Depth × Check × Plug × Vent × Sewer where
  toFun x := (x.depth, x.check, x.plug, x.vent, x.sewer)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Inside := Fintype.ofEquiv _ Inside.equiv.symm

structure Outside where
  test : Bool
  odor : Bool
  deriving DecidableEq, Repr

def Outside.equiv : Outside ≃ Bool × Bool where
  toFun y := (y.test, y.odor)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Outside := Fintype.ofEquiv _ Outside.equiv.symm

inductive Part | trap | check | cleanout | vent
  deriving DecidableEq, Repr

def passes : Part → Inside → Bool
  | .trap, x => x.depth == 0
  | .check, x => x.check == .stuck
  | .cleanout, x => x.plug == .loose
  | .vent, x => x.vent == .clear

abbrev Org := List (List Part)

def orgOut : Org := [[.trap, .check], [.cleanout]]
def orgIn : Org := [[.trap, .check], [.cleanout], [.vent]]

def isolates (org : Org) (x : Inside) : Bool := org.all (fun r => r.any (fun p => !passes p x))
def gasAtFixture (org : Org) (x : Inside) : Bool := x.sewer == .charged && !isolates org x

def trapSealed (x : Inside) : Bool := x.depth != 0
def trapOK (x : Inside) : Bool := decide (2 ≤ x.depth.val)
def allPartsOK (x : Inside) : Bool :=
  trapOK x && x.check == .closes && x.plug == .seated && x.vent == .clear
def allClosed (x : Inside) : Bool :=
  !passes .trap x && !passes .check x && !passes .cleanout x && !passes .vent x

def lawful (org : Org) (m : Inside × Outside) : Bool :=
  (m.2.odor == gasAtFixture org m.1) && (!m.2.test || m.1.sewer == .charged)

def Γ (org : Org) : Set (Inside × Outside) := {m | lawful org m = true}

instance (org : Org) (m : Inside × Outside) : Decidable (m ∈ Γ org) :=
  inferInstanceAs (Decidable (lawful org m = true))

instance {M : Type} (D : Set M) (e : M → Prop) [∀ m, Decidable (m ∈ D)] [DecidablePred e]
    (m : M) : Decidable (m ∈ restrict D e) :=
  inferInstanceAs (Decidable (m ∈ D ∧ e m))

def ev (t o : Bool) (m : Inside × Outside) : Prop := m.2.test = t ∧ m.2.odor = o

instance (t o : Bool) : DecidablePred (ev t o) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def xs (d : Depth) (c : Check) (p : Plug) (v : Vent) (s : Sewer) : Inside := ⟨d, c, p, v, s⟩

/-! ## 1. Admission retains faults; the whole criterion is not partwise -/

theorem every_inside_admitted (org : Org) (x : Inside) : ∃ y, (x, y) ∈ Γ org :=
  ⟨⟨false, gasAtFixture org x⟩, by simp [Γ, lawful]⟩

theorem isolates_orgOut_eq (x : Inside) :
    isolates orgOut x = ((trapSealed x || x.check == .closes) && x.plug == .seated) := by
  revert x; decide

/-- **The whole criterion is not a conjunction of part predicates**, whatever predicates are
chosen for the trap's depth, the valve, the plug, the vent and the context. -/
theorem isolates_not_partwise :
    ¬ ∃ (a : Depth → Bool) (b : Check → Bool) (c : Plug → Bool) (d : Vent → Bool)
        (e : Sewer → Bool), ∀ x : Inside,
        isolates orgOut x = (a x.depth && b x.check && c x.plug && d x.vent && e x.sewer) := by
  rintro ⟨a, b, c, d, e, h⟩
  have h1 : (a 0 && b .closes && c .seated && d .clear && e .quiet) = true := by
    exact (h (xs 0 .closes .seated .clear .quiet)).symm.trans (by decide : isolates orgOut (xs 0 .closes .seated .clear .quiet) = true)
  have h2 : (a 2 && b .stuck && c .seated && d .clear && e .quiet) = true := by
    exact (h (xs 2 .stuck .seated .clear .quiet)).symm.trans (by decide : isolates orgOut (xs 2 .stuck .seated .clear .quiet) = true)
  have h3 : (a 0 && b .stuck && c .seated && d .clear && e .quiet) = false := by
    exact (h (xs 0 .stuck .seated .clear .quiet)).symm.trans (by decide : isolates orgOut (xs 0 .stuck .seated .clear .quiet) = false)
  simp only [Bool.and_eq_true] at h1 h2
  rw [h1.1.1.1.1, h2.1.1.1.2, h1.1.1.2, h1.1.2, h1.2] at h3
  simp at h3

/-! ## 2. The inquiry comparison -/

/-- Untested, no odor: the hidden seal and the whole are open. -/
theorem untested_quiet_open :
    Field.Underdetermined (restrict (Γ orgOut) (ev false false)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev false false)) (isolates orgOut ∘ Prod.fst) :=
  ⟨⟨(xs 0 .closes .seated .clear .quiet, ⟨false, false⟩), by decide,
      (xs 2 .closes .seated .clear .quiet, ⟨false, false⟩), by decide, by decide⟩,
    ⟨(xs 0 .stuck .seated .clear .quiet, ⟨false, false⟩), by decide,
      (xs 2 .closes .seated .clear .quiet, ⟨false, false⟩), by decide, by decide⟩⟩

/-- Same exterior record, different hidden answers: `Abstraction.nonidentifiable`. -/
theorem seal_not_identified :
    ¬ ∃ f : Outside → Bool,
      f (⟨false, false⟩ : Outside) = trapSealed (xs 0 .closes .seated .clear .quiet) ∧
        f (⟨false, false⟩ : Outside) = trapSealed (xs 2 .closes .seated .clear .quiet) :=
  Cascade.Abstraction.nonidentifiable (W := Inside × Outside) Prod.snd (trapSealed ∘ Prod.fst)
    (w₁ := (xs 0 .closes .seated .clear .quiet, ⟨false, false⟩))
    (w₂ := (xs 2 .closes .seated .clear .quiet, ⟨false, false⟩)) rfl (by decide)

/-- **Tested, no odor (exact detection, successful charge): the whole is settled; the seal and
the valve, both participants, stay open; only their disjunction and the plug are settled.** -/
theorem tested_quiet :
    Field.Determined (restrict (Γ orgOut) (ev true false)) (isolates orgOut ∘ Prod.fst) true ∧
      Field.Determined (restrict (Γ orgOut) (ev true false))
        (fun m => trapSealed m.1 || m.1.check == .closes) true ∧
      Field.Determined (restrict (Γ orgOut) (ev true false)) (fun m => m.1.plug) .seated ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (fun m => m.1.check) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (trapOK ∘ Prod.fst) := by
  have w : (xs 2 .closes .seated .clear .charged, (⟨true, false⟩ : Outside)) ∈
      restrict (Γ orgOut) (ev true false) := by decide
  refine ⟨⟨⟨_, w⟩, ?_⟩, ⟨⟨_, w⟩, ?_⟩, ⟨⟨_, w⟩, ?_⟩,
    ⟨(xs 0 .closes .seated .clear .charged, ⟨true, false⟩), by decide, _, w, by decide⟩,
    ⟨(xs 2 .stuck .seated .clear .charged, ⟨true, false⟩), by decide, _, w, by decide⟩,
    ⟨(xs 1 .closes .seated .clear .charged, ⟨true, false⟩), by decide, _, w, by decide⟩⟩ <;>
  · rintro ⟨x, y⟩ hm; revert x y hm; decide

/-- Tested, odor: the whole's failure is settled; every participant's state stays open. -/
theorem tested_odor :
    Field.Determined (restrict (Γ orgOut) (ev true true)) (isolates orgOut ∘ Prod.fst) false ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true true)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true true)) (fun m => m.1.check) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true true)) (fun m => m.1.plug) := by
  have w : (xs 0 .stuck .seated .clear .charged, (⟨true, true⟩ : Outside)) ∈
      restrict (Γ orgOut) (ev true true) := by decide
  refine ⟨⟨⟨_, w⟩, ?_⟩,
    ⟨(xs 2 .closes .loose .clear .charged, ⟨true, true⟩), by decide, _, w, by decide⟩,
    ⟨(xs 2 .closes .loose .clear .charged, ⟨true, true⟩), by decide, _, w, by decide⟩,
    ⟨(xs 2 .closes .loose .clear .charged, ⟨true, true⟩), by decide, _, w, by decide⟩⟩
  rintro ⟨x, y⟩ hm; revert x y hm; decide

/-- **A further observation resolves the hidden question; the whole needed none.**  Adding an
inspection of the valve (it closes) to "tested, no odor" leaves the seal open; adding "the valve
is stuck" settles that the trap is sealed. -/
theorem valve_observation_resolves :
    Field.Underdetermined
        (restrict (Γ orgOut) (fun m => ev true false m ∧ m.1.check = .closes))
        (trapSealed ∘ Prod.fst) ∧
      Field.Determined
        (restrict (Γ orgOut) (fun m => ev true false m ∧ m.1.check = .stuck))
        (trapSealed ∘ Prod.fst) true := by
  refine ⟨⟨(xs 0 .closes .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .closes .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨⟨(xs 2 .stuck .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩⟩
  rintro ⟨x, y⟩ hm; revert x y hm; decide

/-! ## 3. A negative reading needs a detectability premise -/

def lawfulLimit (org : Org) (m : Inside × Outside) : Bool :=
  (!m.2.odor || gasAtFixture org m.1) && (!m.2.test || m.1.sewer == .charged)

def ΓLimit (org : Org) : Set (Inside × Outside) := {m | lawfulLimit org m = true}

instance (org : Org) (m : Inside × Outside) : Decidable (m ∈ ΓLimit org) :=
  inferInstanceAs (Decidable (lawfulLimit org m = true))

/-- Sound but incomplete detection: the tested negative leaves the whole open; the tested
positive still settles its failure. -/
theorem limit_asymmetry :
    Field.Underdetermined (restrict (ΓLimit orgOut) (ev true false)) (isolates orgOut ∘ Prod.fst) ∧
      Field.Determined (restrict (ΓLimit orgOut) (ev true true)) (isolates orgOut ∘ Prod.fst)
        false := by
  refine ⟨⟨(xs 0 .stuck .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .closes .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨⟨(xs 0 .stuck .seated .clear .charged, ⟨true, true⟩), by decide⟩, ?_⟩⟩
  rintro ⟨x, y⟩ hm; revert x y hm; decide

/-! ## 4. All-parts rules and organization -/

/-- "Isolates iff every part closed" fails on a participant: a dry trap behind a closing valve. -/
theorem all_closed_rule_fails :
    (∀ x, allClosed x = true → isolates orgOut x = true) ∧
      isolates orgOut (xs 0 .closes .seated .blocked .quiet) = true ∧
      allClosed (xs 0 .closes .seated .blocked .quiet) = false := by decide

/-- Locally acceptable parts suffice for isolation under one organization and not under another;
a locally faulty assembly can isolate. -/
theorem organization_decides :
    (∀ x, allPartsOK x = true → isolates orgOut x = true) ∧
      allPartsOK (xs 2 .closes .seated .clear .quiet) = true ∧
      isolates orgIn (xs 2 .closes .seated .clear .quiet) = false ∧
      isolates orgOut (xs 0 .closes .seated .blocked .quiet) = true ∧
      allPartsOK (xs 0 .closes .seated .blocked .quiet) = false := by decide

/-! ## 5. The bridge to `field_of_amalg` depends on where the act is placed -/

/-- **Act on the hidden side** (critic's split): inside `(parts and context, test)`, outside the
odor reading, interface the fixture value. -/
def actInside (org : Org) : PreSurgery (Γ org) (Inside × Bool) Bool Bool where
  ins m := (m.1, m.2.test)
  out m := m.2.odor
  ι p := gasAtFixture org p.1
  κ := id
  compat m hm := by
    change lawful org m = true at hm
    simp only [lawful, Bool.and_eq_true, beq_iff_eq] at hm
    exact hm.1.symm

theorem amalg_actInside (org : Org) : Amalg (actInside org) := by
  rintro ⟨x, y⟩ hm ⟨x', y'⟩ _ he
  refine ⟨(x, ⟨y.test, y'.odor⟩), ?_, rfl, rfl⟩
  change gasAtFixture org x = y'.odor at he
  change lawful org (x, y) = true at hm
  change lawful org (x, ⟨y.test, y'.odor⟩) = true
  simp only [lawful, Bool.and_eq_true, beq_iff_eq] at hm ⊢
  exact ⟨he.symm, hm.2⟩

/-- **The bridge on the whole family**: the hidden field under "tested" (inside evidence) and an
odor record (outside evidence) is computed from the fixture values the record permits. -/
theorem whole_family_field (org : Org) {A : Type} (q : Inside × Bool → A) (o : Bool → Prop) :
    Field (restrict (Γ org) (fun m => m.2.test = true ∧ o m.2.odor)) (q ∘ (actInside org).ins) =
      ⋃ v ∈ {v | ∃ m ∈ Γ org, o m.2.odor ∧ m.2.odor = v},
        Field (restrict (Γ org) (fun m => m.2.test = true ∧ gasAtFixture org m.1 = v))
          (q ∘ (actInside org).ins) :=
  field_of_amalg (actInside org) (amalg_actInside org) q (fun p => p.2 = true) o

/-- **Act on the exterior side**: no single-valued interface of any type amalgamates.  This is
an obstruction relative to that split, not to the question (`whole_family_field`, `tested_quiet`). -/
theorem no_single_valued_interface_actOutside {I : Type}
    (S : PreSurgery (Γ orgOut) Inside Outside I) (hins : S.ins = Prod.fst)
    (hout : S.out = Prod.snd) : ¬ Amalg S := by
  intro hA
  have m1 : (xs 0 .stuck .seated .clear .quiet, (⟨false, false⟩ : Outside)) ∈ Γ orgOut := by
    decide
  have m2 : (xs 2 .closes .seated .clear .charged, (⟨false, false⟩ : Outside)) ∈ Γ orgOut := by
    decide
  have m3 : (xs 2 .closes .seated .clear .charged, (⟨true, false⟩ : Outside)) ∈ Γ orgOut := by
    decide
  have c1 := S.compat _ m1
  have c2 := S.compat _ m2
  have c3 := S.compat _ m3
  rw [hins, hout] at c1 c2 c3
  have he : S.ι (S.ins (xs 0 .stuck .seated .clear .quiet, (⟨false, false⟩ : Outside))) =
      S.κ (S.out (xs 2 .closes .seated .clear .charged, (⟨true, false⟩ : Outside))) := by
    rw [hins, hout]; exact c1.trans (c2.symm.trans c3)
  obtain ⟨m, hm, e1, e2⟩ := hA _ m1 _ m3 he
  rw [hins] at e1; rw [hout] at e2
  have : m = (xs 0 .stuck .seated .clear .quiet, ⟨true, false⟩) := Prod.ext e1 e2
  subst this
  exact absurd hm (by decide)

/-- The charge law across that split is native `NonDifunctional.K`. -/
theorem charge_law_is_K (t : Bool) (s : Sewer) :
    (!t || s == .charged) = true ↔ NonDifunctional.K t (s == .charged) := by
  cases t <;> cases s <;> simp [NonDifunctional.K]

/-! ## 6. Evidence on one occasion, a question on a later one -/

/-- Situations `((parts and context at a, trap depth at b), exterior record at a)`.  Valve and
plug persist (supplied).  The supplied loss law: between `a` and `b` the trap loses at most one
unit and gains none. -/
def lawfulLater (org : Org) (m : (Inside × Depth) × Outside) : Bool :=
  lawful org (m.1.1, m.2) && decide (m.1.2.val ≤ m.1.1.depth.val) &&
    decide (m.1.1.depth.val ≤ m.1.2.val + 1)

def ΓLater (org : Org) : Set ((Inside × Depth) × Outside) := {m | lawfulLater org m = true}

instance (org : Org) (m : (Inside × Depth) × Outside) : Decidable (m ∈ ΓLater org) :=
  inferInstanceAs (Decidable (lawfulLater org m = true))

/-- Isolation at the later occasion. -/
def isolatesLater (org : Org) (m : (Inside × Depth) × Outside) : Bool :=
  isolates org { m.1.1 with depth := m.1.2 }

def evL (t o : Bool) (m : (Inside × Depth) × Outside) : Prop := m.2.test = t ∧ m.2.odor = o

instance (t o : Bool) : DecidablePred (evL t o) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- **The aligned test settles isolation now and not later; the trap tolerance, observed now,
settles it later under the loss law.**  The tolerance acquires a consequence through a supplied
loss law; the settled present whole does not carry it. -/
theorem later_needs_tolerance :
    Field.Determined (restrict (ΓLater orgOut) (evL true false))
        (fun m => isolates orgOut m.1.1) true ∧
      Field.Underdetermined (restrict (ΓLater orgOut) (evL true false)) (isolatesLater orgOut) ∧
      Field.Determined
        (restrict (ΓLater orgOut) (fun m => evL true false m ∧ trapOK m.1.1 = true))
        (isolatesLater orgOut) true := by
  have w : ((xs 2 .closes .seated .clear .charged, (2 : Depth)), (⟨true, false⟩ : Outside)) ∈
      restrict (ΓLater orgOut) (evL true false) := by decide
  refine ⟨⟨⟨_, w⟩, ?_⟩,
    ⟨((xs 1 .stuck .seated .clear .charged, 0), ⟨true, false⟩), by decide, _, w, by decide⟩,
    ⟨⟨((xs 2 .stuck .seated .clear .charged, 1), ⟨true, false⟩), by decide⟩, ?_⟩⟩ <;>
  · rintro ⟨⟨x, d⟩, y⟩ hm; revert x d y hm; decide

end B3A05.Redundant
