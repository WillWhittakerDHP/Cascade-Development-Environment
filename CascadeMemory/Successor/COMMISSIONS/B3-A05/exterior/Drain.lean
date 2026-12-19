import Cascade.Assembly
import Cascade.Abstraction
import Mathlib.Data.Fintype.Prod

/-!
# Exterior evidence about a hidden passive condition and a whole condition (B3-A05, on N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.

**This is the first construction, preserved with the critic's corrections marked.**  The revised
model is `Redundant.lean`.  Corrections (see `CRITIC.md`): with only one-part routes, `isolates`
here *is* a conjunction over the parts the organization makes participants (critic finding 3);
the obstruction of §5 is relative to placing the test act on the exterior side (finding 1);
§3's misaligned family only deletes the charge law (finding 5); and the tested settlement uses
exact detection and a successful charge (finding 2, §3b).

**The organized whole.**  A fixture drain assembly separating a room from a sewer side.  Three
differently typed parts, each with an independently stated local meaning:

* the **trap**, whose retained condition is a *quantity*, the depth of standing water
  (`Depth = Fin 4`, supplied units; a finite abstraction);
* the **cleanout plug**, a *named mode* (`seated`, `loose`);
* the **vent**, a *named mode* (`clear`, `blocked`).

One further condition is **not** a part of the assembly: whether the sewer side carries gas on
the occasion (`Sewer`: `charged`, `quiet`).  It is context, needed to interpret a manifestation.

**Local passage meanings (supplied laws).**  The trap passes sewer gas iff it holds no water
(`depth = 0`); a loose plug passes gas; a clear vent passes gas.  These are static, deliberately
simplified laws; pressure transients, siphonage and evaporation are outside the model.

**Organization (supplied).**  An organization lists the routes from the sewer side to the room,
each a list of parts in series (Book II's route reading, enumerated, not derived here).  In
`orgOut` the vent terminates outdoors, so its route does not reach the room; in `orgIn` it
terminates indoors.

**The whole condition** `isolates org x`: every route to the room contains a part that does not
pass gas.  It is a standing, passive condition of the assembly: it concerns what would happen if
gas were present, and holds with no activity.  It is computed from the parts and the organization;
with these one-part routes it is a conjunction over the participating parts; `all_closed_rule_fails`
only shows that the vent participates in no `orgOut` route (corrected after critique).

**The exterior readout** `odor`: the inspector perceives sewer gas (or test smoke) at the fixture
during this observation.  Its meaning is about the room side on this occasion; it is not the
target.  **Interface value** `gasAtFixture`: gas reaches the fixture, i.e. the sewer is charged and
the assembly does not isolate.  Detection is assumed exact within the observation's scope; this is
supply and is stated as a law of the family, not derived.

**Test act** `test`: the inspector charges the sewer side with test smoke on this occasion.

**Admitted family** `Γ org`: every combination of part values and context (faults included),
every exterior record, subject to exactly two laws: the reading law (odor iff gas at the fixture)
and the charge law (a test on this occasion charges the sewer on this occasion).  The **criterion**
of acceptability (trap depth at least 2, plug seated, vent clear) is a separate, supplied tolerance;
it is never imposed on the family.
-/

namespace B3A05

open Cascade.Answer Cascade.Family Cascade.Assembly

/-! ## Local meanings, organization, whole condition -/

abbrev Depth := Fin 4

inductive Plug | seated | loose
  deriving DecidableEq, Repr

inductive Vent | clear | blocked
  deriving DecidableEq, Repr

inductive Sewer | charged | quiet
  deriving DecidableEq, Repr

instance : Fintype Plug := ⟨{.seated, .loose}, by intro x; cases x <;> simp⟩
instance : Fintype Vent := ⟨{.clear, .blocked}, by intro x; cases x <;> simp⟩
instance : Fintype Sewer := ⟨{.charged, .quiet}, by intro x; cases x <;> simp⟩

/-- The hidden side: the assembly's parts and the sewer-side context on this occasion. -/
structure Inside where
  depth : Depth
  plug : Plug
  vent : Vent
  sewer : Sewer
  deriving DecidableEq, Repr

def Inside.equiv : Inside ≃ Depth × Plug × Vent × Sewer where
  toFun x := (x.depth, x.plug, x.vent, x.sewer)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype Inside := Fintype.ofEquiv _ Inside.equiv.symm

/-- The exterior side: the inspector's act and reading on this occasion. -/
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

inductive Part | trap | cleanout | vent
  deriving DecidableEq, Repr

/-- Independently stated local passage meanings. -/
def passes : Part → Inside → Bool
  | .trap, x => x.depth == 0
  | .cleanout, x => x.plug == .loose
  | .vent, x => x.vent == .clear

/-- An organization: the routes from the sewer side to the room, each a series of parts. -/
abbrev Org := List (List Part)

/-- Vent terminates outdoors: its route does not reach the room. -/
def orgOut : Org := [[.trap], [.cleanout]]
/-- Vent terminates indoors. -/
def orgIn : Org := [[.trap], [.cleanout], [.vent]]

/-- **The whole condition.**  Every room route contains a part that does not pass gas. -/
def isolates (org : Org) (x : Inside) : Bool := org.all (fun r => r.any (fun p => !passes p x))

/-- The interface value: sewer gas reaches the fixture on this occasion. -/
def gasAtFixture (org : Org) (x : Inside) : Bool := x.sewer == .charged && !isolates org x

/-- Hidden question about a passive condition: does the trap retain a seal? -/
def trapSealed (x : Inside) : Bool := x.depth != 0

/-! ## The supplied tolerance (criterion), kept apart from admission -/

def trapOK (x : Inside) : Bool := decide (2 ≤ x.depth.val)
def plugOK (x : Inside) : Bool := x.plug == .seated
def ventOK (x : Inside) : Bool := x.vent == .clear
def allPartsOK (x : Inside) : Bool := trapOK x && plugOK x && ventOK x

/-! ## The admitted joint family -/

/-- The two laws: reading (odor iff gas at the fixture) and charge (a test charges the sewer). -/
def lawful (org : Org) (m : Inside × Outside) : Bool :=
  (m.2.odor == gasAtFixture org m.1) && (!m.2.test || m.1.sewer == .charged)

def Γ (org : Org) : Set (Inside × Outside) := {m | lawful org m = true}

instance (org : Org) (m : Inside × Outside) : Decidable (m ∈ Γ org) :=
  inferInstanceAs (Decidable (lawful org m = true))

instance {M : Type} (D : Set M) (e : M → Prop) [∀ m, Decidable (m ∈ D)] [DecidablePred e]
    (m : M) : Decidable (m ∈ restrict D e) :=
  inferInstanceAs (Decidable (m ∈ D ∧ e m))

theorem mem_Γ {org : Org} {m : Inside × Outside} : m ∈ Γ org ↔ lawful org m = true := Iff.rfl

theorem mem_restrict_Γ {org : Org} {e : Inside × Outside → Prop} {m : Inside × Outside} :
    m ∈ restrict (Γ org) e ↔ lawful org m = true ∧ e m := Iff.rfl

/-- Evidence: what the exterior records on this occasion. -/
def ev (t o : Bool) (m : Inside × Outside) : Prop := m.2.test = t ∧ m.2.odor = o

instance (t o : Bool) : DecidablePred (ev t o) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Named witnesses. -/
def xs (d : Depth) (p : Plug) (v : Vent) (s : Sewer) : Inside := ⟨d, p, v, s⟩

/-! ## Admission retains faults -/

/-- Every assignment of part values and context is admitted with some exterior record; in
particular faulty assemblies are admitted.  The acceptable configurations are a proper part. -/
theorem every_inside_admitted (org : Org) (x : Inside) :
    ∃ y, (x, y) ∈ Γ org := ⟨⟨false, gasAtFixture org x⟩, by simp [mem_Γ, lawful]⟩

theorem faults_admitted :
    (xs 0 .loose .blocked .charged, ⟨true, true⟩) ∈ Γ orgOut ∧
      allPartsOK (xs 0 .loose .blocked .charged) = false := by decide

/-! ## 1. One exterior reading, different hidden answers -/

/-- Without a test, "no odor" leaves both the hidden trap question and the whole open. -/
theorem quiet_reading_open :
    Field.Underdetermined (restrict (Γ orgOut) (ev false false)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev false false)) (isolates orgOut ∘ Prod.fst) :=
  ⟨⟨(xs 0 .seated .clear .quiet, ⟨false, false⟩), by decide,
      (xs 2 .seated .clear .quiet, ⟨false, false⟩), by decide, by decide⟩,
    ⟨(xs 0 .seated .clear .quiet, ⟨false, false⟩), by decide,
      (xs 2 .seated .clear .quiet, ⟨false, false⟩), by decide, by decide⟩⟩

/-- **Reuse of `Abstraction.nonidentifiable`.**  The exterior record is identical; the hidden
answer differs; no function of the exterior record computes the trap's seal on this family. -/
theorem trap_not_identified :
    ¬ ∃ f : Outside → Bool,
      f (xs 0 .seated .clear .quiet, (⟨false, false⟩ : Outside)).2 =
          trapSealed (xs 0 .seated .clear .quiet) ∧
        f (xs 2 .seated .clear .quiet, (⟨false, false⟩ : Outside)).2 =
          trapSealed (xs 2 .seated .clear .quiet) :=
  Cascade.Abstraction.nonidentifiable (W := Inside × Outside) Prod.snd (trapSealed ∘ Prod.fst)
    (w₁ := (xs 0 .seated .clear .quiet, ⟨false, false⟩))
    (w₂ := (xs 2 .seated .clear .quiet, ⟨false, false⟩)) rfl (by decide)

/-! ## 2. An aligned test resolves the ambiguity; the whole is settled while parts stay open -/

/-- With the sewer charged by the inspector **on the same occasion**, "no odor" settles the whole
condition and the trap's seal. -/
theorem test_quiet_settles :
    Field.Determined (restrict (Γ orgOut) (ev true false)) (isolates orgOut ∘ Prod.fst) true ∧
      Field.Determined (restrict (Γ orgOut) (ev true false)) (trapSealed ∘ Prod.fst) true := by
  refine ⟨⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩,
    ⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩⟩ <;>
  · rintro ⟨x, y⟩ hm
    rw [mem_restrict_Γ] at hm
    revert x y hm; decide

/-- ... but it leaves the trap's **tolerance** open (a marginal seal of depth 1 is retained as a
possibility) and the vent open.  The whole condition is settled while part values are not, and
settling the fact does not settle conformance to the criterion. -/
theorem test_quiet_parts_open :
    Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (trapOK ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true false)) (fun m => m.1.vent) :=
  ⟨⟨(xs 1 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .seated .blocked .charged, ⟨true, false⟩), by decide, by decide⟩⟩

/-- With the test, odor settles failure of the whole, and leaves open which part fails. -/
theorem test_odor_whole_settled_part_open :
    Field.Determined (restrict (Γ orgOut) (ev true true)) (isolates orgOut ∘ Prod.fst) false ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true true)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgOut) (ev true true)) (fun m => m.1.plug) := by
  refine ⟨⟨⟨(xs 0 .seated .clear .charged, ⟨true, true⟩), by decide⟩, ?_⟩,
    ⟨(xs 0 .seated .clear .charged, ⟨true, true⟩), by decide,
      (xs 2 .loose .clear .charged, ⟨true, true⟩), by decide, by decide⟩,
    ⟨(xs 0 .seated .clear .charged, ⟨true, true⟩), by decide,
      (xs 0 .loose .clear .charged, ⟨true, true⟩), by decide, by decide⟩⟩
  rintro ⟨x, y⟩ hm
  rw [mem_restrict_Γ] at hm
  revert x y hm; decide

/-! ## 3. Occasion alignment is a premise -/

/-- A misaligned record: the test charged the sewer on an earlier occasion `a`; the reading and
its interface concern occasion `b`.  The parts are supplied as persisting between the occasions
(one `Inside` for the parts); the sewer context is not.  Situation: (parts and sewer at `b`,
sewer at `a`, exterior record). -/
def lawfulMis (org : Org) (m : Inside × Sewer × Outside) : Bool :=
  (m.2.2.odor == gasAtFixture org m.1) && (!m.2.2.test || m.2.1 == .charged)

def ΓMis (org : Org) : Set (Inside × Sewer × Outside) := {m | lawfulMis org m = true}

instance (org : Org) (m : Inside × Sewer × Outside) : Decidable (m ∈ ΓMis org) :=
  inferInstanceAs (Decidable (lawfulMis org m = true))

/-- The same record "tested, no odor", read on a different occasion from the charge, does not
settle the whole condition.  (After critique: the other occasion's sewer is idle here, so this
only deletes the charge law; `Redundant.later_needs_tolerance` gives the consequential alignment,
between the evidence's occasion and the question's.) -/
theorem misaligned_test_open :
    Field.Underdetermined
      (restrict (ΓMis orgOut) (fun m => m.2.2.test = true ∧ m.2.2.odor = false))
      (isolates orgOut ∘ Prod.fst) :=
  ⟨(xs 0 .seated .clear .quiet, .charged, ⟨true, false⟩), by decide,
    (xs 2 .seated .clear .quiet, .charged, ⟨true, false⟩), by decide, by decide⟩

/-! ## 3b. A negative reading needs a detectability premise -/

/-- The reading law weakened to soundness only: a perceived odor implies gas at the fixture, but
gas may reach the fixture below the inspector's detection limit. -/
def lawfulLimit (org : Org) (m : Inside × Outside) : Bool :=
  (!m.2.odor || gasAtFixture org m.1) && (!m.2.test || m.1.sewer == .charged)

def ΓLimit (org : Org) : Set (Inside × Outside) := {m | lawfulLimit org m = true}

instance (org : Org) (m : Inside × Outside) : Decidable (m ∈ ΓLimit org) :=
  inferInstanceAs (Decidable (lawfulLimit org m = true))

/-- Under a detection limit, the tested negative no longer settles the whole condition; the
tested positive still settles its failure.  The settlement in `test_quiet_settles` uses the
exact-detection supply. -/
theorem limit_negative_open_positive_settled :
    Field.Underdetermined (restrict (ΓLimit orgOut) (ev true false)) (isolates orgOut ∘ Prod.fst) ∧
      Field.Determined (restrict (ΓLimit orgOut) (ev true true)) (isolates orgOut ∘ Prod.fst)
        false := by
  refine ⟨⟨(xs 0 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨(xs 0 .seated .clear .charged, ⟨true, true⟩), by decide⟩, ?_⟩
  rintro ⟨x, y⟩ hm
  revert x y hm; decide

/-! ## 4. All-parts rules -/

/-- A part "closed" in the sense of the whole's named state (does not pass gas). -/
def allClosed (x : Inside) : Bool := !passes .trap x && !passes .cleanout x && !passes .vent x

/-- **The whole is isolating while one part is open by design**: "isolates iff every part is
closed" fails; only one direction holds (for `orgOut`). -/
theorem all_closed_rule_fails :
    isolates orgOut (xs 2 .seated .clear .quiet) = true ∧
      allClosed (xs 2 .seated .clear .quiet) = false ∧
      ∀ x, allClosed x = true → isolates orgOut x = true := by decide

/-- **Locally acceptable parts need not make an acceptable whole; the same part values give
different whole answers under different organizations.** -/
theorem organization_decides :
    (∀ x, allPartsOK x = true → isolates orgOut x = true) ∧
      allPartsOK (xs 2 .seated .clear .quiet) = true ∧
      isolates orgIn (xs 2 .seated .clear .quiet) = false ∧
      isolates orgOut (xs 1 .seated .blocked .quiet) = true ∧
      allPartsOK (xs 1 .seated .blocked .quiet) = false := by decide

/-! ## 5. Bridge to `Assembly.field_of_amalg`, and its scoped obstruction -/

/-- The readouts on any subfamily of `Γ org`: inside, outside, and the fixture interface. -/
def fixtureS (org : Org) (Δ : Set (Inside × Outside)) (hΔ : Δ ⊆ Γ org) :
    PreSurgery Δ Inside Outside Bool where
  ins := Prod.fst
  out := Prod.snd
  ι := gasAtFixture org
  κ := Outside.odor
  compat m hm := by
    have := hΔ hm; rw [mem_Γ, lawful] at this
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.symm

/-- The untested occasions. -/
def Γ0 (org : Org) : Set (Inside × Outside) := restrict (Γ org) (fun m => m.2.test = false)
/-- The tested occasions. -/
def Γ1 (org : Org) : Set (Inside × Outside) := restrict (Γ org) (fun m => m.2.test = true)

theorem Γ0_sub (org : Org) : Γ0 org ⊆ Γ org := fun _ h => h.1
theorem Γ1_sub (org : Org) : Γ1 org ⊆ Γ org := fun _ h => h.1

/-- **Amalgamation holds on the untested occasions**: matching fixture values glue. -/
theorem amalg_untested (org : Org) : Amalg (fixtureS org (Γ0 org) (Γ0_sub org)) := by
  rw [amalg_iff]
  rintro ⟨x, y⟩ ⟨hm, -⟩ ⟨x', y'⟩ ⟨hm', ht'⟩ he
  refine ⟨(x, y'), ⟨?_, ht'⟩, rfl, rfl⟩
  simp only [fixtureS] at he ht'
  simp [mem_Γ, lawful, he, ht']

/-- **Amalgamation holds on the tested occasions**: the charge law is internal to them. -/
theorem amalg_tested (org : Org) : Amalg (fixtureS org (Γ1 org) (Γ1_sub org)) := by
  rw [amalg_iff]
  rintro ⟨x, y⟩ ⟨hm, ht⟩ ⟨x', y'⟩ ⟨hm', ht'⟩ he
  refine ⟨(x, y'), ⟨?_, ht'⟩, rfl, rfl⟩
  simp only [fixtureS] at he ht ht'
  rw [mem_Γ, lawful] at hm ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hm ⊢
  refine ⟨he.symm, ?_⟩
  rcases hm.2 with h | h
  · simp [ht] at h
  · exact Or.inr h

/-- **The bridge, untested.**  `field_of_amalg` computes any hidden question's field under an
exterior evidence from the fixture values that evidence permits: the reading carries exactly
"gas did or did not reach the fixture", nothing more. -/
theorem untested_field (org : Org) {A : Type} (q : Inside → A) (o : Outside → Prop) :
    Field (restrict (Γ0 org) (fun m => True ∧ o m.2)) (q ∘ Prod.fst) =
      ⋃ v ∈ {v | ∃ m ∈ Γ0 org, o m.2 ∧ m.2.odor = v},
        Field (restrict (Γ0 org) (fun m => True ∧ gasAtFixture org m.1 = v)) (q ∘ Prod.fst) :=
  field_of_amalg (fixtureS org (Γ0 org) (Γ0_sub org)) (amalg_untested org) q
    (fun _ => True) o

/-- **The bridge, tested.**  The same theorem on the tested occasions: the reading still carries
only the fixture value, but the admitted hidden family has changed (the sewer is charged). -/
theorem tested_field (org : Org) {A : Type} (q : Inside → A) (o : Outside → Prop) :
    Field (restrict (Γ1 org) (fun m => True ∧ o m.2)) (q ∘ Prod.fst) =
      ⋃ v ∈ {v | ∃ m ∈ Γ1 org, o m.2 ∧ m.2.odor = v},
        Field (restrict (Γ1 org) (fun m => True ∧ gasAtFixture org m.1 = v)) (q ∘ Prod.fst) :=
  field_of_amalg (fixtureS org (Γ1 org) (Γ1_sub org)) (amalg_tested org) q
    (fun _ => True) o

/-- **Scoped obstruction, relative to the split.**  With the test act read on the exterior side,
no single-valued interface of any type amalgamates the whole family: the charge law relates the
exterior act to the hidden context outside the fixture interface.  With the act read on the
hidden side, the fixture interface amalgamates the whole family (critic, `amalg_whole_family`;
`Redundant.amalg_actInside`). -/
theorem no_single_valued_interface {I : Type}
    (S : PreSurgery (Γ orgOut) Inside Outside I) (hins : S.ins = Prod.fst)
    (hout : S.out = Prod.snd) : ¬ Amalg S := by
  intro hA
  have m1 : (xs 0 .seated .clear .quiet, (⟨false, false⟩ : Outside)) ∈ Γ orgOut := by decide
  have m2 : (xs 2 .seated .clear .charged, (⟨false, false⟩ : Outside)) ∈ Γ orgOut := by decide
  have m3 : (xs 2 .seated .clear .charged, (⟨true, false⟩ : Outside)) ∈ Γ orgOut := by decide
  have c1 := S.compat _ m1
  have c2 := S.compat _ m2
  have c3 := S.compat _ m3
  rw [hins, hout] at c1 c2 c3
  have he : S.ι (S.ins (xs 0 .seated .clear .quiet, (⟨false, false⟩ : Outside))) =
      S.κ (S.out (xs 2 .seated .clear .charged, (⟨true, false⟩ : Outside))) := by
    rw [hins, hout]; exact c1.trans (c2.symm.trans c3)
  obtain ⟨m, hm, e1, e2⟩ := (amalg_iff S).1 hA _ m1 _ m3 he
  rw [hins] at e1; rw [hout] at e2
  have : m = (xs 0 .seated .clear .quiet, ⟨true, false⟩) := Prod.ext e1 e2
  subst this
  exact absurd hm (by decide)

/-- The charge law, as a relation between the exterior act and the hidden context, is native
`NonDifunctional.K`: no single interface value represents it (`NonDifunctional.not_difunctional`, by
`difunctional_iff_readouts`). -/
theorem charge_law_is_K (t : Bool) (s : Sewer) :
    (!t || s == .charged) = true ↔ NonDifunctional.K t (s == .charged) := by
  cases t <;> cases s <;> simp [NonDifunctional.K]

/-- Failure of amalgamation does not make the whole question unanswerable: on the whole family,
"tested, no odor" settles it (`test_quiet_settles`), while the fixture-interface route over the
whole family would admit a non-isolating assembly. -/
theorem interface_route_overshoots :
    false ∈ ⋃ v ∈ {v | ∃ m ∈ Γ orgOut, ev true false m ∧ m.2.odor = v},
      Field (restrict (Γ orgOut) (fun m => True ∧ gasAtFixture orgOut m.1 = v))
        (isolates orgOut ∘ Prod.fst) := by
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨false, ⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide, ⟨rfl, rfl⟩, rfl⟩,
    (xs 0 .seated .clear .quiet, ⟨false, false⟩), ⟨by decide, trivial, rfl⟩, rfl⟩

end B3A05
