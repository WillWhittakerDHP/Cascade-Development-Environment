import Cascade.Assembly
import Cascade.Abstraction
import Mathlib.Data.Fintype.Prod

/-!
# B3-A05 critic probes (independent; nothing adopted)

Self-contained: the definitions of `Drain.lean` that the probes need are copied verbatim (modules
are elaborated standalone).  Probes:

* `P1` the obstruction is relative to the chosen inside/outside split: placing the inspector's
  act with the sewer-side context gives a single-valued interface that amalgamates the **whole**
  family, and `field_of_amalg` then yields the tested verdict on the whole family;
* `P2` under the supplied laws, the tested readout is exactly the negated whole condition;
* `P3` with the supplied organizations, `isolates` is a conjunction of part predicates (`orgOut`:
  trap and plug; `orgIn`: all three), so the all-parts rule holds for `orgIn`;
* `P4` a series route gives a whole condition that is not a conjunction of part predicates, and a
  settled whole with a participating part's closure open;
* `P5` exact detection does the decisive work: with sound-but-incomplete detection the aligned
  test no longer settles the whole;
* `P6` the misaligned model is the untested model with an idle coordinate;
* `P7` alignment of the evidence occasion with the question occasion is a further premise once
  parts may change between occasions (persistence is supplied in `Drain.lean`).
-/

namespace B3A05.Critic

open Cascade.Answer Cascade.Family Cascade.Assembly

/-! ## Copied from `Drain.lean` -/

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

def passes : Part → Inside → Bool
  | .trap, x => x.depth == 0
  | .cleanout, x => x.plug == .loose
  | .vent, x => x.vent == .clear

abbrev Org := List (List Part)
def orgOut : Org := [[.trap], [.cleanout]]
def orgIn : Org := [[.trap], [.cleanout], [.vent]]

def isolates (org : Org) (x : Inside) : Bool := org.all (fun r => r.any (fun p => !passes p x))
def gasAtFixture (org : Org) (x : Inside) : Bool := x.sewer == .charged && !isolates org x
def trapSealed (x : Inside) : Bool := x.depth != 0
def allClosed (x : Inside) : Bool := !passes .trap x && !passes .cleanout x && !passes .vent x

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

def xs (d : Depth) (p : Plug) (v : Vent) (s : Sewer) : Inside := ⟨d, p, v, s⟩

def Γ1 (org : Org) : Set (Inside × Outside) := restrict (Γ org) (fun m => m.2.test = true)

def lawfulMis (org : Org) (m : Inside × Sewer × Outside) : Bool :=
  (m.2.2.odor == gasAtFixture org m.1) && (!m.2.2.test || m.2.1 == .charged)

def ΓMis (org : Org) : Set (Inside × Sewer × Outside) := {m | lawfulMis org m = true}

instance (org : Org) (m : Inside × Sewer × Outside) : Decidable (m ∈ ΓMis org) :=
  inferInstanceAs (Decidable (lawfulMis org m = true))

/-! ## P1. The obstruction is relative to the split

The smoke is introduced on the sewer side.  Read the inspector's act as a known condition of the
hidden side (inside readout `(parts and context, test)`), and the exterior readout as the odor
alone.  The fixture value is then a single-valued interface that amalgamates the whole family. -/

/-- Alternative split of the **whole** family `Γ org`. -/
def splitT (org : Org) : PreSurgery (Γ org) (Inside × Bool) Bool Bool where
  ins m := (m.1, m.2.test)
  out m := m.2.odor
  ι p := gasAtFixture org p.1
  κ := id
  compat m hm := by
    have := hm; change lawful org m = true at this
    simp only [lawful, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.symm

theorem amalg_whole_family (org : Org) : Amalg (splitT org) := by
  rintro ⟨x, y⟩ hm ⟨x', y'⟩ _ he
  refine ⟨(x, ⟨y.test, y'.odor⟩), ?_, rfl, rfl⟩
  change gasAtFixture org x = y'.odor at he
  change lawful org (x, y) = true at hm
  change lawful org (x, ⟨y.test, y'.odor⟩) = true
  simp only [lawful, Bool.and_eq_true, beq_iff_eq] at hm ⊢
  exact ⟨he.symm, hm.2⟩

/-- `field_of_amalg` on the whole family: evidence "tested" is inside evidence, "no odor" is
outside evidence; the field is computed from the hidden side alone. -/
theorem whole_family_field (org : Org) {A : Type} (q : Inside × Bool → A) (o : Bool → Prop) :
    Field (restrict (Γ org) (fun m => (m.2.test = true) ∧ o m.2.odor)) (q ∘ (splitT org).ins) =
      ⋃ v ∈ {v | ∃ m ∈ Γ org, o m.2.odor ∧ m.2.odor = v},
        Field (restrict (Γ org) (fun m => m.2.test = true ∧ gasAtFixture org m.1 = v))
          (q ∘ (splitT org).ins) :=
  field_of_amalg (splitT org) (amalg_whole_family org) q (fun p => p.2 = true) o

/-- The investigator's decisive verdict, recovered through the interface route on the whole
family, by reading the right-hand side of `whole_family_field` (one fixture value: `false`). -/
theorem tested_quiet_via_interface :
    Field.Determined
      (restrict (Γ orgOut) (fun m => m.2.test = true ∧ gasAtFixture orgOut m.1 = false))
      (isolates orgOut ∘ Prod.fst) true := by
  refine ⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hm, ht, hg⟩
  change lawful orgOut (x, y) = true at hm
  revert x y; decide

/-! ## P2. Under the laws, the tested readout restates the whole condition -/

theorem tested_odor_is_not_isolates :
    ∀ m : Inside × Outside, m ∈ Γ1 orgOut → m.2.odor = !isolates orgOut m.1 := by
  rintro ⟨x, y⟩ ⟨hm, ht⟩
  change lawful orgOut (x, y) = true at hm
  revert x y; decide

/-! ## P3. The supplied organizations make `isolates` a conjunction of part predicates -/

theorem isolates_orgOut_conj :
    ∀ x, isolates orgOut x = (!passes .trap x && !passes .cleanout x) := by decide

theorem isolates_orgIn_eq_allClosed : ∀ x, isolates orgIn x = allClosed x := by decide

/-- So "isolates iff every part closed" fails for `orgOut` only because the vent does not
participate in any route; for `orgIn` it holds. -/
theorem all_closed_rule_holds_orgIn : ∀ x, isolates orgIn x = true ↔ allClosed x = true := by
  intro x; rw [isolates_orgIn_eq_allClosed]

/-! ## P4. A series route: a whole condition that is no conjunction of part predicates -/

/-- One route from the sewer to the room passes through trap and cleanout in series (two
barriers on one path, e.g. a redundant seal).  Abstract; physical fit is not asserted. -/
def orgSeries : Org := [[.trap, .cleanout]]

theorem isolates_series : ∀ x, isolates orgSeries x = (trapSealed x || x.plug == .seated) := by
  decide

/-- No conjunction of separately stated part predicates (of depth, plug, vent and context)
equals the series whole condition. -/
theorem series_not_conjunction :
    ¬ ∃ (f : Depth → Bool) (g : Plug → Bool) (h : Vent → Bool) (k : Sewer → Bool),
        ∀ x, isolates orgSeries x = (f x.depth && g x.plug && h x.vent && k x.sewer) := by
  rintro ⟨f, g, h, k, H⟩
  have h1 := H (xs 0 .seated .clear .quiet)
  have h2 := H (xs 2 .loose .clear .quiet)
  have h3 := H (xs 0 .loose .clear .quiet)
  have e1 : isolates orgSeries (xs 0 .seated .clear .quiet) = true := by decide
  have e2 : isolates orgSeries (xs 2 .loose .clear .quiet) = true := by decide
  have e3 : isolates orgSeries (xs 0 .loose .clear .quiet) = false := by decide
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  have a1 : f 0 = true ∧ h .clear = true ∧ k .quiet = true := by
    have := h1.symm; simp only [xs, Bool.and_eq_true] at this
    exact ⟨this.1.1.1, this.1.2, this.2⟩
  have a2 : g .loose = true := by
    have := h2.symm; simp only [xs, Bool.and_eq_true] at this
    exact this.1.1.2
  have := h3.symm
  simp only [xs, a1.1, a1.2.1, a1.2.2, a2] at this
  exact Bool.noConfusion this

/-- Tested, no odor: the series whole is settled while the participating trap's own closure and
the plug's own closure are open (stronger than the tolerance/vent residue of `Drain.lean`, where
every route participant's closure is settled). -/
theorem series_whole_settled_participant_open :
    Field.Determined (restrict (Γ orgSeries) (ev true false)) (isolates orgSeries ∘ Prod.fst) true ∧
      Field.Underdetermined (restrict (Γ orgSeries) (ev true false)) (trapSealed ∘ Prod.fst) ∧
      Field.Underdetermined (restrict (Γ orgSeries) (ev true false)) (fun m => m.1.plug) := by
  refine ⟨⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩,
    ⟨(xs 0 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 2 .loose .clear .charged, ⟨true, false⟩), by decide, by decide⟩⟩
  rintro ⟨x, y⟩ ⟨hm, he⟩
  change lawful orgSeries (x, y) = true at hm
  revert x y; decide

/-- In `orgOut`, by contrast, tested no-odor settles the closure of every route participant. -/
theorem orgOut_participants_settled :
    Field.Determined (restrict (Γ orgOut) (ev true false)) (fun m => m.1.plug) .seated := by
  refine ⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hm, he⟩
  change lawful orgOut (x, y) = true at hm
  revert x y; decide

/-! ## P5. Exact detection is doing the decisive work -/

/-- Sound but incomplete detection: perceived odor implies gas at the fixture, not conversely
(the inspector may miss faint smoke).  Charge law unchanged. -/
def lawfulW (org : Org) (m : Inside × Outside) : Bool :=
  (!m.2.odor || gasAtFixture org m.1) && (!m.2.test || m.1.sewer == .charged)

def ΓW (org : Org) : Set (Inside × Outside) := {m | lawfulW org m = true}

instance (org : Org) (m : Inside × Outside) : Decidable (m ∈ ΓW org) :=
  inferInstanceAs (Decidable (lawfulW org m = true))

theorem incomplete_detection :
    Field.Underdetermined (restrict (ΓW orgOut) (ev true false)) (isolates orgOut ∘ Prod.fst) ∧
      Field.Determined (restrict (ΓW orgOut) (ev true true)) (isolates orgOut ∘ Prod.fst) false := by
  refine ⟨⟨(xs 2 .seated .clear .charged, ⟨true, false⟩), by decide,
      (xs 0 .seated .clear .charged, ⟨true, false⟩), by decide, by decide⟩,
    ⟨⟨(xs 0 .seated .clear .charged, ⟨true, true⟩), by decide⟩, ?_⟩⟩
  rintro ⟨x, y⟩ ⟨hm, he⟩
  change lawfulW orgOut (x, y) = true at hm
  revert x y; decide

/-! ## P6. The misaligned model is the untested model with an idle coordinate -/

theorem misaligned_is_untested :
    ∀ x : Inside, (∃ s : Sewer, (x, s, (⟨true, false⟩ : Outside)) ∈ ΓMis orgOut) ↔
      (x, (⟨false, false⟩ : Outside)) ∈ Γ orgOut := by
  intro x
  constructor
  · rintro ⟨s, hs⟩
    change lawfulMis orgOut _ = true at hs
    change lawful orgOut _ = true
    revert hs; cases s <;> revert x <;> decide
  · intro h
    refine ⟨.charged, ?_⟩
    change lawful orgOut _ = true at h
    change lawfulMis orgOut _ = true
    revert h; revert x; decide

/-! ## P7. Evidence occasion versus question occasion

Test and reading are aligned on occasion `a`; the question concerns the trap at a later occasion
`b`.  If the depth may only fall between occasions (evaporation; supplied), the seal at `b` is not
settled by the aligned test at `a`.  `Drain.lean`'s one `Inside` for parts supplies persistence. -/

def lawfulB (m : Inside × Depth × Outside) : Bool :=
  lawful orgOut (m.1, m.2.2) && decide (m.2.1 ≤ m.1.depth)

def ΓB : Set (Inside × Depth × Outside) := {m | lawfulB m = true}

instance (m : Inside × Depth × Outside) : Decidable (m ∈ ΓB) :=
  inferInstanceAs (Decidable (lawfulB m = true))

theorem later_seal_open :
    Field.Underdetermined
      (restrict ΓB (fun m => m.2.2.test = true ∧ m.2.2.odor = false))
      (fun m => m.2.1 != 0) :=
  ⟨(xs 2 .seated .clear .charged, 0, ⟨true, false⟩), by decide,
    (xs 2 .seated .clear .charged, 2, ⟨true, false⟩), by decide, by decide⟩

end B3A05.Critic

-- Consequential definitions, printed.
#print B3A05.Critic.isolates
#print Cascade.Assembly.Amalg
#check @Cascade.Assembly.field_of_amalg
