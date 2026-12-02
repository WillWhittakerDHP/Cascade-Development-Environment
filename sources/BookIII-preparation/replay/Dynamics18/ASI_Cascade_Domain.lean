import Cascade

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# ASI_Cascade_Domain: physically interpreted and model-specific companion to `Cascade`

This file imports the generic reference `Cascade` and contains the material whose proofs or
statements depend on a physical or model-specific interpretation. The generic reference does
not import it, and nothing in the generic closure refers to it. Each section is a complete model
with its constitutive laws, applicability conditions, counterexamples and qualifications:

* `Cascade.KeyLevels.Examples` (crossing trajectories): two cases, integer trajectories of two
  labelled particles, whose unlabelled observation coincides at every instant; the physical reading of the
  abstract collision witness `Cascade.KeyLevels.Examples.collision_samples_not_determined` of `Cascade`.
* `Cascade.RecordUpdate`: the sixteen cases of a two-member arrangement, a record of them, their feasibility answer, the stipulated force and
  equilibrium reading, and the update that repairs the right connection (generic pattern:
  `Cascade.ChangePreservation`).
* `Cascade.SeriesWall`, `Cascade.VapourSeries`: stipulated series laws and readings of the
  interpolation mathematics in `Cascade.SeriesDivider` and `Cascade.FiveElementSeries`.
* `Cascade.PassageBoundary` (with `WallBay` and `RegimeBay`): openings, permissions and the
  physical route-permission reading of `Cascade.EnabledEdges`. A permitted route is a modelled
  permission; it asserts neither positive flow nor travel time.
* `Cascade.PortLaws`: the interpreted element-law catalogue (zero drop, zero flow, fixed drop,
  linear resistance, threshold one-way; these are distinct from permission to traverse, from a
  switch setting, a command and a realized response), two-terminal assignments, switch
  settings and junction balance, over the neutral integer relations of `Cascade.Arithmetic` and
  the family status mathematics of `Cascade.QuestionStatus` and `Cascade.Grain`.
* `Cascade.PortLaws.SourceAssembly`: switched source assemblies (assignment versus admissible
  assignment under `Cascade.PortLaws.SourceAssembly.Joint`, the licensed and rated families, integer existence limits and the
  two- and three-branch examples).
* `Cascade.PortLaws.Operating` and `Cascade.PortLaws.Operating.Bridge`: operating-point
  exhibits (fan, duct, constant power, stall, zone) and the bridge to `SourceAssembly`. The
  shape conditions, the composition operators and the element laws that coincide with a neutral
  relation are the relations of `Cascade.Arithmetic` themselves (the domain reading is stated
  where they are introduced); the equalities between constitutive relations stay here, and shared
  shape hypotheses justify reuse of proofs but do not identify relations.

Every guarantee keeps the premises of the statement that carries it: unconditional versus
licensed families, positivity of resistance, endpoint realizability, monotonicity,
nonemptiness, and integer-specific claims. The file imports `Cascade` (and through it mathlib)
and nothing else.
-/

/-!
# Two crossing integer trajectories: a physical reading of an observation collision

Two cases, integer trajectories of two labelled particles: `cross t = (t, -t)`; `bounce` agrees with `cross`
up to instant `0` and then swaps. The unlabelled observation (smaller position first) is the same
at every integer instant, so no list of sampled instants and not the whole unlabelled trajectory
determines where the first particle is at instant `1`, while the labelled position at instant `1`
does.

The mathematics is the generic collision witness of `Cascade.KeyLevels.Examples`
(`Collides`, `collision_samples_not_determined`, `collision_trajectory_not_determined`,
`fine_sample_determines`), instantiated at the carrier `Int × Int`, the unlabelled observation and
the first coordinate of the position at instant `1`. The particle and trajectory reading, and the
integer instants, are this example's interpretation only.
-/

namespace Cascade.KeyLevels.Examples

open Cascade.Determination

def cross (t : Int) : Int × Int := (t, -t)
def bounce (t : Int) : Int × Int := if t ≤ 0 then (t, -t) else (-t, t)

/-- The unlabelled observation: the two positions, smaller first. -/
def unlabelled (p : Int × Int) : Int × Int := (min p.1 p.2, max p.1 p.2)

def hist : Bool → (Int → Int × Int) := fun b => if b then cross else bounce

theorem unlabelled_cross_eq_bounce (t : Int) :
    unlabelled (cross t) = unlabelled (bounce t) := by
  simp only [unlabelled, cross, bounce]; split
  · simp [Int.min_def, Int.max_def]
  · simp [Int.min_def, Int.max_def]; omega

/-- The crossing trajectories collide under the unlabelled observation at the first particle's
position at instant `1`. -/
theorem hist_collides : Collides hist unlabelled (fun p => p.1) 1 :=
  ⟨funext unlabelled_cross_eq_bounce, by decide⟩

/-- For every list of sampled instants, the unlabelled samples do not determine the position of
the first particle at instant `1`. -/
theorem crossing_samples_not_determined (S : List Int) :
    ¬ Determines hist (fun h => S.map (fun t => unlabelled (h t))) (fun h => (h 1).1) :=
  collision_samples_not_determined hist unlabelled (fun p => p.1) 1 hist_collides S

/-- Nor does the whole unlabelled trajectory over the integer instants. -/
theorem crossing_trajectory_not_determined :
    ¬ Determines hist (fun h t => unlabelled (h t)) (fun h => (h 1).1) :=
  collision_trajectory_not_determined hist unlabelled (fun p => p.1) 1 hist_collides

/-- The labelled position at instant `1` determines it. -/
theorem labelled_sample_determines :
    Determines hist (fun h => [h 1]) (fun h => (h 1).1) :=
  fine_sample_determines hist (fun p => p.1) 1

end Cascade.KeyLevels.Examples

/-!
# A selected update and the answers the record map keeps about two-member cases

This section is a finite worked model of one question about recorded data. A case of two
members, each a tie or a strut and each with a connection that is ok or deficient, is read
through a coarse record; a fixed update then sets the right connection to ok.
Two claims are kept apart.

* *Present answer.* The feasibility answer is determined by the coarse value
  `Cascade.RecordUpdate.B` (a total factorisation, `Cascade.RecordUpdate.answer_factors`).
* *Answer after the update.* The coarse value does not determine the answer after the update
  (`Cascade.RecordUpdate.updatedAnswer_not_determined`), nor the coarse value after the update (`Cascade.RecordUpdate.update_not_determined`): no
  function of the old coarse value alone returns either. A finer record `Cascade.RecordUpdate.R`, which still
  forgets part of the case, has a callable updater `Cascade.RecordUpdate.V` and answer map `Cascade.RecordUpdate.q` with
  `V (R x) = R (repairRightConnection x)` and `q (R x) = Q x`, hence
  `q (V (R x)) = Q (repairRightConnection x)`.

The mathematics reuses `Cascade.Determination.Determines` and its negation,
`Cascade.Determination.Conflates` and `Cascade.AnswerKey.HasAnswerKey`,
`Cascade.AnswerKey.determines_of_hasAnswerKey`, the descended function `Quotient.lift` on the classes
of `Setoid.ker`, and `Cascade.AnswerKey.descend_classOf`; the family is the whole carrier with the
identity encoding. The three notions that `Cascade.AnswerKey` separates stay separate here: a
function on the classes of records (`Quotient.lift`), a total function on the record
type, and a callable updater. For `Cascade.RecordUpdate.R`, every
value of the record type is realised (`Cascade.RecordUpdate.R_surjective`), so the second and the first coincide
on this family; for the coarse value `Cascade.RecordUpdate.B` likewise (`Cascade.RecordUpdate.B_surjective`).

The conditional reading used to interpret the answer is `Cascade.RecordUpdate.NodalFeasible`: forces with fixed integer
multipliers along fixed directions, one-sided members (a tie pulls along its direction, a strut
pushes against it), a member with a deficient connection that exerts no force, and equilibrium
against a stated load that requires tension in both members. The indicator `Cascade.RecordUpdate.tensionEnabled` marks a tie
carrying tension through an ok connection; it is the indicator of that reading and does not say
that a strut cannot carry compressive force. `Cascade.RecordUpdate.nodalFeasible_iff` proves its agreement with the answer `Cascade.RecordUpdate.Q`
on all sixteen cases. It is a statement about those stipulated equations; it says nothing about
member capacity, stiffness, or any actual structure.

The question-preservation pattern for a change (answer computed through the record map, change
commuting with the record map) is proved once in the generic `Cascade.ChangePreservation`, whose
neutral witness uses four Boolean coordinates; `Cascade.RecordUpdate.answer_determined`, `Cascade.RecordUpdate.q_V_R`,
`Cascade.RecordUpdate.updatedAnswer_hasAnswerKey_R`, `Cascade.RecordUpdate.update_hasAnswerKey_R` and `Cascade.RecordUpdate.descend_updatedAnswer` below are obtained from it. The two-member
interpretation, the forces and the equilibrium theorem `Cascade.RecordUpdate.nodalFeasible_iff` stay here.

Naming. `ConnectionState` (the state of a connection: ok or deficient), `TwoMemberCase` (the
sixteen cases), `Record` (the values of the record map `R`), `FeasibilityAnswer` (an ordinary
two-outcome answer, `feasible` / `infeasible`), `tensionEnabled` (the tension indicator) and
`repairRightConnection` (the change that sets the right connection to ok; it is a change of the
case, not an action sequence) are the names of this section.

No minimality claim is made for `Cascade.RecordUpdate.R`, nor any claim that every coarsening fails, that a full
history is needed, or that the loss is irreversible in a process that retains the source.
-/

namespace Cascade.RecordUpdate

open Cascade.Determination Cascade.AnswerKey

/-- Whether a member is a tie (it pulls the node along its direction) or a strut (it pushes). -/
inductive MemberType
  | tie
  | strut
  deriving DecidableEq

/-- State of the connection of a member to the node: ok or deficient. -/
inductive ConnectionState
  | ok
  | deficient
  deriving DecidableEq

/-- Answer of the feasibility question. -/
inductive FeasibilityAnswer
  | feasible
  | infeasible
  deriving DecidableEq

/-- A case of two members, left and right: their types and their connection states. The
sixteen values of this type are the carrier of the family. -/
structure TwoMemberCase where
  tL : MemberType
  tR : MemberType
  cL : ConnectionState
  cR : ConnectionState
  deriving DecidableEq

/-- The indicator that a member carries tension through an ok connection: a tie with an ok
connection. It is the indicator used by the nodal reading below, whose load requires tension; it
does not say that a strut cannot carry compressive force (see `Cascade.RecordUpdate.pull`, where a strut with an ok
connection pushes). -/
def tensionEnabled : MemberType → ConnectionState → Bool
  | .tie, .ok => true
  | _, _ => false

/-- The coarse record: for each of the two members, whether it is a tie carrying tension
through an ok connection. -/
def B (x : TwoMemberCase) : Bool × Bool := (tensionEnabled x.tL x.cL, tensionEnabled x.tR x.cR)

/-- The feasibility answer: feasible exactly when both members are ties carrying tension through
ok connections. -/
def Q (x : TwoMemberCase) : FeasibilityAnswer :=
  if tensionEnabled x.tL x.cL = true ∧ tensionEnabled x.tR x.cR = true then .feasible else .infeasible

/-- The selected update: set the right connection to ok. -/
def repairRightConnection (x : TwoMemberCase) : TwoMemberCase := { x with cR := .ok }

/-- The explicit factor of the present answer through the coarse value. -/
def presentAnswer : Bool × Bool → FeasibilityAnswer
  | (a, b) => if a = true ∧ b = true then .feasible else .infeasible

/-- Case analysis over the sixteen cases. -/
theorem TwoMemberCase.cases16 (P : TwoMemberCase → Prop)
    (h : ∀ tL tR cL cR, P ⟨tL, tR, cL, cR⟩) : ∀ x, P x := by
  intro x
  exact h x.tL x.tR x.cL x.cR

/-- The present answer factors through the coarse value on all cases. -/
theorem answer_factors : ∀ x : TwoMemberCase, Q x = presentAnswer (B x) := by
  intro x
  rfl

/-- The present answer is a total factorisation over the family. -/
theorem answer_hasAnswerKey : HasAnswerKey (id : TwoMemberCase → TwoMemberCase) B Q :=
  ⟨presentAnswer, fun x => answer_factors x⟩

/-- The present answer is determined by the coarse value over the family. -/
theorem answer_determined : Determines (id : TwoMemberCase → TwoMemberCase) B Q :=
  Cascade.ChangePreservation.determines_of_answer_map _ B Q presentAnswer rfl

/-- Two cases with the same coarse value that differ in the type of the right member. -/
def recA : TwoMemberCase := ⟨.tie, .tie, .ok, .deficient⟩
/-- See `Cascade.RecordUpdate.recA`. -/
def recB : TwoMemberCase := ⟨.tie, .strut, .ok, .deficient⟩

theorem pair_distinct : recA ≠ recB := by decide
theorem pair_same_B : B recA = B recB := by decide
theorem pair_same_Q : Q recA = Q recB := by decide
theorem pair_Q_infeasible : Q recA = .infeasible := by decide
theorem pair_updated_B : B (repairRightConnection recA) = (true, true) ∧ B (repairRightConnection recB) = (true, false) := by decide
theorem pair_updated_B_differ : B (repairRightConnection recA) ≠ B (repairRightConnection recB) := by decide
theorem pair_updated_Q : Q (repairRightConnection recA) = .feasible ∧ Q (repairRightConnection recB) = .infeasible := by decide

/-- Two distinct cases have the same coarse value: the coarse value does not separate every pair
(`Conflates` for the identity grouping and the identity question). -/
theorem B_conflates : Conflates (id : TwoMemberCase → TwoMemberCase) B id :=
  ⟨recA, recB, pair_distinct, pair_same_B⟩

/-- The coarse value after the update is not determined by the coarse value before it. -/
theorem update_not_determined : ¬ Determines (id : TwoMemberCase → TwoMemberCase) B (fun x => B (repairRightConnection x)) :=
  fun h => pair_updated_B_differ (h (a := recA) (b := recB) pair_same_B)

/-- The answer after the update is not determined by the coarse value before it. -/
theorem updatedAnswer_not_determined : ¬ Determines (id : TwoMemberCase → TwoMemberCase) B (fun x => Q (repairRightConnection x)) :=
  fun h => by
    have := h (a := recA) (b := recB) pair_same_B
    revert this
    decide

/-- No function of the coarse value alone returns the coarse value after the update. -/
theorem no_updater_on_B : ¬ ∃ H : Bool × Bool → Bool × Bool, ∀ x : TwoMemberCase, B (repairRightConnection x) = H (B x) := by
  rintro ⟨H, hH⟩
  apply pair_updated_B_differ
  rw [hH recA, hH recB, pair_same_B]

/-- No function of the coarse value alone returns the answer after the update. -/
theorem no_updatedAnswer_on_B : ¬ ∃ K : Bool × Bool → FeasibilityAnswer, ∀ x : TwoMemberCase, Q (repairRightConnection x) = K (B x) := by
  rintro ⟨K, hK⟩
  have h1 := hK recA
  have h2 := hK recB
  rw [pair_same_B] at h1
  have : Q (repairRightConnection recA) = Q (repairRightConnection recB) := h1.trans h2.symm
  revert this
  decide

/-- The updated answer does not factor through the coarse value (the same fact in the
vocabulary of `Cascade.AnswerKey`). -/
theorem updatedAnswer_not_hasAnswerKey :
    ¬ HasAnswerKey (id : TwoMemberCase → TwoMemberCase) B (fun x => Q (repairRightConnection x)) :=
  fun h => updatedAnswer_not_determined (determines_of_hasAnswerKey _ _ _ h)

/-- Every value of the coarse type is the coarse value of some case. -/
theorem B_surjective : ∀ b : Bool × Bool, ∃ x : TwoMemberCase, B x = b := by
  rintro ⟨a, b⟩
  cases a <;> cases b
  · exact ⟨⟨.strut, .strut, .ok, .ok⟩, by decide⟩
  · exact ⟨⟨.strut, .tie, .ok, .ok⟩, by decide⟩
  · exact ⟨⟨.tie, .strut, .ok, .ok⟩, by decide⟩
  · exact ⟨⟨.tie, .tie, .ok, .ok⟩, by decide⟩

/-- The record `Cascade.RecordUpdate.R`: the tension indicator of the left member, and the type and connection
of the right member. -/
abbrev Record : Type := Bool × MemberType × ConnectionState

/-- The record. -/
def R (x : TwoMemberCase) : Record := (tensionEnabled x.tL x.cL, x.tR, x.cR)

/-- The callable updater on records: set the connection to ok. -/
def V : Record → Record
  | (b, t, _) => (b, t, .ok)

/-- The answer map on records. -/
def q : Record → FeasibilityAnswer
  | (b, t, c) => if b = true ∧ t = .tie ∧ c = .ok then .feasible else .infeasible

/-- The record commutes with the update. -/
theorem V_R : ∀ x : TwoMemberCase, V (R x) = R (repairRightConnection x) := by
  intro x
  rfl

/-- The answer map recovers the present answer from the record. -/
theorem q_R : ∀ x : TwoMemberCase, q (R x) = Q x := by
  apply TwoMemberCase.cases16
  intro tL tR cL cR
  cases tL <;> cases tR <;> cases cL <;> cases cR <;> decide

/-- Updating the record and then answering equals recomputing from the updated case. -/
theorem q_V_R : ∀ x : TwoMemberCase, q (V (R x)) = Q (repairRightConnection x) :=
  congrFun (Cascade.ChangePreservation.answer_after_update R Q repairRightConnection V q
    (fun x => (V_R x).symm) (funext q_R))

/-- The record does not determine the case: it is not injective. -/
theorem R_not_injective : ∃ x y : TwoMemberCase, x ≠ y ∧ R x = R y :=
  ⟨⟨.tie, .tie, .deficient, .ok⟩, ⟨.strut, .tie, .deficient, .ok⟩, by decide, by decide⟩

/-- Every value of the record type is realised by some case. -/
theorem R_surjective : ∀ r : Record, ∃ x : TwoMemberCase, R x = r := by
  rintro ⟨b, t, c⟩
  exact ⟨⟨(if b = true then .tie else .strut), t, .ok, c⟩, by cases b <;> rfl⟩

/-- A complete listing of the sixteen cases. -/
def allCases : List TwoMemberCase :=
  [ .tie, .strut ].flatMap fun tL => [ .tie, .strut ].flatMap fun tR =>
    [ .ok, .deficient ].flatMap fun cL => [ .ok, .deficient ].map fun cR =>
      ⟨tL, tR, cL, cR⟩

/-- A complete listing of the eight records. -/
def allRecords : List Record :=
  [ .true, .false ].flatMap fun b => [ MemberType.tie, .strut ].flatMap fun t =>
    [ ConnectionState.ok, .deficient ].map fun c => (b, t, c)

theorem allCases_complete : ∀ x : TwoMemberCase, x ∈ allCases := by
  apply TwoMemberCase.cases16
  intro tL tR cL cR
  cases tL <;> cases tR <;> cases cL <;> cases cR <;> decide

theorem allCases_length : allCases.length = 16 := by decide

/-- The records taken by the sixteen cases are exactly the eight listed values. -/
theorem R_image : ∀ r : Record, r ∈ allRecords ↔ ∃ x : TwoMemberCase, R x = r := by
  intro r
  constructor
  · intro _
    exact R_surjective r
  · rintro ⟨x, rfl⟩
    revert x
    apply TwoMemberCase.cases16
    intro tL tR cL cR
    cases tL <;> cases tR <;> cases cL <;> cases cR <;> decide

theorem allRecords_length : allRecords.length = 8 := by decide

theorem allRecords_nodup : allRecords.Pairwise (· ≠ ·) := by decide

/-- The coarse value, read from the record. -/
def coarsen : Record → Bool × Bool
  | (b, t, c) => (b, tensionEnabled t c)

/-- The coarse value factors through the record. -/
theorem B_factors_R : ∀ x : TwoMemberCase, B x = coarsen (R x) := by
  intro x
  rfl

/-- The record is strictly finer than the coarse value: it does not factor through it. -/
theorem R_not_hasAnswerKey_B : ¬ HasAnswerKey (id : TwoMemberCase → TwoMemberCase) B R := by
  rintro ⟨g, hg⟩
  have h1 := hg recA
  have h2 := hg recB
  simp only [id] at h1 h2
  rw [pair_same_B] at h1
  have : R recA = R recB := h1.trans h2.symm
  revert this
  decide


/-! ### The record through the descent of `Cascade.AnswerKey`

The updater and the answer map exist as total functions on the record type, which every
family member realises; the descended function on classes of records agrees with them. -/

/-- The updated record determines the answer after the update: the answer after the
update factors through `Cascade.RecordUpdate.R` by the composite `q ∘ V`. -/
theorem updatedAnswer_hasAnswerKey_R :
    HasAnswerKey (id : TwoMemberCase → TwoMemberCase) R (fun x => Q (repairRightConnection x)) :=
  Cascade.ChangePreservation.hasAnswerKey_updatedAnswer _ R Q repairRightConnection V q
    (fun x => (V_R x).symm) (funext q_R)

/-- The record after the update factors through `Cascade.RecordUpdate.R` by `Cascade.RecordUpdate.V`. -/
theorem update_hasAnswerKey_R : HasAnswerKey (id : TwoMemberCase → TwoMemberCase) R (fun x => R (repairRightConnection x)) :=
  Cascade.ChangePreservation.hasAnswerKey_updatedDescription _ R repairRightConnection V
    (fun x => (V_R x).symm)

theorem updatedAnswer_determined_R :
    Determines (id : TwoMemberCase → TwoMemberCase) R (fun x => Q (repairRightConnection x)) :=
  determines_of_hasAnswerKey _ _ _ updatedAnswer_hasAnswerKey_R

/-- On the class of a case, the descended answer after the update is the callable composite. -/
theorem descend_updatedAnswer (x : TwoMemberCase) :
    Quotient.lift (s := Setoid.ker fun i => R (id i)) (fun i => Q (repairRightConnection (id i)))
        updatedAnswer_determined_R (Quotient.mk (Setoid.ker fun i => R (id i)) x) = q (V (R x)) := by
  exact Cascade.ChangePreservation.descend_updatedAnswer _ R Q repairRightConnection V q
    (fun x => (V_R x).symm) (funext q_R) updatedAnswer_determined_R x

/-! ### The two-member cases as the neutral four-coordinate witness

The generic `Cascade.ChangePreservation.Quad` has four Boolean coordinates; `Cascade.RecordUpdate.toQuad` reads a
two-member case as such a case (member type `tie` and connection `ok` become `true`). The
following statements check that the generic witness is the abstraction of this model: the coarse
value, the update, the answer and the finer description correspond. -/

/-- The two-member case read as four Boolean coordinates: `a` the left member is a tie, `b` the
right member is a tie, `c` the left connection is ok, `d` the right connection is ok. -/
def toQuad (x : TwoMemberCase) : Cascade.ChangePreservation.Quad :=
  ⟨decide (x.tL = .tie), decide (x.tR = .tie), decide (x.cL = .ok), decide (x.cR = .ok)⟩

/-- The coarse value is the generic coarse description of the four-coordinate case. -/
theorem coarse_toQuad : ∀ x : TwoMemberCase, B x = Cascade.ChangePreservation.Quad.coarse (toQuad x) := by
  apply TwoMemberCase.cases16
  intro tL tR cL cR
  cases tL <;> cases tR <;> cases cL <;> cases cR <;> decide

/-- The case edit that sets the right connection to ok is the generic update (set the fourth
coordinate to `true`). -/
theorem toQuad_repair :
    ∀ x : TwoMemberCase, toQuad (repairRightConnection x) = Cascade.ChangePreservation.Quad.update (toQuad x) := by
  apply TwoMemberCase.cases16
  intro tL tR cL cR
  cases tL <;> cases tR <;> cases cL <;> cases cR <;> rfl

/-- The feasibility answer is the generic query of the four-coordinate case. -/
theorem Q_toQuad : ∀ x : TwoMemberCase,
    decide (Q x = .feasible) = Cascade.ChangePreservation.Quad.answer (toQuad x) := by
  apply TwoMemberCase.cases16
  intro tL tR cL cR
  cases tL <;> cases tR <;> cases cL <;> cases cR <;> decide

/-- The relabelling of a record as the generic finer description: the type and the
connection of the right member become Booleans. -/
def recordToFine : Record → Bool × Bool × Bool
  | (b, t, c) => (b, decide (t = .tie), decide (c = .ok))

/-- The record `Cascade.RecordUpdate.R` is the generic finer description, up to the relabelling
`Cascade.RecordUpdate.recordToFine`. -/
theorem fine_toQuad :
    ∀ x : TwoMemberCase, Cascade.ChangePreservation.Quad.fine (toQuad x) = recordToFine (R x) := by
  apply TwoMemberCase.cases16
  intro tL tR cL cR
  cases tL <;> cases tR <;> cases cL <;> cases cR <;> decide

/-- The callable updater on records corresponds to the generic updater on the finer
description. -/
theorem recordToFine_V :
    ∀ r : Record, recordToFine (V r) = Cascade.ChangePreservation.Quad.fineUpdate (recordToFine r) := by
  rintro ⟨b, t, c⟩
  rfl

/-- The answer map on records corresponds to the generic answer map on the finer
description. -/
theorem recordToFine_q :
    ∀ r : Record, decide (q r = .feasible) = Cascade.ChangePreservation.Quad.fineAnswer (recordToFine r) := by
  rintro ⟨b, t, c⟩
  cases b <;> cases t <;> cases c <;> decide

/-- The two-member case read back from four Boolean coordinates. -/
def ofQuad (x : Cascade.ChangePreservation.Quad) : TwoMemberCase :=
  ⟨if x.a then .tie else .strut, if x.b then .tie else .strut,
    if x.c then .ok else .deficient, if x.d then .ok else .deficient⟩

/-- Reading back after `Cascade.RecordUpdate.toQuad` returns the case: `Cascade.RecordUpdate.toQuad` is injective. -/
theorem ofQuad_toQuad : ∀ x : TwoMemberCase, ofQuad (toQuad x) = x := by
  apply TwoMemberCase.cases16
  intro tL tR cL cR
  cases tL <;> cases tR <;> cases cL <;> cases cR <;> rfl

/-- `Cascade.RecordUpdate.toQuad` after reading back returns the coordinates: `Cascade.RecordUpdate.toQuad` is surjective, hence a
bijection between the sixteen cases and the sixteen coordinate cases. -/
theorem toQuad_ofQuad : ∀ x : Cascade.ChangePreservation.Quad, toQuad (ofQuad x) = x := by
  apply Cascade.ChangePreservation.Quad.cases16
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The map `Cascade.RecordUpdate.toQuad` is injective. -/
theorem toQuad_injective : Function.Injective toQuad :=
  fun x y h => by rw [← ofQuad_toQuad x, ← ofQuad_toQuad y, h]

/-! ### The conditional nodal reading of the answer -/

/-- The horizontal and vertical force per unit multiplier of a member whose direction is
`(dx, dy)`: a tie pulls along the direction, a strut pushes against it, and a member whose
connection is deficient exerts no force. -/
def pull (t : MemberType) (c : ConnectionState) (dx dy : Int) : Int × Int :=
  match t, c with
  | .tie, .ok => (dx, dy)
  | .strut, .ok => (-dx, -dy)
  | _, .deficient => (0, 0)

/-- Equilibrium of the node at a given case against the load `(0, -10)`, with the left member
along `(-1, 1)` and the right member along `(1, 1)`: nonnegative multipliers `u/m` and `w/m`
(common positive denominator `m`) with `u/m · (left force) + w/m · (right force) = (0, 10)`.
Every pair of nonnegative rational multipliers has such a common denominator. -/
def NodalFeasible (x : TwoMemberCase) : Prop :=
  ∃ u w m : Int, 0 ≤ u ∧ 0 ≤ w ∧ 0 < m ∧
    (pull x.tL x.cL (-1) 1).1 * u + (pull x.tR x.cR 1 1).1 * w = 0 ∧
    (pull x.tL x.cL (-1) 1).2 * u + (pull x.tR x.cR 1 1).2 * w = 10 * m

/-- Under the stated equations, the node is in equilibrium exactly when both members are ties
carrying tension through ok connections (the indicator `Cascade.RecordUpdate.tensionEnabled`), that is, exactly when the
answer `Cascade.RecordUpdate.Q` is feasible. -/
theorem nodalFeasible_iff : ∀ x : TwoMemberCase, NodalFeasible x ↔ Q x = .feasible := by
  apply TwoMemberCase.cases16
  intro tL tR cL cR
  cases tL <;> cases tR <;> cases cL <;> cases cR <;>
    simp only [NodalFeasible, pull, Q, tensionEnabled] <;> first
    | (constructor
       · rintro ⟨u, w, m, hu, hw, hm, h1, h2⟩
         omega
       · intro h
         exact absurd h (by decide))
    | (constructor
       · intro _
         decide
       · intro _
         exact ⟨5, 5, 1, by omega, by omega, by omega, by omega, by omega⟩)

end Cascade.RecordUpdate

/-!
# A stipulated series wall: an instance of the five-element series chain

This section is the THERMAL WORKED INSTANCE of the neutral mathematics in
`Cascade.FiveElementSeries` and `Cascade.ExactFraction` (which precede it). It contains only the
stipulated numbers of one wall and the theorems about them; every general statement it uses is
stated and proved in the neutral namespaces. Its supplied premises, its deductions and its
interpretation are kept apart.

*Physical reading (supplied, not derived).* A wall is a stack of five layers from inside to
outside, each with a thermal resistance; in the neutral chain `Cascade.FiveElementSeries.Chain`
these are `r1` interior film, `r2` gypsum, `r3` insulation, `r4` sheathing, `r5` exterior film with
cladding gap. The junctions are faces: `j1` the room-side face of the gypsum, `j2` the
gypsum/insulation interface, `j3` the cavity-side face of the sheathing, `j4` the outer face of the
sheathing. The end values (`EndValues.near`, `EndValues.far`) are the inside and outside air
temperatures; the outside one is the reference datum. The series law is stipulated: the
temperature at a face is the junction value `near - (Rbefore / Rtotal) * (near - far)`
(`junctionValue`). The law is used only when its applicability premise (`law = true`) holds and
the total is positive; otherwise the answer is `none` (not licensed), never a numerical value.
The reading sites are airs: `ReadingPoint.atJ1` the room air, `ReadingPoint.atJ3` the cavity air,
`ReadingPoint.atJ4` the cladding-gap air; the interface `j2` faces no air. A reading's level is a dew
point. Condensation at a face is the position of the face temperature relative to the dew point
of the adjacent air (`ExactFraction.side`): condensation EXPECTED is `Ordering.lt` (face strictly
colder than the dew point), ONSET is `Ordering.eq`, NOT EXPECTED is `Ordering.gt`.

*Exact arithmetic.* Quantities are `Cascade.ExactFraction` values; resistances are integers in a
fixed unit. It does not model real-valued quantities, transient moisture behaviour, or measurement.

*Deductions.* By the neutral theorems, every answer at `j1`, `j3`, `j4` depends on the stack only
through its merged record `merge23` (the interior film, the sum of gypsum and insulation, the
sheathing and the exterior): `Cascade.FiveElementSeries.junctionAnswer_eq_of_merge23`,
`answerTable_factors`, `answerTable_determined`. The answer at the gypsum/insulation interface
does not: here there are stacks with equal merged record whose interface threshold answers differ
(`Cascade.FiveElementSeries.Example.interface_not_determined`), for the station reference and for a revised one.
The station reference (inside air 20, outside air 0) is the neutral end values
`Cascade.FiveElementSeries.Example.ends`, and the stipulated threshold 37/2, chosen so that the four
stacks `Cascade.FiveElementSeries.Example.splitChain` fall on both sides of it at the interface, is
`Cascade.FiveElementSeries.Example.level`. The reference temperature
of the outside air is part of the end values, not of the stack: a revision changes answers
(`datum_revision_changes_answer`) without changing the stack or its merged record.

*What is not established.* That a real wall satisfies the series premises, that a stated
resistance or temperature is the measured one, or that a condensation class implies moisture
accumulation or damage.

*A neutral numeric counterpart.* The generic source carries a numeric chain witness of the same
phenomenon with no physical reading (`Cascade.FiveElementSeries.Example.interface_not_determined`); it is
in addition to, not in place of, the stipulated wall below.

*Readings (interpretation only, not asserted here).* The same two divider forms are the steady
series law, without storage, of linear elements:

| reading     | end values `v0`, `v1` / `far`, `near` | element constants              | interface value |
|-------------|---------------------------------------|--------------------------------|-----------------|
| vapour      | outdoor, indoor vapour pressure       | permeances (conductances)      | vapour pressure |
| thermal     | outside, inside air temperature       | thermal resistances            | face temperature |
| electrical  | potentials at the two ends            | conductances or resistances    | junction potential |
| hydraulic   | pressures at the two ends             | conductances of two restrictions | junction pressure |

Whether a real assembly satisfies the series premise is not established by anything here. (This
table was part of the generic header of `Cascade.SeriesDivider` / `Cascade.FiveElementSeries`;
in the steady-series readings the weights of `Cascade.SeriesDivider` are conductances. The thermal
row is the reading of this region; the vapour row is the reading of `Cascade.VapourSeries`.)

*Where the general statements live.* The exact-fraction arithmetic and the three-way position are
in `Cascade.ExactFraction` (`side`, valued in `Ordering`); the five-element chain, its junction values, readings,
merge theorems and tables are in `Cascade.FiveElementSeries` (`Chain`, `Junction`, `EndValues`,
`ReadingPoint`, `readingPointOf`, `Reading`, `junctionValue`, `junctionAnswer`, `junctionAtLeast`, ...). The
declarations below are statements about the stipulated wall.
-/

namespace Cascade.SeriesWall

open Cascade.Determination
open Cascade.FiveElementSeries

/-! ### The four splits of the merged layer and the interface

The four stacks of the wall are the chains `Cascade.FiveElementSeries.Example.splitChain`, read in
units of one twenty-fifth of the resistance unit: the merged gypsum-and-insulation layer (merged
record (3, 63, 5, 4), total 75: `Cascade.FiveElementSeries.Example.split_total`,
`Cascade.FiveElementSeries.Example.split_merge23`) is split in four ways. At the station reference
the interface threshold answers of the four stacks are
`Cascade.FiveElementSeries.Example.interface_answers`; the interface answer is not determined by the
merged record (`Cascade.FiveElementSeries.Example.interface_not_determined`: stacks with equal merged
record have different interface (`j2`) threshold tables, so `merge23` loses exactly the junction
between the merged elements), while the room-side, cavity-side and outer answer tables agree across
the four splits (`Cascade.FiveElementSeries.Example.faces_determined`). -/

/-- The family has two different stacks with equal merged record. -/
theorem split_conflates : Conflates Example.splitChain Chain.merge23 id :=
  ⟨0, 1, by decide, Example.split_merge23 0 1⟩

/-- Inside air 20, outside air revised to minus five quarters. -/
def revised : EndValues := ⟨ExactFraction.ofInt 20, ⟨-5, 4, by decide⟩⟩

theorem interface_split_answers_revised :
    thresholdTable .j2 (Example.splitChain 2) true revised Example.level = some true ∧
    thresholdTable .j2 (Example.splitChain 0) true revised Example.level = some true ∧
    thresholdTable .j2 (Example.splitChain 1) true revised Example.level = some false ∧
    thresholdTable .j2 (Example.splitChain 3) true revised Example.level = some false := by
  decide

/-- The interface answer differs after the reference revision as well. -/
theorem interface_split_differs_revised :
    thresholdTable .j2 (Example.splitChain 0) true revised Example.level ≠
      thresholdTable .j2 (Example.splitChain 1) true revised Example.level := by
  decide

/-! ### The cavity-side face of the stipulated stack, strict and equal comparisons, the datum -/

/-- The stipulated stack (gypsum 2, insulation 61). -/
def wall : Chain := Example.splitChain 0

theorem wall_total_pos : 0 < wall.total := by decide

/-- The cavity-side face (`j3`) is at temperature 12/5 for the station reference. -/
theorem cavity_ends : (junctionValue Example.ends wall wall_total_pos .j3).eqv ⟨12, 5, by decide⟩ := by
  decide

/-- The cavity-side face is at temperature 13/10 for the revised reference. -/
theorem cavity_revised : (junctionValue revised wall wall_total_pos .j3).eqv ⟨13, 10, by decide⟩ := by
  decide

/-- A dew-point reading of the cavity air (site `atJ3`). Dew points used: 12/5, 2 and 3. -/
def dew (n d : Int) (h : 0 < d) : Reading := ⟨.atJ3, ⟨n, d, h⟩⟩

/-- Face colder than the dew point: `Ordering.lt`, read as condensation expected. -/
theorem cavity_ends_lt : junctionAnswer true Example.ends wall .j3 (dew 3 1 (by decide)) = some .lt := by
  decide

/-- Equality of temperature and dew point is `Ordering.eq` (onset), not `Ordering.lt` and not
`Ordering.gt`. -/
theorem cavity_ends_eq : junctionAnswer true Example.ends wall .j3 (dew 12 5 (by decide)) = some .eq := by
  decide

/-- A dew point strictly below the face temperature: `Ordering.gt`, read as not expected. -/
theorem cavity_ends_gt : junctionAnswer true Example.ends wall .j3 (dew 2 1 (by decide)) = some .gt := by
  decide

/-- The same dew point 2 after the reference revision: the face is now colder than the dew point. -/
theorem cavity_revised_lt : junctionAnswer true revised wall .j3 (dew 2 1 (by decide)) = some .lt := by
  decide

/-- The reference revision changes an answer with the stack, the face and the adjacent air
unchanged. The revision is only a different value of the end values; a recording-time or applicability-time
rule for revisions is not encoded here, so this shows dependence on the reference temperature and
nothing about when a revision applies. -/
theorem datum_revision_changes_answer :
    junctionAnswer true Example.ends wall .j3 (dew 2 1 (by decide)) ≠
      junctionAnswer true revised wall .j3 (dew 2 1 (by decide)) := by
  decide

/-- With the same readings, a reading of the room air (site `atJ1`) gives no answer at the cavity
face. -/
theorem cavity_roomReading : junctionAnswer true Example.ends wall .j3 ⟨.atJ1, ⟨6, 1, by decide⟩⟩ = none := by
  decide

/-- With the series premise defeated, the same numbers give no answer. -/
theorem cavity_notLicensed : junctionAnswer false Example.ends wall .j3 (dew 2 1 (by decide)) = none := by
  decide

/-- Threshold equality: a face exactly at the threshold answers yes, while the strict comparison is
false. -/
theorem threshold_equality_included :
    junctionAtLeast true Example.ends wall .j3 ⟨12, 5, by decide⟩ = some true ∧
      ¬ (junctionValue Example.ends wall (by decide) .j3).lt ⟨12, 5, by decide⟩ := by
  decide

end Cascade.SeriesWall


/-! ### Remark on the physical wording of `Cascade.RefusedEvent`

The generic source states the event-log admission and retention example without a physical
reading. In the original text the question `Q4` is a question on `CR` and the observation `o` is
the observation `CR = ok` by `A` at applicability time 2; the two cases are over the common
events `q4` (question `Q4` on `CR`) and `o` (observation `CR = ok` by `A` at applicability time 2).
That `CR = ok` is the physical reading of a designated observation (a quantity `CR` recorded as
`ok`); it is an interpretation of the designated observation and no theorem of
`Cascade.RefusedEvent` uses it.

The docstrings that were neutralised in the generic source, with the original physical text:

* the module docstring of `Cascade.RefusedEvent`, which originally read: "Two histories over
  the common events `q4` (question `Q4` on `CR`) and `o` (observation `CR = ok` by `A` at
  applicability time 2) differ by one further event: in `H1` an unauthorised withdrawal `reuse`
  (author `B`, target `o`) is refused for authorship." (The generic text reads "`q4` (the question
  `Q4`) and `o` (an observation by `A` at applicability time 2)" and adds a Scope paragraph.)
* `Cascade.RefusedEvent.Kind` (the docstring that describes the constructor `Kind.obs`), which
  originally read: "The kind of an event: registering a question, an observation of `CR = ok` at an
  applicability time, or a withdrawal naming a target event."
* `Cascade.RefusedEvent.evQ` (the question event, `evQ4` in some notes), which originally
  read: "The question `Q4` on `CR`."
* `Cascade.RefusedEvent.evO`, which originally read: "The observation `o` of `CR = ok` by `A`
  at recording time 2 and applicability time 2." -/

/-!
# The vapour-diffusion reading of the series divider, and a worked evaluator guard

This part asserts no physical law and no measured value. The closed-band classification is in
`Cascade.ClosedBand` and the two-element series divider with a hidden weight is in
`Cascade.SeriesDivider`; both are neutral, generic mathematics in the generic Cascade source. This region records the vapour
reading of those statements and the one piece that is about a stipulated worked temperature formula
rather than a generic structure (the evaluator guard).

**Vapour reading of the neutral symbols (interpretation only).** In a steady one-dimensional
series without storage, the trial vapour pressure at the face between an interior layer of
permeance `Wi` and a sheathing of permeance `Wx`, between the outdoor pressure `po` and the indoor
pressure `pi` (`po < pi`), is `Cascade.SeriesDivider.interfaceValueGeneral Wi po pi Wx`: permeances are
the conductances `g1 = Wi`, `g0 = Wx`, and the end values are `v0 = po`, `v1 = pi`. This is a
*trial* profile: no condensation-adjusted profile is modelled. A trial condensation test compares
the face pressure with saturation pressures at the face temperature `T ± δ`: with thresholds
`a = psat (T - δ)` and `b = psat (T + δ)`, the closed-band position
(`Cascade.ClosedBand.classifyGeneral`) reads `below` as condensation NOT EXPECTED, `inBand` as ONSET and
`above` as condensation EXPECTED. The inherited record (`Cascade.SeriesDivider.Inherited`) is
everything except the sheathing permeance; the sheathing permeance is the hidden weight `g0` (a conductance in this reading)
ranging over `[L, U]`. With `psat` strictly increasing and a dew-point temperature `D` supplied,
`Cascade.ClosedBand.classify_image_eq_classifyAround` (with `f = psat`, `m = T`, `r = δ`, `x = D`)
and `Cascade.SeriesDivider.answerAt_eq_classifyAround` are the temperature link.

**Orientation.** A physical verdict such as "condensation expected" may correspond to opposite
positions in different readings: in the wall reading it is the position `below` (face temperature
below the dew point), in the vapour reading it is the position `above` (pressure above the band).
The names in the generic source state the position only; each physical region states which position its physical
verdict is. (The wall reading is `Cascade.SeriesWall`; the readings table is in its header.)

**Where the general statements live.** The closed-band position is `Cascade.ClosedBand.Position`
(`below` / `inBand` / `above`) with `classifyGeneral`, `classifyAroundGeneral`, `strictMono_lt_iff`,
`strictMono_le_iff`, `image_band_le` and `classify_image_eq_classifyAround`; the divider is
`Cascade.SeriesDivider` (`interfaceValueGeneral`, `weightForGeneral`, `Inherited`, `Case`, the family,
endpoint, attained-set, binary, sample and box results, with the fields `g1`, `v0`, `v1`, `g0`).

**Algebra.** Statements are universally quantified over an ordered field, expressed with the core
classes `Lean.Grind.Field` and `Lean.Grind.OrderedRing` together with the order classes `LE`, `LT`,
`Std.IsLinearOrder` and `Std.LawfulOrderLT` (Lean 4.35.0). Core Lean 4.35.0 itself provides such
instances for `Rat` (in the `Lean.Grind` namespace); this file neither constructs nor relies on any
instance, and the statements are over an arbitrary field `K`. The numerals are the `OfNat` and
division of the field.
-/

namespace Cascade.VapourSeries

open Lean.Grind
open Classical

universe u

section Guard

set_option linter.unusedSectionVars false

variable {K : Type u} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

/-! ### Worked evaluator guard (kept: a statement about a stipulated face-temperature formula) -/

/-- A face temperature of the form `Tin - r * (Tin - Tout)` with the supplied constants `Tin = 20`
and `r = 22/25` (read as `r = R_Fs / R_tot` with `R_Fs = 66/25` and `R_tot = 3`). The constants
are supplied inputs of a worked case, not derived here, and this definition is not linked to
`psat` or to the classification. -/
def sampleFaceTemp (Tout : K) : K := 20 - (22 / 25) * (20 - Tout)

/-- **Guard arithmetic.** The evaluator's guard `Tout ≥ -3 ∧ Tf > 0` holds iff `Tout > -30/11`.
This concerns the GUARDED domain only; it is not a hypothesis of the divider theorems, and nothing
is proved here about what an evaluator returns outside the guard. Given the second conjunct, the
first (`-3 ≤ Tout`) is redundant, because `-30/11 > -3`. -/
theorem guard_iff (Tout : K) : (-3 ≤ Tout ∧ 0 < sampleFaceTemp Tout) ↔ -30 / 11 < Tout := by
  have h25 : (25 : K) ≠ 0 := (Std.ne_of_lt (show (0 : K) < 25 by grind)).symm
  have h11 : (11 : K) ≠ 0 := (Std.ne_of_lt (show (0 : K) < 11 by grind)).symm
  have e25 := Lean.Grind.Field.mul_inv_cancel h25
  have e11 := Lean.Grind.Field.mul_inv_cancel h11
  have k : 25 * sampleFaceTemp Tout = 60 + 22 * Tout := by
    unfold sampleFaceTemp
    rw [Lean.Grind.Field.div_eq_mul_inv (22 : K) 25]
    grind
  rw [Lean.Grind.Field.div_eq_mul_inv (-30 : K) 11]
  generalize sampleFaceTemp Tout = Tf at *
  constructor
  · rintro ⟨_, h⟩; grind
  · intro h; constructor <;> grind

/-- The guarded domain is strictly smaller than `Tout ≥ -3`: `Tout = -3` satisfies the first
condition but fails `Tf > 0`. -/
theorem guard_strict : (-3 : K) ≤ -3 ∧ ¬ (0 < sampleFaceTemp (-3 : K)) := by
  refine ⟨Std.le_refl _, fun h => ?_⟩
  have := (guard_iff (-3 : K)).1 ⟨Std.le_refl _, h⟩
  have e11 := Lean.Grind.Field.mul_inv_cancel (Std.ne_of_lt (show (0 : K) < 11 by grind)).symm
  rw [Lean.Grind.Field.div_eq_mul_inv (-30 : K) 11] at this
  grind

end Guard

end Cascade.VapourSeries

/-!
# Passage across a boundary built from openings

This section is the physical reading of `Cascade.EnabledEdges`. The graph mathematics (enabled
edges, reflexive reachability, the lower and upper bound tests, the confinement certificate, cone
relevance, coarsening and the endpoint test) lives in the generic file; here the vertices are
regions of a building and the edges are openings, and what the generic statements say is recorded
for that reading.

A boundary between regions is composed of openings (joints, laps, penetrations). The model has limits. The
states between the bounds are all the ways of choosing which openings in between are open, so the
openings are independent of one another (a leak that changes the pressure across the others is not
represented); a route permission is reachability along open openings, so it is monotone in the state and the order in
which layers are lapped is not represented; one directed relation is one pressure regime; and passage
is instantaneous, with no storage. Two openings between the same regions being alternatives is a
modelling choice here, not a sourced law. Each opening joins a
source region to a target region and, when open, permits passage from the one to the other. A
boundary assembly is a `Cascade.EnabledEdges.DirectedEdges Region Opening` (regions as vertices,
openings as edges; the passages of a state `s` are its steps `A.step s`). A state of permissions,
the set of openings that are open, is a `Set Opening`, ordered by containment. The air can get
from `x` to `y` when a chain of open openings leads from `x` to `y`, that is
`Relation.ReflTransGen (A.step s) x y`; chains of openings in series
need every link open, and openings from the same region to the same region are alternatives. This is a
modelled route permission for one fixed configuration and one fixed pressure regime. It is not an
actual nonzero flow, a transport amount, a travel time or a maintained driving difference, and it
does not represent a retained actuator state. The route relation is reflexive: a region is
permitted a route to itself by the chain of length zero, which crosses no opening
(`Cascade.EnabledEdges.DirectedEdges.reachable_refl`).

Evidence bounds the state: openings known open (`lo`) and openings not known to be sealed (`hi`).
The states between the bounds form the family of admissible states. The question whether the boundary
passes air is monotone in the state, so the family falls into the cases of
`Cascade.BoundedFamily`: every admissible state passes (`Cascade.EnabledEdges.DirectedEdges.breached_iff`), none does
(`Cascade.EnabledEdges.DirectedEdges.sealed_iff`), or it is undecided (`Cascade.EnabledEdges.DirectedEdges.mixed_iff`). An empty family, which occurs
when a known-open opening is excluded from the possibly-open ones
(`Cascade.EnabledEdges.betweenEnabledSets_nonempty_iff`), is a separate case: every universal statement about its
members is true. Sealing for the upper bound is certified by a forward-confined set of regions
(`Cascade.EnabledEdges.DirectedEdges.not_reachable_iff_confined`), and openings whose source lies outside the region reachable
under the upper bound (the image `SetRel.image {p | Relation.ReflTransGen (A.step hi) p.1 p.2} {x}`)
cannot change the answer (`Cascade.EnabledEdges.DirectedEdges.reachable_iff_of_agree_on_cone`).

Merging regions along `r` gives the coarser assembly `A.coarsen r`, whose passages are the pushforward of the finer ones
(`Cascade.PassageBoundary.step_coarsen`). Whatever passes in the finer assembly passes in the coarser one
(`Cascade.EnabledEdges.DirectedEdges.reachable_coarsen_of_reachable`), so a coarse seal certifies the fine seal; the converse fails
when merging joins openings that no fine chain joins (`WallBay.coarse_passes_fine_sealed`).

**Bridge from physical situations.** A model of physical situations supplies a map
`permissions : Situation → Set Opening`. The physical route-permission question in a
situation `σ` is `Cascade.EnabledEdges.DirectedEdges.ReachableIn A permissions σ` and is, by definition, the generic
reachability question after that map (`Cascade.EnabledEdges.DirectedEdges.reachableIn_iff`). Two kinds of
guarantee must be kept apart. If `lo` is contained in every realisation's permission set, reachability at
`lo` soundly certifies the query for every situation, and if every realisation's permission set is
contained in `hi`, non-reachability at `hi` soundly excludes it for every situation
(`Cascade.EnabledEdges.DirectedEdges.reachableIn_of_lower`, `Cascade.EnabledEdges.DirectedEdges.not_reachableIn_of_upper`); "every situation" is
vacuous for an empty situation family, so an entailed or excluded verdict also needs a nonempty
family. An answer that is mixed at the bounds (`lo` does not reach and `hi` does) shows that both
answers occur among the situations only when the bounds are realised by situations
(`Cascade.EnabledEdges.DirectedEdges.mixed_reachableIn_iff`); without that, couplings can exclude an endpoint or make every
actual situation agree, and only the forward direction (both answers occur among the situations,
hence `lo` does not reach and `hi` does) holds (`Cascade.EnabledEdges.DirectedEdges.mixed_reachableIn_imp`). The exact
all/none tests need only the one-sided containment and the corresponding bound to be realised
(`Cascade.EnabledEdges.DirectedEdges.all_reachableIn_iff`, `Cascade.EnabledEdges.DirectedEdges.none_reachableIn_iff`; with every realisation
between the bounds, `Cascade.PassageBoundary.all_reachableIn_iff_of_between`,
`Cascade.PassageBoundary.none_reachableIn_iff_of_between`). The situation-indexed
statements are instances of the generic `Cascade.EnabledEdges.DirectedEdges.ReachableIn` results,
which need no physical reading.
-/

namespace Cascade.PassageBoundary

universe u v w

open Cascade.EnabledEdges

section Assembly

variable {Region : Type u} {Opening : Type v} (A : DirectedEdges Region Opening)

variable {A}

/-- When the lower bound is not contained in the upper bound there is no admissible state, and
every claim about all admissible states holds, including both "all pass" and "none passes". -/
theorem vacuous_of_incompatible {lo hi : Set Opening} (hno : ¬ lo ⊆ hi)
    (P : Set Opening → Prop) : ∀ s, s ∈ Set.Icc lo hi → P s :=
  fun s hs => Cascade.EnabledEdges.vacuous_of_incompatible hno P s hs.1 hs.2

/-! ### From physical situations to route permissions -/

section Bridge

variable {Situation : Type w} (permissions : Situation → Set Opening)

/-- Exact all-situations test when every realisation lies between `lo` and `hi`: if the lower bound
is realised by a situation, every situation permits the route exactly when the lower bound does. -/
theorem all_reachableIn_iff_of_between {lo hi : Set Opening}
    (hb : ∀ σ, (permissions σ) ∈ Set.Icc lo hi) (hrl : ∃ σ, permissions σ = lo)
    {x y : Region} :
    (∀ σ, DirectedEdges.ReachableIn A permissions σ x y) ↔ Relation.ReflTransGen (A.step lo) x y :=
  DirectedEdges.all_reachableIn_iff (A := A) (ι := permissions) (fun σ => (hb σ).1) hrl

/-- Exact no-situation test when every realisation lies between `lo` and `hi`: if the upper bound
is realised by a situation, no situation permits the route exactly when the upper bound does not. -/
theorem none_reachableIn_iff_of_between {lo hi : Set Opening}
    (hb : ∀ σ, (permissions σ) ∈ Set.Icc lo hi) (hrh : ∃ σ, permissions σ = hi)
    {x y : Region} :
    (∀ σ, ¬ DirectedEdges.ReachableIn A permissions σ x y) ↔ ¬ Relation.ReflTransGen (A.step hi) x y :=
  DirectedEdges.none_reachableIn_iff (A := A) (ι := permissions) (fun σ => (hb σ).2) hrh

/-- If the permission images are exactly the states between `lo` and `hi` (a stronger bridge than the
endpoint tests need), the physical all-situations query is the generic all-states query. -/
theorem all_reachableIn_iff_all_between {lo hi : Set Opening}
    (himg : ∀ s, s ∈ Set.Icc lo hi ↔ ∃ σ, permissions σ = s) {x y : Region} :
    (∀ σ, DirectedEdges.ReachableIn A permissions σ x y) ↔
      (∀ s, s ∈ Set.Icc lo hi → Relation.ReflTransGen (A.step s) x y) :=
  DirectedEdges.all_reachableIn_iff_all_between permissions
    (Set.ext fun s => (himg s).trans Set.mem_range.symm)

end Bridge

/-! ### A bound supported only by examination -/

/-- The upper bound that an examination supports. `possible` holds of the openings that the
claim leaves possibly open and `examined` of those that were examined: an examined opening found
sealed is excluded, and an unexamined opening stays possible. -/
def supportedUpper (possible : Set Opening) (examined : Opening → Prop) : Set Opening :=
  fun e => possible e ∨ ¬ examined e

theorem subset_supportedUpper (possible : Set Opening) (examined : Opening → Prop) :
    possible ⊆ (supportedUpper possible examined) := fun _ he => Or.inl he

/-- If the boundary is sealed for the supported upper bound, it is sealed for the claimed upper
bound; the converse needs the exclusions to be warranted. -/
theorem not_reachable_possible_of_not_reachable_supported {possible : Set Opening} {examined : Opening → Prop}
    {x y : Region} (h : ¬ Relation.ReflTransGen (A.step (supportedUpper possible examined)) x y) :
    ¬ Relation.ReflTransGen (A.step possible) x y :=
  DirectedEdges.not_reachable_of_le_upper (subset_supportedUpper possible examined) h

/-! ### Coarser regions -/

variable {Region' : Type u}

/-- The passages of the coarsened assembly are the pushforward of the passages of the finer one. -/
theorem step_coarsen {Region Region' : Type u} (A : DirectedEdges Region Opening) (r : Region → Region')
    (s : Set Opening) (a b : Region') :
    (A.coarsen r).step s a b ↔ Relation.Map (A.step s) r r a b :=
  Iff.of_eq (congrFun (congrFun (DirectedEdges.step_coarsen A r s) a) b)

end Assembly

end Cascade.PassageBoundary

/-! # A wall bay with two cavity pockets

An interior finish and a sheathing separate the inside from the outside. The cavity between them
is divided into two pockets (stud bays). The finish joint and the outlet box open from the inside to
the first pocket, the sheathing joint opens from the first pocket to the outside, a pipe
penetration opens from the inside to the second pocket and a sill gap opens from the second pocket
to the outside. Air gets from the inside to the outside through a first-pocket route (a finish
opening and the sheathing joint) or a second-pocket route (the pipe penetration and the sill gap).
-/

namespace Cascade.PassageBoundary.WallBay

open Cascade.EnabledEdges

/-- The regions of the wall bay. -/
inductive Region where
  | inside
  | pocketA
  | pocketB
  | outside
  deriving DecidableEq

/-- The openings of the wall bay. -/
inductive Opening where
  | finishJoint
  | outletBox
  | sheathJoint
  | sillGap
  | pipePenetration
  deriving DecidableEq

/-- The wall bay: source and target region of each opening. -/
def wall : DirectedEdges Region Opening where
  src
    | .finishJoint => .inside
    | .outletBox => .inside
    | .sheathJoint => .pocketA
    | .sillGap => .pocketB
    | .pipePenetration => .inside
  tgt
    | .finishJoint => .pocketA
    | .outletBox => .pocketA
    | .sheathJoint => .outside
    | .sillGap => .outside
    | .pipePenetration => .pocketB

/-- The regions of the coarser description in which the two pockets are one cavity. -/
inductive MergedRegion where
  | inside
  | cavity
  | outside
  deriving DecidableEq

/-- Merge the two pockets into one cavity. -/
def mergePockets : Region → MergedRegion
  | .inside => .inside
  | .pocketA => .cavity
  | .pocketB => .cavity
  | .outside => .outside

/-- The regions reached from the inside in the state `s`. -/
def reached (s : Opening → Prop) : Region → Prop
  | .inside => True
  | .pocketA => s .finishJoint ∨ s .outletBox
  | .pocketB => s .pipePenetration
  | .outside => ((s .finishJoint ∨ s .outletBox) ∧ s .sheathJoint) ∨ (s .pipePenetration ∧ s .sillGap)

/-- Air gets from the inside to the outside exactly through a first-pocket route or a second-pocket
route. -/
theorem reachable_iff (s : Opening → Prop) :
    Relation.ReflTransGen (wall.step s) .inside .outside ↔
      (((s .finishJoint ∨ s .outletBox) ∧ s .sheathJoint) ∨ (s .pipePenetration ∧ s .sillGap)) := by
  constructor
  · intro h
    exact Cascade.Coarsening.ContextErasure.reflTransGen_invariant (T := wall.step s)
      (reached s) (by
        rintro a b ha ⟨e, (he : s e), rfl, rfl⟩
        cases e <;> simp only [wall, reached] at ha ⊢ <;> grind) h trivial
  · rintro (⟨hf | ho, hs⟩ | ⟨hp, hk⟩)
    · exact .tail (.tail .refl ⟨.finishJoint, hf, rfl, rfl⟩) ⟨.sheathJoint, hs, rfl, rfl⟩
    · exact .tail (.tail .refl ⟨.outletBox, ho, rfl, rfl⟩) ⟨.sheathJoint, hs, rfl, rfl⟩
    · exact .tail (.tail .refl ⟨.pipePenetration, hp, rfl, rfl⟩) ⟨.sillGap, hk, rfl, rfl⟩

/-- The regions of the coarser description reached from the inside in the state `s`. -/
def reachedMerged (s : Opening → Prop) : MergedRegion → Prop
  | .inside => True
  | .cavity => s .finishJoint ∨ s .outletBox ∨ s .pipePenetration
  | .outside => (s .finishJoint ∨ s .outletBox ∨ s .pipePenetration) ∧ (s .sheathJoint ∨ s .sillGap)

/-- In the coarser description air gets from the inside to the outside when some opening into the
cavity and some opening out of it are open. -/
theorem reachable_coarsen_iff (s : Opening → Prop) :
    Relation.ReflTransGen ((wall.coarsen mergePockets).step s) .inside .outside ↔
      ((s .finishJoint ∨ s .outletBox ∨ s .pipePenetration) ∧ (s .sheathJoint ∨ s .sillGap)) := by
  constructor
  · intro h
    exact Cascade.Coarsening.ContextErasure.reflTransGen_invariant
      (T := (wall.coarsen mergePockets).step s) (reachedMerged s) (by
        rintro a b ha ⟨e, (he : s e), rfl, rfl⟩
        cases e <;> simp only [DirectedEdges.coarsen, DirectedEdges.coarsen, Function.comp_apply, wall, mergePockets, reachedMerged] at ha ⊢ <;> grind) h trivial
  · rintro ⟨hin, hout⟩
    have h1 : Relation.ReflTransGen ((wall.coarsen mergePockets).step s) .inside .cavity := by
      rcases hin with hf | ho | hp
      · exact .tail .refl ⟨.finishJoint, hf, rfl, rfl⟩
      · exact .tail .refl ⟨.outletBox, ho, rfl, rfl⟩
      · exact .tail .refl ⟨.pipePenetration, hp, rfl, rfl⟩
    rcases hout with hs | hk
    · exact .tail h1 ⟨.sheathJoint, hs, rfl, rfl⟩
    · exact .tail h1 ⟨.sillGap, hk, rfl, rfl⟩

/-- A state in which the finish joint and the sill gap are open and nothing else: the pockets are
not joined, so no chain of openings leads from the inside to the outside. -/
def finishAndSill : Opening → Prop := fun e => e = .finishJoint ∨ e = .sillGap

/-- Merging the pockets creates a passage that the finer description does not have: with only the
finish joint and the sill gap open, the coarser description lets air through and the finer one
does not. -/
theorem coarse_passes_fine_sealed :
    Relation.ReflTransGen ((wall.coarsen mergePockets).step finishAndSill) .inside .outside ∧
      ¬ Relation.ReflTransGen (wall.step finishAndSill) .inside .outside := by
  rw [reachable_coarsen_iff, reachable_iff]
  simp [finishAndSill]

/-! ### The states, listed -/

/-- The state whose open openings are the set bits of `n`: finish joint 1, outlet box 2, sheathing
joint 4, sill gap 8, pipe penetration 16. -/
def stateOfBits (n : Nat) : Opening → Bool
  | .finishJoint => n.testBit 0
  | .outletBox => n.testBit 1
  | .sheathJoint => n.testBit 2
  | .sillGap => n.testBit 3
  | .pipePenetration => n.testBit 4

/-- Passage in the finer description, in the state `n`, as a Boolean formula. -/
def fineB (n : Nat) : Bool :=
  ((n.testBit 0 || n.testBit 1) && n.testBit 2) || (n.testBit 4 && n.testBit 3)

/-- Passage in the coarser description, in the state `n`, as a Boolean formula. -/
def coarseB (n : Nat) : Bool :=
  (n.testBit 0 || n.testBit 1 || n.testBit 4) && (n.testBit 2 || n.testBit 3)

theorem reachable_bits_iff (n : Nat) :
    Relation.ReflTransGen (wall.step (fun e => stateOfBits n e = true)) .inside .outside ↔ fineB n = true := by
  rw [reachable_iff]
  simp [stateOfBits, fineB]

theorem reachable_coarsen_bits_iff (n : Nat) :
    Relation.ReflTransGen ((wall.coarsen mergePockets).step (fun e => stateOfBits n e = true)) .inside .outside ↔
      coarseB n = true := by
  rw [reachable_coarsen_iff]
  simp only [stateOfBits, coarseB, Bool.and_eq_true, Bool.or_eq_true]
  grind

/-- Of the 32 states, 17 pass in the finer description and 21 in the coarser one. -/
theorem state_counts :
    ((List.range 32).filter fineB).length = 17 ∧ ((List.range 32).filter coarseB).length = 21 := by
  decide

/-- Every state that passes in the finer description passes in the coarser one. -/
theorem fine_passes_coarse_passes : ∀ n, n < 32 → fineB n = true → coarseB n = true := by
  decide

/-- Exactly four states pass in the coarser description and not in the finer one. -/
theorem coarse_only_states :
    (List.range 32).filter (fun n => coarseB n && !fineB n) = [9, 10, 11, 20] := by
  decide

/-- A count of the bit masks `n < 32` that contain `lo` and are contained in `hi`; it is a count of numbers,
not a proved count of the states between two bounds. -/
def familySize (lo hi : Nat) : Nat :=
  ((List.range 32).filter (fun n => n &&& lo == lo && n &&& hi == n)).length

theorem family_sizes :
    familySize 0 31 = 32 ∧ familySize 5 31 = 8 ∧ familySize 0 11 = 8 ∧ familySize 1 9 = 2 ∧
      familySize 5 4 = 0 ∧ familySize 0 0 = 1 := by
  decide

/-! ### Families of admissible states -/

/-- The state in which exactly the openings in the list are open. -/
def openSet (l : List Opening) : Set Opening := fun e => e ∈ l

/-- Every opening. -/
def allOpenings : List Opening :=
  [.finishJoint, .outletBox, .sheathJoint, .sillGap, .pipePenetration]

/-- Nothing known open and anything possibly open: the finer description is undecided. -/
theorem family_undecided :
    (openSet []) ⊆ (openSet allOpenings) ∧ ¬ Relation.ReflTransGen (wall.step (openSet [])) .inside .outside ∧
      Relation.ReflTransGen (wall.step (openSet allOpenings)) .inside .outside := by
  refine ⟨fun e (he : e ∈ ([] : List Opening)) => by simp at he, ?_, ?_⟩ <;>
    rw [reachable_iff (openSet _)] <;>
    simp [openSet, allOpenings]

/-- The finish joint and the sheathing joint known open: every admissible state passes. -/
theorem family_breached :
    (openSet [.finishJoint, .sheathJoint]) ⊆ (openSet allOpenings) ∧
      Relation.ReflTransGen (wall.step (openSet [.finishJoint, .sheathJoint])) .inside .outside := by
  refine ⟨fun e he => ?_, ?_⟩
  · change e ∈ [Opening.finishJoint, .sheathJoint] at he
    change e ∈ allOpenings
    cases e <;> simp_all [allOpenings]
  · rw [reachable_iff (openSet _)]; simp [openSet]

/-- With the finish joint, the outlet box and the sill gap open, and no other opening, the finer description
does not pass and the coarser description does. This is the upper bound of a family in which the finer
description is sealed throughout (`Cascade.EnabledEdges.DirectedEdges.sealed_iff`). -/
theorem fine_sealed_coarse_passes_at_upper :
    ¬ Relation.ReflTransGen (wall.step (openSet [.finishJoint, .outletBox, .sillGap])) .inside .outside ∧
      Relation.ReflTransGen ((wall.coarsen mergePockets).step (openSet [.finishJoint, .outletBox, .sillGap]))
        .inside .outside := by
  rw [reachable_iff (openSet _), reachable_coarsen_iff (openSet _)]
  simp [openSet]

/-- With the finish joint known open and the sill gap possibly open, the finer description does not pass at the
upper bound, and the coarser description passes at the upper bound and not at the lower bound. -/
theorem family_fine_sealed_coarse_undecided :
    ¬ Relation.ReflTransGen (wall.step (openSet [.finishJoint, .sillGap])) .inside .outside ∧
      ¬ Relation.ReflTransGen ((wall.coarsen mergePockets).step (openSet [.finishJoint])) .inside .outside ∧
      Relation.ReflTransGen ((wall.coarsen mergePockets).step (openSet [.finishJoint, .sillGap])) .inside .outside := by
  rw [reachable_iff (openSet _), reachable_coarsen_iff (openSet _),
    reachable_coarsen_iff (openSet _)]
  simp [openSet]

/-- A known-open finish joint that is not among the possibly open openings: no state is
admissible, which is neither a failure nor a seal. Both universal statements hold of the empty
family. -/
theorem family_empty :
    ¬ (openSet [.finishJoint, .sheathJoint]) ⊆ (openSet [.sheathJoint]) ∧
      (∀ s, ¬ s ∈ Set.Icc (openSet [.finishJoint, .sheathJoint]) (openSet [.sheathJoint])) := by
  refine ⟨fun h => absurd (h (show Opening.finishJoint ∈ openSet [.finishJoint, .sheathJoint] from
      (show Opening.finishJoint ∈ [Opening.finishJoint, .sheathJoint] by simp)))
      (by change Opening.finishJoint ∉ [Opening.sheathJoint]; simp), fun s hs => ?_⟩
  exact (fun h => absurd (h (show Opening.finishJoint ∈ openSet [.finishJoint, .sheathJoint] from
      (show Opening.finishJoint ∈ [Opening.finishJoint, .sheathJoint] by simp)))
      (by change Opening.finishJoint ∉ [Opening.sheathJoint]; simp))
    (betweenEnabledSets_nonempty_iff.mp ⟨s, hs⟩)

/-! ### An exclusion that the examination does not support -/

/-- A smoke test examined only the outlet box and found it sealed. -/
def examinedOutletBox : Opening → Prop := fun e => e = .outletBox

/-- The claim "no leakage anywhere" leaves nothing possibly open and yields a sealed boundary; the
upper bound that supposes only the examined opening excluded does not. Which openings were examined is
supplied, not derived; the scope of a negative test is not part of the definition. -/
theorem claimed_seal_exceeds_supported_bound :
    ¬ Relation.ReflTransGen (wall.step (openSet [])) .inside .outside ∧
      Relation.ReflTransGen (wall.step (supportedUpper (openSet []) examinedOutletBox)) .inside .outside := by
  rw [reachable_iff (openSet _), reachable_iff (supportedUpper _ _)]
  simp [openSet, supportedUpper, examinedOutletBox]

/-! ### Which openings can matter -/

/-- With the pipe penetration and the sill gap's upstream closed (possibly-open openings: finish
joint, outlet box, sheathing joint, sill gap), the pocket B is not reached from the inside, so the
sill gap cannot change the answer. -/
theorem sillGap_irrelevant {s s' : Set Opening}
    (hs : s ∈ Set.Icc (openSet []) (openSet [.finishJoint, .outletBox, .sheathJoint, .sillGap]))
    (hs' : s' ∈ Set.Icc (openSet []) (openSet [.finishJoint, .outletBox, .sheathJoint, .sillGap]))
    (hf : s .finishJoint ↔ s' .finishJoint) (ho : s .outletBox ↔ s' .outletBox)
    (hh : s .sheathJoint ↔ s' .sheathJoint) :
    Relation.ReflTransGen (wall.step s) .inside .outside ↔ Relation.ReflTransGen (wall.step s') .inside .outside := by
  refine DirectedEdges.reachable_iff_of_agree_on_cone hs Region.inside ?_ Region.outside
  intro e he
  cases e with
  | finishJoint => exact hf
  | outletBox => exact ho
  | sheathJoint => exact hh
  | pipePenetration =>
      have h1 : s .pipePenetration →
          Opening.pipePenetration ∈ [Opening.finishJoint, .outletBox, .sheathJoint, .sillGap] :=
        fun h => hs.2 h
      have h2 : s' .pipePenetration →
          Opening.pipePenetration ∈ [Opening.finishJoint, .outletBox, .sheathJoint, .sillGap] :=
        fun h => hs'.2 h
      constructor
      · intro h; simpa using h1 h
      · intro h; simpa using h2 h
  | sillGap =>
      exfalso
      obtain ⟨a, rfl, hr⟩ := he
      have := Cascade.Coarsening.ContextErasure.reflTransGen_invariant
        (T := wall.step (openSet [.finishJoint, .outletBox, .sheathJoint, .sillGap]))
        (fun r => r ≠ Region.pocketB) (by
          rintro a b ha ⟨e, (he : e ∈ [Opening.finishJoint, .outletBox, .sheathJoint, .sillGap]), rfl, rfl⟩
          cases e <;> simp_all [wall]) hr (by simp)
      exact this rfl

end Cascade.PassageBoundary.WallBay

/-! # Supplying the pressure regime or representing it

The direction in which air can pass an opening depends on the pressure regime. The example below is a toy of
the logic of that dependence and states no building physics. A relation of passages indexed by regime (the regime is the context index) can be
read two ways. With the regime supplied from outside and held along the whole route, a route must lie
in one regime (`Cascade.Coarsening.ContextErasure.OneContextReach`). With the regime erased, so that steps may
come from different regimes, the reading is the closure of the union of the regimes
(`Cascade.Coarsening.ContextErasure.MixedReach`); it keeps no record of which regime held. The second reading reaches whatever the first
does (`Cascade.Coarsening.ContextErasure.oneContextReach_le_mixedReach`) and, in the example below, strictly
more.
-/

namespace Cascade.PassageBoundary.RegimeBay

/-- The places of a bay seen in one dimension. -/
inductive Place where
  | inside
  | cavity
  | outside

/-- In the regime `true` the opening from the inside to the cavity is open and in the regime
`false` the opening from the cavity to the outside is open. -/
def regimePassage : Bool → Place → Place → Prop
  | true, .inside, .cavity => True
  | false, .cavity, .outside => True
  | _, _, _ => False

/-- With the regime held along the whole route, air does not get from the inside to the outside. -/
theorem not_oneContextReach :
    ¬ Cascade.Coarsening.ContextErasure.OneContextReach regimePassage Place.inside Place.outside := by
  rintro ⟨c, h⟩
  cases c
  · exact Cascade.Coarsening.ContextErasure.reflTransGen_invariant
      (T := regimePassage false) (fun r => r = Place.inside)
      (by
        intro a b ha hab
        subst ha
        exact hab.elim) h rfl |> fun e => Place.noConfusion e
  · exact (Cascade.Coarsening.ContextErasure.reflTransGen_invariant
        (T := regimePassage true) (fun r => r ≠ Place.outside)
        (by
          intro a b ha hab
          cases a <;> cases b <;> first | exact hab.elim | exact (by intro e; exact Place.noConfusion e))
        h (fun e => Place.noConfusion e)) rfl

/-- With the regime allowed to change along the route, air gets from the inside to the outside. -/
theorem mixedReach :
    Cascade.Coarsening.ContextErasure.MixedReach regimePassage Place.inside Place.outside :=
  have h1 : (⨆ c, regimePassage c) Place.inside Place.cavity := by
    simp only [iSup_apply, iSup_Prop_eq]
    exact ⟨true, trivial⟩
  have h2 : (⨆ c, regimePassage c) Place.cavity Place.outside := by
    simp only [iSup_apply, iSup_Prop_eq]
    exact ⟨false, trivial⟩
  .tail (.tail .refl h1) h2

end Cascade.PassageBoundary.RegimeBay

/-! # Order-indexed form for boundary assemblies -/

namespace Cascade.PassageBoundary

universe u v

open Cascade.EnabledEdges

section Assembly

variable {Region : Type u} {Opening : Type v} {A : DirectedEdges Region Opening}

/-- The order-indexed endpoint test, applied to boundary assemblies: whether air gets from `x` to `y`
is the same in every state between `lo` and `hi` exactly when it is the same at the two bounds. The
containment `lo ≤ hi` is needed, and monotonicity in the state is what the proof uses. -/
theorem reachable_constant_iff_endpoints {lo hi : Set Opening} (hlohi : lo ≤ hi)
    (x y : Region) :
    (∀ s t : Set Opening, s ∈ Set.Icc lo hi → t ∈ Set.Icc lo hi →
        (Relation.ReflTransGen (A.step s) x y ↔ Relation.ReflTransGen (A.step t) x y)) ↔
      (Relation.ReflTransGen (A.step lo) x y ↔ Relation.ReflTransGen (A.step hi) x y) :=
  ⟨fun H => (DirectedEdges.reachable_constant_iff_endpoints (A := A) hlohi x y).1
      (fun s hs t ht => H s t hs ht),
   fun H s t hs ht => (DirectedEdges.reachable_constant_iff_endpoints (A := A) hlohi x y).2 H s hs t ht⟩

end Assembly

end Cascade.PassageBoundary

/-!
# Port laws: series conduction, status of questions over families, switching, junction balance

(Domain fragment extracted from the generic reference; imports `Cascade`.)

This section studies interconnected components through the integer relations that each component
allows between an *effort drop* `v` and a *flow* `i`, with `v` measured across the component in
the direction of `i` (load convention). All statements are about relations on `Int`. The proofs use
only sign arguments (and, for `LinearResistanceLaw`, the sign of a product), so they could be
repeated over any linear ordered abelian group, but no such transfer is formalised here, and no
scaling theorem relates these integer statements to real-valued or irrational data.

* **Element laws.** `Resistive`, the zero-drop law `Cascade.Arithmetic.ZeroFirst` (zero drop,
  any flow: the relation a closed switch realizes in the load convention; it is not a switch
  setting, a command to close, or a permission to traverse), the zero-flow law
  `Cascade.Arithmetic.ZeroSecond` (zero flow, any drop: the relation an open switch realizes; it is
  neither a switch setting nor the absence of a permission to traverse, and it is unrelated to
  `Cascade.QuestionStatus.MixedAnswers`), `ThresholdOneWayLaw`, the fixed-drop law
  `Cascade.Arithmetic.FixedFirst V` (constant drop `V`, any flow: an ideal source or constant-head
  pump in load convention), the linear law `LinearResistanceLaw k` (`v = k * i`, `k > 0`), and two leak laws:
  `ReverseLeaky` (a one-way element that also allows reverse flow) and `BiLeaky` (a one-way element
  whose leak has the sign of the drop and is bounded by `lmax`). `l ≤ m` says the relation `l`
  is a subrelation of `m` (the pointwise order on relations). The relations themselves are integer
  pair relations (`ℤ → ℤ → Prop`), with the drop as first and the flow as second coordinate. The
  names keep apart: *zero flow* (the relation `Cascade.Arithmetic.ZeroSecond`), *zero drop* (`Cascade.Arithmetic.ZeroFirst`), the
  *permission to traverse* a route (a passage notion, not a law), the *setting* of a
  switch, the *command* that would change it, and the *realized response* (the pair `(v, i)` that a
  law allows). A law relates a drop to a flow; it records none of the others.
* **Series loops.** A list of elements `(law, drop)` sharing one flow `i`, with the drops summing
  to `0`. A source of strength `V` is the element `(FixedFirst (-V), -V)`: its load-convention
  drop is `-V`, so the remaining drops sum to `V` (`loop_with_source`). The conduction, division,
  zero-flow, one-way and no-source theorems take hypotheses of the form `e.1 ≤ Resistive` (or
  `Cascade.Arithmetic.ZeroFirst`), so they apply to every element whose law is a subrelation, for instance
  `LinearResistanceLaw k` with `k > 0` (`linearResistanceLaw_within_resistive`).
* **Query status over families** (generic, `Cascade.QuestionStatus`): the statuses `Inconsistent`,
  `Entailed`, `Excluded` and `MixedAnswers` of a question over a family of alternatives, their
  behaviour under restriction by an observation (`F ⊓ fun s => obs s = b`), and their relation to
  determination by an observation (`Cascade.Determination.Determines`). Hiding variables (image of
  a family, `π '' F`) keeps statuses of questions that can be asked at the coarse
  grain; adding a constraint (the meet `F ⊓ D`) does not.
* **Bounded families.** The endpoint test of `Cascade.BoundedFamily` needs monotonicity. For two
  two-setting sources the Boolean answer "the load flow is zero" is not monotone in any of the four
  product orders and the endpoint test fails for it (the abstract counterpart, for the equality of
  two Boolean coordinates, is `Cascade.BoundedFamily.BoolProduct.coordEq_not_monotone`); the signed
  load drop is monotone in one product order and the "some source is on" predicate is monotone in
  another.
* **Grain.** The two-terminal resistive element: merging its nodes (adding a constraint) creates
  entailments and can empty the family.

## What this segment does and does not cover

Covered: the integer series-loop sign results above, one junction balance as a
`Cascade.Balance.Tally`, query status over a family (generic), hiding and adding a constraint as
changes of a family, and the two-source switching example.

Without content here: a network of components (nodes, ports, element assignment sets, balance at
every node, a reference); grounds, supplied or conditional premises, and open-question
bookkeeping; records, corrections, withdrawals of several evidence items, epochs, persistence and
intervention (restriction by an observation, `F ⊓ fun s => obs s = b`, is a single equality fiber of one observation map); replacing
a sub-network by a coarse element with its own law and lumping alternatives (so no statement that
adding a constraint is not a pushforward); joint constraints between elements (interlocks);
nonlinear laws (quadratic loss, `K0` terms, pump curves, ratings, tolerances); real-valued or
irrational data. Among the laws of the catalogue, `LC`, `LO` and `LF` appear as `Cascade.Arithmetic.ZeroFirst`,
`Cascade.Arithmetic.ZeroSecond` and `Cascade.Arithmetic.FixedFirst` (ratings and flow signs are not represented), `LR` and `LD` with
`K0 = 0` appear as `LinearResistanceLaw` and `ThresholdOneWayLaw`, and `LL` appears in the
restricted form `BiLeaky`; `LQ`, `LD` with `K0 > 0` and `LP` have no content.

The results about laws say what the integer relations force. They do not say that a physical
device obeys a law, and a status says nothing about the unmodelled remainder of a system.
-/

namespace Cascade.PortLaws

universe u v

open Cascade.Arithmetic

/-! ## Element laws

The catalogue below interprets integer pair relations (`ℤ → ℤ → Prop`) as
laws of components. Zero flow, zero drop, permission to traverse, switch setting, command and
realized response are kept distinct: `Cascade.Arithmetic.ZeroFirst` and `Cascade.Arithmetic.ZeroSecond` are relations between a drop
and a flow (the realized response of a closed or an open switch, respectively); a switch setting
is stored data that selects which of them applies; a command is an input that may change the
setting; permission to traverse is a property of a route under a set of enabled edges and is
stated, if at all, in the passage-boundary material, not here. -/

/-- Strictly passive: the drop and the flow are both positive, both zero, or both negative. -/
def Resistive (v i : Int) : Prop := (0 < v ∧ 0 < i) ∨ (v = 0 ∧ i = 0) ∨ (v < 0 ∧ i < 0)

/-- **Threshold one-way law**: one-way element with threshold `θ`: no flow with a drop at most
`θ`, or positive flow with drop exactly `θ`. -/
def ThresholdOneWayLaw (θ v i : Int) : Prop := (i = 0 ∧ v ≤ θ) ∨ (0 < i ∧ v = θ)

/-- One-way element with *reverse* leakage only: `ThresholdOneWayLaw θ`, or negative flow with
negative drop. It allows no flow in the forward direction below the threshold; see `BiLeaky` for a
leak that has the sign of the drop. -/
def ReverseLeaky (θ v i : Int) : Prop := ThresholdOneWayLaw θ v i ∨ (i < 0 ∧ v < 0)

/-- The leak relation of sign and bound: the flow has the sign of the drop and magnitude at most
`lmax`. -/
def Leak (lmax v i : Int) : Prop :=
  (0 < v ∧ 0 < i ∧ i ≤ lmax) ∨ (v = 0 ∧ i = 0) ∨ (v < 0 ∧ -lmax ≤ i ∧ i < 0)

/-- One-way element with a bounded leak of the sign of the drop: `ThresholdOneWayLaw θ`, or a drop
below the threshold with a leak flow (forward leak for a positive drop, reverse leak for a negative
one). -/
def BiLeaky (θ lmax v i : Int) : Prop := ThresholdOneWayLaw θ v i ∨ (v < θ ∧ Leak lmax v i)

/-- **Linear resistance law** `v = k * i`; for `k > 0` it is strictly passive
(`linearResistanceLaw_within_resistive`). -/
def LinearResistanceLaw (k v i : Int) : Prop := v = k * i

/-- No positive drop without positive flow. -/
def NoDropWithoutFlow (l : ℤ → ℤ → Prop) : Prop := ∀ v i, l v i → i ≤ 0 → v ≤ 0

/-- No drop without flow: zero flow forces zero drop. -/
def ZeroFlowZeroDrop (l : ℤ → ℤ → Prop) : Prop := ∀ v, l v 0 → v = 0

/-- A law included in a law with no positive drop without positive flow has the same property. -/
theorem NoDropWithoutFlow.of_within {l m : ℤ → ℤ → Prop} (h : l ≤ m) (hm : NoDropWithoutFlow m) :
    NoDropWithoutFlow l :=
  fun v i hl => hm v i (h v i hl)

/-- A law included in a law with zero drop at zero flow has the same property. -/
theorem ZeroFlowZeroDrop.of_within {l m : ℤ → ℤ → Prop} (h : l ≤ m) (hm : ZeroFlowZeroDrop m) :
    ZeroFlowZeroDrop l :=
  fun v hl => hm v (h v 0 hl)

/-- `Resistive` allows no positive drop without positive flow. -/
theorem resistive_noDropWithoutFlow : NoDropWithoutFlow Resistive := by
  intro v i h hi; unfold Resistive at h; omega

/-- `Cascade.Arithmetic.ZeroFirst` allows no positive drop at all, hence none without positive flow. -/
theorem zeroFirst_noDropWithoutFlow : NoDropWithoutFlow ZeroFirst := by
  intro v i h hi; unfold ZeroFirst at h; omega

/-- `Resistive` forces a zero drop at zero flow. -/
theorem resistive_zeroFlowZeroDrop : ZeroFlowZeroDrop Resistive := by
  intro v h; unfold Resistive at h; omega

/-- `Cascade.Arithmetic.ZeroFirst` forces a zero drop at any flow, in particular at zero flow. -/
theorem zeroFirst_zeroFlowZeroDrop : ZeroFlowZeroDrop ZeroFirst := by
  intro v h; unfold ZeroFirst at h; omega

/-- Under a strictly passive law, positive flow means positive drop. -/
theorem resistive_pos_drop {v i : Int} (h : Resistive v i) (hi : 0 < i) : 0 < v := by
  unfold Resistive at h; omega

/-- Under a one-way law the flow is never negative. -/
theorem thresholdOneWayLaw_flow_nonneg {θ v i : Int} (h : ThresholdOneWayLaw θ v i) : 0 ≤ i := by
  unfold ThresholdOneWayLaw at h; omega

/-- **The linear law is strictly passive.** For `k > 0`, `v = k * i` is included in `Resistive`:
the drop and the flow have the same sign. -/
theorem linearResistanceLaw_within_resistive {k : Int} (hk : 0 < k) : (LinearResistanceLaw k) ≤ Resistive := by
  intro v i h
  unfold LinearResistanceLaw at h
  unfold Resistive
  rcases Int.lt_trichotomy i 0 with hi | hi | hi
  · exact Or.inr (Or.inr ⟨by rw [h]; exact Int.mul_neg_of_pos_of_neg hk hi, hi⟩)
  · exact Or.inr (Or.inl ⟨by rw [h, hi]; exact Int.mul_zero k, hi⟩)
  · exact Or.inl ⟨by rw [h]; exact Int.mul_pos hk hi, hi⟩

/-- The fixed-resistance instance used in the examples: `LinearResistanceLaw 2` is `v = 2 * i`. -/
theorem linearResistanceLaw_two_eq : LinearResistanceLaw 2 = fun v i : Int => v = 2 * i := rfl

/-! ## Series loops -/

/-- An element of a series loop: its law and its drop. -/
abbrev Elem : Type := (ℤ → ℤ → Prop) × Int

/-- All elements obey their laws at the common flow `i`. -/
def Holds (i : Int) : List Elem → Prop
  | [] => True
  | e :: es => e.1 e.2 i ∧ Holds i es

/-- The sum of the drops. -/
def dropSum : List Elem → Int
  | [] => 0
  | e :: es => e.2 + dropSum es

/-- A series loop with common flow `i`: every element obeys its law at `i` and the drops sum
to zero. -/
def SeriesLoop (i : Int) (es : List Elem) : Prop := Holds i es ∧ dropSum es = 0

/-- `Holds` is the statement that each listed element obeys its law at the flow `i`. -/
theorem holds_iff (i : Int) : ∀ es : List Elem, Holds i es ↔ ∀ e ∈ es, e.1 e.2 i
  | [] => by simp [Holds]
  | e :: es => by
      simp only [Holds, List.mem_cons, forall_eq_or_imp]
      rw [holds_iff i es]

/-- The drop sum of a concatenation is the sum of the drop sums. -/
theorem dropSum_append : ∀ (l r : List Elem), dropSum (l ++ r) = dropSum l + dropSum r
  | [], r => by simp [dropSum]
  | e :: l, r => by simp only [List.cons_append, dropSum]; rw [dropSum_append l r]; omega

/-- A source of strength `V` is the element `(FixedFirst (-V), -V)`: the remaining drops of the loop
sum to `V`. -/
theorem loop_with_source {V w i : Int} {rest : List Elem} :
    SeriesLoop i ((FixedFirst (-V), w) :: rest) ↔ w = -V ∧ Holds i rest ∧ dropSum rest = V := by
  simp only [SeriesLoop, Holds, dropSum, FixedFirst, FixedFirst]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩

/-- Nonpositive drops have nonpositive sum. -/
theorem dropSum_nonpos : ∀ es : List Elem, (∀ e ∈ es, e.2 ≤ 0) → dropSum es ≤ 0
  | [], _ => by simp [dropSum]
  | e :: es, h => by
      have h1 := h e (by simp)
      have h2 := dropSum_nonpos es (fun x hx => h x (by simp [hx]))
      simp only [dropSum]; omega

/-- Nonnegative drops have nonnegative sum. -/
theorem dropSum_nonneg : ∀ es : List Elem, (∀ e ∈ es, 0 ≤ e.2) → 0 ≤ dropSum es
  | [], _ => by simp [dropSum]
  | e :: es, h => by
      have h1 := h e (by simp)
      have h2 := dropSum_nonneg es (fun x hx => h x (by simp [hx]))
      simp only [dropSum]; omega

/-- A member of a list of nonnegative drops is at most the sum. -/
theorem mem_le_dropSum : ∀ es : List Elem, (∀ e ∈ es, 0 ≤ e.2) → ∀ {e}, e ∈ es → e.2 ≤ dropSum es
  | [], _, e, he => by simp at he
  | a :: es, h, e, he => by
      have h1 := h a (by simp)
      have h2 := dropSum_nonneg es (fun x hx => h x (by simp [hx]))
      simp only [dropSum]
      rcases List.mem_cons.mp he with rfl | he'
      · omega
      · have := mem_le_dropSum es (fun x hx => h x (by simp [hx])) he'
        omega

/-- A member of a list of nonpositive drops is at least the sum. -/
theorem dropSum_le_mem : ∀ es : List Elem, (∀ e ∈ es, e.2 ≤ 0) → ∀ {e}, e ∈ es → dropSum es ≤ e.2
  | [], _, e, he => by simp at he
  | a :: es, h, e, he => by
      have h1 := h a (by simp)
      have h2 := dropSum_nonpos es (fun x hx => h x (by simp [hx]))
      simp only [dropSum]
      rcases List.mem_cons.mp he with rfl | he'
      · omega
      · have := dropSum_le_mem es (fun x hx => h x (by simp [hx])) he'
        omega

/-- Positive drops on a nonempty list have positive sum. -/
theorem dropSum_pos_of_mem {es : List Elem} (h : ∀ e ∈ es, 0 ≤ e.2) {e : Elem} (he : e ∈ es)
    (hp : 0 < e.2) : 0 < dropSum es :=
  Int.lt_of_lt_of_le hp (mem_le_dropSum es h he)

/-- If all drops are nonpositive and one is negative, the sum is negative. -/
theorem dropSum_neg_of_mem {es : List Elem} (h : ∀ e ∈ es, e.2 ≤ 0) {e : Elem} (he : e ∈ es)
    (hp : e.2 < 0) : dropSum es < 0 :=
  Int.lt_of_le_of_lt (dropSum_le_mem es h he) hp

/-! ## Series conduction and division -/

/-- **Conduction.** In a series loop with a source of strength `V > 0` (the other drops sum to
`V`) in which every other element allows no positive drop without positive flow, the common flow
is positive. Nothing is said about its magnitude. -/
theorem flow_pos_of_source {V i : Int} (hV : 0 < V) {es : List Elem} (hh : Holds i es)
    (hs : dropSum es = V) (hl : ∀ e ∈ es, NoDropWithoutFlow e.1) : 0 < i := by
  refine Classical.byContradiction (fun hi => ?_)
  have hi' : i ≤ 0 := by omega
  have hd := (holds_iff i es).mp hh
  have := dropSum_nonpos es (fun e he => hl e he e.2 i (hd e he) hi')
  omega

/-- **Division.** If moreover every other element law is included in `Resistive` (it is
`Resistive`, or `LinearResistanceLaw k` with `k > 0`, ...), every drop is positive. -/
theorem drops_pos_of_source {V i : Int} (hV : 0 < V) {es : List Elem} (hh : Holds i es)
    (hs : dropSum es = V) (hr : ∀ e ∈ es, e.1 ≤ Resistive) : ∀ e ∈ es, 0 < e.2 := by
  have hd := (holds_iff i es).mp hh
  have hi := flow_pos_of_source hV hh hs
    (fun e he => NoDropWithoutFlow.of_within (hr e he) resistive_noDropWithoutFlow)
  intro e he
  exact resistive_pos_drop (hr e he _ _ (hd e he)) hi

/-- With at least two elements whose laws are included in `Resistive`, each drop is strictly
less than `V`. -/
theorem drops_lt_source {V i : Int} (hV : 0 < V) {es : List Elem} (hh : Holds i es)
    (hs : dropSum es = V) (hr : ∀ e ∈ es, e.1 ≤ Resistive) (h2 : 2 ≤ es.length) :
    ∀ e ∈ es, e.2 < V := by
  have hp := drops_pos_of_source hV hh hs hr
  intro e he
  have hnn : ∀ x ∈ es, 0 ≤ x.2 := fun x hx => Int.le_of_lt (hp x hx)
  have key : ∀ (l : List Elem), (∀ x ∈ l, 0 < x.2) → ∀ {e}, e ∈ l → 2 ≤ l.length →
      e.2 < dropSum l := by
    intro l
    induction l with
    | nil => intro _ e he; simp at he
    | cons a t ih =>
        intro hpos e he hlen
        have ha := hpos a (by simp)
        have htnn : ∀ x ∈ t, 0 ≤ x.2 := fun x hx => Int.le_of_lt (hpos x (by simp [hx]))
        simp only [dropSum]
        rcases List.mem_cons.mp he with rfl | he'
        · have : t ≠ [] := by
            intro h; rw [h] at hlen; simp at hlen
          obtain ⟨b, t', rfl⟩ := List.exists_cons_of_ne_nil this
          have hb := hpos b (by simp)
          have := mem_le_dropSum (b :: t') htnn (e := b) (by simp)
          omega
        · have := mem_le_dropSum t htnn he'
          omega
  have := key es hp he h2
  omega

/-! ## Zero-flow elements and one-way elements in series -/

/-- **A zero-flow element takes the whole drop.** If one element obeys `Cascade.Arithmetic.ZeroSecond` and every
other element allows no drop without flow (`Resistive`, `Cascade.Arithmetic.ZeroFirst`), the flow is `0` and that
element's drop equals the total `V` of the non-source drops. With two zero-flow elements only the
sum of their drops is determined (`Cascade.PortLaws.zeroSecond_pair_split_undetermined`). -/
theorem zeroSecond_takes_drop {V i w : Int} {L R : List Elem}
    (hh : Holds i (L ++ (ZeroSecond, w) :: R)) (hs : dropSum (L ++ (ZeroSecond, w) :: R) = V)
    (hz : ∀ e ∈ L ++ R, ZeroFlowZeroDrop e.1) : i = 0 ∧ w = V := by
  have hd := (holds_iff i _).mp hh
  have hi : i = 0 := hd (ZeroSecond, w) (by simp)
  subst hi
  have hz0 : ∀ e ∈ L ++ R, e.2 = 0 := fun e he =>
    hz e he e.2 (hd e (by
      rcases List.mem_append.mp he with h | h
      · exact List.mem_append.mpr (Or.inl h)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))))
  have hL : dropSum L = 0 := by
    have h1 := dropSum_nonneg L (fun e he => by have := hz0 e (by simp [he]); omega)
    have h2 := dropSum_nonpos L (fun e he => by have := hz0 e (by simp [he]); omega)
    omega
  have hR : dropSum R = 0 := by
    have h1 := dropSum_nonneg R (fun e he => by have := hz0 e (by simp [he]); omega)
    have h2 := dropSum_nonpos R (fun e he => by have := hz0 e (by simp [he]); omega)
    omega
  rw [dropSum_append] at hs
  simp only [dropSum] at hs
  exact ⟨rfl, by omega⟩

/-- Two zero-flow elements in series with total drop `V ≠ 0`: the split of the drop between them is
not determined. -/
theorem zeroSecond_pair_split_undetermined {V : Int} (hV : V ≠ 0) :
    ∃ w₁ w₂ w₁' w₂' : Int, w₁ ≠ w₁' ∧
      SeriesLoop 0 [(FixedFirst (-V), -V), (ZeroSecond, w₁), (ZeroSecond, w₂)] ∧
      SeriesLoop 0 [(FixedFirst (-V), -V), (ZeroSecond, w₁'), (ZeroSecond, w₂')] := by
  refine ⟨V, 0, 0, V, hV, ?_, ?_⟩ <;>
  · simp only [SeriesLoop, Holds, dropSum, FixedFirst, FixedFirst, ZeroSecond, ZeroSecond, true_and, and_true]; omega

/-- Facts about the drops of elements whose laws are included in `Resistive` or in `Cascade.Arithmetic.ZeroFirst`, at
a common flow `i`: at zero flow the drops sum to zero; at positive flow they sum to a nonnegative
number, positive when some element has a law included in `Resistive`. -/
theorem others_sum {i : Int} {os : List Elem} (hh : Holds i os)
    (ho : ∀ e ∈ os, e.1 ≤ Resistive ∨ e.1 ≤ ZeroFirst) :
    (i = 0 → dropSum os = 0) ∧ (0 < i → 0 ≤ dropSum os) ∧
      ((∃ e ∈ os, e.1 ≤ Resistive) → 0 < i → 0 < dropSum os) := by
  have hd := (holds_iff i os).mp hh
  refine ⟨fun hi => ?_, fun hi => ?_, fun ⟨e, he, hre⟩ hi => ?_⟩
  · subst hi
    have hz : ∀ e ∈ os, e.2 = 0 := by
      intro e he
      rcases ho e he with h | h
      · exact resistive_zeroFlowZeroDrop e.2 (h _ _ (hd e he))
      · exact zeroFirst_zeroFlowZeroDrop e.2 (h _ _ (hd e he))
    have h1 := dropSum_nonneg os (fun e he => by have := hz e he; omega)
    have h2 := dropSum_nonpos os (fun e he => by have := hz e he; omega)
    omega
  · exact dropSum_nonneg os (fun e he => by
      rcases ho e he with h | h
      · have := resistive_pos_drop (h _ _ (hd e he)) hi; omega
      · have := h _ _ (hd e he); unfold ZeroFirst at this; omega)
  · have hnn : ∀ e ∈ os, 0 ≤ e.2 := fun e he => by
      rcases ho e he with h | h
      · have := resistive_pos_drop (h _ _ (hd e he)) hi; omega
      · have := h _ _ (hd e he); unfold ZeroFirst at this; omega
    exact dropSum_pos_of_mem hnn he (resistive_pos_drop (hre _ _ (hd e he)) hi)

/-- **Conduction and blocking of a one-way element in series with resistive and zero-drop
elements.** Let the loop be `L ++ (ThresholdOneWayLaw θ, w) :: R`, the other element laws each
included in `Resistive` or in `Cascade.Arithmetic.ZeroFirst`, the other drops and `w` summing to `V` (the strength
of the source).
Then the flow is never negative; if `V > θ` the flow is positive; if the flow is zero then
`w = V ≤ θ`; if the flow is positive then `w = θ ≤ V`. If some other law is included in
`Resistive`, the flow is positive exactly when `V > θ`. (For the case with only
`Cascade.Arithmetic.ZeroFirst` others see `Cascade.PortLaws.thresholdOneWayLaw_zeroFirst_only_no_solution` and
`Cascade.PortLaws.thresholdOneWayLaw_zeroFirst_threshold_undetermined`.) -/
theorem thresholdOneWayLaw_series {θ V i w : Int} {L R : List Elem}
    (hh : Holds i (L ++ (ThresholdOneWayLaw θ, w) :: R)) (hs : dropSum (L ++ (ThresholdOneWayLaw θ, w) :: R) = V)
    (ho : ∀ e ∈ L ++ R, e.1 ≤ Resistive ∨ e.1 ≤ ZeroFirst) :
    0 ≤ i ∧ (θ < V → 0 < i) ∧ (i = 0 → w = V ∧ V ≤ θ) ∧ (0 < i → w = θ ∧ θ ≤ V) ∧
      ((∃ e ∈ L ++ R, e.1 ≤ Resistive) → (0 < i ↔ θ < V)) := by
  have hd := (holds_iff i _).mp hh
  have hw : ThresholdOneWayLaw θ w i := hd (ThresholdOneWayLaw θ, w) (by simp)
  have hos : Holds i (L ++ R) := by
    rw [holds_iff]; intro e he
    apply hd e
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append.mpr (Or.inl h)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))
  obtain ⟨h0, h1, h2⟩ := others_sum hos ho
  have hsum : w + dropSum (L ++ R) = V := by
    rw [dropSum_append] at hs ⊢
    simp only [dropSum] at hs
    omega
  have hnn := thresholdOneWayLaw_flow_nonneg hw
  unfold ThresholdOneWayLaw at hw
  refine ⟨hnn, fun hV => ?_, fun hi => ?_, fun hi => ?_, fun hex => ?_⟩
  · rcases Int.lt_or_le 0 i with h | h
    · exact h
    · have hi : i = 0 := by omega
      have := h0 hi
      omega
  · have := h0 hi; omega
  · have := h1 hi; omega
  · constructor
    · intro hi; have := h2 hex hi; omega
    · intro hV
      rcases Int.lt_or_le 0 i with h | h
      · exact h
      · have hi : i = 0 := by omega
        have := h0 hi
        omega

/-! ## One-way elements under reverse drive -/

/-- **Reverse drive.** A one-way element with threshold `θ ≥ 0` and a negative drop carries no
flow. -/
theorem thresholdOneWayLaw_blocks_reverse {θ v i : Int} (hθ : 0 ≤ θ) (hv : v < 0) (h : ThresholdOneWayLaw θ v i) :
    i = 0 := by
  unfold ThresholdOneWayLaw at h; omega

/-- In any series loop containing a one-way element (`θ ≥ 0`) with a negative drop, the flow
is `0`. -/
theorem loop_flow_zero_of_thresholdOneWayLaw_reverse {θ w i : Int} (hθ : 0 ≤ θ) (hw : w < 0)
    {es : List Elem} (hh : Holds i es) (hm : (ThresholdOneWayLaw θ, w) ∈ es) : i = 0 :=
  thresholdOneWayLaw_blocks_reverse hθ hw ((holds_iff i es).mp hh _ hm)

/-- A reverse-leaky one-way element (`θ ≥ 0`) under reverse drive never carries positive flow. -/
theorem reverseLeaky_no_forward_under_reverse {θ v i : Int} (hθ : 0 ≤ θ) (hv : v < 0)
    (h : ReverseLeaky θ v i) : ¬ 0 < i := by
  unfold ReverseLeaky ThresholdOneWayLaw at h; omega

/-- A reverse-leaky element under reverse drive allows both zero flow and negative flow. -/
theorem reverseLeaky_reverse_allows {θ : Int} (hθ : 0 ≤ θ) :
    ReverseLeaky θ (-1) 0 ∧ ReverseLeaky θ (-1) (-1) := by
  unfold ReverseLeaky ThresholdOneWayLaw; constructor <;> omega

/-- Forward delivery through a one-way or reverse-leaky element needs drop exactly `θ`. (This
fails for `BiLeaky`, which allows a forward leak below the threshold.) -/
theorem forward_needs_threshold {θ v i : Int} (hi : 0 < i) (h : ReverseLeaky θ v i) :
    v = θ := by
  unfold ReverseLeaky ThresholdOneWayLaw at h; omega

/-- **Bounded leak with the sign of the drop, under reverse drive.** A `BiLeaky` element with
`θ ≥ 0` and a negative drop never carries positive flow. -/
theorem biLeaky_no_forward_under_reverse {θ lmax v i : Int} (hθ : 0 ≤ θ) (hv : v < 0)
    (h : BiLeaky θ lmax v i) : ¬ 0 < i := by
  unfold BiLeaky ThresholdOneWayLaw Leak at h; omega

/-- Below the threshold a `BiLeaky` element carries only a bounded flow (`lmax ≥ 0`). -/
theorem biLeaky_below_threshold_bounded {θ lmax v i : Int} (hl : 0 ≤ lmax) (hv : v < θ)
    (h : BiLeaky θ lmax v i) : -lmax ≤ i ∧ i ≤ lmax := by
  unfold BiLeaky ThresholdOneWayLaw Leak at h; omega

/-- **A forward leak below the threshold.** `BiLeaky 2 1` allows flow `1` at drop `1 < 2`, which
neither `ThresholdOneWayLaw 2` nor `ReverseLeaky 2` allows. -/
theorem biLeaky_forward_leak_example :
    BiLeaky 2 1 1 1 ∧ ¬ ThresholdOneWayLaw 2 1 1 ∧ ¬ ReverseLeaky 2 1 1 := by
  unfold BiLeaky ReverseLeaky Leak ThresholdOneWayLaw
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-! ## No source, no steady flow -/

/-- **No source, no steady flow.** In a series loop with no source whose elements are `Resistive`,
`Cascade.Arithmetic.ZeroFirst` or `ThresholdOneWayLaw θ` with `θ ≥ 0`, at least one being `Resistive`, the flow is `0`. -/
theorem no_source_no_flow {i : Int} {es : List Elem} (hl : SeriesLoop i es)
    (hk : ∀ e ∈ es, e.1 ≤ Resistive ∨ e.1 ≤ ZeroFirst ∨ ∃ θ, 0 ≤ θ ∧ e.1 ≤ (ThresholdOneWayLaw θ))
    (hr : ∃ e ∈ es, e.1 ≤ Resistive) : i = 0 := by
  obtain ⟨hh, hs⟩ := hl
  have hd := (holds_iff i es).mp hh
  obtain ⟨r, hrm, hre⟩ := hr
  have hrd : Resistive r.2 i := hre _ _ (hd r hrm)
  refine Classical.byContradiction (fun hne => ?_)
  rcases Int.lt_or_gt_of_ne hne with hi | hi
  · have hle : ∀ e ∈ es, e.2 ≤ 0 := by
      intro e he
      rcases hk e he with h | h | ⟨θ, _, h⟩
      · exact resistive_noDropWithoutFlow _ _ (h _ _ (hd e he)) (by omega)
      · exact zeroFirst_noDropWithoutFlow _ _ (h _ _ (hd e he)) (by omega)
      · have := thresholdOneWayLaw_flow_nonneg (h _ _ (hd e he) : ThresholdOneWayLaw θ e.2 i); omega
    have hrn : r.2 < 0 := by unfold Resistive at hrd; omega
    have := dropSum_neg_of_mem hle hrm hrn
    omega
  · have hge : ∀ e ∈ es, 0 ≤ e.2 := by
      intro e he
      rcases hk e he with h | h | ⟨θ, hθ, h⟩
      · have := resistive_pos_drop (h _ _ (hd e he)) hi; omega
      · have := h _ _ (hd e he); unfold ZeroFirst at this; omega
      · have := (h _ _ (hd e he) : ThresholdOneWayLaw θ e.2 i); unfold ThresholdOneWayLaw at this; omega
    have := dropSum_pos_of_mem hge hrm (resistive_pos_drop hrd hi)
    omega

/-- **Why the resistive element is needed.** A loop of two zero-drop elements has every flow as a
solution: the flow is not determined. -/
theorem lossless_loop_flow_undetermined :
    ∃ i₁ i₂ : Int, i₁ ≠ i₂ ∧ SeriesLoop i₁ [(ZeroFirst, 0), (ZeroFirst, 0)] ∧
      SeriesLoop i₂ [(ZeroFirst, 0), (ZeroFirst, 0)] := by
  refine ⟨0, 1, by decide, ?_, ?_⟩ <;>
  · simp only [SeriesLoop, Holds, dropSum, ZeroFirst, ZeroFirst, true_and, and_true]; omega

/-- A list of elements whose laws are included in `Cascade.Arithmetic.ZeroFirst` and that obey them has drop sum `0`. -/
theorem dropSum_zero_of_zeroFirst {i : Int} {os : List Elem} (hh : Holds i os)
    (ho : ∀ e ∈ os, e.1 ≤ ZeroFirst) : dropSum os = 0 := by
  have hd := (holds_iff i os).mp hh
  have hz : ∀ e ∈ os, e.2 = 0 := fun e he => ho e he _ _ (hd e he)
  have h1 := dropSum_nonneg os (fun e he => by have := hz e he; omega)
  have h2 := dropSum_nonpos os (fun e he => by have := hz e he; omega)
  omega

/-- **Zero-drop others above the threshold.** If every other element law is included in
`Cascade.Arithmetic.ZeroFirst`, a source strength `V > θ` has no solution: the loop of the source, a
`ThresholdOneWayLaw θ` element and zero-drop elements is inconsistent. -/
theorem thresholdOneWayLaw_zeroFirst_only_no_solution {θ V i w : Int} {L R : List Elem}
    (hh : Holds i (L ++ (ThresholdOneWayLaw θ, w) :: R)) (hs : dropSum (L ++ (ThresholdOneWayLaw θ, w) :: R) = V)
    (ho : ∀ e ∈ L ++ R, e.1 ≤ ZeroFirst) : ¬ θ < V := by
  have hd := (holds_iff i _).mp hh
  have hw : ThresholdOneWayLaw θ w i := hd (ThresholdOneWayLaw θ, w) (by simp)
  have hos : Holds i (L ++ R) := by
    rw [holds_iff]; intro e he
    apply hd e
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append.mpr (Or.inl h)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h))
  have h0 := dropSum_zero_of_zeroFirst hos ho
  rw [dropSum_append] at hs h0
  simp only [dropSum] at hs
  unfold ThresholdOneWayLaw at hw
  omega

/-- **At the threshold the flow is undetermined.** With `V = θ = 1`, the loop of a `ThresholdOneWayLaw 1`
element and a `Cascade.Arithmetic.ZeroFirst` element (with the source accounted for in `V`) has the flows `0` and `1`
as solutions. -/
theorem thresholdOneWayLaw_zeroFirst_threshold_undetermined :
    ∃ i₁ i₂ : Int, i₁ ≠ i₂ ∧ Holds i₁ [(ThresholdOneWayLaw 1, 1), (ZeroFirst, 0)] ∧
      Holds i₂ [(ThresholdOneWayLaw 1, 1), (ZeroFirst, 0)] :=
  ⟨0, 1, by decide, by simp [Holds, ThresholdOneWayLaw, ZeroFirst, ZeroFirst], by simp [Holds, ThresholdOneWayLaw, ZeroFirst, ZeroFirst]⟩

/-! ## The linear law in series -/

/-- A list of elements each obeying `LinearResistanceLaw k` with `k > 0` has all laws included in `Resistive`. -/
theorem linearResistanceLaw_list_within {es : List Elem} (h : ∀ e ∈ es, ∃ k, 0 < k ∧ e.1 = LinearResistanceLaw k) :
    ∀ e ∈ es, e.1 ≤ Resistive := by
  intro e he
  obtain ⟨k, hk, hek⟩ := h e he
  rw [hek]; exact linearResistanceLaw_within_resistive hk

/-- **Series division for linear resistors.** In a loop with a source of strength `V > 0` and
other elements `LinearResistanceLaw k` (each `k > 0`), the flow and every drop are positive. -/
theorem linearResistanceLaw_series_division {V i : Int} (hV : 0 < V) {es : List Elem} (hh : Holds i es)
    (hs : dropSum es = V) (h : ∀ e ∈ es, ∃ k, 0 < k ∧ e.1 = LinearResistanceLaw k) :
    0 < i ∧ ∀ e ∈ es, 0 < e.2 :=
  ⟨flow_pos_of_source hV hh hs (fun e he =>
      NoDropWithoutFlow.of_within (linearResistanceLaw_list_within h e he) resistive_noDropWithoutFlow),
    drops_pos_of_source hV hh hs (linearResistanceLaw_list_within h)⟩

/-- **Instance with `v = 2 * i`.** A source of strength `V > 0` in series with the linear
resistors `v = 2 * i` and `v = 3 * i`: the flow is positive and each drop is positive and less
than `V`. -/
theorem linearResistanceLaw_two_three_example {V i w₁ w₂ : Int} (hV : 0 < V)
    (hh : Holds i [(LinearResistanceLaw 2, w₁), (LinearResistanceLaw 3, w₂)]) (hs : w₁ + w₂ = V) :
    0 < i ∧ 0 < w₁ ∧ w₁ < V ∧ 0 < w₂ ∧ w₂ < V := by
  have hs' : dropSum [(LinearResistanceLaw 2, w₁), (LinearResistanceLaw 3, w₂)] = V := by simp only [dropSum]; omega
  have hr : ∀ e ∈ [(LinearResistanceLaw 2, w₁), (LinearResistanceLaw 3, w₂)], e.1 ≤ Resistive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact linearResistanceLaw_within_resistive (by decide)
  have hp := drops_pos_of_source hV hh hs' hr
  have hl := drops_lt_source hV hh hs' hr (by simp)
  have hi := flow_pos_of_source hV hh hs' (fun e he =>
    NoDropWithoutFlow.of_within (hr e he) resistive_noDropWithoutFlow)
  refine ⟨hi, hp (LinearResistanceLaw 2, w₁) (by simp), hl (LinearResistanceLaw 2, w₁) (by simp), hp (LinearResistanceLaw 3, w₂) (by simp),
    hl (LinearResistanceLaw 3, w₂) (by simp)⟩

/-- **Instance with a one-way element.** A source of strength `V`, a `ThresholdOneWayLaw 1` element and the
linear resistor `v = 2 * i` in series: the flow is positive exactly when `V > 1`. -/
theorem thresholdOneWayLaw_linearResistanceLaw_example {V i w u : Int}
    (hh : Holds i [(ThresholdOneWayLaw 1, w), (LinearResistanceLaw 2, u)]) (hs : w + u = V) : 0 < i ↔ 1 < V := by
  have key := thresholdOneWayLaw_series (θ := 1) (V := V) (i := i) (w := w) (L := []) (R := [(LinearResistanceLaw 2, u)])
    (by simpa using hh) (by simp only [List.nil_append, dropSum]; omega)
    (by
      intro e he
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact Or.inl (linearResistanceLaw_within_resistive (by decide)))
  exact key.2.2.2.2 ⟨(LinearResistanceLaw 2, u), by simp, linearResistanceLaw_within_resistive (by decide)⟩

/-- **No source, linear resistors.** A loop of linear resistors `v = 2 * i` and `v = 3 * i`
with no source, drops summing to `0`, has flow `0`. -/
theorem linearResistanceLaw_no_source_example {i w₁ w₂ : Int}
    (hl : SeriesLoop i [(LinearResistanceLaw 2, w₁), (LinearResistanceLaw 3, w₂)]) : i = 0 := by
  refine no_source_no_flow hl ?_ ⟨(LinearResistanceLaw 2, w₁), by simp, linearResistanceLaw_within_resistive (by decide)⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact Or.inl (linearResistanceLaw_within_resistive (by decide))

/-! ## Grain: two-terminal element examples -/

namespace Grain

open Cascade.QuestionStatus

/-- Assignments of one resistive element between two nodes: the efforts `a` and `b` at the two
terminals and the flow `i`. -/
abbrev TwoTerminalAssignment : Type := Int × Int × Int

/-- The element's drop `a - b` and flow `i` obey `Resistive`. -/
def elementFamily : TwoTerminalAssignment → Prop := fun s => Resistive (s.1 - s.2.1) s.2.2

/-- The question "the element carries no flow". -/
def noFlow : TwoTerminalAssignment → Prop := fun s => s.2.2 = 0

/-- The constraint "the two node efforts are equal" (the nodes are merged). -/
def merged : TwoTerminalAssignment → Prop := fun s => s.1 = s.2.1

/-- **Adding a constraint can create entailments.** The unmerged resistive element leaves "no flow"
with mixed answers; merging its two nodes (adding the constraint `merged`) entails it. So an
entailed status of the constrained family need not hold of the original family. (The abstract
Boolean counterpart is `Cascade.Grain.addConstraint_mixed_to_entailed`.) -/
theorem addConstraint_creates_entailment :
    MixedAnswers elementFamily noFlow ∧ Entailed (elementFamily ⊓ merged) noFlow ∧
      ¬ Entailed elementFamily noFlow := by
  have ho : MixedAnswers elementFamily noFlow :=
    ⟨⟨(0, 0, 0), by simp [elementFamily, Resistive], rfl⟩,
     ⟨(1, 0, 1), by simp [elementFamily, Resistive], by simp [noFlow]⟩⟩
  refine ⟨ho, ⟨⟨(0, 0, 0), by simp [elementFamily, Resistive], rfl⟩, ?_⟩,
    fun h => ?_⟩
  · rintro ⟨a, b, i⟩ ⟨h1, h2⟩
    simp only [elementFamily, merged, Resistive] at h1 h2
    simp only [noFlow]; omega
  · obtain ⟨s, hs, hn⟩ := ho.2
    exact hn (h.2 s hs)

/-- A driven element: the drop is `1` and the law holds. -/
def drivenFamily : TwoTerminalAssignment → Prop := fun s => elementFamily s ∧ s.1 - s.2.1 = 1

/-- **The constrained family may be empty.** Merging the nodes of a driven element leaves no
assignment: the constrained family is inconsistent, although the unmerged family has members. -/
theorem addConstraint_can_be_inconsistent :
    (∃ s, drivenFamily s) ∧ Inconsistent (drivenFamily ⊓ merged) := by
  refine ⟨⟨(1, 0, 1), by simp [drivenFamily, elementFamily, Resistive]⟩, ?_⟩
  rintro ⟨⟨a, b, i⟩, ⟨_, h2⟩, h3⟩
  simp only [merged] at h3
  simp only at h2 h3
  omega

end Grain

/-! ## Answers are not monotone in switch settings -/

namespace Switching

open Cascade.BoundedFamily.BoolProduct (Pol coordLe)

/-- The strength a two-setting source contributes: `1` for the first source and `-1` for the second
when on, `0` (a short) when off. -/
def strengthA (on : Bool) : Int := if on then 1 else 0

/-- The strength of the second, opposed source. -/
def strengthB (on : Bool) : Int := if on then -1 else 0

/-- The load drop forced by loop balance: the load-convention drops of the two source elements
are `-strengthA` and `-strengthB`, so the load drop is the sum of the strengths. -/
def loadDrop (s : Bool × Bool) : Int := strengthA s.1 + strengthB s.2

/-- The loop at the switch settings `s` and the common flow `i`: two source elements and a `Resistive`
load, drops summing to zero. The load drop is `loadDrop s`. -/
def loopAtSettings (s : Bool × Bool) (i : Int) : Prop :=
  SeriesLoop i [(FixedFirst (-strengthA s.1), -strengthA s.1), (FixedFirst (-strengthB s.2), -strengthB s.2),
    (Resistive, loadDrop s)]

/-- The load drop is the sum of the strengths, and the load obeys its law. -/
theorem loopAtSettings_iff (s : Bool × Bool) (i : Int) : loopAtSettings s i ↔ Resistive (loadDrop s) i := by
  simp only [loopAtSettings, SeriesLoop, Holds, dropSum, FixedFirst, FixedFirst, loadDrop, true_and, and_true]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by omega⟩

/-- Every assignment of settings has a flow. -/
theorem loopAtSettings_exists (s : Bool × Bool) : ∃ i, loopAtSettings s i := by
  simp only [loopAtSettings_iff, Resistive]
  rcases Int.lt_trichotomy (loadDrop s) 0 with h | h | h
  · exact ⟨-1, by omega⟩
  · exact ⟨0, by omega⟩
  · exact ⟨1, by omega⟩

/-- The answer "the load flow is zero": every flow of the loop is zero. The non-monotonicity
results below are about this Boolean answer in this two-source example; they say nothing about
other answers (see `signed_monotone`). -/
def FlowZero (s : Bool × Bool) : Prop := ∀ i, loopAtSettings s i → i = 0

/-- The load flow is zero exactly when the load drop is zero. -/
theorem flowZero_iff (s : Bool × Bool) : FlowZero s ↔ loadDrop s = 0 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := loopAtSettings_exists s
    have := h i hi
    rw [loopAtSettings_iff] at hi
    subst this
    unfold Resistive at hi; omega
  · intro h i hi
    rw [loopAtSettings_iff] at hi
    unfold Resistive at hi; omega

/-- The load flow is nonzero exactly when exactly one source is on. -/
theorem flow_nonzero_iff_exactly_one (s : Bool × Bool) : ¬ FlowZero s ↔ s.1 ≠ s.2 := by
  rw [flowZero_iff]
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> simp [loadDrop, strengthA, strengthB]

/-! The Boolean product orders `Pol pa pb` on pairs of source settings (polarity `true` for the
order `false ≤ true`, `false` for its reverse) are the neutral orders of
`Cascade.BoundedFamily.BoolProduct`; here a pair is read as the switch settings of the two sources
(`s.1` for the first, `s.2` for the second; order statements need the ascription `Pol pa pb`).

Since the load flow is zero exactly when the two settings are equal (`flowZero_iff_eq`), the Boolean
answer "the load flow is zero" on `Pol pa pb` is the neutral answer
`Cascade.BoundedFamily.BoolProduct.coordEqAnswer pa pb` ("the two coordinates are equal"), in every
polarity. Its agreement at the bounds is `Cascade.BoundedFamily.BoolProduct.coordEq_endpoints_agree`
(both bounds have load drop `0`, or both `±1`). -/

/-- The lower and upper settings bound every assignment of settings. -/
theorem lowerCorner_le (pa pb : Bool) (s : Pol pa pb) : BoundedFamily.BoolProduct.lowerCorner pa pb ≤ s ∧ s ≤ BoundedFamily.BoolProduct.upperCorner pa pb := by
  obtain ⟨a, b⟩ := s
  cases pa <;> cases pb <;> cases a <;> cases b <;>
    simp [BoundedFamily.BoolProduct.lowerCorner, BoundedFamily.BoolProduct.upperCorner, LE.le, coordLe]

/-- Every assignment of settings lies between the bounds of the product order. -/
theorem between_all (pa pb : Bool) (s : Pol pa pb) :
    Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner pa pb) (BoundedFamily.BoolProduct.upperCorner pa pb) s := lowerCorner_le pa pb s

/-- **The Boolean zero-flow answer is not constant between the bounds.** -/
theorem zeroFlow_not_constant (pa pb : Bool) :
    ¬ ∀ x y : Pol pa pb, Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner pa pb) (BoundedFamily.BoolProduct.upperCorner pa pb) x →
      Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner pa pb) (BoundedFamily.BoolProduct.upperCorner pa pb) y →
        BoundedFamily.BoolProduct.coordEqAnswer pa pb x = BoundedFamily.BoolProduct.coordEqAnswer pa pb y := by
  intro h
  have := h (false, false) (true, false) (between_all pa pb _) (between_all pa pb _)
  simp [BoundedFamily.BoolProduct.coordEqAnswer] at this

/-- **The endpoint test fails for the Boolean zero-flow answer.** In every polarity it agrees at the bounds
but is not constant on the settings between them, so the equivalence of
`Cascade.BoundedFamily.constantOn_iff_endpoints_of_monotoneOn` does not hold for it. -/
theorem zeroFlow_endpoint_test_fails (pa pb : Bool) :
    ¬ ((∀ x y : Pol pa pb, Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner pa pb) (BoundedFamily.BoolProduct.upperCorner pa pb) x →
      Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner pa pb) (BoundedFamily.BoolProduct.upperCorner pa pb) y →
        BoundedFamily.BoolProduct.coordEqAnswer pa pb x = BoundedFamily.BoolProduct.coordEqAnswer pa pb y) ↔
      BoundedFamily.BoolProduct.coordEqAnswer pa pb (BoundedFamily.BoolProduct.lowerCorner pa pb) = BoundedFamily.BoolProduct.coordEqAnswer pa pb (BoundedFamily.BoolProduct.upperCorner pa pb)) :=
  fun h => zeroFlow_not_constant pa pb (h.mpr (BoundedFamily.BoolProduct.coordEq_endpoints_agree pa pb))

/-- **The Boolean zero-flow answer is not monotone in any of the four product orders.** (The
same answer is stated with an instance argument and `Set.Icc` membership as
`Cascade.BoundedFamily.BoolProduct.coordEq_not_monotone`.) For no
antisymmetric order `rel` on `Bool` is the answer monotone between the bounds, so the hypothesis of
`Cascade.BoundedFamily.constantOn_iff_endpoints_of_monotoneOn` fails for it in each of the four
polarities. -/
theorem zeroFlow_not_monotone (pa pb : Bool) (rel : Bool → Bool → Prop)
    (hanti : ∀ a b, rel a b → rel b a → a = b) :
    ¬ ∀ x y : Pol pa pb, BoundedFamily.BoolProduct.lowerCorner pa pb ≤ x → x ≤ y → y ≤ BoundedFamily.BoolProduct.upperCorner pa pb →
      rel (BoundedFamily.BoolProduct.coordEqAnswer pa pb x) (BoundedFamily.BoolProduct.coordEqAnswer pa pb y) := by
  intro hmono
  have : Std.Antisymm rel := ⟨hanti⟩
  have key := Cascade.BoundedFamily.constantOn_iff_endpoints_of_monotoneOn (r := rel)
    (BoundedFamily.BoolProduct.coordEqAnswer pa pb) (lo := BoundedFamily.BoolProduct.lowerCorner pa pb) (hi := BoundedFamily.BoolProduct.upperCorner pa pb)
    (lowerCorner_le pa pb (BoundedFamily.BoolProduct.upperCorner pa pb)).1
    (fun x hx y hy hxy => hmono x y hx.1 hxy hy.2)
  apply zeroFlow_endpoint_test_fails pa pb
  refine Iff.trans ⟨fun hc => ?_, fun hs x y hx hy => hs ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩⟩ key
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hc x y hx hy

/-- The load flow is zero exactly when the two source settings are equal. -/
theorem flowZero_iff_eq (s : Bool × Bool) : FlowZero s ↔ s.1 = s.2 := by
  rw [flowZero_iff]
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> simp [loadDrop, strengthA, strengthB]

/-! ### The signed answer is monotone in one polarity -/

/-- **The signed load drop is monotone in the order with the first source `false ≤ true` and the
second reversed.** In `Pol true false` raising the first source or lowering the second raises
`loadDrop`, for the integer order. (The sign of the load flow is the sign of `loadDrop`.) -/
theorem signed_monotone :
    ∀ x y : Pol true false, BoundedFamily.BoolProduct.lowerCorner true false ≤ x → x ≤ y → y ≤ BoundedFamily.BoolProduct.upperCorner true false →
      loadDrop x ≤ loadDrop y := by
  rintro ⟨a, b⟩ ⟨c, d⟩ _ ⟨h1, h2⟩ _
  revert h1 h2
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The signed answer differs at the bounds of `Pol true false`. -/
theorem signed_endpoints_differ :
    loadDrop (BoundedFamily.BoolProduct.lowerCorner true false) ≠ loadDrop (BoundedFamily.BoolProduct.upperCorner true false) := by decide

/-- **The endpoint test applies to the signed answer.** By `signed_monotone` and
`Cascade.BoundedFamily.constantOn_iff_endpoints_of_monotoneOn`, the signed answer is constant on
the settings between the bounds exactly when it agrees at the bounds; it does not, so it is not
constant. (This is the counterpart of the failure for the Boolean zero-flow answer: whether the
endpoint test applies depends on the answer asked and the order chosen.) -/
theorem signed_endpoint_test :
    (∀ x y : Pol true false,
      Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner true false) (BoundedFamily.BoolProduct.upperCorner true false) x →
      Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner true false) (BoundedFamily.BoolProduct.upperCorner true false) y →
        loadDrop x = loadDrop y) ↔
      loadDrop (BoundedFamily.BoolProduct.lowerCorner true false) = loadDrop (BoundedFamily.BoolProduct.upperCorner true false) := by
  have : Std.Antisymm (fun a b : Int => a ≤ b) := ⟨fun _ _ h1 h2 => Int.le_antisymm h1 h2⟩
  have key := Cascade.BoundedFamily.constantOn_iff_endpoints_of_monotoneOn
    (r := fun a b : Int => a ≤ b) (fun s : Pol true false => loadDrop s)
    (lowerCorner_le true false (BoundedFamily.BoolProduct.upperCorner true false)).1
    (fun x hx y hy hxy => signed_monotone x y hx.1 hxy hy.2)
  refine Iff.trans ⟨fun hc => ?_, fun hs x y hx hy => hs ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩⟩ key
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hc x y hx hy

/-- The signed answer is not constant between the bounds of `Pol true false`. -/
theorem signed_not_constant :
    ¬ ∀ x y : Pol true false,
      Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner true false) (BoundedFamily.BoolProduct.upperCorner true false) x →
      Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner true false) (BoundedFamily.BoolProduct.upperCorner true false) y →
        loadDrop x = loadDrop y :=
  fun h => signed_endpoints_differ (signed_endpoint_test.mp h)

/-! ### The predicate "some source is on" -/

/-- The predicate "some source is on" (at least one of the two source settings is `true`). It is a
statement about the settings only: it does not say whether any path of the loop conducts, and the
loop is closed (has a flow solution) in every assignment of settings, including when no source is on
(`loopAtSettings_exists`, `sourceOn_false_loop_closed`). -/
def SourceOn (s : Bool × Bool) : Prop := s.1 = true ∨ s.2 = true

/-- `SourceOn` is monotone in the componentwise order `false ≤ true` (polarity `true true`). -/
theorem sourceOn_monotone : ∀ x y : Pol true true, BoundedFamily.BoolProduct.lowerCorner true true ≤ x → x ≤ y →
    y ≤ BoundedFamily.BoolProduct.upperCorner true true → (SourceOn x → SourceOn y) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ _ hxy _ h
  obtain ⟨h1, h2⟩ := hxy
  simp only [coordLe, ite_true] at h1 h2
  unfold SourceOn at h ⊢
  rcases h with h | h
  · exact Or.inl (h1 h)
  · exact Or.inr (h2 h)

/-- **`SourceOn` is not monotone in another polarity.** In `Pol true false` the settings
`(false, true)` lie below `(false, false)` and satisfy `SourceOn`, which `(false, false)` does
not. Monotonicity of `SourceOn` is specific to the order. -/
theorem sourceOn_not_monotone_other_polarity :
    ¬ ∀ x y : Pol true false, BoundedFamily.BoolProduct.lowerCorner true false ≤ x → x ≤ y → y ≤ BoundedFamily.BoolProduct.upperCorner true false →
      (SourceOn x → SourceOn y) := by
  intro h
  let x : Pol true false := (false, true)
  let y : Pol true false := (false, false)
  have hx : BoundedFamily.BoolProduct.lowerCorner true false ≤ x := (lowerCorner_le _ _ _).1
  have hxy : x ≤ y := ⟨fun h => h, fun h => by simp [y] at h⟩
  have hy : y ≤ BoundedFamily.BoolProduct.upperCorner true false := (lowerCorner_le _ _ _).2
  have := h x y hx hxy hy (Or.inr rfl)
  simp [SourceOn, y] at this

/-- The endpoint test applies to `SourceOn` in the order `true true`: it is constant on the
settings between the bounds exactly when it agrees at the bounds. (This is the baseline theorem
applied to a monotone predicate; it carries no information about paths of the loop.) -/
theorem sourceOn_endpoint_test :
    (∀ x y : Pol true true,
      Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner true true) (BoundedFamily.BoolProduct.upperCorner true true) x →
      Cascade.BoundedFamily.BetweenGeneral (BoundedFamily.BoolProduct.lowerCorner true true) (BoundedFamily.BoolProduct.upperCorner true true) y →
        SourceOn x = SourceOn y) ↔
      SourceOn (BoundedFamily.BoolProduct.lowerCorner true true) = SourceOn (BoundedFamily.BoolProduct.upperCorner true true) := by
  have : Std.Antisymm (fun a b : Prop => a → b) := ⟨fun _ _ h1 h2 => propext ⟨h1, h2⟩⟩
  have key := Cascade.BoundedFamily.constantOn_iff_endpoints_of_monotoneOn
    (r := fun a b : Prop => a → b) (fun s : Pol true true => SourceOn s)
    (lowerCorner_le true true (BoundedFamily.BoolProduct.upperCorner true true)).1
    (fun x hx y hy hxy => sourceOn_monotone x y hx.1 hxy hy.2)
  refine Iff.trans ⟨fun hc => ?_, fun hs x y hx hy => hs ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩⟩ key
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact hc x y hx hy

/-- A nonzero load flow needs some source on. -/
theorem sourceOn_of_flow (s : Bool × Bool) (h : ¬ FlowZero s) : SourceOn s := by
  rw [flow_nonzero_iff_exactly_one] at h
  obtain ⟨a, b⟩ := s
  cases a <;> cases b <;> simp_all [SourceOn]

/-- **`SourceOn` is necessary but not sufficient for flow.** With both sources on, `SourceOn`
holds and the load flow is zero. -/
theorem sourceOn_not_sufficient : SourceOn (true, true) ∧ FlowZero (true, true) :=
  ⟨Or.inl rfl, (flowZero_iff _).mpr (by decide)⟩

/-- **`SourceOn` is not whether the loop is closed.** With no source on, `SourceOn` fails while
the loop still has a flow solution (a dead source is a short). -/
theorem sourceOn_false_loop_closed : ¬ SourceOn (false, false) ∧ ∃ i, loopAtSettings (false, false) i :=
  ⟨by simp [SourceOn], loopAtSettings_exists _⟩

end Switching

/-! ## Junction balance as a Cascade balance package -/

namespace Junction

open Cascade.Ab

/- The integers are an additive commutative group through mathlib's instance, so `Cascade.Balance`
applies to integer flows with no further declaration. -/

/-- A junction with branches `ι`: flows are counted **positive into the junction**, so flow
balance says the branch flows sum to `0`. The branches in `obs` have observed flows `o`, and the
branch `u` is the one unresolved branch. -/
def junction {ι : Type v} (obs : List ι) (o : ι → Int) (u : ι) : Cascade.Balance.Tally ι Int :=
  ⟨obs, [u], o, 0⟩

/-- **Direct application of `Cascade.Balance.singleton_complete_identified`.** At a junction whose
branch list is complete (the completeness premise: no unmodelled branch; `obs` is a list, and
a branch listed twice is counted twice, as in the list sum) with all branches but
`u` observed, the flow into the junction from branch `u` is determined, and it is the negative of
the observed sum. A pair satisfying the premise exists. -/
theorem junction_flow_identified {ι : Type v} [DecidableEq ι] (obs : List ι) (o : ι → Int)
    (u : ι) (hu : u ∉ obs) :
    Cascade.Balance.Consistent (Cascade.Balance.AdmissibleC (junction obs o u)) ∧
      Cascade.Balance.Criteria.Determined (Cascade.Balance.AdmissibleC (junction obs o u))
        (fun y _ => y u) (-(obs.map o).sum) := by
  have h := Cascade.Balance.singleton_complete_identified (junction obs o u) u rfl hu
  refine ⟨h.1, ?_⟩
  have hres : Cascade.Balance.residual (junction obs o u) = -(obs.map o).sum := by
    simp [Cascade.Balance.residual, junction]
  rw [← hres]; exact h.2

/-- **Without completeness the remaining flow is not determined.** If `u` is not observed, an
unmodelled branch (the unaccounted term `e`) may carry flow, and the flow of `u` takes more than
one value over the admissible pairs. (The unmodelled branch is the single unaccounted term `e` of
`Cascade.Balance.Admissible`, not a branch of the list.) This applies `Cascade.Balance.Criteria.admissible_bump` and
`Cascade.Balance.admissible_always_consistent`. -/
theorem junction_flow_not_determined_without_completeness {ι : Type v} [DecidableEq ι]
    (obs : List ι) (o : ι → Int) (u : ι) (hu : u ∉ obs) :
    ¬ (Function.uncurry (fun y _ => y u) ''
        {p | Cascade.Balance.Admissible (junction obs o u) p.1 p.2}).Subsingleton := by
  intro hag
  obtain ⟨y, e, hy⟩ := Cascade.Balance.Criteria.consistent_admissible (junction obs o u)
  have hb := Cascade.Balance.Criteria.admissible_bump (junction obs o u) hy hu (1 : Int)
  have h3 : y u = (y + Pi.single u (1 : Int) : ι → Int) u := hag ⟨(y, e), hy, rfl⟩ ⟨(_, _), hb, rfl⟩
  simp at h3

/-- A junction of three branches; the first two have observed flows `a` and `b`, and the third
is unresolved. -/
def junction3 (a b : Int) : Cascade.Balance.Tally (Fin 3) Int :=
  junction [0, 1] (fun i => if i = 0 then a else b) 2

/-- The third flow into a three-branch junction with complete branch list is `-(a + b)`. -/
theorem junction3_flow (a b : Int) :
    Cascade.Balance.Criteria.Determined (Cascade.Balance.AdmissibleC (junction3 a b))
      (fun y _ => y 2) (-(a + b)) := by
  have h := (junction_flow_identified [0, 1] (fun i : Fin 3 => if i = 0 then a else b) 2
    (by decide)).2
  rw [show (([0, 1] : List (Fin 3)).map (fun i : Fin 3 => if i = 0 then a else b)).sum = a + b
    by simp] at h
  exact h

/-- **A concrete incomplete junction.** With branch flows `3` and `-5` observed and the third
branch unresolved, an unmodelled branch lets the third flow be `2` or `3`. -/
theorem junction3_incomplete_example :
    ¬ (Function.uncurry (fun y _ => y 2) ''
        {p | Cascade.Balance.Admissible (junction3 3 (-5)) p.1 p.2}).Subsingleton :=
  junction_flow_not_determined_without_completeness _ _ _ (by decide)

/-- **Reversing the orientation convention of one recorded flow without re-expressing its number
changes the determined value.** At a complete three-branch junction, the determined third flow is
`-(a + b)` for the records `a, b` and `-(-a + b)` when the first record is read with the opposite
orientation (so `-a` is the number entered). Each is a determined value (`junction3_flow`), and
when `a ≠ 0` the value `-(a + b)` is *not* determined at the reversed record. This is arithmetic
on the junction's determined value; it does not apply
`Cascade.SignConvention.toggleConventionFlag_changes_netMeaning`, which concerns transfer records. -/
theorem junction3_reversed_record_changes_value (a b : Int) :
    Cascade.Balance.Criteria.Determined (Cascade.Balance.AdmissibleC (junction3 a b))
      (fun y _ => y 2) (-(a + b)) ∧
    Cascade.Balance.Criteria.Determined (Cascade.Balance.AdmissibleC (junction3 (-a) b))
      (fun y _ => y 2) (-(-a + b)) ∧
    (a ≠ 0 → ¬ Cascade.Balance.Criteria.Determined
      (Cascade.Balance.AdmissibleC (junction3 (-a) b)) (fun y _ => y 2) (-(a + b))) := by
  refine ⟨junction3_flow a b, junction3_flow (-a) b, fun ha hd => ?_⟩
  obtain ⟨y, e, hy⟩ := (junction_flow_identified [0, 1]
    (fun i : Fin 3 => if i = 0 then -a else b) 2 (by decide)).1
  have h1 := hd y e hy
  have h2 := (junction3_flow (-a) b) y e hy
  simp only at h1 h2
  omega

/-- A concrete case: with records `3` and `-5` the third flow is determined to be `2`; with the
first record entered reversed (`-3` and `-5`) it is determined to be `8`. -/
theorem junction3_reversed_example :
    Cascade.Balance.Criteria.Determined (Cascade.Balance.AdmissibleC (junction3 3 (-5)))
      (fun y _ => y 2) 2 ∧
    Cascade.Balance.Criteria.Determined (Cascade.Balance.AdmissibleC (junction3 (-3) (-5)))
      (fun y _ => y 2) 8 := by
  have h1 := junction3_flow 3 (-5)
  have h2 := junction3_flow (-3) (-5)
  rw [show -(3 + -5 : Int) = 2 by omega] at h1
  rw [show -(-3 + -5 : Int) = 8 by omega] at h2
  exact ⟨h1, h2⟩

end Junction

end Cascade.PortLaws


/-!
# Source assemblies: switched resistive branches on sources with internal resistance

This section composes the port laws above into one reusable account of a steady, lumped,
direct-current assembly: sources, each an emf in series with an internal resistance, and
branches, each an ideal switch in series with a linear resistor, every branch attached to exactly
one source. Two- and three-branch arrangements, with one shared source, separate sources or mixed
attachments, are instances of the same definitions, and the joint-setting, balance and coupling
arguments are proved once, for a branch list of any length.

## Quantities, references and signs

* For a source `g`: the emf `E g` (the terminal potential difference at zero current), the
  terminal potential difference `vt g` and the total current `it g` out of its positive terminal.
  The emf, the terminal potential difference under load and a branch's resistor drop are distinct
  quantities; a nominal label or a voltmeter reading is none of them until its meaning is supplied.
* For a branch `k`: its switch setting `x.switchSettings k` (the field of the assignment), switch drop `w k`, resistor drop `v k` and current
  `i k`, in the load direction (from the source's positive terminal through the branch).
* One declared integer convention: a voltage number `v` denotes `v / D` volt, a resistance
  number `k` denotes `k / U` ohm and a current number `i` denotes `U * i / D` ampere, so that
  `v = k * i` is Ohm's law in numbers. `scaleV`, `scaleR`, `grain_independent` and
  `exists_group_iff` state how the grains `D` and `U` enter.

## Component relations and the assembled relation

* Source (Thevenin form): `Cascade.Arithmetic.AffineRelation E r v i`, that is `E - v = r * i`: the
  internal resistor `LinearResistanceLaw r` carries `i` with drop `E - v`, and `E` is the emf (the
  terminal potential difference at zero current); it is the
  series loop of an emf, the internal resistor and the external port (`Cascade.PortLaws.SourceAssembly.affineRelation_iff_seriesLoop`).
* Branch: `BranchLoop`, a `PortLaws.SeriesLoop` of the driving terminal potential difference, the
  switch (`Cascade.Arithmetic.ZeroFirst` or `Cascade.Arithmetic.ZeroSecond`) and the resistor (`LinearResistanceLaw R`), with one branch current.
* Balance at a positive terminal: `Balanced`, the admissible pairs of the complete junction package
  `PortLaws.Junction.junction` (`Balance.AdmissibleC`, completeness premise `e = 0`), with the
  recording direction converted to the package's into-junction sign (`intoNode`). Every attached
  branch is listed, once; list multiplicity is counted (`balanced_duplicate`) and an unconverted
  record gives the wrong current (`balanced_unconverted`).
* `GroupLaw A g x`: the source law of `g`, every attached branch loop driven by `vt g`, and balance
  at `g`. `Joint A x`: every group law holds of the same situation `x`. An allowed-set `Al` is a
  predicate on joint switch settings only; `Fam A Al` adds it.

## Results

* Formation (`WellFormed`): every branch listed once, positive branch resistances, nonnegative
  internal resistances; attachment is a function.
* Within a group: comparison of terminal values under more closed branches
  (`vt_le_of_closed_subset`, `vt_lt_of_more_closed`), positivity, uniqueness (`group_unique`); for
  the assembly, uniqueness of the joint situation given the settings (`joint_unique`).
* Composition: groups share no quantity, so separately chosen group witnesses glue
  (`joint_glue`), and a joint situation exists exactly when each group has one with the given
  settings (`exists_joint_iff_groups`, `exists_fam_iff`). Each group is the relational composite of
  its source and its loads through one middle witness, the port pair (`comp_iff_groupLaw`). A
  witness chosen for one branch alone is not part of the joint witness when another branch shares
  the source (`shared_marginal_not_joint`).
* Coupling: enabling a branch never raises, and with `r > 0` strictly lowers, the voltage of every
  branch already enabled on its source (`enable_never_raises`, `enable_strictly_lowers`), and leaves
  every other source's group unchanged (`other_source_unaffected`).
* Solution and representability: `N * vt = E * P` and `N * i k = E * cof k`
  (`solution_formula`), with `P` the product of the closed resistances and `N = P + r * Σ cof`;
  an integer situation exists exactly under the divisibility conditions of `exists_group_iff`.
* Three relations with different standing. `Joint` asserts the linear source law at every
  current: it is the unconditional (extrapolating) linear model, and its values outside a rating
  are extrapolations. `Licensed A x := Joint A x ∧ InRegime A x` is the licensed family: the source
  law holds and every source current is within `0 ≤ I ≤ Imax` (equivalently `JointC ∧ InRegime`,
  `licensed_iff_jointC`). `JointC` asserts the law only for in-regime currents and nothing else.
  When every joint situation of the allowed settings is in regime, licensed and unconditional
  families coincide (`licensed_state_eq`, `lfam_eq_fam`), so statuses transfer without new
  argument; if the unconditional solution exceeds a rating, the licensed family at that setting is
  empty (`no_in_regime_solution`, `licensed_empty_of_over`). `JointC` alone, with no complementary
  law outside the regime, leaves terminal values undetermined even at in-regime settings
  (`TwoBranchOverRating.conditional_vt_open_alone`).
* Necessary condition: adequacy `vmin k ≤ v k` of every enabled branch of a source forces
  `Σ cof k * vmin k ≤ P * I`, i.e. `I ≥ Σ vmin_k / R_k`, from loads and balance alone
  (`adequacy_requires_current`, `no_adequate_in_regime`).
* Allowed-sets: the conduction relation of a setting is admitted in a constrained family
  `Set.Icc lo hi ∩ {R | A R}` exactly when the setting is allowed (`admitted_condRel_iff`). This is an injectivity
  statement for `s ↦ condRel s`: the interval bounds carry no information, the relation is the
  same for every grouping, the library example `BoundedFamily.Interlock` is not used, and no
  actuation, persistence or history law follows.
* Statuses over families of situations reduce to finite checks over settings
  (`fam_verdicts`, `verdicts_of_classify`).

## What is not covered

Transients, switching events and any history; nonlinear, regulated, current-limited or protected
sources; resistance of wires, contacts or switches; shared return impedance between distinct
sources; measurement loading; real-valued (irrational) data. `Joint` does assert the linear
source law at every current; results stated over `Joint` alone are facts of that unconditional
model, and outside a rating they are extrapolations, not licensed answers. Licensed answers are
those stated over `Licensed` (or transferred to it). What a physical source does above its rating
(trip, collapse, damage, or another steady state) is not represented by any definition here. The
results say what the stated laws force; they do not say that a physical device obeys them.
-/

namespace Cascade.PortLaws.SourceAssembly

open Cascade.PortLaws
open Cascade.Arithmetic (FixedFirst ZeroFirst ZeroSecond ZeroSwitch)

/-! ## List arithmetic used below -/

/-- Sum of a list of integers given by a function. -/
def lsumI {ι : Type} (l : List ι) (f : ι → Int) : Int := (l.map f).sum

theorem lsumI_nil {ι : Type} (f : ι → Int) : lsumI [] f = 0 := rfl

theorem lsumI_cons {ι : Type} (k : ι) (l : List ι) (f : ι → Int) :
    lsumI (k :: l) f = f k + lsumI l f := by
  simp [lsumI, List.sum_cons]

theorem lsumI_neg {ι : Type} (f : ι → Int) : ∀ l : List ι, lsumI l (fun k => -f k) = -lsumI l f
  | [] => rfl
  | k :: l => by rw [lsumI_cons, lsumI_cons, lsumI_neg f l]; omega

theorem lsumI_congr {ι : Type} (f g : ι → Int) :
    ∀ l : List ι, (∀ k ∈ l, f k = g k) → lsumI l f = lsumI l g
  | [], _ => rfl
  | k :: l, h => by
      rw [lsumI_cons, lsumI_cons, h k (by simp), lsumI_congr f g l (fun j hj => h j (by simp [hj]))]

theorem lsumI_le {ι : Type} (f g : ι → Int) :
    ∀ l : List ι, (∀ k ∈ l, f k ≤ g k) → lsumI l f ≤ lsumI l g
  | [], _ => Int.le_refl 0
  | k :: l, h => by
      rw [lsumI_cons, lsumI_cons]
      have h1 := h k (by simp)
      have h2 := lsumI_le f g l (fun j hj => h j (by simp [hj]))
      omega

theorem lsumI_lt {ι : Type} (f g : ι → Int) :
    ∀ l : List ι, (∀ k ∈ l, f k ≤ g k) → ∀ j ∈ l, f j < g j → lsumI l f < lsumI l g
  | [], _, j, hj, _ => by simp at hj
  | k :: l, h, j, hj, hlt => by
      rw [lsumI_cons, lsumI_cons]
      have h1 := h k (by simp)
      have h2 := lsumI_le f g l (fun i hi => h i (by simp [hi]))
      rcases List.mem_cons.mp hj with rfl | hj'
      · omega
      · have := lsumI_lt f g l (fun i hi => h i (by simp [hi])) j hj' hlt
        omega

theorem lsumI_zero {ι : Type} : ∀ l : List ι, lsumI l (fun _ => (0 : Int)) = 0
  | [] => rfl
  | k :: l => by rw [lsumI_cons, lsumI_zero l]; rfl

theorem lsumI_nonneg {ι : Type} (f : ι → Int) (l : List ι) (h : ∀ k ∈ l, 0 ≤ f k) :
    0 ≤ lsumI l f := by
  have := lsumI_le (fun _ => 0) f l h
  rw [lsumI_zero] at this
  exact this

theorem lsumI_mul_left {ι : Type} (c : Int) (f : ι → Int) :
    ∀ l : List ι, lsumI l (fun k => c * f k) = c * lsumI l f
  | [] => by simp [lsumI]
  | k :: l => by rw [lsumI_cons, lsumI_cons, lsumI_mul_left c f l, Int.mul_add]

/-- A sum over a list equals the sum over the members selected by `p` when the summand vanishes
off `p`. -/
theorem lsumI_filter {ι : Type} (p : ι → Bool) (f : ι → Int) :
    ∀ l : List ι, (∀ k ∈ l, p k = false → f k = 0) → lsumI l f = lsumI (l.filter p) f
  | [], _ => rfl
  | k :: l, h => by
      have ih := lsumI_filter p f l (fun j hj => h j (by simp [hj]))
      rw [List.filter_cons]
      cases hp : p k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [lsumI_cons, ih, h k (by simp) hp]; omega
      · simp only [↓reduceIte]
        rw [lsumI_cons, lsumI_cons, ih]

/-- Product of the integers `R k` over a list. -/
def prodR {ι : Type} (R : ι → Int) : List ι → Int
  | [] => 1
  | k :: l => R k * prodR R l

/-- The product of `R` over the list with the first occurrence of `j` left out (the cofactor of
`j`). -/
def cof {ι : Type} [DecidableEq ι] (R : ι → Int) : List ι → ι → Int
  | [], _ => 1
  | k :: l, j => if k = j then prodR R l else R k * cof R l j

theorem prodR_pos {ι : Type} (R : ι → Int) :
    ∀ l : List ι, (∀ k ∈ l, 0 < R k) → 0 < prodR R l
  | [], _ => show (0 : Int) < 1 by decide
  | k :: l, h => Int.mul_pos (h k (by simp)) (prodR_pos R l (fun j hj => h j (by simp [hj])))

theorem cof_pos {ι : Type} [DecidableEq ι] (R : ι → Int) (j : ι) :
    ∀ l : List ι, (∀ k ∈ l, 0 < R k) → 0 < cof R l j
  | [], _ => show (0 : Int) < 1 by decide
  | k :: l, h => by
      unfold cof
      split
      · exact prodR_pos R l (fun i hi => h i (by simp [hi]))
      · exact Int.mul_pos (h k (by simp)) (cof_pos R j l (fun i hi => h i (by simp [hi])))

/-- **Cofactor identity.** For a member `j`, `R j * cof R l j = prodR R l`. -/
theorem mul_cof {ι : Type} [DecidableEq ι] (R : ι → Int) (j : ι) :
    ∀ l : List ι, j ∈ l → R j * cof R l j = prodR R l
  | [], hj => by simp at hj
  | k :: l, hj => by
      show R j * cof R (k :: l) j = R k * prodR R l
      simp only [cof]
      by_cases hkj : k = j
      · subst hkj; rw [ite_eq_left rfl]
      · rw [ite_eq_right hkj]
        have hj' : j ∈ l := by
          rcases List.mem_cons.mp hj with h | h
          · exact absurd h.symm hkj
          · exact h
        rw [Int.mul_left_comm, mul_cof R j l hj']

/-! ## Component laws -/

/-- The source law is the series loop of the emf `(FixedFirst (-E), -E)`, the internal resistor and the
external port element with drop `v`: one common current `i` in that loop. -/
theorem affineRelation_iff_seriesLoop (E r v i : Int) (ext : ℤ → ℤ → Prop) :
    SeriesLoop i [(FixedFirst (-E), -E), (LinearResistanceLaw r, E - v), (ext, v)] ↔ Arithmetic.AffineRelation E r v i ∧ ext v i := by
  simp only [SeriesLoop, Holds, dropSum, Arithmetic.AffineRelation]
  constructor
  · rintro ⟨⟨-, h1, h2, -⟩, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨rfl, h1, h2, trivial⟩, by omega⟩

/-- **Branch loop.** An ideal switch in setting `s` is `Cascade.Arithmetic.ZeroSwitch s`: closed
(`true`) is `Cascade.Arithmetic.ZeroFirst` (zero drop, any current), open (`false`) is
`Cascade.Arithmetic.ZeroSecond` (zero current, any drop); a conduction setting, not an actuation
law. A branch (ideal switch in setting `s` with drop `w`, in series with a linear
resistor `LinearResistanceLaw R` with drop `v`) connected across source terminals at potential difference `vt`: a
series loop with the driving element `(FixedFirst (-vt), -vt)` and one branch current `i`. -/
def BranchLoop (s : Bool) (R vt w v i : Int) : Prop :=
  SeriesLoop i [(FixedFirst (-vt), -vt), (ZeroSwitch s, w), (LinearResistanceLaw R, v)]

theorem branchLoop_iff (s : Bool) (R vt w v i : Int) :
    BranchLoop s R vt w v i ↔ (if s then w = 0 else i = 0) ∧ v = R * i ∧ w + v = vt := by
  cases s <;>
  simp [BranchLoop, SeriesLoop, Holds, dropSum, FixedFirst, FixedFirst, ZeroSwitch, ZeroFirst, ZeroFirst, ZeroSecond, ZeroSecond, LinearResistanceLaw] <;> omega

/-- An enabled branch with `R > 0` across a positive terminal potential difference conducts, with
positive resistor drop: `PortLaws.linearResistanceLaw_series_division` applied to the branch loop. -/
theorem enabled_branch_conducts {R vt v i : Int} (hR : 0 < R) (hv : 0 < vt)
    (h : BranchLoop true R vt 0 v i) : 0 < i ∧ 0 < v := by
  obtain ⟨-, hh, hs⟩ := (loop_with_source (V := vt) (w := -vt) (i := i)
    (rest := [(ZeroSwitch true, 0), (LinearResistanceLaw R, v)])).mp h
  have hh2 : Holds i [(LinearResistanceLaw R, v)] := by
    simp only [Holds] at hh ⊢; exact ⟨hh.2.1, trivial⟩
  have hs2 : dropSum [(LinearResistanceLaw R, v)] = vt := by simp only [dropSum] at hs ⊢; omega
  have := linearResistanceLaw_series_division hv hh2 hs2 (by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; exact ⟨R, hR, rfl⟩)
  exact ⟨this.1, this.2 (LinearResistanceLaw R, v) (by simp)⟩

/-- An open branch carries no current and its switch takes the whole terminal potential
difference: `Cascade.PortLaws.zeroSecond_takes_drop` applied to the branch loop. -/
theorem open_branch_takes_drop {R vt w v i : Int} (hR : 0 < R)
    (h : BranchLoop false R vt w v i) : i = 0 ∧ w = vt := by
  obtain ⟨-, hh, hs⟩ := (loop_with_source (V := vt) (w := -vt) (i := i)
    (rest := [(ZeroSwitch false, w), (LinearResistanceLaw R, v)])).mp h
  exact zeroSecond_takes_drop (L := []) (R := [(LinearResistanceLaw R, v)]) (by simpa [ZeroSwitch] using hh)
    (by simpa [ZeroSwitch] using hs) (by
      intro e he; simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact ZeroFlowZeroDrop.of_within (linearResistanceLaw_within_resistive hR) resistive_zeroFlowZeroDrop)

/-! ## Junction balance at a source terminal -/

/-- Into-junction flows at the positive terminal of a source: the source lead (`none`) brings the
source current `I`; each branch `some k` takes away its branch current `i k`, so it enters the
package negated. This is the declared conversion from the recording direction (out of the
positive terminal, through the branch) to the package's into-junction convention. -/
def intoNode {ι : Type} (I : Int) (i : ι → Int) : Option ι → Int
  | none => I
  | some k => -(i k)

/-- **Balance at a terminal** as a complete junction package (`PortLaws.Junction.junction`,
completeness premise `e = 0` of `Balance.AdmissibleC`): the listed branches `ms` are every branch
attached at the terminal, counted with their list multiplicity, and the source lead is the
remaining contributor. -/
def Balanced {ι : Type} (ms : List ι) (I : Int) (i : ι → Int) : Prop :=
  Cascade.Balance.AdmissibleC (Junction.junction (ms.map some) (intoNode I i) none)
    (intoNode I i) 0

/-- **Balance identifies the source current as the list sum of branch currents**, by
`PortLaws.Junction.junction_flow_identified` (hence `Balance.singleton_complete_identified`), for
a branch list of any length. -/
theorem balanced_iff {ι : Type} [DecidableEq ι] (ms : List ι) (I : Int) (i : ι → Int) :
    Balanced ms I i ↔ I = lsumI ms i := by
  have hu : (none : Option ι) ∉ ms.map some := by simp
  constructor
  · intro hk
    have h := (Junction.junction_flow_identified (ms.map some) (intoNode I i) none hu).2 _ _ hk
    have e1 : ((ms.map some).map (intoNode I i)) = ms.map (fun k => -(i k)) := by
      rw [List.map_map]; rfl
    simp only at h
    rw [e1] at h
    have e2 := lsumI_neg i ms
    simp only [lsumI] at e2
    show I = lsumI ms i
    have : intoNode I i none = I := rfl
    rw [this, e2] at h
    simp only [lsumI]; omega
  · intro h
    refine ⟨⟨fun _ _ => rfl, ?_⟩, rfl⟩
    show (((ms.map some).map (intoNode I i)).sum + ([none].map (intoNode I i)).sum) + 0 = 0
    have e1 : ((ms.map some).map (intoNode I i)) = ms.map (fun k => -(i k)) := by
      rw [List.map_map]; rfl
    rw [e1]
    have e2 := lsumI_neg i ms
    simp only [lsumI] at e2 h
    rw [e2]
    show -(List.map i ms).sum + (I + 0) + 0 = 0
    omega

/-- **The recording direction must be converted.** Entering the branch currents into the package
with their recording sign (out of the terminal) instead of the into-junction sign makes the same
complete package identify the source current as the *negative* of the branch-current sum. -/
theorem balanced_unconverted {ι : Type} [DecidableEq ι] (ms : List ι) (I : Int) (i : ι → Int) :
    Cascade.Balance.AdmissibleC (Junction.junction (ms.map some) (Option.elim · I i) none)
      (Option.elim · I i) 0 ↔ I = -lsumI ms i := by
  have h := balanced_iff ms I (fun k => -i k)
  have e : (intoNode I (fun k => -i k)) = (Option.elim · I i) := by
    funext o; cases o <;> simp [intoNode]
  unfold Balanced at h
  rw [e, lsumI_neg] at h
  exact h

/-- **List multiplicity is counted.** Listing one branch twice makes balance require twice its
current: the package does not deduplicate, so the formation condition that each branch is listed
once is what makes the balance physically correct. -/
theorem balanced_duplicate {ι : Type} [DecidableEq ι] (k : ι) (I : Int) (i : ι → Int) :
    Balanced [k, k] I i ↔ I = 2 * i k := by
  rw [balanced_iff, lsumI_cons, lsumI_cons, lsumI_nil]; omega

/-! ## Assemblies, formation conditions and the common situation -/

/-- An assembly of switched resistive branches on sources (all quantities as integers in one
declared convention). `branches` lists the branches, `src k` is the one source branch `k` is
attached to, `E g`, `r g` and `Imax g` are the emf, internal resistance and current rating of
source `g`, and `R k` is the resistance of branch `k`. -/
structure Assembly (ι σ : Type) where
  branches : List ι
  src : ι → σ
  E : σ → Int
  r : σ → Int
  R : ι → Int
  Imax : σ → Int

/-- **Formation conditions.** Every branch is listed, and listed once; branch resistances are
positive and internal resistances nonnegative. Attachment to exactly one source is built into
`src` being a function. `complete` makes the index type exactly the set of branches. Each result
below states its own hypotheses. Those that take `WellFormed A` use `nodup` only to rebuild
`WellFormed` after rescaling (`wellFormed_scaleV`, `wellFormed_scaleR`). Results that take no
`WellFormed` hypothesis (for example `loads_iff`, `vt_nonneg`, `group_unique`, `joint_glue`,
`nodup_guards_balance`) are stated for an arbitrary branch list, including one with repetitions; a
repeated branch is counted twice in its source's balance (`nodup_guards_balance`), and `nodup` is
the physical guard against that double counting. -/
structure WellFormed {ι σ : Type} (A : Assembly ι σ) : Prop where
  nodup : A.branches.Nodup
  complete : ∀ k, k ∈ A.branches
  R_pos : ∀ k, 0 < A.R k
  r_nonneg : ∀ g, 0 ≤ A.r g

variable {ι σ : Type} [DecidableEq ι] [DecidableEq σ]

/-- The branches attached to source `g`, in listed order. -/
def members (A : Assembly ι σ) (g : σ) : List ι := A.branches.filter (fun k => decide (A.src k = g))

omit [DecidableEq ι] in
theorem mem_members {A : Assembly ι σ} {g : σ} {k : ι} :
    k ∈ members A g ↔ k ∈ A.branches ∧ A.src k = g := by
  simp [members]

omit [DecidableEq ι] in
theorem mem_members_src {A : Assembly ι σ} (hA : WellFormed A) (k : ι) : k ∈ members A (A.src k) :=
  mem_members.mpr ⟨hA.complete k, rfl⟩

/-- **The common switched-source assignment** (formerly `Sit`): one joint assignment of switch
settings `switchSettings`, source terminal potential differences `vt` and total source currents `it`
(out of each positive terminal), and for every branch its switch drop `w`, resistor drop `v` and
current `i`. This is a bare assignment of quantities: it need not satisfy any constitutive law. The
laws are the separate predicates `Loads`, `GroupLaw` and `Joint`; an assignment satisfying `Joint A`
is an *admissible assignment* of the assembly `A`, and only those are constitutively valid
situations of the stated model. -/
structure SwitchedSourceAssignment (ι σ : Type) where
  switchSettings : ι → Bool
  vt : σ → Int
  it : σ → Int
  w : ι → Int
  v : ι → Int
  i : ι → Int

/-- The loads of source `g`: every attached branch is a branch loop driven by the terminal
potential difference of `g`, and balance holds at the positive terminal of `g`. No source law. -/
def Loads (A : Assembly ι σ) (g : σ) (x : SwitchedSourceAssignment ι σ) : Prop :=
  (∀ k ∈ members A g, BranchLoop (x.switchSettings k) (A.R k) (x.vt g) (x.w k) (x.v k) (x.i k)) ∧
    Balanced (members A g) (x.it g) x.i

/-- The group of source `g`: its source law together with its loads. -/
def GroupLaw (A : Assembly ι σ) (g : σ) (x : SwitchedSourceAssignment ι σ) : Prop :=
  Arithmetic.AffineRelation (A.E g) (A.r g) (x.vt g) (x.it g) ∧ Loads A g x

/-- **The assembled joint relation**: every group law holds of the same assignment. An assignment
`x` with `Joint A x` is an *admissible assignment* of `A` (constitutively valid under the stated
laws); an arbitrary `SwitchedSourceAssignment` is not. -/
def Joint (A : Assembly ι σ) (x : SwitchedSourceAssignment ι σ) : Prop := ∀ g, GroupLaw A g x

/-- The family of admissible assignments (`Joint`) whose joint switch settings are allowed by `Al`. -/
def Fam (A : Assembly ι σ) (Al : (ι → Bool) → Prop) (x : SwitchedSourceAssignment ι σ) : Prop := Joint A x ∧ Al x.switchSettings

theorem loads_iff (A : Assembly ι σ) (g : σ) (x : SwitchedSourceAssignment ι σ) :
    Loads A g x ↔ (∀ k ∈ members A g, (if x.switchSettings k then x.w k = 0 else x.i k = 0) ∧
      x.v k = A.R k * x.i k ∧ x.w k + x.v k = x.vt g) ∧ x.it g = lsumI (members A g) x.i := by
  simp only [Loads, branchLoop_iff, balanced_iff]

theorem closed_branch {A : Assembly ι σ} {g : σ} {x : SwitchedSourceAssignment ι σ} (h : Loads A g x) {k : ι}
    (hk : k ∈ members A g) (hs : x.switchSettings k = true) :
    x.v k = x.vt g ∧ A.R k * x.i k = x.vt g ∧ x.w k = 0 := by
  have := ((loads_iff A g x).mp h).1 k hk
  rw [hs] at this; simp only [↓reduceIte] at this
  omega

theorem open_branch {A : Assembly ι σ} {g : σ} {x : SwitchedSourceAssignment ι σ} (h : Loads A g x) {k : ι}
    (hk : k ∈ members A g) (hs : x.switchSettings k = false) :
    x.i k = 0 ∧ x.v k = 0 ∧ x.w k = x.vt g := by
  have := ((loads_iff A g x).mp h).1 k hk
  rw [hs] at this; simp only [Bool.false_eq_true, ↓reduceIte] at this
  obtain ⟨h1, h2, h3⟩ := this
  rw [h1, Int.mul_zero] at h2; omega

theorem loads_current {A : Assembly ι σ} {g : σ} {x : SwitchedSourceAssignment ι σ} (h : Loads A g x) :
    x.it g = lsumI (members A g) x.i :=
  ((loads_iff A g x).mp h).2

/-- **What `nodup` guards.** If a branch is listed twice, its source's balance counts its current
twice (`balanced_duplicate`): the loads then force the source current to be twice the branch
current. This is all that the formation condition `nodup` excludes. -/
theorem nodup_guards_balance {A : Assembly ι σ} {g : σ} {k : ι} (hb : A.branches = [k, k])
    (hk : A.src k = g) {x : SwitchedSourceAssignment ι σ} (hL : Loads A g x) : x.it g = 2 * x.i k := by
  have hm : members A g = [k, k] := by simp [members, hb, hk]
  have h := hL.2
  rw [hm] at h
  exact (balanced_duplicate k _ _).mp h

/-! ## Comparison, positivity and uniqueness within one group -/

/-- **Comparison.** Two situations of the same group, where every branch closed in `x` is closed in
`y` (and the terminal potential difference of `y` is nonnegative if `y` closes more branches): the
terminal potential difference of `y` is at most that of `x`. The proof uses the branch laws,
balance and the source law with `r ≥ 0`, for a branch list of any length. -/
theorem vt_le_of_closed_subset {A : Assembly ι σ} {g : σ} {x y : SwitchedSourceAssignment ι σ}
    (hR : ∀ k ∈ members A g, 0 < A.R k) (hr : 0 ≤ A.r g)
    (hx : GroupLaw A g x) (hy : GroupLaw A g y)
    (hsub : ∀ k ∈ members A g, x.switchSettings k = true → y.switchSettings k = true)
    (hext : ∀ k ∈ members A g, y.switchSettings k = true → x.switchSettings k = false → 0 ≤ y.vt g) :
    y.vt g ≤ x.vt g := by
  refine Int.not_lt.mp (fun hlt => ?_)
  obtain ⟨hTx, hLx⟩ := hx
  obtain ⟨hTy, hLy⟩ := hy
  have hcur : ∀ k ∈ members A g, x.i k ≤ y.i k := by
    intro k hk
    cases hxs : x.switchSettings k
    · have h1 := (open_branch hLx hk hxs).1
      cases hys : y.switchSettings k
      · have := (open_branch hLy hk hys).1; omega
      · have h2 := (closed_branch hLy hk hys).2.1
        have h0 := hext k hk hys hxs
        have : 0 ≤ y.i k :=
          Int.le_of_mul_le_mul_left (by rw [Int.mul_zero, h2]; exact h0) (hR k hk)
        omega
    · have hys := hsub k hk hxs
      have h1 := (closed_branch hLx hk hxs).2.1
      have h2 := (closed_branch hLy hk hys).2.1
      exact Int.le_of_lt (Int.lt_of_mul_lt_mul_left (by rw [h1, h2]; exact hlt)
        (Int.le_of_lt (hR k hk)))
  have hI : x.it g ≤ y.it g := by
    rw [loads_current hLx, loads_current hLy]; exact lsumI_le _ _ _ hcur
  have hm := Int.mul_le_mul_of_nonneg_left hI hr
  unfold Arithmetic.AffineRelation at hTx hTy
  omega

/-- **Strict comparison.** If moreover `r > 0`, `y` closes some branch of the group that `x` leaves
open, and the terminal potential difference of `y` is positive, then it is strictly smaller than
that of `x`. -/
theorem vt_lt_of_more_closed {A : Assembly ι σ} {g : σ} {x y : SwitchedSourceAssignment ι σ}
    (hR : ∀ k ∈ members A g, 0 < A.R k) (hr : 0 < A.r g)
    (hx : GroupLaw A g x) (hy : GroupLaw A g y)
    (hsub : ∀ k ∈ members A g, x.switchSettings k = true → y.switchSettings k = true)
    {j : ι} (hj : j ∈ members A g) (hyj : y.switchSettings j = true) (hxj : x.switchSettings j = false)
    (hpos : 0 < y.vt g) :
    y.vt g < x.vt g := by
  refine Int.not_le.mp (fun hle => ?_)
  obtain ⟨hTx, hLx⟩ := hx
  obtain ⟨hTy, hLy⟩ := hy
  have hcur : ∀ k ∈ members A g, x.i k ≤ y.i k := by
    intro k hk
    cases hxs : x.switchSettings k
    · have h1 := (open_branch hLx hk hxs).1
      cases hys : y.switchSettings k
      · have := (open_branch hLy hk hys).1; omega
      · have h2 := (closed_branch hLy hk hys).2.1
        have : 0 ≤ y.i k :=
          Int.le_of_mul_le_mul_left (by rw [Int.mul_zero, h2]; omega) (hR k hk)
        omega
    · have hys := hsub k hk hxs
      have h1 := (closed_branch hLx hk hxs).2.1
      have h2 := (closed_branch hLy hk hys).2.1
      exact Int.le_of_mul_le_mul_left (by rw [h1, h2]; exact hle) (hR k hk)
  have hjlt : x.i j < y.i j := by
    have h1 := (open_branch hLx hj hxj).1
    have h2 := (closed_branch hLy hj hyj).2.1
    have : 0 < y.i j :=
      Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero, h2]; exact hpos) (Int.le_of_lt (hR j hj))
    omega
  have hI : x.it g < y.it g := by
    rw [loads_current hLx, loads_current hLy]; exact lsumI_lt _ _ _ hcur j hj hjlt
  have hm := Int.mul_lt_mul_of_pos_left hI hr
  unfold Arithmetic.AffineRelation at hTx hTy
  omega

/-- **Positivity.** With `E ≥ 0` (resp. `E > 0`), the terminal potential difference of any
situation of the group is nonnegative (resp. positive). -/
theorem vt_nonneg {A : Assembly ι σ} {g : σ} {x : SwitchedSourceAssignment ι σ}
    (hR : ∀ k ∈ members A g, 0 < A.R k) (hr : 0 ≤ A.r g) (hE : 0 ≤ A.E g)
    (hx : GroupLaw A g x) : 0 ≤ x.vt g := by
  refine Int.not_lt.mp (fun hlt => ?_)
  obtain ⟨hT, hL⟩ := hx
  have hcur : ∀ k ∈ members A g, x.i k ≤ 0 := by
    intro k hk
    cases hs : x.switchSettings k
    · have := (open_branch hL hk hs).1; omega
    · have h2 := (closed_branch hL hk hs).2.1
      have : x.i k < 0 :=
        Int.lt_of_mul_lt_mul_left (by rw [Int.mul_zero, h2]; exact hlt) (Int.le_of_lt (hR k hk))
      omega
  have hI : x.it g ≤ 0 := by
    rw [loads_current hL]
    have := lsumI_le x.i (fun _ => 0) _ hcur
    rw [lsumI_zero] at this; exact this
  have hm := Int.mul_le_mul_of_nonneg_left hI hr
  rw [Int.mul_zero] at hm
  unfold Arithmetic.AffineRelation at hT
  omega

theorem vt_pos {A : Assembly ι σ} {g : σ} {x : SwitchedSourceAssignment ι σ}
    (hR : ∀ k ∈ members A g, 0 < A.R k) (hr : 0 ≤ A.r g) (hE : 0 < A.E g)
    (hx : GroupLaw A g x) : 0 < x.vt g := by
  refine Int.not_le.mp (fun hle => ?_)
  obtain ⟨hT, hL⟩ := hx
  have hcur : ∀ k ∈ members A g, x.i k ≤ 0 := by
    intro k hk
    cases hs : x.switchSettings k
    · have := (open_branch hL hk hs).1; omega
    · have h2 := (closed_branch hL hk hs).2.1
      exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero, h2]; exact hle) (hR k hk)
  have hI : x.it g ≤ 0 := by
    rw [loads_current hL]
    have := lsumI_le x.i (fun _ => 0) _ hcur
    rw [lsumI_zero] at this; exact this
  have hm := Int.mul_le_mul_of_nonneg_left hI hr
  rw [Int.mul_zero] at hm
  unfold Arithmetic.AffineRelation at hT
  omega

/-- **Uniqueness within a group.** Two situations of the same group with the same settings of its
branches agree on the terminal potential difference, the source current and every branch
quantity of the group. -/
theorem group_unique {A : Assembly ι σ} {g : σ} {x y : SwitchedSourceAssignment ι σ}
    (hR : ∀ k ∈ members A g, 0 < A.R k) (hr : 0 ≤ A.r g)
    (hx : GroupLaw A g x) (hy : GroupLaw A g y)
    (hs : ∀ k ∈ members A g, x.switchSettings k = y.switchSettings k) :
    x.vt g = y.vt g ∧ x.it g = y.it g ∧
      ∀ k ∈ members A g, x.w k = y.w k ∧ x.v k = y.v k ∧ x.i k = y.i k := by
  have h1 := vt_le_of_closed_subset hR hr hx hy (fun k hk h => (hs k hk) ▸ h)
    (fun k hk h1 h2 => by rw [hs k hk] at h2; rw [h1] at h2; cases h2)
  have h2 := vt_le_of_closed_subset hR hr hy hx (fun k hk h => (hs k hk).symm ▸ h)
    (fun k hk h1 h2 => by rw [← hs k hk] at h2; rw [h1] at h2; cases h2)
  have hv : x.vt g = y.vt g := by omega
  have hb : ∀ k ∈ members A g, x.w k = y.w k ∧ x.v k = y.v k ∧ x.i k = y.i k := by
    intro k hk
    cases hxs : x.switchSettings k
    · have hys : y.switchSettings k = false := by rw [← hs k hk]; exact hxs
      have a := open_branch hx.2 hk hxs
      have b := open_branch hy.2 hk hys
      omega
    · have hys : y.switchSettings k = true := by rw [← hs k hk]; exact hxs
      have a := closed_branch hx.2 hk hxs
      have b := closed_branch hy.2 hk hys
      have hi : x.i k = y.i k :=
        Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (hR k hk)) (by rw [a.2.1, b.2.1, hv])
      omega
  refine ⟨hv, ?_, hb⟩
  rw [loads_current hx.2, loads_current hy.2]
  exact lsumI_congr _ _ _ (fun k hk => (hb k hk).2.2)

/-- **Uniqueness of the joint situation.** In a well-formed assembly two joint situations with the
same switch settings are equal. -/
theorem joint_unique {A : Assembly ι σ} (hA : WellFormed A) {x y : SwitchedSourceAssignment ι σ}
    (hx : Joint A x) (hy : Joint A y) (hs : x.switchSettings = y.switchSettings) : x = y := by
  have hu : ∀ g, x.vt g = y.vt g ∧ x.it g = y.it g ∧
      ∀ k ∈ members A g, x.w k = y.w k ∧ x.v k = y.v k ∧ x.i k = y.i k := fun g =>
    group_unique (fun k _ => hA.R_pos k) (hA.r_nonneg g) (hx g) (hy g)
      (fun k _ => congrFun hs k)
  have hk : ∀ k, x.w k = y.w k ∧ x.v k = y.v k ∧ x.i k = y.i k := fun k =>
    (hu (A.src k)).2.2 k (mem_members_src hA k)
  cases x; cases y
  simp only at hs hu hk
  subst hs
  have e1 : ∀ g, _ := fun g => (hu g).1
  have e2 : ∀ g, _ := fun g => (hu g).2.1
  congr
  · funext g; exact e1 g
  · funext g; exact e2 g
  · funext k; exact (hk k).1
  · funext k; exact (hk k).2.1
  · funext k; exact (hk k).2.2

/-! ## Groups factor; witnesses glue -/

/-- A group law depends only on the group's own quantities. -/
theorem groupLaw_of_agree {A : Assembly ι σ} {g : σ} {x y : SwitchedSourceAssignment ι σ}
    (hvt : x.vt g = y.vt g) (hit : x.it g = y.it g)
    (hm : ∀ k ∈ members A g, x.switchSettings k = y.switchSettings k ∧ x.w k = y.w k ∧ x.v k = y.v k ∧ x.i k = y.i k)
    (h : GroupLaw A g x) : GroupLaw A g y := by
  obtain ⟨hT, hB, hK⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← hvt, ← hit]; exact hT
  · intro k hk
    obtain ⟨a, b, c, d⟩ := hm k hk
    rw [← a, ← b, ← c, ← d, ← hvt]; exact hB k hk
  · rw [balanced_iff] at hK ⊢
    rw [← hit, hK]; exact lsumI_congr _ _ _ (fun k hk => (hm k hk).2.2.2)

/-- **Gluing.** Situations chosen separately for each source (`y g` for source `g`) combine into
one situation: each source's own quantities come from its chosen situation, and each branch's
quantities come from the situation chosen for the source it is attached to. -/
def glue (A : Assembly ι σ) (y : σ → SwitchedSourceAssignment ι σ) : SwitchedSourceAssignment ι σ where
  switchSettings := fun k => (y (A.src k)).switchSettings k
  vt := fun g => (y g).vt g
  it := fun g => (y g).it g
  w := fun k => (y (A.src k)).w k
  v := fun k => (y (A.src k)).v k
  i := fun k => (y (A.src k)).i k

/-- Separately chosen group witnesses glue into a joint situation: attachment to exactly one source
makes the groups share no quantity. -/
theorem joint_glue (A : Assembly ι σ) (y : σ → SwitchedSourceAssignment ι σ) (h : ∀ g, GroupLaw A g (y g)) :
    Joint A (glue A y) := by
  intro g
  refine groupLaw_of_agree (x := y g) (y := glue A y) rfl rfl (fun k hk => ?_) (h g)
  have hg : A.src k = g := (mem_members.mp hk).2
  subst hg
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Factorization.** In a well-formed assembly, a joint situation with switch setting `s` exists
exactly when, for every source separately, a situation of its group with the settings `s` on its
branches exists. Combined with an allowed-set `Al`, which constrains only the joint setting, this
is the complete existence condition: the sources interact only through `Al`. -/
theorem exists_joint_iff_groups {A : Assembly ι σ} (hA : WellFormed A) (s : ι → Bool) :
    (∃ x, Joint A x ∧ x.switchSettings = s) ↔
      ∀ g, ∃ y, GroupLaw A g y ∧ ∀ k ∈ members A g, y.switchSettings k = s k := by
  constructor
  · rintro ⟨x, hx, rfl⟩ g; exact ⟨x, hx g, fun _ _ => rfl⟩
  · intro h
    let y : σ → SwitchedSourceAssignment ι σ := fun g => Classical.choose (h g)
    have hy : ∀ g, GroupLaw A g (y g) ∧ ∀ k ∈ members A g, (y g).switchSettings k = s k :=
      fun g => Classical.choose_spec (h g)
    refine ⟨glue A y, joint_glue A y (fun g => (hy g).1), ?_⟩
    funext k
    exact (hy (A.src k)).2 k (mem_members_src hA k)

theorem exists_fam_iff {A : Assembly ι σ} (hA : WellFormed A) (Al : (ι → Bool) → Prop) :
    (∃ x, Fam A Al x) ↔
      ∃ s, Al s ∧ ∀ g, ∃ y, GroupLaw A g y ∧ ∀ k ∈ members A g, y.switchSettings k = s k := by
  constructor
  · rintro ⟨x, hx, hal⟩
    exact ⟨x.switchSettings, hal, (exists_joint_iff_groups hA x.switchSettings).mp ⟨x, hx, rfl⟩⟩
  · rintro ⟨s, hal, h⟩
    obtain ⟨x, hx, rfl⟩ := (exists_joint_iff_groups hA s).mpr h
    exact ⟨x, hx, hal⟩

/-! ## Enabling a branch: coupling on a shared source, independence across sources -/

/-- Changing only the setting of branch `j` leaves every other source's group unchanged. -/
theorem other_source_unaffected {A : Assembly ι σ} (hA : WellFormed A) {x y : SwitchedSourceAssignment ι σ}
    (hx : Joint A x) (hy : Joint A y) {j : ι} (hdiff : ∀ k, k ≠ j → x.switchSettings k = y.switchSettings k)
    {g : σ} (hg : A.src j ≠ g) :
    x.vt g = y.vt g ∧ x.it g = y.it g ∧
      ∀ k ∈ members A g, x.w k = y.w k ∧ x.v k = y.v k ∧ x.i k = y.i k :=
  group_unique (fun k _ => hA.R_pos k) (hA.r_nonneg g) (hx g) (hy g) (fun k hk =>
    hdiff k (fun hkj => hg (by rw [← hkj]; exact (mem_members.mp hk).2)))

/-- **Enabling a branch never raises the terminal potential difference of its source**, hence never
raises the voltage of any branch already enabled on that source (`E ≥ 0`). -/
theorem enable_never_raises {A : Assembly ι σ} (hA : WellFormed A) {x y : SwitchedSourceAssignment ι σ}
    (hx : Joint A x) (hy : Joint A y) {j : ι} (hxj : x.switchSettings j = false) (_hyj : y.switchSettings j = true)
    (hdiff : ∀ k, k ≠ j → x.switchSettings k = y.switchSettings k) (hE : 0 ≤ A.E (A.src j)) :
    y.vt (A.src j) ≤ x.vt (A.src j) ∧
      ∀ k ∈ members A (A.src j), x.switchSettings k = true → y.v k ≤ x.v k := by
  have hR : ∀ k ∈ members A (A.src j), 0 < A.R k := fun k _ => hA.R_pos k
  have hsub : ∀ k ∈ members A (A.src j), x.switchSettings k = true → y.switchSettings k = true := by
    intro k _ hk
    have hkj : k ≠ j := fun h => by rw [h, hxj] at hk; cases hk
    rw [← hdiff k hkj]; exact hk
  have hle := vt_le_of_closed_subset hR (hA.r_nonneg _) (hx _) (hy _) hsub
    (fun _ _ _ _ => vt_nonneg hR (hA.r_nonneg _) hE (hy _))
  refine ⟨hle, fun k hk hks => ?_⟩
  have a := closed_branch (hx _).2 hk hks
  have b := closed_branch (hy _).2 hk (hsub k hk hks)
  omega

/-- **Enabling a branch on a source with positive internal resistance strictly lowers** the terminal
potential difference of that source and the voltage of every branch already enabled on it
(`E > 0`, `r > 0`). Together with `other_source_unaffected` this is the coupling statement: the
effect is confined to the source the branch is attached to. -/
theorem enable_strictly_lowers {A : Assembly ι σ} (hA : WellFormed A) {x y : SwitchedSourceAssignment ι σ}
    (hx : Joint A x) (hy : Joint A y) {j : ι} (hxj : x.switchSettings j = false) (hyj : y.switchSettings j = true)
    (hdiff : ∀ k, k ≠ j → x.switchSettings k = y.switchSettings k) (hE : 0 < A.E (A.src j)) (hr : 0 < A.r (A.src j)) :
    y.vt (A.src j) < x.vt (A.src j) ∧
      ∀ k ∈ members A (A.src j), x.switchSettings k = true → y.v k < x.v k := by
  have hR : ∀ k ∈ members A (A.src j), 0 < A.R k := fun k _ => hA.R_pos k
  have hsub : ∀ k ∈ members A (A.src j), x.switchSettings k = true → y.switchSettings k = true := by
    intro k _ hk
    have hkj : k ≠ j := fun h => by rw [h, hxj] at hk; cases hk
    rw [← hdiff k hkj]; exact hk
  have hlt := vt_lt_of_more_closed hR hr (hx _) (hy _) hsub (mem_members_src hA j) hyj hxj
    (vt_pos hR (hA.r_nonneg _) hE (hy _))
  refine ⟨hlt, fun k hk hks => ?_⟩
  have a := closed_branch (hx _).2 hk hks
  have b := closed_branch (hy _).2 hk (hsub k hk hks)
  omega

/-! ## Composition through one middle witness -/

/-- The source of `g` as a relation from a trivial input to its port pair
(terminal potential difference, total current). -/
def SrcRel (A : Assembly ι σ) (g : σ) : Unit → Int × Int → Prop :=
  fun _ p => Arithmetic.AffineRelation (A.E g) (A.r g) p.1 p.2

/-- The loads of `g` as a relation from a port pair to situations whose group-`g` terminal
quantities are that pair. -/
def LoadRel (A : Assembly ι σ) (g : σ) : Int × Int → SwitchedSourceAssignment ι σ → Prop :=
  fun p x => x.vt g = p.1 ∧ x.it g = p.2 ∧ Loads A g x

omit [DecidableEq ι] in
/-- **A group is the relational composite of its source and its loads** (`Relation.Comp`): the
middle witness is the one port pair that the source and all attached branches share. -/
theorem comp_iff_groupLaw (A : Assembly ι σ) (g : σ) (x : SwitchedSourceAssignment ι σ) :
    Relation.Comp (SrcRel A g) (LoadRel A g) () x ↔ GroupLaw A g x := by
  constructor
  · rintro ⟨p, hp, h1, h2, hL⟩
    refine ⟨?_, hL⟩
    rw [h1, h2]; exact hp
  · rintro ⟨hT, hL⟩
    exact ⟨(x.vt g, x.it g), hT, rfl, rfl, hL⟩

omit [DecidableEq ι] in
theorem joint_iff_comp (A : Assembly ι σ) (x : SwitchedSourceAssignment ι σ) :
    Joint A x ↔ ∀ g, Relation.Comp (SrcRel A g) (LoadRel A g) () x :=
  ⟨fun h g => (comp_iff_groupLaw A g x).mpr (h g), fun h g => (comp_iff_groupLaw A g x).mp (h g)⟩

/-- **A single-branch witness is not a component of the joint witness.** Two branches `j ≠ k` on
one source with `r > 0`, `E > 0`: the middle witness (port pair) of the situation with both
enabled differs from the one with only `k` enabled, and branch `k` receives strictly less. This
concerns physical witnesses (marginal versus joint situations). The different distinction between
settings that are each allowed and a combination that is allowed belongs to allowed-sets and is
exhibited in the uses (`TwoBranch.interlock_contrast`, `ThreeBranch.allowed_and_grouping`). -/
theorem shared_marginal_not_joint {A : Assembly ι σ} (hA : WellFormed A) {x y : SwitchedSourceAssignment ι σ}
    (hx : Joint A x) (hy : Joint A y) {j k : ι} (hsrc : A.src k = A.src j)
    (hxj : x.switchSettings j = false) (hyj : y.switchSettings j = true) (hk : x.switchSettings k = true)
    (hdiff : ∀ l, l ≠ j → x.switchSettings l = y.switchSettings l) (hE : 0 < A.E (A.src j)) (hr : 0 < A.r (A.src j)) :
    (y.vt (A.src j), y.it (A.src j)) ≠ (x.vt (A.src j), x.it (A.src j)) ∧ y.v k < x.v k := by
  have h := enable_strictly_lowers hA hx hy hxj hyj hdiff hE hr
  have hkm : k ∈ members A (A.src j) := mem_members.mpr ⟨hA.complete k, hsrc⟩
  refine ⟨fun he => ?_, h.2 k hkm hk⟩
  have := congrArg Prod.fst he
  simp only at this
  omega

/-! ## Solution formula and integer representability -/

/-- The closed branches of source `g` under the switch setting `s`. -/
def closedOn (A : Assembly ι σ) (g : σ) (s : ι → Bool) : List ι := (members A g).filter s

/-- The product of the closed branch resistances of `g`. -/
def Pg (A : Assembly ι σ) (g : σ) (s : ι → Bool) : Int := prodR A.R (closedOn A g s)

/-- The sum of the cofactors of the closed branch resistances of `g`. -/
def Sg (A : Assembly ι σ) (g : σ) (s : ι → Bool) : Int :=
  lsumI (closedOn A g s) (cof A.R (closedOn A g s))

/-- The normalizer `P + r * S`; in physical terms `P * (1 + r * Σ 1/R_k)`. -/
def Ng (A : Assembly ι σ) (g : σ) (s : ι → Bool) : Int := Pg A g s + A.r g * Sg A g s

omit [DecidableEq ι] in
theorem mem_closedOn {A : Assembly ι σ} {g : σ} {s : ι → Bool} {k : ι} :
    k ∈ closedOn A g s ↔ k ∈ members A g ∧ s k = true := by
  simp [closedOn]

omit [DecidableEq ι] in
theorem closedOn_congr {A : Assembly ι σ} {g : σ} {s t : ι → Bool}
    (h : ∀ k ∈ members A g, s k = t k) : closedOn A g s = closedOn A g t :=
  List.filter_congr h

omit [DecidableEq ι] in
theorem Pg_pos {A : Assembly ι σ} (hA : WellFormed A) (g : σ) (s : ι → Bool) : 0 < Pg A g s :=
  prodR_pos _ _ (fun k _ => hA.R_pos k)

theorem Sg_nonneg {A : Assembly ι σ} (hA : WellFormed A) (g : σ) (s : ι → Bool) : 0 ≤ Sg A g s :=
  lsumI_nonneg _ _ (fun _ _ => Int.le_of_lt (cof_pos _ _ _ (fun j _ => hA.R_pos j)))

theorem Ng_pos {A : Assembly ι σ} (hA : WellFormed A) (g : σ) (s : ι → Bool) : 0 < Ng A g s := by
  have h1 := Pg_pos hA g s
  have h2 := Int.mul_nonneg (hA.r_nonneg g) (Sg_nonneg hA g s)
  unfold Ng; omega

/-- The source current is the sum over the closed branches. -/
theorem it_eq_closed_sum {A : Assembly ι σ} {g : σ} {x : SwitchedSourceAssignment ι σ} (hL : Loads A g x) :
    x.it g = lsumI (closedOn A g x.switchSettings) x.i := by
  rw [loads_current hL]
  exact lsumI_filter _ _ _ (fun k hk hs => (open_branch hL hk hs).1)

/-- For a closed branch, `P * i = cof * v`. -/
theorem P_mul_i {A : Assembly ι σ} {g : σ} {x : SwitchedSourceAssignment ι σ} (hL : Loads A g x) {k : ι}
    (hk : k ∈ closedOn A g x.switchSettings) :
    Pg A g x.switchSettings * x.i k = cof A.R (closedOn A g x.switchSettings) k * x.vt g := by
  have hm := mem_closedOn.mp hk
  have hc := closed_branch hL hm.1 hm.2
  unfold Pg
  rw [← mul_cof A.R k _ hk, Int.mul_comm (A.R k), Int.mul_assoc, hc.2.1]

/-- **Solution formula (cross-multiplied).** Every situation of the group satisfies
`N * vt = E * P` and, for each closed branch `k`, `N * i k = E * cof k`. With `N > 0` these
determine the solution; read physically they are `vt = E / (1 + r Σ 1/R_k)` and
`i_k = vt / R_k`. -/
theorem solution_formula {A : Assembly ι σ} (hA : WellFormed A) {g : σ} {x : SwitchedSourceAssignment ι σ}
    (hx : GroupLaw A g x) :
    Ng A g x.switchSettings * x.vt g = A.E g * Pg A g x.switchSettings ∧
      ∀ k ∈ closedOn A g x.switchSettings, Ng A g x.switchSettings * x.i k = A.E g * cof A.R (closedOn A g x.switchSettings) k := by
  obtain ⟨hT, hL⟩ := hx
  unfold Arithmetic.AffineRelation at hT
  have hPI : Pg A g x.switchSettings * x.it g = x.vt g * Sg A g x.switchSettings := by
    rw [it_eq_closed_sum hL, ← lsumI_mul_left, Sg, ← lsumI_mul_left]
    exact lsumI_congr _ _ _ (fun k hk => by rw [P_mul_i hL hk, Int.mul_comm])
  have key : A.r g * (x.vt g * Sg A g x.switchSettings) = Pg A g x.switchSettings * (A.E g - x.vt g) := by
    rw [← hPI, hT, Int.mul_left_comm]
  have hV : Ng A g x.switchSettings * x.vt g = A.E g * Pg A g x.switchSettings := by
    unfold Ng
    rw [Int.add_mul, Int.mul_assoc, Int.mul_comm (Sg A g x.switchSettings) (x.vt g), key, Int.mul_sub,
      Int.mul_comm (Pg A g x.switchSettings) (A.E g), Int.mul_comm (Pg A g x.switchSettings) (x.vt g)]
    omega
  refine ⟨hV, fun k hk => ?_⟩
  have hP := Pg_pos hA g x.switchSettings
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hP)
  rw [Int.mul_left_comm, P_mul_i hL hk, Int.mul_left_comm, hV]
  simp only [Int.mul_comm, Int.mul_left_comm]

/-- The terminal potential difference is the unique `V` with `N * V = E * P`. -/
theorem vt_eq_iff {A : Assembly ι σ} (hA : WellFormed A) {g : σ} {x : SwitchedSourceAssignment ι σ}
    (hx : GroupLaw A g x) (V : Int) :
    x.vt g = V ↔ Ng A g x.switchSettings * V = A.E g * Pg A g x.switchSettings := by
  have h := (solution_formula hA hx).1
  constructor
  · intro e; rw [← e]; exact h
  · intro e
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Ng_pos hA g x.switchSettings)) (by rw [h, e])

/-- **Integer representability, exactly.** A situation of group `g` with the switch settings `s` on
its branches exists in the declared integer convention exactly when `N` divides `E * P` and every
`E * cof k` for the closed branches. For one source, refining the voltage grain by the factor
`N` always meets this (`exists_group_scaleV`); for several sources refining by a common multiple
of their `N` is sufficient, though not always necessary. The physical solution does not depend on the choice (`grain_independent`). -/
theorem exists_group_iff {A : Assembly ι σ} (hA : WellFormed A) (g : σ) (s : ι → Bool) :
    (∃ y, GroupLaw A g y ∧ ∀ k ∈ members A g, y.switchSettings k = s k) ↔
      Ng A g s ∣ A.E g * Pg A g s ∧
        ∀ k ∈ closedOn A g s, Ng A g s ∣ A.E g * cof A.R (closedOn A g s) k := by
  constructor
  · rintro ⟨y, hy, hs⟩
    have hc : closedOn A g y.switchSettings = closedOn A g s := closedOn_congr hs
    have hN : Ng A g y.switchSettings = Ng A g s := by unfold Ng Sg Pg; rw [hc]
    have hP : Pg A g y.switchSettings = Pg A g s := by unfold Pg; rw [hc]
    have hf := solution_formula hA hy
    rw [hN, hP, hc] at hf
    refine ⟨⟨y.vt g, hf.1.symm⟩, fun k hk => ⟨y.i k, (hf.2 k hk).symm⟩⟩
  · rintro ⟨hdV, hdi⟩
    let C := closedOn A g s
    let N := Ng A g s
    obtain ⟨V, hVdef⟩ := hdV
    let cur : ι → Int := fun k => if s k then A.E g * cof A.R C k / N else 0
    have hNV : N * V = A.E g * Pg A g s := hVdef.symm
    have hNi : ∀ k ∈ C, N * cur k = A.E g * cof A.R C k := by
      intro k hk
      have hs : s k = true := (mem_closedOn.mp hk).2
      simp only [cur, hs, ↓reduceIte]
      exact Int.mul_ediv_cancel' (hdi k hk)
    have hNpos : 0 < N := Ng_pos hA g s
    have hRi : ∀ k ∈ C, A.R k * cur k = V := by
      intro k hk
      apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hNpos)
      rw [Int.mul_left_comm, hNi k hk, hNV, Int.mul_left_comm, mul_cof A.R k _ hk]
      rfl
    let y : SwitchedSourceAssignment ι σ :=
      { switchSettings := s, vt := fun _ => V, it := fun _ => lsumI (members A g) cur,
        w := fun k => if s k then 0 else V, v := fun k => if s k then V else 0, i := cur }
    have hL : Loads A g y := by
      rw [loads_iff]
      refine ⟨fun k hk => ?_, rfl⟩
      by_cases hs : s k = true
      · have := hRi k (mem_closedOn.mpr ⟨hk, hs⟩)
        simp only [y, hs, ↓reduceIte, true_and]
        omega
      · have hs' : s k = false := by simpa using hs
        simp only [y, cur, hs', Bool.false_eq_true, ↓reduceIte, Int.mul_zero, true_and]
        omega
    refine ⟨y, ⟨?_, hL⟩, fun _ _ => rfl⟩
    -- source law: cancel N
    show LinearResistanceLaw (A.r g) (A.E g - V) (lsumI (members A g) cur)
    unfold LinearResistanceLaw
    have hI : lsumI (members A g) cur = lsumI C cur :=
      lsumI_filter _ _ _ (fun k _ hs => by simp only [cur, hs, Bool.false_eq_true, ↓reduceIte])
    have hNI : N * lsumI C cur = A.E g * Sg A g s := by
      rw [← lsumI_mul_left, Sg, ← lsumI_mul_left]
      exact lsumI_congr _ _ _ hNi
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hNpos)
    rw [hI, Int.mul_left_comm, hNI, Int.mul_sub, hNV]
    show (Pg A g s + A.r g * Sg A g s) * A.E g - A.E g * Pg A g s = A.r g * (A.E g * Sg A g s)
    rw [Int.add_mul, Int.mul_comm (Pg A g s) (A.E g), Int.mul_assoc, Int.mul_comm (Sg A g s),
      ← Int.mul_assoc, Int.mul_comm (A.r g) (A.E g), Int.mul_assoc]
    omega

/-! ## One quantity convention: scaling and grain independence

Declared convention: a voltage number `v` denotes `v / D` volt, a resistance number `k` denotes
`k / U` ohm and a current number `i` denotes `U * i / D` ampere, so that `v = k * i` is Ohm's law
in numbers. The rating `Imax` is a current number. Refining the voltage grain (`D ↦ c * D`)
multiplies voltage and current numbers by `c` (`scaleV`); refining the resistance grain together
with the voltage grain (`U ↦ c * U`, `D ↦ c * D`) multiplies voltage and resistance numbers by `c`
and leaves current numbers unchanged (`scaleR`). -/

/-- The assembly at voltage grain refined by `c`. -/
def scaleV (c : Int) (A : Assembly ι σ) : Assembly ι σ :=
  { A with E := fun g => c * A.E g, Imax := fun g => c * A.Imax g }

/-- The assembly at resistance and voltage grains both refined by `c`. -/
def scaleR (c : Int) (A : Assembly ι σ) : Assembly ι σ :=
  { A with E := fun g => c * A.E g, r := fun g => c * A.r g, R := fun k => c * A.R k }

/-- Voltage and current numbers multiplied by `c`. -/
def SwitchedSourceAssignment.scaleV (c : Int) (x : SwitchedSourceAssignment ι σ) : SwitchedSourceAssignment ι σ :=
  { x with vt := fun g => c * x.vt g, it := fun g => c * x.it g, w := fun k => c * x.w k,
           v := fun k => c * x.v k, i := fun k => c * x.i k }

/-- Voltage numbers multiplied by `c`, current numbers unchanged. -/
def SwitchedSourceAssignment.scaleR (c : Int) (x : SwitchedSourceAssignment ι σ) : SwitchedSourceAssignment ι σ :=
  { x with vt := fun g => c * x.vt g, w := fun k => c * x.w k, v := fun k => c * x.v k }

omit [DecidableEq ι] [DecidableEq σ] in
theorem wellFormed_scaleV {A : Assembly ι σ} (hA : WellFormed A) (c : Int) :
    WellFormed (scaleV c A) := ⟨hA.nodup, hA.complete, hA.R_pos, hA.r_nonneg⟩

omit [DecidableEq ι] [DecidableEq σ] in
theorem wellFormed_scaleR {A : Assembly ι σ} (hA : WellFormed A) {c : Int} (hc : 0 < c) :
    WellFormed (scaleR c A) :=
  ⟨hA.nodup, hA.complete, fun k => Int.mul_pos hc (hA.R_pos k),
    fun g => Int.mul_nonneg (Int.le_of_lt hc) (hA.r_nonneg g)⟩

theorem groupLaw_iff (A : Assembly ι σ) (g : σ) (x : SwitchedSourceAssignment ι σ) :
    GroupLaw A g x ↔ A.E g - x.vt g = A.r g * x.it g ∧
      (∀ k ∈ members A g, (if x.switchSettings k then x.w k = 0 else x.i k = 0) ∧
        x.v k = A.R k * x.i k ∧ x.w k + x.v k = x.vt g) ∧
      x.it g = lsumI (members A g) x.i := by
  rw [GroupLaw, loads_iff]; rfl

/-- **Homogeneity in the emf.** Multiplying every emf (and rating) by `c` multiplies every voltage
and current of a joint situation by `c`. -/
theorem joint_scaleV {A : Assembly ι σ} {x : SwitchedSourceAssignment ι σ} (c : Int) (h : Joint A x) :
    Joint (scaleV c A) (x.scaleV c) := by
  intro g
  have hg := (groupLaw_iff A g x).mp (h g)
  rw [groupLaw_iff]
  obtain ⟨hT, hB, hK⟩ := hg
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · show c * A.E g - c * x.vt g = A.r g * (c * x.it g)
    rw [← Int.mul_sub, hT, Int.mul_left_comm]
  · obtain ⟨h1, h2, h3⟩ := hB k hk
    refine ⟨?_, ?_, ?_⟩
    · show if x.switchSettings k then c * x.w k = 0 else c * x.i k = 0
      split
      · rename_i hs; rw [ite_eq_left hs] at h1; rw [h1, Int.mul_zero]
      · rename_i hs; rw [ite_eq_right hs] at h1; rw [h1, Int.mul_zero]
    · show c * x.v k = A.R k * (c * x.i k)
      rw [h2, Int.mul_left_comm]
    · show c * x.w k + c * x.v k = c * x.vt g
      rw [← Int.mul_add, h3]
  · show c * x.it g = lsumI (members A g) (fun k => c * x.i k)
    rw [lsumI_mul_left, hK]

/-- **Homogeneity in the resistance grain.** Multiplying emfs and all resistances by `c` multiplies
every voltage by `c` and leaves every current unchanged. -/
theorem joint_scaleR {A : Assembly ι σ} {x : SwitchedSourceAssignment ι σ} (c : Int) (h : Joint A x) :
    Joint (scaleR c A) (x.scaleR c) := by
  intro g
  have hg := (groupLaw_iff A g x).mp (h g)
  rw [groupLaw_iff]
  obtain ⟨hT, hB, hK⟩ := hg
  refine ⟨?_, fun k hk => ?_, hK⟩
  · show c * A.E g - c * x.vt g = c * A.r g * x.it g
    rw [← Int.mul_sub, hT, Int.mul_assoc]
  · obtain ⟨h1, h2, h3⟩ := hB k hk
    refine ⟨?_, ?_, ?_⟩
    · show if x.switchSettings k then c * x.w k = 0 else x.i k = 0
      split
      · rename_i hs; rw [ite_eq_left hs] at h1; rw [h1, Int.mul_zero]
      · rename_i hs; rw [ite_eq_right hs] at h1; exact h1
    · show c * x.v k = c * A.R k * x.i k
      rw [h2, Int.mul_assoc]
    · show c * x.w k + c * x.v k = c * x.vt g
      rw [← Int.mul_add, h3]

/-- Two quantity numbers at grains `D` and `D'` denote the same physical value. -/
def SameValue (a D a' D' : Int) : Prop := a * D' = a' * D

/-- **Grain independence.** In a well-formed assembly, if `x` is a joint situation at voltage grain
`D > 0`, then every joint situation with the same settings at the refined grain `c * D` (`c > 0`, so
the refined grain is again a grain) is `x.scaleV c`; in particular its terminal voltages and branch
currents denote the same physical values as those of `x`. Requirements and readings are not part
of an `Assembly`; at the refined grain they are multiplied by the same `c`
(`adequate_scaleV`, `reading_scaleV`). -/
theorem grain_independent {A : Assembly ι σ} (hA : WellFormed A) {x y : SwitchedSourceAssignment ι σ} {c D : Int}
    (hc : 0 < c) (hD : 0 < D)
    (hx : Joint A x) (hy : Joint (scaleV c A) y) (hs : y.switchSettings = x.switchSettings) :
    0 < c * D ∧ y = x.scaleV c ∧ (∀ g, SameValue (x.vt g) D (y.vt g) (c * D)) ∧
      (∀ k, SameValue (x.i k) D (y.i k) (c * D)) := by
  have he := joint_unique (wellFormed_scaleV hA c) hy (joint_scaleV c hx) hs
  subst he
  refine ⟨Int.mul_pos hc hD, rfl, fun g => ?_, fun k => ?_⟩
  · show x.vt g * (c * D) = c * x.vt g * D
    rw [Int.mul_left_comm, Int.mul_assoc]
  · show x.i k * (c * D) = c * x.i k * D
    rw [Int.mul_left_comm, Int.mul_assoc]

omit [DecidableEq ι] [DecidableEq σ] in
/-- Requirements scale with the grain: for `c > 0`, `vmin k ≤ v k` holds exactly when
`c * vmin k ≤ c * v k`, so adequacy of the enabled branches of `x` with requirements `vmin` is
adequacy of `x.scaleV c` with requirements `c * vmin`. -/
theorem adequate_scaleV {x : SwitchedSourceAssignment ι σ} {c : Int} (hc : 0 < c) (vmin : ι → Int) :
    (∀ k, x.switchSettings k = true → vmin k ≤ x.v k) ↔
      (∀ k, (x.scaleV c).switchSettings k = true → c * vmin k ≤ (x.scaleV c).v k) := by
  constructor
  · intro h k hk; exact Int.mul_le_mul_of_nonneg_left (h k hk) (Int.le_of_lt hc)
  · intro h k hk; exact Int.le_of_mul_le_mul_left (h k hk) hc

omit [DecidableEq ι] [DecidableEq σ] in
/-- Readings scale with the grain: for `c ≠ 0`, `v k = reading` exactly when
`c * v k = c * reading`. -/
theorem reading_scaleV {x : SwitchedSourceAssignment ι σ} {c : Int} (hc : c ≠ 0) (k : ι) (reading : Int) :
    x.v k = reading ↔ (x.scaleV c).v k = c * reading := by
  constructor
  · intro h; show c * x.v k = c * reading; rw [h]
  · intro h; exact Int.eq_of_mul_eq_mul_left hc h

/-- **A finer grain always represents one source.** Refining the voltage grain by the factor
`N = Ng A g s` makes the group of `g` with settings `s` representable. (`Ng` does not involve `E`.) -/
theorem exists_group_scaleV {A : Assembly ι σ} (hA : WellFormed A) (g : σ) (s : ι → Bool) :
    ∃ y, GroupLaw (scaleV (Ng A g s) A) g y ∧ ∀ k ∈ members A g, y.switchSettings k = s k := by
  have hN : Ng (scaleV (Ng A g s) A) g s = Ng A g s := rfl
  have hP : Pg (scaleV (Ng A g s) A) g s = Pg A g s := rfl
  have hm : members (scaleV (Ng A g s) A) g = members A g := rfl
  have h := (exists_group_iff (wellFormed_scaleV hA (Ng A g s)) g s).mpr ?_
  · rw [hm] at h; exact h
  · rw [hN, hP]
    refine ⟨⟨A.E g * Pg A g s, ?_⟩, fun k _ => ⟨A.E g * cof A.R (closedOn A g s) k, ?_⟩⟩
    · show Ng A g s * A.E g * Pg A g s = _; rw [Int.mul_assoc]
    · show Ng A g s * A.E g * _ = _; rw [Int.mul_assoc]; rfl

/-! ## Source-law regime -/

/-- The source currents are within the declared regime `0 ≤ I ≤ Imax` of every source. -/
def InRegime (A : Assembly ι σ) (x : SwitchedSourceAssignment ι σ) : Prop := ∀ g, 0 ≤ x.it g ∧ x.it g ≤ A.Imax g

/-- The group of `g` with the source law asserted only inside its regime. Outside the regime no
source law is asserted: the account is silent there. -/
def GroupLawC (A : Assembly ι σ) (g : σ) (x : SwitchedSourceAssignment ι σ) : Prop :=
  (0 ≤ x.it g ∧ x.it g ≤ A.Imax g → Arithmetic.AffineRelation (A.E g) (A.r g) (x.vt g) (x.it g)) ∧ Loads A g x

/-- The regime-conditional joint relation. -/
def JointC (A : Assembly ι σ) (x : SwitchedSourceAssignment ι σ) : Prop := ∀ g, GroupLawC A g x

omit [DecidableEq ι] in
theorem jointC_of_joint {A : Assembly ι σ} {x : SwitchedSourceAssignment ι σ} (h : Joint A x) : JointC A x :=
  fun g => ⟨fun _ => (h g).1, (h g).2⟩

omit [DecidableEq ι] in
/-- Inside the regime the conditional and unconditional relations agree. -/
theorem jointC_iff_joint_of_inRegime {A : Assembly ι σ} {x : SwitchedSourceAssignment ι σ} (hreg : InRegime A x) :
    JointC A x ↔ Joint A x :=
  ⟨fun h g => ⟨(h g).1 (hreg g), (h g).2⟩, jointC_of_joint⟩

omit [DecidableEq ι] in
/-- Outside the regime of `g` the conditional group law is just the loads of `g`. -/
theorem groupLawC_out_of_regime {A : Assembly ι σ} {g : σ} {x : SwitchedSourceAssignment ι σ}
    (hout : ¬ (0 ≤ x.it g ∧ x.it g ≤ A.Imax g)) : GroupLawC A g x ↔ Loads A g x :=
  ⟨fun h => h.2, fun h => ⟨fun hin => absurd hin hout, h⟩⟩

/-- **Regime boundary.** If the unique unconditional joint situation `x` for the setting `s` has a
source current above its rating, then no situation with setting `s` satisfies the regime-conditional
law inside the regime. This is a statement about the licensed model (see `licensed_empty_of_over`);
it says nothing about how a physical source behaves above its rating. -/
theorem no_in_regime_solution {A : Assembly ι σ} (hA : WellFormed A) {x : SwitchedSourceAssignment ι σ}
    (hx : Joint A x) {g : σ} (hover : ¬ (x.it g ≤ A.Imax g)) :
    ¬ ∃ y, JointC A y ∧ InRegime A y ∧ y.switchSettings = x.switchSettings := by
  rintro ⟨y, hy, hreg, hs⟩
  have hyj := (jointC_iff_joint_of_inRegime hreg).mp hy
  have := joint_unique hA hyj hx hs
  subst this
  exact hover (hreg g).2

/-- **The licensed family**: the source law holds and every source current is within its rating.
Values of `Joint` situations that are not `Licensed` are extrapolations of the linear law. -/
def Licensed (A : Assembly ι σ) (x : SwitchedSourceAssignment ι σ) : Prop := Joint A x ∧ InRegime A x

omit [DecidableEq ι] in
/-- Licensed is the regime-conditional law restricted to the regime. -/
theorem licensed_iff_jointC (A : Assembly ι σ) (x : SwitchedSourceAssignment ι σ) :
    Licensed A x ↔ JointC A x ∧ InRegime A x :=
  ⟨fun ⟨h, hr⟩ => ⟨jointC_of_joint h, hr⟩,
    fun ⟨h, hr⟩ => ⟨(jointC_iff_joint_of_inRegime hr).mp h, hr⟩⟩

/-- **The licensed family is empty above a rating.** If the unconditional solution `x` exceeds a
rating, no licensed situation has its states. -/
theorem licensed_empty_of_over {A : Assembly ι σ} (hA : WellFormed A) {x : SwitchedSourceAssignment ι σ}
    (hx : Joint A x) {g : σ} (hover : ¬ (x.it g ≤ A.Imax g)) :
    ¬ ∃ y, Licensed A y ∧ y.switchSettings = x.switchSettings := fun ⟨y, hy, hs⟩ =>
  no_in_regime_solution hA hx hover ⟨y, (licensed_iff_jointC A y).mp hy |>.1, hy.2, hs⟩

/-! ## A necessary condition for adequate performance -/

/-- **Adequacy requires current.** If every closed branch of `g` receives at least `vmin k`, the
loads and balance alone (no source law) force `Σ_{closed} cof k * vmin k ≤ P * I`; physically,
`I ≥ Σ_{closed} vmin_k / R_k`. -/
theorem adequacy_requires_current {A : Assembly ι σ} (hA : WellFormed A) {g : σ} {x : SwitchedSourceAssignment ι σ}
    (hL : Loads A g x) (vmin : ι → Int)
    (had : ∀ k ∈ closedOn A g x.switchSettings, vmin k ≤ x.v k) :
    lsumI (closedOn A g x.switchSettings) (fun k => cof A.R (closedOn A g x.switchSettings) k * vmin k) ≤
      Pg A g x.switchSettings * x.it g := by
  rw [it_eq_closed_sum hL, ← lsumI_mul_left]
  apply lsumI_le
  intro k hk
  rw [P_mul_i hL hk]
  have hm := mem_closedOn.mp hk
  have hc := closed_branch hL hm.1 hm.2
  rw [← hc.1]
  exact Int.mul_le_mul_of_nonneg_left (had k hk)
    (Int.le_of_lt (cof_pos _ _ _ (fun j _ => hA.R_pos j)))

/-- **No adequate in-regime completion.** If the required current exceeds the rating,
`P * Imax < Σ_{closed} cof k * vmin k`, then no situation with those closed branches has every
closed branch adequate with the source current within its rating — whatever source law is
assumed, since only loads and balance are used. -/
theorem no_adequate_in_regime {A : Assembly ι σ} (hA : WellFormed A) {g : σ} {x : SwitchedSourceAssignment ι σ}
    (hL : Loads A g x) (vmin : ι → Int)
    (hreq : Pg A g x.switchSettings * A.Imax g <
      lsumI (closedOn A g x.switchSettings) (fun k => cof A.R (closedOn A g x.switchSettings) k * vmin k))
    (hin : x.it g ≤ A.Imax g) :
    ¬ ∀ k ∈ closedOn A g x.switchSettings, vmin k ≤ x.v k := by
  intro had
  have h1 := adequacy_requires_current hA hL vmin had
  have h2 := Int.mul_le_mul_of_nonneg_left hin (Int.le_of_lt (Pg_pos hA g x.switchSettings))
  omega

/-! ## Allowed joint settings -/

/-- Independent enablement: every joint setting is allowed. -/
abbrev Indep (_s : ι → Bool) : Prop := True

/-- At most `n` of the listed branches closed. -/
abbrev AtMost (bs : List ι) (n : Nat) (s : ι → Bool) : Prop := (bs.filter s).length ≤ n

/-- Branches `j` and `k` not both closed. -/
abbrev NotBoth (j k : ι) (s : ι → Bool) : Prop := ¬ (s j = true ∧ s k = true)

/-- The conduction steps of a joint setting, from the source terminal (`none`) to the far end of
each closed branch (`some k`). -/
def condRel (s : ι → Bool) : Option ι → Option ι → Prop :=
  fun a b => a = none ∧ ∃ k, b = some k ∧ s k = true

/-- No conduction step. -/
def condLo : Option ι → Option ι → Prop := fun _ _ => False

/-- Every possible conduction step. -/
def condHi : Option ι → Option ι → Prop := fun a b => a = none ∧ ∃ k, b = some k

/-- The joint constraint on step relations induced by an allowed-set of states. -/
def AllowedRel (Al : (ι → Bool) → Prop) (R : Option ι → Option ι → Prop) : Prop :=
  ∃ s, Al s ∧ ∀ a b, R a b ↔ condRel s a b

omit [DecidableEq ι] in
/-- **Allowed-sets as constrained families** (`Set.Icc lo hi ∩ {R | A R}`): the conduction relation
of a setting lies between no step and every step, and it is admitted by the joint constraint exactly
when the setting is allowed. This is the injectivity of `s ↦ condRel s`; the interval bound carries
no information, `condRel` is the same for every grouping (one source terminal `none`), and the
library example `BoundedFamily.Interlock` is not used. The content is the joint predicate, and it
supplies no actuation, persistence or history law. -/
theorem admitted_condRel_iff (Al : (ι → Bool) → Prop) (s : ι → Bool) :
    condRel s ∈ Set.Icc condLo condHi ∩ {R | AllowedRel Al R} ↔ Al s := by
  constructor
  · rintro ⟨-, t, ht, heq⟩
    have : t = s := by
      funext k
      have h := heq none (some k)
      cases hs : s k <;> cases htk : t k
      · rfl
      · exfalso
        have : condRel s none (some k) := h.mpr ⟨rfl, k, rfl, htk⟩
        obtain ⟨-, k', hk', hs'⟩ := this
        cases hk'; rw [hs] at hs'; cases hs'
      · exfalso
        have : condRel t none (some k) := h.mp ⟨rfl, k, rfl, hs⟩
        obtain ⟨-, k', hk', ht'⟩ := this
        cases hk'; rw [htk] at ht'; cases ht'
      · rfl
    rw [← this]; exact ht
  · intro h
    exact ⟨⟨fun _ _ hf => hf.elim, fun a b ⟨ha, k, hb, _⟩ => ⟨ha, k, hb⟩⟩, s, h, fun _ _ => Iff.rfl⟩

omit [DecidableEq ι] in
/-- Under the conduction relation of a setting, the far end of branch `k` is reached from the source
terminal exactly when `k` is closed. -/
theorem reach_condRel_iff (s : ι → Bool) (k : ι) :
    Relation.ReflTransGen (condRel s) none (some k) ↔ s k = true := by
  constructor
  · intro h
    have key : ∀ b, Relation.ReflTransGen (condRel s) none b →
        b = none ∨ ∃ k, b = some k ∧ s k = true := by
      intro b hb
      induction hb with
      | refl => exact Or.inl rfl
      | tail _ hst _ => exact Or.inr hst.2
    rcases key _ h with h1 | ⟨k', hk', hs⟩
    · cases h1
    · cases hk'; exact hs
  · intro h
    exact .tail .refl ⟨rfl, k, rfl, h⟩

/-! ## Statuses over families classified by their settings -/

omit [DecidableEq ι] [DecidableEq σ] in
/-- **Reduction of statuses to settings.** For a family of (completion, situation) pairs whose
membership forces a condition `Q` on the completion and the switch setting, a question that depends
only on them, and a witness for every pair satisfying `Q`, the entailed and mixed-answer statuses are
decided by `Q` alone. Instances then need only finite checks. This is the instance of the generic
`Cascade.Grain.status_of_represented` with `X = P × SwitchedSourceAssignment ι σ`, reading
`π (p, x) = (p, x.switchSettings)`, the represented coarse family `fun (p, s) => Q p s` and the coarse
question `Φ`. -/
theorem verdicts_of_classify {P : Type} {F : P × SwitchedSourceAssignment ι σ → Prop} {Q : P → (ι → Bool) → Prop}
    {φ : P × SwitchedSourceAssignment ι σ → Prop} {Φ : P → (ι → Bool) → Prop}
    (hF : ∀ q, F q → Q q.1 q.2.switchSettings) (hφ : ∀ q, F q → (φ q ↔ Φ q.1 q.2.switchSettings))
    (hex : ∀ p s, Q p s → ∃ x, F (p, x) ∧ x.switchSettings = s) :
    (QuestionStatus.Entailed F φ ↔ (∃ p s, Q p s) ∧ ∀ p s, Q p s → Φ p s) ∧
      (QuestionStatus.MixedAnswers F φ ↔ (∃ p s, Q p s ∧ Φ p s) ∧ ∃ p s, Q p s ∧ ¬ Φ p s) := by
  have h := Cascade.Grain.status_of_represented
    (π := fun q : P × SwitchedSourceAssignment ι σ => (q.1, q.2.switchSettings))
    (G := fun y : P × (ι → Bool) => Q y.1 y.2) (qc := fun y : P × (ι → Bool) => Φ y.1 y.2)
    (F := F) (q := φ) (fun q hq => hF q hq)
    (fun y hy => by
      obtain ⟨x, hx, hs⟩ := hex y.1 y.2 hy
      exact ⟨(y.1, x), hx, by simp [hs]⟩)
    (fun q hq => hφ q hq)
  refine ⟨?_, ?_⟩
  · rw [h.2.1]
    constructor
    · rintro ⟨⟨y, hy⟩, hall⟩
      exact ⟨⟨y.1, y.2, hy⟩, fun p s hQ => hall (p, s) hQ⟩
    · rintro ⟨⟨p, s, hQ⟩, hall⟩
      exact ⟨⟨(p, s), hQ⟩, fun y hy => hall y.1 y.2 hy⟩
  · rw [h.2.2.2]
    constructor
    · rintro ⟨⟨y, hy, h1⟩, ⟨y', hy', h2⟩⟩
      exact ⟨⟨y.1, y.2, hy, h1⟩, ⟨y'.1, y'.2, hy', h2⟩⟩
    · rintro ⟨⟨p, s, hQ, h1⟩, ⟨p', s', hQ', h2⟩⟩
      exact ⟨⟨(p, s), hQ, h1⟩, ⟨(p', s'), hQ', h2⟩⟩

/-! ## Reading off values in an instance -/

/-- The voltage of a closed branch is the terminal potential difference of its source. -/
theorem v_of_closed {A : Assembly ι σ} (hA : WellFormed A) {x : SwitchedSourceAssignment ι σ} (hx : Joint A x)
    {k : ι} (hk : x.switchSettings k = true) : x.v k = x.vt (A.src k) :=
  (closed_branch (hx _).2 (mem_members_src hA k) hk).1

/-- The voltage of an open branch's resistor is zero. -/
theorem v_of_open {A : Assembly ι σ} (hA : WellFormed A) {x : SwitchedSourceAssignment ι σ} (hx : Joint A x)
    {k : ι} (hk : x.switchSettings k = false) : x.v k = 0 :=
  (open_branch (hx _).2 (mem_members_src hA k) hk).2.1

/-- `P * I = vt * S` for every situation of a group. -/
theorem it_formula {A : Assembly ι σ} {g : σ} {x : SwitchedSourceAssignment ι σ} (hx : GroupLaw A g x) :
    Pg A g x.switchSettings * x.it g = x.vt g * Sg A g x.switchSettings := by
  rw [it_eq_closed_sum hx.2, ← lsumI_mul_left, Sg, ← lsumI_mul_left]
  exact lsumI_congr _ _ _ (fun k hk => by rw [P_mul_i hx.2 hk, Int.mul_comm])

/-- **Terminal value from the formula.** In an instance it suffices to check `N * V = E * P`
for the computed `N` and `P`. -/
theorem vt_value {A : Assembly ι σ} (hA : WellFormed A) {x : SwitchedSourceAssignment ι σ} (hx : Joint A x)
    {s : ι → Bool} (hs : x.switchSettings = s) (g : σ) {V : Int}
    (h : Ng A g s * V = A.E g * Pg A g s) : x.vt g = V := by
  subst hs; exact (vt_eq_iff hA (hx g) V).mpr h

/-- **Source current from the formula**: given the terminal value, check `P * I = V * S`. -/
theorem it_value {A : Assembly ι σ} (hA : WellFormed A) {x : SwitchedSourceAssignment ι σ} (hx : Joint A x)
    {s : ι → Bool} (hs : x.switchSettings = s) (g : σ) {V I : Int} (hV : x.vt g = V)
    (h : Pg A g s * I = V * Sg A g s) : x.it g = I := by
  subst hs
  have := it_formula (hx g)
  rw [hV, ← h] at this
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Pg_pos hA g x.switchSettings)) this

/-- **Existence from divisibility at every source**: the instance check for nonemptiness. -/
theorem exists_joint_of_dvd {A : Assembly ι σ} (hA : WellFormed A) (s : ι → Bool)
    (h : ∀ g, Ng A g s ∣ A.E g * Pg A g s ∧
      ∀ k ∈ closedOn A g s, Ng A g s ∣ A.E g * cof A.R (closedOn A g s) k) :
    ∃ x, Joint A x ∧ x.switchSettings = s :=
  (exists_joint_iff_groups hA s).mpr (fun g => (exists_group_iff hA g s).mpr (h g))

/-- The terminal value computed from the formula (`E * P / N`). -/
def vtOf (A : Assembly ι σ) (g : σ) (s : ι → Bool) : Int := A.E g * Pg A g s / Ng A g s

/-- The source current computed from the formula (`vt * S / P`). -/
def itOf (A : Assembly ι σ) (g : σ) (s : ι → Bool) : Int := vtOf A g s * Sg A g s / Pg A g s

theorem vt_eq_vtOf {A : Assembly ι σ} (hA : WellFormed A) {x : SwitchedSourceAssignment ι σ} (hx : Joint A x)
    (g : σ) : x.vt g = vtOf A g x.switchSettings :=
  (Int.ediv_eq_of_eq_mul_right (Int.ne_of_gt (Ng_pos hA g x.switchSettings))
    (solution_formula hA (hx g)).1.symm).symm

theorem it_eq_itOf {A : Assembly ι σ} (hA : WellFormed A) {x : SwitchedSourceAssignment ι σ} (hx : Joint A x)
    (g : σ) : x.it g = itOf A g x.switchSettings := by
  unfold itOf
  rw [← vt_eq_vtOf hA hx g]
  exact (Int.ediv_eq_of_eq_mul_right (Int.ne_of_gt (Pg_pos hA g x.switchSettings))
    (it_formula (hx g)).symm).symm

/-- Every enabled branch receives at least its requirement, read in the setting. -/
abbrev AdequateOf (A : Assembly ι σ) (vmin : ι → Int) (s : ι → Bool) : Prop :=
  ∀ k, s k = true → vmin k ≤ vtOf A (A.src k) s

theorem adequate_iff {A : Assembly ι σ} (hA : WellFormed A) {x : SwitchedSourceAssignment ι σ} (hx : Joint A x)
    (vmin : ι → Int) :
    (∀ k, x.switchSettings k = true → vmin k ≤ x.v k) ↔ AdequateOf A vmin x.switchSettings := by
  constructor
  · intro h k hk; rw [← vt_eq_vtOf hA hx, ← v_of_closed hA hx hk]; exact h k hk
  · intro h k hk; rw [v_of_closed hA hx hk, vt_eq_vtOf hA hx]; exact h k hk

/-- The regime test, read in the setting. -/
abbrev InRegimeOf (A : Assembly ι σ) (s : ι → Bool) : Prop :=
  ∀ g, 0 ≤ itOf A g s ∧ itOf A g s ≤ A.Imax g

theorem inRegime_iff {A : Assembly ι σ} (hA : WellFormed A) {x : SwitchedSourceAssignment ι σ} (hx : Joint A x) :
    InRegime A x ↔ InRegimeOf A x.switchSettings := by
  unfold InRegime InRegimeOf
  constructor
  · intro h g; rw [← it_eq_itOf hA hx g]; exact h g
  · intro h g; rw [it_eq_itOf hA hx g]; exact h g

/-- **Transfer at a setting.** If the setting `s` is in regime (checked in the setting, `InRegimeOf`),
the licensed and the unconditional families at `s` are the same family, so every status over one
is the status over the other. -/
theorem licensed_state_eq {A : Assembly ι σ} (hA : WellFormed A) {s : ι → Bool}
    (hreg : InRegimeOf A s) :
    (fun x => Licensed A x ∧ x.switchSettings = s) = (fun x => Joint A x ∧ x.switchSettings = s) := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨h, _⟩, hs⟩; exact ⟨h, hs⟩
  · rintro ⟨h, hs⟩
    refine ⟨⟨h, (inRegime_iff hA h).mpr ?_⟩, hs⟩
    rw [hs]; exact hreg

/-- The licensed family of situations whose joint setting is allowed by `Al`. -/
def LFam (A : Assembly ι σ) (Al : (ι → Bool) → Prop) (x : SwitchedSourceAssignment ι σ) : Prop :=
  Licensed A x ∧ Al x.switchSettings

/-- **Transfer for allowed-set families.** If every allowed setting is in regime, the licensed and the
unconditional allowed-set families coincide; a licensed situation is always an unconditional one. -/
theorem lfam_eq_fam {A : Assembly ι σ} (hA : WellFormed A) {Al : (ι → Bool) → Prop}
    (hreg : ∀ s, Al s → InRegimeOf A s) : LFam A Al = Fam A Al := by
  funext x
  apply propext
  constructor
  · rintro ⟨⟨h, _⟩, hal⟩; exact ⟨h, hal⟩
  · rintro ⟨h, hal⟩; exact ⟨⟨h, (inRegime_iff hA h).mpr (hreg _ hal)⟩, hal⟩

omit [DecidableEq ι] in
theorem lfam_sub_fam (A : Assembly ι σ) (Al : (ι → Bool) → Prop) :
    (LFam A Al) ≤ (Fam A Al) := fun _ h => ⟨h.1.1, h.2⟩

omit [DecidableEq ι] in
/-- **Family statuses reduce to settings.** For an allowed-set family, a question that depends on a
joint situation only through its setting has the status decided over the allowed settings, provided
every allowed setting has a joint situation. -/
theorem fam_verdicts {A : Assembly ι σ} {Al : (ι → Bool) → Prop} {φ : SwitchedSourceAssignment ι σ → Prop}
    {Φ : (ι → Bool) → Prop} (hφ : ∀ x, Joint A x → (φ x ↔ Φ x.switchSettings))
    (hex : ∀ s, Al s → ∃ x, Joint A x ∧ x.switchSettings = s) :
    (QuestionStatus.Entailed (Fam A Al) φ ↔ (∃ s, Al s) ∧ ∀ s, Al s → Φ s) ∧
      (QuestionStatus.Excluded (Fam A Al) φ ↔ (∃ s, Al s) ∧ ∀ s, Al s → ¬ Φ s) ∧
      (QuestionStatus.MixedAnswers (Fam A Al) φ ↔ (∃ s, Al s ∧ Φ s) ∧ ∃ s, Al s ∧ ¬ Φ s) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨⟨x, hx, hal⟩, hall⟩
    refine ⟨⟨x.switchSettings, hal⟩, fun s hs => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hex s hs
    exact (hφ y hy).mp (hall y ⟨hy, hs⟩)
  · rintro ⟨⟨s, hs⟩, hall⟩
    obtain ⟨y, hy, rfl⟩ := hex s hs
    exact ⟨⟨y, hy, hs⟩, fun x hx => (hφ x hx.1).mpr (hall _ hx.2)⟩
  · rintro ⟨⟨x, hx, hal⟩, hall⟩
    refine ⟨⟨x.switchSettings, hal⟩, fun s hs h => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hex s hs
    exact hall y ⟨hy, hs⟩ ((hφ y hy).mpr h)
  · rintro ⟨⟨s, hs⟩, hall⟩
    obtain ⟨y, hy, rfl⟩ := hex s hs
    exact ⟨⟨y, hy, hs⟩, fun x hx h => hall _ hx.2 ((hφ x hx.1).mp h)⟩
  · rintro ⟨⟨x, hx, h1⟩, ⟨x', hx', h2⟩⟩
    exact ⟨⟨x.switchSettings, hx.2, (hφ x hx.1).mp h1⟩, ⟨x'.switchSettings, hx'.2, fun h => h2 ((hφ x' hx'.1).mpr h)⟩⟩
  · rintro ⟨⟨s, hs, h1⟩, ⟨s', hs', h2⟩⟩
    obtain ⟨y, hy, rfl⟩ := hex s hs
    obtain ⟨y', hy', rfl⟩ := hex s' hs'
    exact ⟨⟨y, ⟨hy, hs⟩, (hφ y hy).mpr h1⟩, ⟨y', ⟨hy', hs'⟩, fun h => h2 ((hφ y' hy').mp h)⟩⟩

/-- The integrality check of `exists_joint_of_dvd`, as one decidable condition on a setting. -/
abbrev Representable (A : Assembly ι σ) (s : ι → Bool) (gs : List σ) : Prop :=
  ∀ g ∈ gs, Ng A g s ∣ A.E g * Pg A g s ∧
    ∀ k ∈ closedOn A g s, Ng A g s ∣ A.E g * cof A.R (closedOn A g s) k

/-- Sources with no attached branch need no check (their group is `vt = E`, `it = 0`). -/
theorem exists_joint_of_representable {A : Assembly ι σ} (hA : WellFormed A) (s : ι → Bool)
    (gs : List σ) (hgs : ∀ g, g ∈ gs ∨ members A g = []) (h : Representable A s gs) :
    ∃ x, Joint A x ∧ x.switchSettings = s := by
  refine exists_joint_of_dvd hA s (fun g => ?_)
  rcases hgs g with hg | hg
  · exact h g hg
  · have hc : closedOn A g s = [] := by unfold closedOn; rw [hg]; rfl
    refine ⟨?_, fun k hk => by rw [hc] at hk; cases hk⟩
    unfold Ng Sg Pg; rw [hc]
    exact ⟨A.E g, by simp [prodR, lsumI]⟩

/-! ## Use 1: two branches on one source or on two sources

Convention: `U = 2` (a resistance number is half-ohms) and `D = 5850` (a voltage number is
`1/5850` volt), so a current number is `1/2925` ampere. Supplied data: emf 12 V (`70200`), internal
resistance 0.5 Ω (`1`), rating 5 A (`14625`) for every source; branch resistances 12 Ω (`24`) and
6 Ω (`12`); requirements 11 V (`64350`) and 10.5 V (`61425`). At this grain every setting of both
groupings is representable (`two_representable`). -/

namespace TwoBranch

/-- How the two branches are attached: both to source `0`, or each to its own source. -/
inductive Grouping
  | common
  | separate
  deriving DecidableEq

/-- Attachment map of a grouping. -/
def srcOf : Grouping → Fin 2 → Fin 2
  | .common, _ => 0
  | .separate, k => k

/-- The two-branch assembly for a grouping. -/
def A (p : Grouping) : Assembly (Fin 2) (Fin 2) where
  branches := [0, 1]
  src := srcOf p
  E := fun _ => 70200
  r := fun _ => 1
  R := fun k => if k = 0 then 24 else 12
  Imax := fun _ => 14625

/-- Requirements of the branches. -/
def vmin : Fin 2 → Int := fun k => if k = 0 then 64350 else 61425

theorem wf (p : Grouping) : WellFormed (A p) := by
  cases p <;> exact ⟨by decide, by decide, by decide, by decide⟩

/-! A setting of the two branches is a vector `![a, b] : Fin 2 → Bool` (branch `0` in setting `a`,
branch `1` in setting `b`); every setting is of this form (`Cascade.Propagation.cfg2_eta`). -/

theorem two_representable (p : Grouping) (a b : Bool) :
    ∃ x, Joint (A p) x ∧ x.switchSettings = ![a, b] :=
  exists_joint_of_representable (wf p) _ [0, 1] (fun g => Or.inl (by
    match g with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp)) (by cases p <;> cases a <;> cases b <;> decide)

/-- Every setting of every grouping has a unique joint situation. -/
theorem two_exists_unique (p : Grouping) (s : Fin 2 → Bool) :
    ∃ x, Joint (A p) x ∧ x.switchSettings = s ∧ ∀ y, Joint (A p) y → y.switchSettings = s → y = x := by
  obtain ⟨x, hx, hs⟩ := two_representable p (s 0) (s 1)
  rw [← Cascade.Propagation.cfg2_eta] at hs
  exact ⟨x, hx, hs, fun y hy hys => joint_unique (wf p) hy hx (hys.trans hs.symm)⟩

/-- The situations of grouping `p` in setting `s`. -/
def Fs (p : Grouping) (s : Fin 2 → Bool) (x : SwitchedSourceAssignment (Fin 2) (Fin 2)) : Prop :=
  Joint (A p) x ∧ x.switchSettings = s

/-- Branch `k` receives at least its requirement. -/
def adeq (k : Fin 2) (x : SwitchedSourceAssignment (Fin 2) (Fin 2)) : Prop := vmin k ≤ x.v k

/-- **Values, read from the formula.** Common source, branch 0 alone: 11.52 V (`67392`) at
0.96 A (`2808`); branch 1 alone: 144/13 V (`64800`) at 24/13 A (`5400`); both: 32/3 V (`62400`)
at 8/3 A (`7800`). Separate sources, both enabled: 11.52 V and 144/13 V. -/
theorem two_values (x : SwitchedSourceAssignment (Fin 2) (Fin 2)) :
    (Fs .common (![true, false]) x → x.v 0 = 67392 ∧ x.it 0 = 2808) ∧
    (Fs .common (![false, true]) x → x.v 1 = 64800 ∧ x.it 0 = 5400) ∧
    (Fs .common (![true, true]) x → x.v 0 = 62400 ∧ x.v 1 = 62400 ∧ x.it 0 = 7800) ∧
    (Fs .separate (![true, true]) x → x.v 0 = 67392 ∧ x.v 1 = 64800) := by
  refine ⟨fun ⟨hx, hs⟩ => ?_, fun ⟨hx, hs⟩ => ?_, fun ⟨hx, hs⟩ => ?_, fun ⟨hx, hs⟩ => ?_⟩
  · have h0 : x.switchSettings 0 = true := by rw [hs]; rfl
    have hv := vt_value (wf _) hx hs 0 (V := 67392) (by decide)
    refine ⟨by rw [v_of_closed (wf _) hx h0]; exact hv, it_value (wf _) hx hs 0 hv (by decide)⟩
  · have h1 : x.switchSettings 1 = true := by rw [hs]; rfl
    have hv := vt_value (wf _) hx hs 0 (V := 64800) (by decide)
    refine ⟨by rw [v_of_closed (wf _) hx h1]; exact hv, it_value (wf _) hx hs 0 hv (by decide)⟩
  · have h0 : x.switchSettings 0 = true := by rw [hs]; rfl
    have h1 : x.switchSettings 1 = true := by rw [hs]; rfl
    have hv := vt_value (wf _) hx hs 0 (V := 62400) (by decide)
    refine ⟨by rw [v_of_closed (wf _) hx h0]; exact hv, by rw [v_of_closed (wf _) hx h1]; exact hv,
      it_value (wf _) hx hs 0 hv (by decide)⟩
  · have h0 : x.switchSettings 0 = true := by rw [hs]; rfl
    have h1 : x.switchSettings 1 = true := by rw [hs]; rfl
    refine ⟨by rw [v_of_closed (wf _) hx h0]; exact vt_value (wf _) hx hs 0 (by decide),
      by rw [v_of_closed (wf _) hx h1]; exact vt_value (wf _) hx hs 1 (by decide)⟩

theorem fs_nonempty (p : Grouping) (a b : Bool) : ∃ x, Fs p (![a, b]) x := two_representable p a b

/-- **In-regime coupling contrast.** On one source each branch alone is adequate; with both enabled
branch 0 is inadequate (32/3 V < 11 V) while the source current, 8/3 A, is within the 5 A
rating; on separate sources both enabled branches are adequate. -/
theorem coupling_contrast :
    QuestionStatus.Entailed (Fs .common (![true, false])) (adeq 0) ∧
    QuestionStatus.Entailed (Fs .common (![false, true])) (adeq 1) ∧
    QuestionStatus.Excluded (Fs .common (![true, true])) (adeq 0) ∧
    QuestionStatus.Entailed (Fs .common (![true, true])) (adeq 1) ∧
    QuestionStatus.Entailed (Fs .common (![true, true])) (InRegime (A .common)) ∧
    QuestionStatus.Entailed (Fs .separate (![true, true])) (fun x => adeq 0 x ∧ adeq 1 x) := by
  refine ⟨⟨fs_nonempty _ _ _, fun x hx => ?_⟩, ⟨fs_nonempty _ _ _, fun x hx => ?_⟩,
    ⟨fs_nonempty _ _ _, fun x hx => ?_⟩, ⟨fs_nonempty _ _ _, fun x hx => ?_⟩,
    ⟨fs_nonempty _ _ _, fun x hx => ?_⟩, ⟨fs_nonempty _ _ _, fun x hx => ?_⟩⟩
  · have := ((two_values x).1 hx).1; unfold adeq vmin; rw [this]; decide
  · have := ((two_values x).2.1 hx).1; unfold adeq vmin; rw [this]; decide
  · have := ((two_values x).2.2.1 hx).1; unfold adeq vmin; rw [this]; decide
  · have := ((two_values x).2.2.1 hx).2.1; unfold adeq vmin; rw [this]; decide
  · rw [inRegime_iff (wf _) hx.1, hx.2]; decide
  · have := (two_values x).2.2.2 hx
    show vmin 0 ≤ x.v 0 ∧ vmin 1 ≤ x.v 1
    rw [this.1, this.2]; decide

/-- Enabling branch 1 next to branch 0 on the common source lowers branch 0's voltage: an instance
of `enable_strictly_lowers`, with no arithmetic. -/
theorem enabling_lowers_common {x y : SwitchedSourceAssignment (Fin 2) (Fin 2)} (hx : Fs .common (![true, false]) x)
    (hy : Fs .common (![true, true]) y) : y.v 0 < x.v 0 := by
  have h := enable_strictly_lowers (wf .common) hx.1 hy.1 (j := 1)
    (by rw [hx.2]; rfl) (by rw [hy.2]; rfl)
    (fun k hk => by rw [hx.2, hy.2]; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact absurd rfl hk)
    (by decide) (by decide)
  exact h.2 0 (mem_members_src (wf _) 0) (by rw [hx.2]; rfl)

/-- On separate sources, enabling branch 1 leaves branch 0's group unchanged: an instance of
`other_source_unaffected`. -/
theorem enabling_unaffected_separate {x y : SwitchedSourceAssignment (Fin 2) (Fin 2)}
    (hx : Fs .separate (![true, false]) x) (hy : Fs .separate (![true, true]) y) :
    x.v 0 = y.v 0 ∧ x.vt 0 = y.vt 0 :=
  have h := other_source_unaffected (wf .separate) hx.1 hy.1 (j := 1) (g := 0)
    (fun k hk => by rw [hx.2, hy.2]; match k with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact absurd rfl hk)
    (by decide)
  ⟨((h.2.2) 0 (mem_members_src (wf _) 0)).2.1, h.1⟩

/-- Every enabled branch adequate, as a question about a joint situation. -/
def allAdeq (x : SwitchedSourceAssignment (Fin 2) (Fin 2)) : Prop := ∀ k, x.switchSettings k = true → vmin k ≤ x.v k

theorem allAdeq_iff (p : Grouping) (x : SwitchedSourceAssignment (Fin 2) (Fin 2)) (hx : Joint (A p) x) :
    allAdeq x ↔ AdequateOf (A p) vmin (![x.switchSettings 0, x.switchSettings 1]) := by
  rw [← Cascade.Propagation.cfg2_eta]; exact adequate_iff (wf p) hx vmin

theorem fam_hex (p : Grouping) (Al : (Fin 2 → Bool) → Prop) :
    ∀ s, Al s → ∃ x, Joint (A p) x ∧ x.switchSettings = s := fun s _ => by
  obtain ⟨x, hx, hs⟩ := two_representable p (s 0) (s 1)
  exact ⟨x, hx, by rw [hs, ← Cascade.Propagation.cfg2_eta]⟩

/-- **Allowed-set versus independent enablement (common source).** Under the interlock "not both
enabled" every allowed situation has every enabled branch adequate; under independent enablement
the same question is open. The interlock does not determine which allowed setting holds: "branch 0
is enabled" is open over the interlocked family. -/
theorem interlock_contrast :
    QuestionStatus.Entailed (Fam (A .common) (NotBoth 0 1)) allAdeq ∧
    QuestionStatus.MixedAnswers (Fam (A .common) Indep) allAdeq ∧
    QuestionStatus.MixedAnswers (Fam (A .common) (NotBoth 0 1)) (fun x => x.switchSettings 0 = true) := by
  have hφ : ∀ x, Joint (A .common) x → (allAdeq x ↔ AdequateOf (A .common) vmin x.switchSettings) :=
    fun x hx => by rw [allAdeq_iff .common x hx, ← Cascade.Propagation.cfg2_eta]
  refine ⟨((fam_verdicts hφ (fam_hex .common _)).1).mpr ⟨⟨![false, false], by decide⟩, ?_⟩,
    ((fam_verdicts hφ (fam_hex .common _)).2.2).mpr
      ⟨⟨![true, false], trivial, by decide⟩, ⟨![true, true], trivial, by decide⟩⟩,
    ((fam_verdicts (Φ := fun s => s 0 = true) (fun _ _ => Iff.rfl) (fam_hex .common _)).2.2).mpr
      ⟨⟨![true, false], by decide, rfl⟩, ⟨![false, false], by decide, by decide⟩⟩⟩
  intro s hs
  rw [Cascade.Propagation.cfg2_eta s] at hs ⊢
  revert hs
  cases s 0 <;> cases s 1 <;> decide

/-- **The interlock as a constrained family** (`Set.Icc lo hi ∩ {R | A R}`): the conduction relation of
a setting is admitted under "not both" exactly for the three allowed settings, and the full hull
(both conducting) is not admitted. This uses the constrained family through the injectivity statement
`admitted_condRel_iff`; the library example `BoundedFamily.Interlock` is not used. -/
theorem interlock_admitted :
    (∀ s, condRel s ∈ Set.Icc condLo condHi ∩ {R | AllowedRel (NotBoth (0 : Fin 2) 1) R} ↔ NotBoth 0 1 s) ∧
    ¬ condRel (fun _ => true) ∈ Set.Icc condLo condHi ∩ {R | AllowedRel (NotBoth (0 : Fin 2) 1) R} :=
  ⟨fun s => admitted_condRel_iff _ s,
    fun h => ((admitted_condRel_iff _ _).mp h) ⟨rfl, rfl⟩⟩

/-! ### The same statuses over the licensed family -/

/-- Every setting of either grouping is within the rating (largest source current 8/3 A). -/
theorem two_all_in_regime (p : Grouping) (s : Fin 2 → Bool) : InRegimeOf (A p) s := by
  have hs : s = ![s 0, s 1] := by
    funext k
    match k with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  rw [hs]
  cases p <;> cases s 0 <;> cases s 1 <;> decide

/-- **The in-regime coupling contrast over the licensed family.** Every setting is in regime
(`two_all_in_regime`), so the licensed situations of grouping `p` in setting `s` are exactly
`Fs p s` (`licensed_state_eq`), and the statuses are those of `coupling_contrast`. -/
theorem coupling_contrast_licensed :
    QuestionStatus.Entailed (Fs .common (![true, false])) (adeq 0) ∧
    QuestionStatus.Entailed (Fs .common (![false, true])) (adeq 1) ∧
    QuestionStatus.Excluded (Fs .common (![true, true])) (adeq 0) ∧
    QuestionStatus.Entailed (Fs .common (![true, true])) (adeq 1) ∧
    QuestionStatus.Entailed (Fs .separate (![true, true])) (fun x => adeq 0 x ∧ adeq 1 x) := by
  have h := coupling_contrast
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- **The interlock statuses over the licensed family**, transferred from `interlock_contrast` by
`lfam_eq_fam`. -/
theorem interlock_contrast_licensed :
    QuestionStatus.Entailed (LFam (A .common) (NotBoth 0 1)) allAdeq ∧
    QuestionStatus.MixedAnswers (LFam (A .common) Indep) allAdeq ∧
    QuestionStatus.MixedAnswers (LFam (A .common) (NotBoth 0 1)) (fun x => x.switchSettings 0 = true) := by
  rw [lfam_eq_fam (wf _) (fun s _ => two_all_in_regime _ s),
    lfam_eq_fam (wf _) (fun s _ => two_all_in_regime _ s)]
  exact interlock_contrast

end TwoBranch

/-! ## Use 1, loads above the rating: the regime boundary

The same two-branch construction with the branch resistances 4 Ω and 2 Ω and requirements 10 V
and 8 V, at `U = 2`, `D = 330` (emf `3960`, internal resistance `1`, rating `825`, resistances `8`
and `4`, requirements `3300` and `2640`). Each branch alone is adequate within the rating. With both
enabled on one source the unconditional linear law has the unique solution 96/11 V at 72/11 A,
above the 5 A rating: that number is an extrapolation of the law outside its regime, not a
licensed prediction. -/

namespace TwoBranchOverRating

/-- The common-source assembly with the loads 4 Ω and 2 Ω. -/
def A : Assembly (Fin 2) (Fin 2) where
  branches := [0, 1]
  src := fun _ => 0
  E := fun _ => 3960
  r := fun _ => 1
  R := fun k => if k = 0 then 8 else 4
  Imax := fun _ => 825

def vmin : Fin 2 → Int := fun k => if k = 0 then 3300 else 2640

theorem wf : WellFormed A := ⟨by decide, by decide, by decide, by decide⟩

theorem representable (a b : Bool) : ∃ x, Joint A x ∧ x.switchSettings = ![a, b] :=
  exists_joint_of_representable wf _ [0] (fun g => by
    rcases Coarsening.ContextErasure.Examples.fin2_cases g with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by decide)) (by cases a <;> cases b <;> decide)

/-- Each branch alone: adequate and within the rating (32/3 V at 8/3 A; 48/5 V at 24/5 A). -/
theorem alone_adequate_in_regime :
    (∀ x, Joint A x → x.switchSettings = ![true, false] → vmin 0 ≤ x.v 0 ∧ InRegime A x) ∧
    (∀ x, Joint A x → x.switchSettings = ![false, true] → vmin 1 ≤ x.v 1 ∧ InRegime A x) := by
  refine ⟨fun x hx hs => ⟨?_, ?_⟩, fun x hx hs => ⟨?_, ?_⟩⟩
  · rw [v_of_closed wf hx (by rw [hs]; rfl), vt_eq_vtOf wf hx, hs]; decide
  · rw [inRegime_iff wf hx, hs]; decide
  · rw [v_of_closed wf hx (by rw [hs]; rfl), vt_eq_vtOf wf hx, hs]; decide
  · rw [inRegime_iff wf hx, hs]; decide

/-- **(ii) The extrapolated number (unconditional model only).** Under the unconditional linear
law (`Joint`) the both-enabled situation is unique, with terminal value 96/11 V (`2880`) and
source current 72/11 A (`1080`), above the rating. This is a fact of the extrapolating model; the
situation is not licensed (`extrapolated_not_licensed`). -/
theorem extrapolated (x : SwitchedSourceAssignment (Fin 2) (Fin 2)) (hx : Joint A x) (hs : x.switchSettings = ![true, true]) :
    x.vt 0 = 2880 ∧ x.it 0 = 1080 ∧ ¬ x.it 0 ≤ A.Imax 0 := by
  have hv := vt_value wf hx hs 0 (V := 2880) (by decide)
  have hi := it_value wf hx hs 0 hv (I := 1080) (by decide)
  exact ⟨hv, hi, by rw [hi]; decide⟩

theorem extrapolated_not_licensed (x : SwitchedSourceAssignment (Fin 2) (Fin 2)) (hx : Joint A x)
    (hs : x.switchSettings = ![true, true]) : ¬ Licensed A x :=
  fun h => (extrapolated x hx hs).2.2 (h.2 0).2

/-- **(i) No licensed steady solution.** The licensed family has no situation with both branches
enabled. -/
theorem no_licensed_solution : ¬ ∃ y, Licensed A y ∧ y.switchSettings = ![true, true] := by
  obtain ⟨x, hx, hs⟩ := representable true true
  rw [← hs]
  exact licensed_empty_of_over wf hx (extrapolated x hx hs).2.2

/-- The same, for the regime-conditional law restricted to the regime. -/
theorem no_conditional_in_regime_solution :
    ¬ ∃ y, JointC A y ∧ InRegime A y ∧ y.switchSettings = ![true, true] := by
  obtain ⟨x, hx, hs⟩ := representable true true
  rw [← hs]
  exact no_in_regime_solution wf hx (extrapolated x hx hs).2.2

/-- **No adequate completion within the rating, from loads and balance alone.** Adequacy of both
enabled branches needs `I ≥ 10/4 + 8/2 = 13/2` A, more than the rating; this uses no source law,
so it holds under the conditional law, the unconditional law, or any other source law. -/
theorem no_adequate_within_rating (y : SwitchedSourceAssignment (Fin 2) (Fin 2)) (hL : Loads A 0 y)
    (hs : y.switchSettings = ![true, true]) (hin : y.it 0 ≤ A.Imax 0) :
    ¬ (vmin 0 ≤ y.v 0 ∧ vmin 1 ≤ y.v 1) := by
  rintro ⟨h0, h1⟩
  refine no_adequate_in_regime wf hL vmin (by rw [hs]; decide) hin ?_
  rw [hs]
  intro k hk
  match k with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

/-- A situation with both branches enabled at 3000 (≈ 9.09 V), satisfying the loads and balance,
with source current 1125 (above the rating). -/
def yAlt : SwitchedSourceAssignment (Fin 2) (Fin 2) where
  switchSettings := ![true, true]
  vt := fun g => if g = 0 then 3000 else 3960
  it := fun g => if g = 0 then 1125 else 0
  w := fun _ => 0
  v := fun _ => 3000
  i := fun k => if k = 0 then 375 else 750

theorem yAlt_jointC : JointC A yAlt := by
  intro g
  rcases Coarsening.ContextErasure.Examples.fin2_cases g with rfl | rfl
  · refine ⟨fun h => absurd h.2 (by decide), (loads_iff A 0 yAlt).mpr ⟨by decide, by decide⟩⟩
  · refine ⟨fun _ => show A.E 1 - yAlt.vt 1 = A.r 1 * yAlt.it 1 by decide,
        (loads_iff A 1 yAlt).mpr ⟨by decide, by decide⟩⟩

/-- **What the regime-conditional law alone leaves undetermined (both enabled).** `JointC` asserts the
source law only for in-regime currents and nothing outside: among `JointC` situations with both
branches enabled the terminal value is open (the extrapolated `2880` and `3000` are both admitted).
This is a property of a conditional law with no complementary law outside the regime; it is not
specific to over-rating settings (`conditional_vt_open_alone`). It is not a statement about device
behaviour above the rating (trip, collapse, damage or another steady state), which no definition
here represents. -/
theorem conditional_vt_open_both :
    QuestionStatus.MixedAnswers (fun y => JointC A y ∧ y.switchSettings = ![true, true]) (fun y => y.vt 0 = 2880) := by
  obtain ⟨x, hx, hs⟩ := representable true true
  exact ⟨⟨x, ⟨jointC_of_joint hx, hs⟩, (extrapolated x hx hs).1⟩,
    ⟨yAlt, ⟨yAlt_jointC, rfl⟩, by decide⟩⟩

/-- Branch 0 alone, with an over-rating current 1000 at 8000: it satisfies the loads, and the
conditional law asserts nothing for it. -/
def yAltAlone : SwitchedSourceAssignment (Fin 2) (Fin 2) where
  switchSettings := ![true, false]
  vt := fun g => if g = 0 then 8000 else 3960
  it := fun g => if g = 0 then 1000 else 0
  w := fun k => if k = 0 then 0 else 8000
  v := fun k => if k = 0 then 8000 else 0
  i := fun k => if k = 0 then 1000 else 0

theorem yAltAlone_jointC : JointC A yAltAlone := by
  intro g
  rcases Coarsening.ContextErasure.Examples.fin2_cases g with rfl | rfl
  · refine ⟨fun h => absurd h.2 (by decide), (loads_iff A 0 yAltAlone).mpr ⟨by decide, by decide⟩⟩
  · refine ⟨fun _ => show A.E 1 - yAltAlone.vt 1 = A.r 1 * yAltAlone.it 1 by decide,
        (loads_iff A 1 yAltAlone).mpr ⟨by decide, by decide⟩⟩

/-- **The same indeterminacy at an in-regime setting.** Branch 0 alone has the licensed value
32/3 V (`3520`, within the rating); over `JointC` its terminal value is nonetheless open, because a
situation with an over-rating current (`yAltAlone`) is not excluded. Licensed answers therefore
come from `Licensed`, not from `JointC` alone. -/
theorem conditional_vt_open_alone :
    QuestionStatus.MixedAnswers (fun y => JointC A y ∧ y.switchSettings = ![true, false]) (fun y => y.vt 0 = 3520) := by
  obtain ⟨x, hx, hs⟩ := representable true false
  have hv : x.vt 0 = 3520 := vt_value wf hx hs 0 (by decide)
  exact ⟨⟨x, ⟨jointC_of_joint hx, hs⟩, hv⟩, ⟨yAltAlone, ⟨yAltAlone_jointC, rfl⟩, by decide⟩⟩

end TwoBranchOverRating

/-! ## Use 2: three branches, five groupings

The same construction with three branches (12 Ω, 6 Ω, 4 Ω; requirements 11 V, 10.5 V, 10 V) and
every attachment of the branches to up to three sources: all on one source, each on its own, and
the three mixed groupings. Convention `U = 2`, `D = 1187550`: emf `14250600`, internal resistance
`1`, rating `2968875`, resistances `24`, `12`, `8`, requirements `13063050`, `12469275`,
`11875500`. At this grain every setting of every grouping is representable. -/

namespace ThreeBranch

/-- Attachments of the three branches (`a12b3`: branches 0 and 1 on source 0, branch 2 on
source 1; similarly for the others). -/
inductive Grouping
  | common
  | separate
  | a12b3
  | a13b2
  | a23b1
  deriving DecidableEq

def srcOf : Grouping → Fin 3 → Fin 3
  | .common, _ => 0
  | .separate, k => k
  | .a12b3, k => if k = 2 then 1 else 0
  | .a13b2, k => if k = 1 then 1 else 0
  | .a23b1, k => if k = 0 then 1 else 0

def A (p : Grouping) : Assembly (Fin 3) (Fin 3) where
  branches := [0, 1, 2]
  src := srcOf p
  E := fun _ => 14250600
  r := fun _ => 1
  R := fun k => if k = 0 then 24 else if k = 1 then 12 else 8
  Imax := fun _ => 2968875

def vmin : Fin 3 → Int := fun k => if k = 0 then 13063050 else if k = 1 then 12469275 else 11875500

theorem wf (p : Grouping) : WellFormed (A p) := by
  cases p <;> exact ⟨by decide, by decide, by decide, by decide⟩

/-! A setting of the three branches is a vector `![a, b, c] : Fin 3 → Bool`. -/

theorem st_eta (s : Fin 3 → Bool) : s = ![s 0, s 1, s 2] := by
  funext k
  rcases Coarsening.ContextErasure.Examples.fin3_cases k with rfl | rfl | rfl <;> rfl

theorem forall_st (P : (Fin 3 → Bool) → Prop) : (∀ s, P s) ↔ ∀ a b c, P (![a, b, c]) :=
  ⟨fun h a b c => h _, fun h s => by rw [st_eta s]; exact h _ _ _⟩

theorem forall_grouping (P : Grouping → Prop) :
    (∀ p, P p) ↔ P .common ∧ P .separate ∧ P .a12b3 ∧ P .a13b2 ∧ P .a23b1 :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _⟩, fun ⟨h1, h2, h3, h4, h5⟩ p => by cases p <;> assumption⟩

theorem representable (p : Grouping) (a b c : Bool) : ∃ x, Joint (A p) x ∧ x.switchSettings = ![a, b, c] :=
  exists_joint_of_representable (wf p) _ [0, 1, 2]
    (fun g => Or.inl (by rcases Coarsening.ContextErasure.Examples.fin3_cases g with rfl | rfl | rfl <;> simp))
    (by cases p <;> cases a <;> cases b <;> cases c <;> decide)

theorem hex (p : Grouping) (Al : (Fin 3 → Bool) → Prop) :
    ∀ s, Al s → ∃ x, Joint (A p) x ∧ x.switchSettings = s := fun s _ => by
  obtain ⟨x, hx, hs⟩ := representable p (s 0) (s 1) (s 2)
  exact ⟨x, hx, by rw [hs, ← st_eta]⟩

/-- Every enabled branch adequate. -/
def allAdeq (x : SwitchedSourceAssignment (Fin 3) (Fin 3)) : Prop := ∀ k, x.switchSettings k = true → vmin k ≤ x.v k

theorem allAdeq_iff (p : Grouping) (x : SwitchedSourceAssignment (Fin 3) (Fin 3)) (hx : Joint (A p) x) :
    allAdeq x ↔ AdequateOf (A p) vmin x.switchSettings := adequate_iff (wf p) hx vmin

/-- **Every situation of every grouping is within the rating** (largest source current 24/5 A, all
three on one source): the main parameters keep every coupling consequence in the regime. -/
theorem all_in_regime (p : Grouping) : QuestionStatus.Entailed (Fam (A p) Indep) (InRegime (A p)) := by
  refine ((fam_verdicts (fun x hx => inRegime_iff (wf p) hx) (hex p _)).1).mpr
    ⟨⟨![false, false, false], trivial⟩, fun s _ => ?_⟩
  revert s
  rw [forall_st]
  revert p
  rw [forall_grouping]
  decide

/-- **Allowed-sets and groupings.** On one common source, under "at most two enabled", adequacy of
every enabled branch is open (each branch alone is adequate; branches 0 and 1 together are not);
with all three enabled, which the allowed-set excludes, every branch is inadequate although the
current is within the rating. With branches 0 and 1 on one source and branch 2 on another, the
interlock "not 0 and 1 together" makes every allowed situation adequate; the same interlock on
the common source does not (branches 1 and 2 together fail). -/
theorem allowed_and_grouping :
    QuestionStatus.MixedAnswers (Fam (A .common) (AtMost [0, 1, 2] 2)) allAdeq ∧
    QuestionStatus.Excluded (Fam (A .common) (fun s => s = ![true, true, true]))
      (fun x => ∃ k, vmin k ≤ x.v k) ∧
    QuestionStatus.Entailed (Fam (A .a12b3) (NotBoth 0 1)) allAdeq ∧
    QuestionStatus.MixedAnswers (Fam (A .common) (NotBoth 0 1)) allAdeq ∧
    QuestionStatus.MixedAnswers (Fam (A .a12b3) (AtMost [0, 1, 2] 2)) allAdeq := by
  have hφ := fun p x hx => allAdeq_iff p x hx
  refine ⟨((fam_verdicts (hφ .common) (hex .common _)).2.2).mpr
      ⟨⟨![true, false, false], by decide, by decide⟩, ⟨![true, true, false], by decide, by decide⟩⟩,
    ⟨?_, ?_⟩, ((fam_verdicts (hφ .a12b3) (hex .a12b3 _)).1).mpr
      ⟨⟨![false, false, false], by decide⟩, ?_⟩,
    ((fam_verdicts (hφ .common) (hex .common _)).2.2).mpr
      ⟨⟨![true, false, false], by decide, by decide⟩, ⟨![false, true, true], by decide, by decide⟩⟩,
    ((fam_verdicts (hφ .a12b3) (hex .a12b3 _)).2.2).mpr
      ⟨⟨![true, false, false], by decide, by decide⟩, ⟨![true, true, false], by decide, by decide⟩⟩⟩
  · obtain ⟨x, hx, hs⟩ := representable .common true true true
    exact ⟨x, hx, hs⟩
  · rintro x ⟨hx, hs⟩ ⟨k, hk⟩
    have hk' : x.switchSettings k = true := by rw [hs]; rcases Coarsening.ContextErasure.Examples.fin3_cases k with rfl | rfl | rfl <;> rfl
    rw [v_of_closed (wf _) hx hk', vt_eq_vtOf (wf _) hx, hs] at hk
    revert hk
    rcases Coarsening.ContextErasure.Examples.fin3_cases k with rfl | rfl | rfl <;> decide
  · intro s hs
    revert s
    rw [forall_st]
    decide

/-- Enabling branch 1 lowers branch 2's voltage when they share a source, and leaves it unchanged
when they do not: instances of `enable_strictly_lowers` and `other_source_unaffected`. -/
theorem coupling_by_grouping {x y x' y' : SwitchedSourceAssignment (Fin 3) (Fin 3)}
    (hx : Joint (A .common) x ∧ x.switchSettings = ![false, false, true])
    (hy : Joint (A .common) y ∧ y.switchSettings = ![false, true, true])
    (hx' : Joint (A .a13b2) x' ∧ x'.switchSettings = ![false, false, true])
    (hy' : Joint (A .a13b2) y' ∧ y'.switchSettings = ![false, true, true]) :
    y.v 2 < x.v 2 ∧ y'.v 2 = x'.v 2 := by
  have hd : ∀ (u w : SwitchedSourceAssignment (Fin 3) (Fin 3)), u.switchSettings = ![false, false, true] →
      w.switchSettings = ![false, true, true] → ∀ k, k ≠ 1 → u.switchSettings k = w.switchSettings k := by
    intro u w hu hw k hk
    rw [hu, hw]; rcases Coarsening.ContextErasure.Examples.fin3_cases k with rfl | rfl | rfl
    · rfl
    · exact absurd rfl hk
    · rfl
  refine ⟨?_, ?_⟩
  · have h := enable_strictly_lowers (wf .common) hx.1 hy.1 (j := 1)
      (by rw [hx.2]; rfl) (by rw [hy.2]; rfl) (hd x y hx.2 hy.2) (by decide) (by decide)
    exact h.2 2 (mem_members_src (wf _) 2) (by rw [hx.2]; rfl)
  · have h := other_source_unaffected (wf .a13b2) hx'.1 hy'.1 (j := 1) (g := 0)
      (hd x' y' hx'.2 hy'.2) (by decide)
    exact (((h.2.2) 2 (mem_members_src (wf _) 2)).2.1).symm

/-! ### An incomplete record: one voltmeter reading, grouping and other settings unrecorded

An ideal voltmeter across enabled branch 0 (between its source-side terminal and the return of its
source), steady, with the settings not changing during the reading, reads `reading`. Not recorded:
the grouping, and the settings of branches 1 and 2. A completion is a grouping together with a joint
situation of it. -/

/-- The completions compatible with the record. -/
def Rec (reading : Int) (q : Grouping × SwitchedSourceAssignment (Fin 3) (Fin 3)) : Prop :=
  Joint (A q.1) q.2 ∧ q.2.switchSettings 0 = true ∧ q.2.v 0 = reading

/-- The record read in the completion's grouping and setting. -/
abbrev RecQ (reading : Int) (p : Grouping) (s : Fin 3 → Bool) : Prop :=
  s 0 = true ∧ vtOf (A p) (srcOf p 0) s = reading

theorem rec_classify (reading : Int) :
    (∀ q, Rec reading q → RecQ reading q.1 q.2.switchSettings) ∧
      (∀ p s, RecQ reading p s → ∃ x, Rec reading (p, x) ∧ x.switchSettings = s) := by
  refine ⟨fun q ⟨hx, h0, hv⟩ => ⟨h0, ?_⟩, fun p s ⟨h0, hv⟩ => ?_⟩
  · rw [← hv, v_of_closed (wf _) hx h0, vt_eq_vtOf (wf _) hx]; rfl
  · obtain ⟨x, hx, hs⟩ := hex p (fun _ => True) s trivial
    refine ⟨x, ⟨hx, by rw [hs]; exact h0, ?_⟩, hs⟩
    rw [v_of_closed (wf _) hx (by rw [hs]; exact h0), vt_eq_vtOf (wf _) hx, hs]
    exact hv

/-- The completions with the grouping recorded as common. -/
def RecCommon (reading : Int) (q : Grouping × SwitchedSourceAssignment (Fin 3) (Fin 3)) : Prop :=
  Rec reading q ∧ q.1 = .common

theorem recCommon_sub (reading : Int) : (RecCommon reading) ≤ (Rec reading) :=
  fun _ h => h.1

/-- Status reduction for the record family and its common-grouping subfamily. -/
theorem rec_verdicts (reading : Int) (Φ : Grouping → (Fin 3 → Bool) → Prop) :
    (QuestionStatus.Entailed (Rec reading) (fun q => Φ q.1 q.2.switchSettings) ↔
      (∃ p s, RecQ reading p s) ∧ ∀ p s, RecQ reading p s → Φ p s) ∧
    (QuestionStatus.MixedAnswers (Rec reading) (fun q => Φ q.1 q.2.switchSettings) ↔
      (∃ p s, RecQ reading p s ∧ Φ p s) ∧ ∃ p s, RecQ reading p s ∧ ¬ Φ p s) :=
  verdicts_of_classify (rec_classify reading).1 (fun _ _ => Iff.rfl)
    (rec_classify reading).2

theorem recCommon_verdicts (reading : Int) (Φ : Grouping → (Fin 3 → Bool) → Prop) :
    (QuestionStatus.Entailed (RecCommon reading) (fun q => Φ q.1 q.2.switchSettings) ↔
      (∃ p s, RecQ reading p s ∧ p = .common) ∧
        ∀ p s, RecQ reading p s ∧ p = .common → Φ p s) :=
  (verdicts_of_classify (Q := fun p s => RecQ reading p s ∧ p = .common)
    (fun q h => ⟨(rec_classify reading).1 q h.1, h.2⟩) (fun _ _ => Iff.rfl)
    (fun p s ⟨h, hp⟩ => by
      obtain ⟨x, hx, hs⟩ := (rec_classify reading).2 p s h
      exact ⟨x, ⟨hx, hp⟩, hs⟩)).1

/-- The reading 288/25 V (`13680576`), which is what branch 0 receives when it is the only enabled
branch on its source. -/
def r1 : Int := 13680576

/-- The reading 32/3 V (`12667200`). -/
def r2 : Int := 12667200

/-- **The omitted-family effect, reading 288/25 V.** Over all completions the record entails that no
other branch on branch 0's source is enabled, but leaves open whether branch 1 is enabled (it may be,
on another source). If the separate and mixed groupings are left out of the family (sharing assumed
without a record), the record appears to entail that branch 1 is open. Which recorded groupings
make "branch 1 open" entailed, and the completion counts, are stated in `r1_by_grouping` and
`completion_counts`. -/
theorem omitted_family_r1 :
    QuestionStatus.Entailed (Rec r1)
      (fun q => ∀ k, k ≠ 0 → srcOf q.1 k = srcOf q.1 0 → q.2.switchSettings k = false) ∧
    QuestionStatus.MixedAnswers (Rec r1) (fun q => q.2.switchSettings 1 = false) ∧
    (RecCommon r1) ≤ (Rec r1) ∧
    QuestionStatus.Entailed (RecCommon r1) (fun q => q.2.switchSettings 1 = false ∧ q.2.switchSettings 2 = false) := by
  refine ⟨((rec_verdicts r1
      (fun p s => ∀ k, k ≠ 0 → srcOf p k = srcOf p 0 → s k = false)).1).mpr ⟨?_, ?_⟩,
    ((rec_verdicts r1 (fun _ s => s 1 = false)).2).mpr ?_, recCommon_sub r1,
    ((recCommon_verdicts r1 (fun _ s => s 1 = false ∧ s 2 = false))).mpr ⟨?_, ?_⟩⟩
  · exact ⟨.common, ![true, false, false], by decide⟩
  · rw [forall_grouping]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [forall_st]; decide)
  · exact ⟨⟨.common, ![true, false, false], by decide, rfl⟩,
      ⟨.separate, ![true, true, false], by decide, by decide⟩⟩
  · exact ⟨.common, ![true, false, false], ⟨by decide, rfl⟩⟩
  · rw [forall_grouping]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [forall_st]; decide)

/-- **The omitted-family effect, reading 32/3 V.** Over all completions the record entails that
branch 1 is enabled on branch 0's source (only branches 0 and 1 together on one source give this
value), but leaves the setting of branch 2's switch undetermined (status `MixedAnswers`: it may be closed on
another source). Leaving out the non-common groupings makes the record entail that branch 2's
switch is open (not enabled). Per recorded grouping see
`r2_by_grouping`. -/
theorem omitted_family_r2 :
    QuestionStatus.Entailed (Rec r2) (fun q => q.2.switchSettings 1 = true ∧ srcOf q.1 1 = srcOf q.1 0) ∧
    QuestionStatus.MixedAnswers (Rec r2) (fun q => q.2.switchSettings 2 = false) ∧
    QuestionStatus.Entailed (RecCommon r2) (fun q => q.2.switchSettings 2 = false) := by
  refine ⟨((rec_verdicts r2 (fun p s => s 1 = true ∧ srcOf p 1 = srcOf p 0)).1).mpr ⟨?_, ?_⟩,
    ((rec_verdicts r2 (fun _ s => s 2 = false)).2).mpr ?_,
    ((recCommon_verdicts r2 (fun _ s => s 2 = false))).mpr ⟨?_, ?_⟩⟩
  · exact ⟨.common, ![true, true, false], by decide⟩
  · rw [forall_grouping]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [forall_st]; decide)
  · exact ⟨⟨.common, ![true, true, false], by decide, rfl⟩,
      ⟨.a12b3, ![true, true, true], by decide, by decide⟩⟩
  · exact ⟨.common, ![true, true, false], ⟨by decide, rfl⟩⟩
  · rw [forall_grouping]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [forall_st]; decide)

/-! ### Completions per recorded grouping, and counts -/

/-- The five groupings. -/
def groupings : List Grouping := [.common, .separate, .a12b3, .a13b2, .a23b1]

/-- The eight states. -/
def states : List (Fin 3 → Bool) :=
  [![false, false, false], ![false, false, true], ![false, true, false], ![false, true, true],
   ![true, false, false], ![true, false, true], ![true, true, false], ![true, true, true]]

/-- The number of (grouping, setting) completions compatible with a reading. Counts are counts of
completions, not probabilities. -/
def completionCount (reading : Int) : Nat :=
  ((groupings.flatMap fun p => states.map fun s => (p, s)).filter
    (fun q => decide (RecQ reading q.1 q.2))).length

/-- The number of completions with grouping `p` compatible with a reading. -/
def completionCountAt (reading : Int) (p : Grouping) : Nat :=
  (states.filter (fun s => decide (RecQ reading p s))).length

/-- **Completion counts.** Reading 288/25 V: 13 completions (common 1, separate 4, a12b3 2,
a13b2 2, a23b1 4). Reading 32/3 V: 3 completions (common 1, a12b3 2, others 0). -/
theorem completion_counts :
    completionCount r1 = 13 ∧ completionCount r2 = 3 ∧
    groupings.map (completionCountAt r1) = [1, 4, 2, 2, 4] ∧
    groupings.map (completionCountAt r2) = [1, 0, 2, 0, 0] := by decide

/-- The completions with a given recorded grouping. -/
def RecAt (reading : Int) (p : Grouping) (q : Grouping × SwitchedSourceAssignment (Fin 3) (Fin 3)) : Prop :=
  Rec reading q ∧ q.1 = p

theorem recAt_verdicts (reading : Int) (p : Grouping) (Φ : Grouping → (Fin 3 → Bool) → Prop) :
    (QuestionStatus.Entailed (RecAt reading p) (fun q => Φ q.1 q.2.switchSettings) ↔
      (∃ s, RecQ reading p s) ∧ ∀ s, RecQ reading p s → Φ p s) ∧
    (QuestionStatus.MixedAnswers (RecAt reading p) (fun q => Φ q.1 q.2.switchSettings) ↔
      (∃ s, RecQ reading p s ∧ Φ p s) ∧ ∃ s, RecQ reading p s ∧ ¬ Φ p s) ∧
    (QuestionStatus.Inconsistent (RecAt reading p) ↔ ∀ s, ¬ RecQ reading p s) := by
  have hc := verdicts_of_classify (F := RecAt reading p) (Q := fun p' s => RecQ reading p' s ∧ p' = p)
    (φ := fun q => Φ q.1 q.2.switchSettings) (Φ := Φ)
    (fun q h => ⟨(rec_classify reading).1 q h.1, h.2⟩) (fun _ _ => Iff.rfl)
    (fun p' s ⟨h, hp⟩ => by
      obtain ⟨x, hx, hs⟩ := (rec_classify reading).2 p' s h
      exact ⟨x, ⟨hx, hp⟩, hs⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [hc.1]
    constructor
    · rintro ⟨⟨p', s, h, rfl⟩, hall⟩; exact ⟨⟨s, h⟩, fun s h => hall _ s ⟨h, rfl⟩⟩
    · rintro ⟨⟨s, h⟩, hall⟩; exact ⟨⟨p, s, h, rfl⟩, fun p' s ⟨h, hp⟩ => hp ▸ hall s (hp ▸ h)⟩
  · rw [hc.2]
    constructor
    · rintro ⟨⟨p', s, ⟨h, rfl⟩, h1⟩, ⟨p'', s', ⟨h', rfl⟩, h2⟩⟩; exact ⟨⟨s, h, h1⟩, ⟨s', h', h2⟩⟩
    · rintro ⟨⟨s, h, h1⟩, ⟨s', h', h2⟩⟩; exact ⟨⟨p, s, ⟨h, rfl⟩, h1⟩, ⟨p, s', ⟨h', rfl⟩, h2⟩⟩
  · constructor
    · intro hi s h
      obtain ⟨x, hx, _⟩ := (rec_classify reading).2 p s h
      exact hi ⟨(p, x), hx, rfl⟩
    · rintro hn ⟨q, hq, rfl⟩
      exact hn _ ((rec_classify reading).1 q hq)

/-- **Reading 288/25 V, per recorded grouping.** Every grouping is compatible with the reading. With
the grouping recorded, "branch 1 open" is entailed exactly for the groupings in which branch 1
shares branch 0's source (common, a12b3), and open for the others (separate, a13b2, a23b1). So the
premise that completes this question is the record of whether branch 1 shares branch 0's source;
recording the grouping is one way to supply it. -/
theorem r1_by_grouping (p : Grouping) :
    (srcOf p 1 = srcOf p 0 → QuestionStatus.Entailed (RecAt r1 p) (fun q => q.2.switchSettings 1 = false)) ∧
    (srcOf p 1 ≠ srcOf p 0 → QuestionStatus.MixedAnswers (RecAt r1 p) (fun q => q.2.switchSettings 1 = false)) := by
  have hv := recAt_verdicts r1 p (fun _ s => s 1 = false)
  refine ⟨fun h => hv.1.mpr ⟨?_, ?_⟩, fun h => hv.2.1.mpr ⟨?_, ?_⟩⟩
  · exact ⟨![true, false, false], by revert h; cases p <;> decide⟩
  · rw [forall_st]; revert h; cases p <;> decide
  · exact ⟨![true, false, false], by revert h; cases p <;> decide⟩
  · exact ⟨![true, true, false], by revert h; cases p <;> decide⟩

/-- **Reading 32/3 V, per recorded grouping.** With the grouping recorded as common, "branch 2 open"
is entailed; recorded as a12b3 it is open; every other grouping is inconsistent with the reading. -/
theorem r2_by_grouping :
    QuestionStatus.Entailed (RecAt r2 .common) (fun q => q.2.switchSettings 2 = false) ∧
    QuestionStatus.MixedAnswers (RecAt r2 .a12b3) (fun q => q.2.switchSettings 2 = false) ∧
    QuestionStatus.Inconsistent (RecAt r2 .separate) ∧ QuestionStatus.Inconsistent (RecAt r2 .a13b2) ∧
    QuestionStatus.Inconsistent (RecAt r2 .a23b1) := by
  refine ⟨(recAt_verdicts r2 .common (fun _ s => s 2 = false)).1.mpr
      ⟨⟨![true, true, false], by decide⟩, by rw [forall_st]; decide⟩,
    (recAt_verdicts r2 .a12b3 (fun _ s => s 2 = false)).2.1.mpr
      ⟨⟨![true, true, false], by decide⟩, ⟨![true, true, true], by decide⟩⟩,
    (recAt_verdicts r2 .separate (fun _ _ => True)).2.2.mpr (by rw [forall_st]; decide),
    (recAt_verdicts r2 .a13b2 (fun _ _ => True)).2.2.mpr (by rw [forall_st]; decide),
    (recAt_verdicts r2 .a23b1 (fun _ _ => True)).2.2.mpr (by rw [forall_st]; decide)⟩

/-! ### The same statuses over the licensed family -/

/-- Every setting of every grouping is within the rating, read in the setting. -/
theorem three_all_in_regime (p : Grouping) (s : Fin 3 → Bool) : InRegimeOf (A p) s := by
  revert s
  rw [forall_st]
  revert p
  rw [forall_grouping]
  decide

/-- **Allowed-set and grouping statuses over the licensed family**, transferred from
`allowed_and_grouping` by `lfam_eq_fam`. -/
theorem allowed_and_grouping_licensed :
    QuestionStatus.MixedAnswers (LFam (A .common) (AtMost [0, 1, 2] 2)) allAdeq ∧
    QuestionStatus.Excluded (LFam (A .common) (fun s => s = ![true, true, true]))
      (fun x => ∃ k, vmin k ≤ x.v k) ∧
    QuestionStatus.Entailed (LFam (A .a12b3) (NotBoth 0 1)) allAdeq ∧
    QuestionStatus.MixedAnswers (LFam (A .common) (NotBoth 0 1)) allAdeq ∧
    QuestionStatus.MixedAnswers (LFam (A .a12b3) (AtMost [0, 1, 2] 2)) allAdeq := by
  simp only [lfam_eq_fam (wf _) (fun s _ => three_all_in_regime _ s)]
  exact allowed_and_grouping

/-- **The omitted-family statuses over the licensed family.** Every setting is in regime
(`three_all_in_regime`), so a completion compatible with the record is licensed exactly when it is a
joint situation (`inRegime_iff`): the record family with licensed completions is `Rec reading`, and
the statuses are those of `omitted_family_r1` and `omitted_family_r2`. -/
theorem omitted_family_licensed :
    QuestionStatus.MixedAnswers (Rec r1) (fun q => q.2.switchSettings 1 = false) ∧
    QuestionStatus.Entailed (fun q => Rec r1 q ∧ q.1 = .common)
      (fun q => q.2.switchSettings 1 = false ∧ q.2.switchSettings 2 = false) ∧
    QuestionStatus.Entailed (Rec r2) (fun q => q.2.switchSettings 1 = true ∧ srcOf q.1 1 = srcOf q.1 0) ∧
    QuestionStatus.MixedAnswers (Rec r2) (fun q => q.2.switchSettings 2 = false) := by
  exact ⟨omitted_family_r1.2.1, omitted_family_r1.2.2.2, omitted_family_r2.1, omitted_family_r2.2.1⟩

/-! ### The grains of the two uses -/

/-- **The two uses share one physical convention.** The three-branch grain is the two-branch grain
refined by `203` (`1187550 = 203 * 5850`): the two-branch assemblies refined by `203` have the
three-branch emf and rating, branches 0 and 1 have the same resistance numbers (`U = 2` in both),
and the two-branch requirements multiplied by `203` are the three-branch requirements of branches
0 and 1. -/
theorem grain_link (p : TwoBranch.Grouping) :
    (∀ g, (scaleV 203 (TwoBranch.A p)).E g = 14250600 ∧
      (scaleV 203 (TwoBranch.A p)).Imax g = 2968875) ∧
    (TwoBranch.A p).R 0 = (A .common).R 0 ∧ (TwoBranch.A p).R 1 = (A .common).R 1 ∧
    203 * TwoBranch.vmin 0 = vmin 0 ∧ 203 * TwoBranch.vmin 1 = vmin 1 := by
  cases p <;> exact ⟨fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

end ThreeBranch

end Cascade.PortLaws.SourceAssembly

/-!
# Operating points of monotone branches on an antitone port

This section continues the port laws (`Cascade.PortLaws`). A law is a relation `ℤ → ℤ → Prop` between an
*effort drop* `v` and a *flow* `i`, in load convention: `v` is measured across the component in
the direction in which `i` is counted. A *port* is a pair of laws sharing `(v, i)`: a *source
side* `S` (for a source, `(v, i)` is its terminal drop and the flow it supplies) and a *load
side* `L` (the branches the source drives). An *operating point* is a pair `(v, i)` allowed by
both (`Arithmetic.Inter S L v i`). All quantities are integers; the names say nothing about which medium
(charge, water, air, heat) is meant.

* **Shape conditions.** `Cascade.Arithmetic.PairMonotone L` (a rising, load-like characteristic:
  between any two of its points the drop and the flow change in the same weak direction, stated as
  `0 ≤ (v - v') * (i - i')`), `Cascade.Arithmetic.PairAntitone S` (a drooping, source-like
  characteristic: the opposite weak direction; more flow supplied, never more terminal drop) and
  `Cascade.Arithmetic.PairTight L` (no two distinct points of `L` with a zero product: no flat and
  no vertical pieces); `Relator.RightUnique L` (at each drop at most one flow) and
  `Relator.LeftUnique L` (at each flow at most one drop). `Cascade.Arithmetic.pairMonotone_iff_mono` and `Cascade.Arithmetic.pairAntitone_iff_anti` give
  the order form of the first two.
* **Operators.** `Cascade.Arithmetic.SumSecond` (parallel connection: shared drop, flows add), `Cascade.Arithmetic.SumFirst` (series connection: shared flow, drops add; for two
  elements it is the `SeriesLoop` with a source, `Cascade.PortLaws.Operating.sumFirst_iff_seriesLoop`), `Cascade.Arithmetic.Gated s L`
  (a setting-conditioned branch: `L` in series with the switch `Cascade.Arithmetic.ZeroSwitch s`,
  which is `Cascade.Arithmetic.ZeroFirst` when closed and `Cascade.Arithmetic.ZeroSecond` when open),
  `Cascade.Arithmetic.NegateBoth` (orientation reversed), `Cascade.Arithmetic.ShiftFirst e` (effort
  reference moved by `e`, for instance an opening whose far side sits at reference effort `e`),
  `Cascade.Arithmetic.GatedSum ms law s` (the parallel aggregate of the gated branches listed in
  `ms`; a branch listed twice is one branch counted twice), `Cascade.Arithmetic.PairProduct` (two
  laws side by side with no shared quantity) and `Cascade.Arithmetic.SignedAbout e L` (a branch
  signed about the reference `e`).
* **Instances.** `LinearResistanceLaw k`, `Cascade.Arithmetic.ZeroFirst`, `Cascade.Arithmetic.ZeroSecond`, `FixedFirst V`, `ThresholdOneWayLaw θ` and the laws `Quad K`
  (`v = K * i * |i|`), `Cascade.Arithmetic.FixedSecond q` (constant flow `q` at any drop: a
  fixed-displacement mover, in load convention) and `Cascade.Arithmetic.AffineRelation E r` (a source
  with open-circuit drop `E` and linear internal resistance `r`: `v = E - r * i`).
* **Results.** Closure of `Cascade.Arithmetic.PairMonotone`, `Cascade.Arithmetic.PairAntitone` and `Cascade.Arithmetic.PairTight` under the operators, with the exact
  extra hypothesis where `Cascade.Arithmetic.PairTight` needs one and counterexamples where it fails; uniqueness of
  the operating point (`Cascade.Arithmetic.inter_unique_of_tight_left`, `Cascade.Arithmetic.inter_unique_of_tight_right`); the sign
  of the effect of enabling a further branch (`Cascade.Arithmetic.inter_sumSecond_first_le`,
  `Cascade.Arithmetic.inter_sumSecond_first_le_of_tight_right`, `Cascade.Arithmetic.inter_gatedSum_close_more_first_le`); independence of two port
  groups sharing no quantity; separating examples for uniqueness (`StallFan`, `CPower`,
  `Cascade.Arithmetic.inter_not_unique_without_tight`) and for the tightness, rising-load, anchoring and
  nonnegative-drop hypotheses of the enabling statement (no separator is given for `Cascade.Arithmetic.PairAntitone` of the
  source or `Cascade.Arithmetic.PairMonotone` of the added branch); and a zone balance with openings
  and a constant-flow branch (uniqueness of the zone effort, the zone effort lies between the
  opening references, more exhaust never raises it, and an exhibit in which the direction of
  flow through one opening reverses although the signs of all reference offsets are unchanged).

## What is not covered

Only integer relations are studied; no statement transfers these results to real-valued data,
and the integer exhibits (in particular the operating-point counts of `CPower` and `StallFan`)
depend on integrality: a real-valued version of the same equations can have operating points
that have no integer counterpart. No existence theorem for operating points is proved (over the
integers a monotone law and an antitone law need not meet at all, `cpower_forty_no_point` is one
way it fails and integrality is another). Nothing is said about dynamics, stability, or which of
several operating points a device would reach; "no operating point" is a property of the stated
relations, not a prediction of a physical collapse. Networks with more than one shared effort
(several zones, meshes), interlocks between branch settings, and tolerances are not covered. The
results say what the stated relations force; they do not say that a physical component obeys
any of these laws.

## Layout: generic relation algebra and domain interpretation

The shape conditions, the operators on pair relations, uniqueness of a common point, the
comparison of first coordinates when a summand is added, the aggregate theory, the product of two
relations, the balance with signed references and the cross-multiplied identity are statements about
arbitrary integer pair relations and live in `Cascade.Arithmetic` (`PairMonotone`, `PairAntitone`,
`PairTight`, `SumSecond`, `SumFirst`, `Gated`, `GatedSum`, `Inter`, `PairProduct`, `GraphFirst`,
`AffineRelation`, ...; see the header of that section in `Cascade`). This file uses those
relations and their theorems directly: the shape conditions, the operators, the switch
`Cascade.Arithmetic.ZeroSwitch`, the operating points `Cascade.Arithmetic.Inter S L` and the element
laws listed above are the generic relations, and the domain words (rising, drooping, tight,
parallel, series, gate, operating point) are readings of them, not further definitions. Using a
generic theorem identifies no constitutive relation of this file with another one: `Quad K`,
`LinearResistanceLaw k`, `Cascade.Arithmetic.AffineRelation E r`, `Cascade.Arithmetic.FixedFirst V`,
`Cascade.Arithmetic.FixedSecond q`, `ThresholdOneWayLaw θ`, `CPower P`, `StallFan` remain separate
relations with their own interpretation (`Cascade.PortLaws.Operating.Bridge.quad_ne_lr`,
`Cascade.PortLaws.Operating.Bridge.fan_ne_affineRelation`). The physical catalogue, its integer exhibits, the zone
exhibits and every counterexample to a hypothesis stay in this file with their constitutive laws.
-/

namespace Cascade.PortLaws.Operating

universe u

open Cascade.Arithmetic

/-! ## Integer sign helpers -/

/-! ## Shape conditions -/

/-- **`Cascade.Arithmetic.PairMonotone` does not pass to superrelations.** The strictly passive relation
`Resistive` is not rising (it allows `(1, 2)` and `(2, 1)`), although `LinearResistanceLaw 1` is rising and
included in it. Passivity (sign agreement with the origin) is weaker than a monotone graph. -/
theorem resistive_not_pairMonotone : ¬ PairMonotone Resistive := by
  intro h
  have := h 1 2 2 1 (by unfold Resistive; omega) (by unfold Resistive; omega)
  exact absurd this (by decide)

/-! ## Operators on laws -/

/-- **Two-element series and series loops.** `SumFirst L₁ L₂ V i` holds exactly when
the loop of a source of strength `V` with the two elements has a solution at the common flow
`i` (`loop_with_source`). -/
theorem sumFirst_iff_seriesLoop (L₁ L₂ : ℤ → ℤ → Prop) (V i : Int) :
    SumFirst L₁ L₂ V i ↔ ∃ v₁ v₂, SeriesLoop i [(FixedFirst (-V), -V), (L₁, v₁), (L₂, v₂)] := by
  constructor
  · rintro ⟨v₁, v₂, hv, h1, h2⟩
    refine ⟨v₁, v₂, loop_with_source.mpr ⟨rfl, ?_, ?_⟩⟩
    · simp only [Holds]; exact ⟨h1, h2, trivial⟩
    · simp only [dropSum]; omega
  · rintro ⟨v₁, v₂, h⟩
    obtain ⟨-, hh, hs⟩ := loop_with_source.mp h
    simp only [Holds] at hh
    simp only [dropSum] at hs
    exact ⟨v₁, v₂, by omega, hh.1, hh.2.1⟩

/-! ## Closure of the shape conditions -/

/-- `Cascade.Arithmetic.SumFirst` with a non-drop-functional partner need not be tight: `SumFirst (LinearResistanceLaw 1) ZeroSecond` allows
`(0, 0)` and `(1, 0)`. -/
theorem sumFirst_pairTight_needs_firstUnique : ¬ PairTight (SumFirst (LinearResistanceLaw 1) ZeroSecond) := by
  intro h
  have := h 0 0 1 0 ⟨0, 0, rfl, rfl, rfl⟩ ⟨0, 1, rfl, rfl, rfl⟩ (by decide)
  omega

/-- `Cascade.Arithmetic.SumSecond` with a non-flow-functional partner need not be tight: `SumSecond (LinearResistanceLaw 1) ZeroFirst` allows
`(0, 0)` and `(0, 1)`. -/
theorem sumSecond_pairTight_needs_secondUnique : ¬ PairTight (SumSecond (LinearResistanceLaw 1) ZeroFirst) := by
  intro h
  have := h 0 0 0 1 ⟨0, 0, rfl, rfl, rfl⟩ ⟨0, 1, rfl, rfl, rfl⟩ (by decide)
  omega

/-! ## Element characteristics -/

/-- Quadratic loss `v = K * i * |i|` (the drop grows with the square of the flow and has its
sign; a stated characteristic often used for ducts, pipes and orifices). -/
def Quad (K : Int) : ℤ → ℤ → Prop := fun v i => v = K * ssq i

/-- The defining equation of the source law: `AffineRelation E r v i` is `LinearResistanceLaw r (E - v) i`,
i.e. `v = E - r * i`. -/
theorem affineRelation_iff_linearResistanceLaw (E r v i : Int) :
    AffineRelation E r v i ↔ LinearResistanceLaw r (E - v) i := Iff.rfl

/-- `Quad K` is rising for `K ≥ 0`. -/
theorem quad_pairMonotone {K : Int} (hK : 0 ≤ K) : PairMonotone (Quad K) :=
  Cascade.Arithmetic.graphFirst_ssq_pairMonotone hK

/-- `Quad K` is tight for `K > 0`. -/
theorem quad_pairTight {K : Int} (hK : 0 < K) : PairTight (Quad K) :=
  Cascade.Arithmetic.graphFirst_ssq_pairTight hK

/-- `LinearResistanceLaw k` is rising for `k ≥ 0`. -/
theorem linearResistanceLaw_pairMonotone {k : Int} (hk : 0 ≤ k) : PairMonotone (LinearResistanceLaw k) :=
  Cascade.Arithmetic.graphFirst_linear_pairMonotone hk

/-- `LinearResistanceLaw k` is tight for `k > 0`. -/
theorem linearResistanceLaw_pairTight {k : Int} (hk : 0 < k) : PairTight (LinearResistanceLaw k) :=
  Cascade.Arithmetic.graphFirst_linear_pairTight hk

/-- `ThresholdOneWayLaw θ` is rising: blocked below the threshold, any forward flow at the threshold. -/
theorem thresholdOneWayLaw_pairMonotone (θ : Int) : PairMonotone (ThresholdOneWayLaw θ) := by
  intro v i v' i' h1 h2
  unfold ThresholdOneWayLaw at h1 h2
  rcases h1 with ⟨hi, hv⟩ | ⟨hi, hv⟩ <;> rcases h2 with ⟨hi', hv'⟩ | ⟨hi', hv'⟩
  · rw [show i - i' = 0 by omega]; simp
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact Int.mul_nonneg (by omega) (by omega)
  · rw [show v - v' = 0 by omega]; simp

/-! ## Uniqueness of the operating point -/

/-! ## Enabling a further branch -/

/-- **The sign hypothesis is needed.** With the source `AffineRelation (-6) 1` and two branches `LinearResistanceLaw 1`,
enabling the second branch moves the drop from `-3` to `-2`: up, towards zero. -/
theorem enable_needs_nonneg_drop :
    Arithmetic.Inter (AffineRelation (-6) 1) (LinearResistanceLaw 1) (-3) (-3) ∧ Arithmetic.Inter (AffineRelation (-6) 1) (SumSecond (LinearResistanceLaw 1) (LinearResistanceLaw 1)) (-2) (-4) ∧
      ¬ ((-2 : Int) ≤ -3) :=
  ⟨⟨by unfold AffineRelation; decide, by unfold LinearResistanceLaw; decide⟩,
    ⟨by unfold AffineRelation; decide, ⟨-2, -2, by unfold LinearResistanceLaw; decide, by unfold LinearResistanceLaw; decide, by decide⟩⟩,
    by decide⟩

/-- **The anchoring hypothesis `Lb 0 0` is needed.** The added branch `FixedSecond (-6)` (rising,
but injecting flow at every drop) raises the drop of `AffineRelation 12 1` with `LinearResistanceLaw 1` from `6` to `9`. -/
theorem enable_needs_anchor :
    PairMonotone (FixedSecond (-6)) ∧ ¬ FixedSecond (-6) 0 0 ∧
      Arithmetic.Inter (AffineRelation 12 1) (LinearResistanceLaw 1) 6 6 ∧ Arithmetic.Inter (AffineRelation 12 1) (SumSecond (LinearResistanceLaw 1) (FixedSecond (-6))) 9 3 :=
  ⟨fixedSecond_pairMonotone _, by unfold FixedSecond; decide, ⟨by unfold AffineRelation; decide, by unfold LinearResistanceLaw; decide⟩,
    ⟨by unfold AffineRelation; decide, ⟨9, -6, by unfold LinearResistanceLaw; decide, by unfold FixedSecond; decide,
      by decide⟩⟩⟩

/-! ## Aggregates of gated branches -/

section Aggregate

variable {ι : Type u}

end Aggregate

/-! ## Two groups sharing no quantity -/

/-! ## The hypotheses are not decorative -/

/-- Constant-power load: positive flow and `v * i = P`. -/
def CPower (P : Int) : ℤ → ℤ → Prop := fun v i => 0 < i ∧ v * i = P

/-- **A constant-power load is not rising** for `P ≥ 2`: it allows `(P, 1)` and `(1, P)`.
(For `P = 1` the only integer point is `(1, 1)`, so the integer relation is vacuously rising;
see `cpower_one_points`.) -/
theorem cpower_not_pairMonotone {P : Int} (hP : 2 ≤ P) : ¬ PairMonotone (CPower P) := by
  intro h
  have := h P 1 1 P ⟨by decide, Int.mul_one P⟩ ⟨by omega, Int.one_mul P⟩
  have := Int.mul_neg_of_pos_of_neg (by omega : 0 < P - 1) (by omega : 1 - P < 0)
  omega

/-- The integer points of `CPower 1`: only `(1, 1)`. -/
theorem cpower_one_points {v i : Int} (h : CPower 1 v i) : v = 1 ∧ i = 1 := by
  obtain ⟨hi, hp⟩ := h
  have := Int.eq_one_of_mul_eq_one_left (Int.le_of_lt hi) hp
  subst this; omega

/-- The operating points of `AffineRelation E 1` with `CPower P` for `E ≤ 12` and `0 < P`: the flow lies in `1 .. 11`
(used to decide the exhibits below by cases). -/
theorem affineRelation_cpower_flow_range {E P v i : Int} (hE : E ≤ 12) (hP : 0 < P)
    (h : Arithmetic.Inter (AffineRelation E 1) (CPower P) v i) : v = E - i ∧ 1 ≤ i ∧ i ≤ 11 ∧ v * i = P := by
  obtain ⟨h1, hi, hp⟩ := h
  unfold AffineRelation at h1
  have hv : v = E - i := by omega
  refine ⟨hv, by omega, ?_, hp⟩
  refine Classical.byContradiction (fun hn => ?_)
  have := Int.mul_nonneg (by omega : 0 ≤ -v) (Int.le_of_lt hi)
  rw [Int.neg_mul] at this
  omega

/-- **Two operating points.** `AffineRelation 12 1` (drooping, tight) with `CPower 20` has exactly the
operating points `(10, 2)` and `(2, 10)`: `Cascade.Arithmetic.inter_unique_of_tight_left` fails without `Cascade.Arithmetic.PairMonotone`
on the load. -/
theorem affineRelation_cpower_twenty_points (v i : Int) :
    Arithmetic.Inter (AffineRelation 12 1) (CPower 20) v i ↔ (v = 10 ∧ i = 2) ∨ (v = 2 ∧ i = 10) := by
  constructor
  · intro h
    obtain ⟨hv, h1, h2, hp⟩ := affineRelation_cpower_flow_range (by decide) (by decide) h
    subst hv
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
      i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact ⟨by unfold AffineRelation; decide, by decide, by decide⟩

/-- **No operating point.** `AffineRelation 12 1` with `CPower 40` has no operating point (the largest
`v * i` along `v = 12 - i` is `36`). This is a property of the stated relations; it says nothing
about what a device does. -/
theorem cpower_forty_no_point : ¬ ∃ v i, Arithmetic.Inter (AffineRelation 12 1) (CPower 40) v i := by
  rintro ⟨v, i, h⟩
  obtain ⟨hv, -, -, hp⟩ := affineRelation_cpower_flow_range (by decide) (by decide) h
  subst hv
  have h1 := sq_nonneg' (i - 6)
  have e : (i - 6) * (i - 6) = 36 - (12 - i) * i := by grind
  omega

/-- A source law given by a table of six points, with a rising stretch between the flows `1`
and `4` (a stall region): the drop at flows `0 .. 5` is `2, 1, 4, 7, 16, 9`. It is a tabulated
separator, not a fitted fan curve; it shows that the drooping hypothesis cannot be dropped from
the uniqueness statements. -/
def StallFan : ℤ → ℤ → Prop := fun v i =>
  (i = 0 ∧ v = 2) ∨ (i = 1 ∧ v = 1) ∨ (i = 2 ∧ v = 4) ∨ (i = 3 ∧ v = 7) ∨ (i = 4 ∧ v = 16) ∨
    (i = 5 ∧ v = 9)

/-- `StallFan` does not droop: it allows `(1, 1)` and `(4, 2)`. -/
theorem stallFan_not_pairAntitone : ¬ PairAntitone StallFan := by
  intro h
  have := h 1 1 4 2 (by unfold StallFan; decide) (by unfold StallFan; decide)
  exact absurd this (by decide)

/-- **Three operating points.** `StallFan` with the rising, tight load `Quad 1` has exactly the
operating points `(1, 1)`, `(4, 2)` and `(16, 4)`: uniqueness fails without `Cascade.Arithmetic.PairAntitone` on the
source. -/
theorem stallFan_quad_points (v i : Int) :
    Arithmetic.Inter StallFan (Quad 1) v i ↔ (v = 1 ∧ i = 1) ∨ (v = 4 ∧ i = 2) ∨ (v = 16 ∧ i = 4) := by
  unfold Arithmetic.Inter StallFan Quad
  constructor
  · rintro ⟨h, hq⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      revert hq <;> decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- The operating points of `AffineRelation 8 1` with `CPower 12`: exactly `(6, 2)` and `(2, 6)`. -/
theorem affineRelation8_cpower12_points (v i : Int) :
    Arithmetic.Inter (AffineRelation 8 1) (CPower 12) v i ↔ (v = 6 ∧ i = 2) ∨ (v = 2 ∧ i = 6) := by
  constructor
  · intro h
    obtain ⟨hv, h1, h2, hp⟩ := affineRelation_cpower_flow_range (by decide) (by decide) h
    subst hv
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨
      i = 11 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact ⟨by unfold AffineRelation; decide, by decide, by decide⟩

/-- After enabling `LinearResistanceLaw 3` in parallel with `CPower 12` on `AffineRelation 8 1` the only operating point is
`(3, 5)` (flow `4` through the constant-power branch and `1` through `LinearResistanceLaw 3`). -/
theorem affineRelation8_cpower12_lr3_points (v i : Int) :
    Arithmetic.Inter (AffineRelation 8 1) (SumSecond (CPower 12) (LinearResistanceLaw 3)) v i ↔ v = 3 ∧ i = 5 := by
  constructor
  · rintro ⟨h1, a, b, ⟨ha, hp⟩, hb, rfl⟩
    unfold AffineRelation at h1
    unfold LinearResistanceLaw at hb
    have hvpos : 0 < v := by
      refine Classical.byContradiction (fun hn => ?_)
      have := Int.mul_nonneg (by omega : 0 ≤ -v) (Int.le_of_lt ha)
      rw [Int.neg_mul] at this
      omega
    have hb1 : b = 1 := by omega
    subst hb1
    have hv : v = 3 := by omega
    subst hv
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨by unfold AffineRelation; decide, 4, 1, ⟨by decide, by decide⟩, by unfold LinearResistanceLaw; decide,
      by decide⟩

/-- **The coupling sign fails without `Cascade.Arithmetic.PairMonotone` on the load.** All other hypotheses of
`Cascade.Arithmetic.inter_sumSecond_first_le` hold (`AffineRelation 8 1` droops and is tight, `LinearResistanceLaw 3` is rising with `LinearResistanceLaw 3 0 0`,
the drop `2` is nonnegative), yet enabling `LinearResistanceLaw 3` moves the operating drop from `2` (an
operating point of `CPower 12`) to `3`. Against the other operating point `(6, 2)` the drop
falls; with a non-rising load "the" operating drop is not a single number to compare. -/
theorem enable_raises_with_cpower :
    PairAntitone (AffineRelation 8 1) ∧ PairTight (AffineRelation 8 1) ∧ PairMonotone (LinearResistanceLaw 3) ∧ LinearResistanceLaw 3 0 0 ∧ ¬ PairMonotone (CPower 12) ∧
      Arithmetic.Inter (AffineRelation 8 1) (CPower 12) 2 6 ∧ Arithmetic.Inter (AffineRelation 8 1) (SumSecond (CPower 12) (LinearResistanceLaw 3)) 3 5 ∧
      (2 : Int) < 3 :=
  ⟨affineRelation_pairAntitone 8 (by decide), affineRelation_pairTight 8 (by decide), linearResistanceLaw_pairMonotone (by decide),
    by unfold LinearResistanceLaw; decide, cpower_not_pairMonotone (by decide),
    (affineRelation8_cpower12_points 2 6).mpr (Or.inr ⟨rfl, rfl⟩),
    (affineRelation8_cpower12_lr3_points 3 5).mpr ⟨rfl, rfl⟩, by decide⟩

/-! ## A zone with openings -/

/-- An opening `ShiftFirst e (Quad K)` with `K > 0` is signed about `e`. -/
theorem shiftFirst_quad_signedAbout (e : Int) {K : Int} (hK : 0 < K) : SignedAbout e (ShiftFirst e (Quad K)) := by
  intro v i h
  unfold ShiftFirst Quad at h
  constructor
  · intro hv
    refine ssq_pos_iff.mp (Classical.byContradiction (fun hn => ?_))
    have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hK) (by omega : ssq i ≤ 0)
    omega
  · intro hv
    refine ssq_neg_iff.mp (Classical.byContradiction (fun hn => ?_))
    have := Int.mul_nonneg (Int.le_of_lt hK) (by omega : 0 ≤ ssq i)
    omega

/-- The exhibit zone: a low opening `ShiftFirst 0 (Quad 1)`, a high opening `ShiftFirst (-5) (Quad 1)`
(its outside reference effort is `5` lower) and a constant outflow `q`, all in parallel at the
zone effort. -/
def zoneLaw (q : Int) : ℤ → ℤ → Prop := SumSecond (ShiftFirst 0 (Quad 1)) (SumSecond (ShiftFirst (-5) (Quad 1)) (FixedSecond q))

/-- The exhibit zone law is tight (`Cascade.Arithmetic.sumSecond_pairTight`, `Cascade.Arithmetic.shiftFirst_pairTight`, `Cascade.PortLaws.Operating.quad_pairTight`). -/
theorem zoneLaw_pairTight (q : Int) : PairTight (zoneLaw q) := by
  have hq := shiftFirst_pairMonotone 0 (quad_pairMonotone (K := 1) (by decide))
  have hq' := shiftFirst_pairMonotone (-5) (quad_pairMonotone (K := 1) (by decide))
  have tq := shiftFirst_pairTight 0 (quad_pairTight (K := 1) (by decide))
  have tq' := shiftFirst_pairTight (-5) (quad_pairTight (K := 1) (by decide))
  have inner := sumSecond_pairTight hq' tq' (fixedSecond_pairMonotone q) (fixedSecond_secondUnique q)
  exact sumSecond_pairTight hq tq (sumSecond_pairMonotone hq' (fixedSecond_pairMonotone q)) inner.secondUnique

/-- The flow of an opening `ShiftFirst e (Quad 1)` at a zone effort with `P - e = ssq c`: it is `c`. -/
theorem shiftFirst_quad_one_flow {e P b c : Int} (hc : P - e = ssq c) : ShiftFirst e (Quad 1) P b ↔ b = c := by
  unfold ShiftFirst Quad
  constructor
  · intro h; exact ssq_inj (by omega)
  · rintro rfl; omega

/-- **Reversal exhibit.** With the same reference offsets (`0` and `-5`) and exhaust of the same
sign (`q = 1` and `q = 5`, both outflow), the balanced zone effort is exactly `-4`, resp. `-9`,
and the flow out through the high opening is exactly `1` (outward), resp. `-2` (inward); the
low opening carries `-2`, resp. `-3` (inward in both). The signs of the driving offsets do not
determine the flow directions; their magnitudes relative to the zone effort do. -/
theorem reversal_exhibit :
    (∀ P, Arithmetic.Inter ZeroSecond (zoneLaw 1) P 0 ↔ P = -4) ∧ (∀ P, Arithmetic.Inter ZeroSecond (zoneLaw 5) P 0 ↔ P = -9) ∧
      (∀ b, ShiftFirst (-5) (Quad 1) (-4) b ↔ b = 1) ∧ (∀ b, ShiftFirst (-5) (Quad 1) (-9) b ↔ b = -2) ∧
      (∀ a, ShiftFirst 0 (Quad 1) (-4) a ↔ a = -2) ∧ (∀ a, ShiftFirst 0 (Quad 1) (-9) a ↔ a = -3) := by
  have p1 : Arithmetic.Inter ZeroSecond (zoneLaw 1) (-4) 0 :=
    ⟨rfl, -2, 2, by unfold ShiftFirst Quad; decide, ⟨1, 1, by unfold ShiftFirst Quad; decide, rfl, rfl⟩,
      by decide⟩
  have p5 : Arithmetic.Inter ZeroSecond (zoneLaw 5) (-9) 0 :=
    ⟨rfl, -3, 3, by unfold ShiftFirst Quad; decide, ⟨-2, 5, by unfold ShiftFirst Quad; decide, rfl, rfl⟩,
      by decide⟩
  refine ⟨fun P => ⟨fun h => inter_zeroSecond_unique_of_tight (zoneLaw_pairTight 1) h p1, fun h => h ▸ p1⟩,
    fun P => ⟨fun h => inter_zeroSecond_unique_of_tight (zoneLaw_pairTight 5) h p5, fun h => h ▸ p5⟩,
    fun b => shiftFirst_quad_one_flow (by decide), fun b => shiftFirst_quad_one_flow (by decide),
    fun a => shiftFirst_quad_one_flow (by decide), fun a => shiftFirst_quad_one_flow (by decide)⟩

/-! ## Series of parallels and parallel of series -/

/-- **The two composites differ as relations.** With `R₁ = 1, R₂ = 2, R₃ = 2, R₄ = 1`
(`R₁ R₄ ≠ R₂ R₃`) the parallel of series allows `(3, 2)`, the series of
parallels does not. -/
theorem series_parallel_differ :
    SumSecond (SumFirst (LinearResistanceLaw 1) (LinearResistanceLaw 2)) (SumFirst (LinearResistanceLaw 2) (LinearResistanceLaw 1)) 3 2 ∧
      ¬ SumFirst (SumSecond (LinearResistanceLaw 1) (LinearResistanceLaw 2)) (SumSecond (LinearResistanceLaw 2) (LinearResistanceLaw 1)) 3 2 := by
  refine ⟨⟨1, 1, ⟨1, 2, rfl, rfl, rfl⟩, ⟨2, 1, rfl, rfl, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨v₁, v₂, hv, ⟨a, b, ha, hb, hab⟩, ⟨c, d, hc, hd, hcd⟩⟩
  unfold LinearResistanceLaw at ha hb hc hd
  omega

/-! ## Interpretation map: the domain relations as members of the generic families

These are definitional identifications of the operators and of the two parametrised relations with
their generic counterparts. They record which statements about the generic algebra apply; they do
not identify one constitutive relation with another (`Quad K` and `LinearResistanceLaw k` are both
graphs `v = f i` and stay different relations). -/

theorem linearResistanceLaw_eq_graphFirst (k : Int) :
    LinearResistanceLaw k = GraphFirst (fun i => k * i) := rfl

theorem quad_eq_graphFirst (K : Int) : Quad K = GraphFirst (fun i => K * ssq i) := rfl

end Cascade.PortLaws.Operating

/-!
# Bridge: source groups as operating points, and further instances of the operating account

This section connects two earlier parts of the port laws.

* `Cascade.PortLaws.SourceAssembly` describes switched resistive branches on sources with
  internal resistance through a full joint situation `SwitchedSourceAssignment` (switch settings, terminal values and
  every branch quantity) and the relations `GroupLaw`, `Cascade.PortLaws.SourceAssembly.Joint`.
* `Cascade.PortLaws.Operating` describes operating points `Arithmetic.Inter S L v i` of a source side `S`
  and a load side `L` sharing one drop and one flow, with the shape conditions `Cascade.Arithmetic.PairMonotone`,
  `Cascade.Arithmetic.PairAntitone`, `Cascade.Arithmetic.PairTight` and the gated parallel aggregate `Cascade.Arithmetic.GatedSum`.

## Results

* **Interface.** The group law of a source `g` holds of some completion of the port pair
  `(vt g, it g)` and the switch settings exactly when that pair is an operating point of the
  source law `Arithmetic.AffineRelation (E g) (r g)` and the aggregate of the gated branches `LinearResistanceLaw (R k)` attached to
  `g` (`Cascade.PortLaws.Operating.Bridge.inter_iff_exists_groupLaw`). The branch quantities are hidden by `Cascade.Arithmetic.Inter`; they are
  recovered uniquely from the switch setting and the terminal drop when the branch resistance is
  positive (`branch_determined`), and not when it is zero (`zero_resistance_split`).
* **Coupling from the operating account.** Closing more branches of a group never raises a
  nonnegative terminal drop when `r > 0` and every `R ≥ 0` (`group_close_more_never_raises`,
  from `Cascade.Arithmetic.inter_gatedSum_close_more_first_le`). With `r = 0` the terminal drop is the emf
  (`vt_eq_emf_of_r_zero`); the two cases together recover the weak part of
  `SourceAssembly.enable_never_raises` (`enable_never_raises_recovered`); the comparison step for
  `r > 0` comes from the operating account, while `0 ≤ vt` and the per-branch voltage clause use
  `SourceAssembly.vt_nonneg` and `SourceAssembly.closed_branch`. The strict statement `enable_strictly_lowers` is proved in
  `SourceAssembly` for positive branch resistance. The weak statements do not entail it: with
  `LinearResistanceLaw 0` branches, enabling a further branch leaves the drop unchanged
  (`strict_needs_positive_resistance`). Whether strictness follows from the operating-account
  theorems together with positive resistance is not examined here.
* **Independent groups.** A joint situation with given switch settings and terminal values exists
  exactly when every group's port pair is an operating point (`Cascade.PortLaws.Operating.Bridge.exists_joint_iff_inter`); for two
  sources this is `Cascade.Arithmetic.pairProduct_inter_iff` (`two_groups_iff`). Re-attaching one branch to
  another source changes the operating-point condition of no group other than the old and the
  new source of that branch (`reattach_joint_iff`).
* **Reference (gauge) reading.** Moving the effort reference by `e` on both sides of a port
  moves every operating drop by `e` and leaves the flows unchanged (`Cascade.Arithmetic.inter_shiftFirst_iff`,
  `Cascade.Arithmetic.shiftFirst_both_second`, `Cascade.Arithmetic.shiftFirst_both_difference`); moving it on one side only is a different
  port: for a linear source it is a change of emf (`Cascade.Arithmetic.shiftFirst_affineRelation`), and the operating point
  changes, flow included (`Cascade.PortLaws.Operating.Bridge.one_side_shiftFirst_exhibit`).
* **A fan and dampered ducts.** `Fan P0 K` (`v = P0 - K * i * |i|`) droops and, for `K > 0`, is
  tight; with ducts `Quad K_k` behind dampers, opening dampers never raises a nonnegative
  plenum drop and the operating point is unique (`fan_open_more_never_raises`,
  `fan_point_unique`). An integer exhibit and an electrical exhibit with the same gating
  pattern, the same operating point before and the same total flow after give different
  drops after (`same_pattern_different_coupling`). The duct law and the linear law are
  different relations (`quad_ne_lr`, `quad_one_ne_lr`), as are the fan law and the linear
  source law (`Cascade.PortLaws.Operating.Bridge.fan_ne_affineRelation`), although the duct and the resistor satisfy the same shape hypotheses
  (`duct_and_resistor_same_shape`) and so do the fan and the linear source (`Cascade.PortLaws.Operating.Bridge.fan_pairAntitone`,
  `Cascade.PortLaws.Operating.Bridge.fan_pairTight`, `Cascade.Arithmetic.affineRelation_pairAntitone`, `Cascade.Arithmetic.affineRelation_pairTight`).
* **One-way branches.** A `ThresholdOneWayLaw θ` branch with `θ ≥ 0` meets the hypotheses of the aggregate
  results; an exhibit shows it carrying forward flow after enabling with the drop lowered, and
  carrying no flow under a reversed source (`oneway_exhibit`, `oneway_reverse_blocked`).

## What is not covered

The interface is stated for the switched linear branches of `SourceAssembly` only; the
`Licensed` and `JointC` relations, ratings and allowed-sets are not translated. No existence
theorem for operating points is added. The fan and duct laws are stated relations over the
integers; nothing here says that a physical fan or duct obeys them, and the exhibits depend on
integrality. The comparison of the two exhibits is a comparison of two stated relations at one
gating pattern, not a general statement about media.

## Layout: generic and domain

The statements about generic pair relations proved here are proved from `Cascade.Arithmetic`:
agreement of aggregates on the listed indices (`Cascade.Arithmetic.gatedSum_congr_state`), the listed-index form of the
coupling comparison (`Cascade.Arithmetic.inter_gatedSum_close_more_first_le_on`), the two-index sum (`Cascade.Arithmetic.gatedSum_bool`), uniqueness of an
exhibited common point (`Cascade.Arithmetic.inter_iff_of_point`), the reference translations (`Cascade.Arithmetic.inter_shiftFirst_iff`,
`Cascade.Arithmetic.shiftFirst_both_second`, `Cascade.Arithmetic.shiftFirst_both_difference`, `Cascade.Arithmetic.shiftFirst_affineRelation`) and the shape of the fan graph
(`Cascade.PortLaws.Operating.Bridge.fan_pairAntitone`, `Cascade.PortLaws.Operating.Bridge.fan_pairTight`); their original statements are kept here. The interface with
`SourceAssembly`, the exhibits and the non-identification results stay here with their constitutive
laws: the fan and duct laws, and the linear source and resistor laws, are different relations even
though they satisfy the same shape hypotheses. The linear source law of the operating account and
that of `SourceAssembly` are both the canonical affine relation `Cascade.Arithmetic.AffineRelation E r`.
-/

namespace Cascade.PortLaws.Operating.Bridge

open Cascade.PortLaws
open Cascade.Arithmetic (ssq)

/-! ## Generic aggregate facts -/

/-- `LinearResistanceLaw k` passes through `(0, 0)`. -/
theorem lr_origin (k : Int) : LinearResistanceLaw k 0 0 := by unfold LinearResistanceLaw; simp

/-- `Quad K` passes through `(0, 0)`. -/
theorem quad_origin (K : Int) : Quad K 0 0 := by unfold Quad ssq; simp

/-! ## The interface between a source group and an operating point -/

section Interface

variable {ι σ : Type}

/-- The source side of group `g`: the linear source law of `SourceAssembly` written as the
canonical affine relation `Cascade.Arithmetic.AffineRelation`. -/
abbrev groupSource (A : SourceAssembly.Assembly ι σ) (g : σ) : ℤ → ℤ → Prop :=
  Arithmetic.AffineRelation (A.E g) (A.r g)

/-- The load side of group `g` at switch setting `s`: the parallel aggregate of the attached
branches, each `LinearResistanceLaw (R k)` behind its switch. -/
abbrev groupLoad [DecidableEq σ] (A : SourceAssembly.Assembly ι σ) (g : σ) (s : ι → Bool) :
    ℤ → ℤ → Prop :=
  Arithmetic.GatedSum (SourceAssembly.members A g) (fun k => LinearResistanceLaw (A.R k)) s

/-- **A gated linear branch is a branch loop.** `Arithmetic.Gated s (LinearResistanceLaw R)` allows `(v, i)` exactly when the
branch loop of `SourceAssembly` driven by `v` has a solution with current `i` for some switch
drop and resistor drop. -/
theorem gated_lr_iff (s : Bool) (R v i : Int) :
    Arithmetic.Gated s (LinearResistanceLaw R) v i ↔ ∃ w u, SourceAssembly.BranchLoop s R v w u i := by
  simp only [SourceAssembly.branchLoop_iff]
  constructor
  · rintro ⟨w, u, hv, hs, hu⟩
    refine ⟨w, u, ?_, hu, by omega⟩
    cases s <;> simpa [Arithmetic.ZeroSwitch, Arithmetic.ZeroFirst, Arithmetic.ZeroSecond, Cascade.Arithmetic.ZeroFirst, Cascade.Arithmetic.ZeroSecond] using hs
  · rintro ⟨w, u, hs, hu, hv⟩
    refine ⟨w, u, by omega, ?_, hu⟩
    cases s <;> simpa [Arithmetic.ZeroSwitch, Arithmetic.ZeroFirst, Arithmetic.ZeroSecond, Cascade.Arithmetic.ZeroFirst, Cascade.Arithmetic.ZeroSecond] using hs

/-- **The group law yields an operating point.** If the group law of `g` holds of a situation
`x`, its port pair `(vt g, it g)` is an operating point of the source law and the aggregate of
the attached gated branches at the switch settings of `x`. -/
theorem groupLaw_inter [DecidableEq ι] [DecidableEq σ] {A : SourceAssembly.Assembly ι σ}
    {g : σ} {x : SourceAssembly.SwitchedSourceAssignment ι σ} (h : SourceAssembly.GroupLaw A g x) :
    Arithmetic.Inter (groupSource A g) (groupLoad A g x.switchSettings) (x.vt g) (x.it g) := by
  obtain ⟨hT, hB, hK⟩ := h
  exact ⟨hT, x.i, fun k hk => (gated_lr_iff _ _ _ _).mpr ⟨x.w k, x.v k, hB k hk⟩,
    (SourceAssembly.balanced_iff _ _ _).mp hK⟩

/-- The completion of switch settings `s`, terminal values `vt`, `it` and branch currents `f`: a
closed branch has zero switch drop and the terminal drop of its source across its resistor, an
open branch the reverse. -/
def completion (A : SourceAssembly.Assembly ι σ) (s : ι → Bool) (vt it : σ → Int)
    (f : ι → Int) : SourceAssembly.SwitchedSourceAssignment ι σ :=
  ⟨s, vt, it, fun k => if s k then 0 else vt (A.src k), fun k => if s k then vt (A.src k) else 0,
    f⟩

/-- **An operating point yields the group law.** If the source law holds of `(vt g, it g)`, every
attached branch `k` allows `(vt g, f k)` behind its switch, and `it g` is the sum of the `f k`,
then the group law of `g` holds of the completion. -/
theorem groupLaw_completion [DecidableEq ι] [DecidableEq σ] (A : SourceAssembly.Assembly ι σ)
    (s : ι → Bool) (vt it : σ → Int) (f : ι → Int) {g : σ}
    (hT : Arithmetic.AffineRelation (A.E g) (A.r g) (vt g) (it g))
    (hf : ∀ k ∈ SourceAssembly.members A g, Arithmetic.Gated (s k) (LinearResistanceLaw (A.R k)) (vt g) (f k))
    (hsum : it g = ((SourceAssembly.members A g).map f).sum) :
    SourceAssembly.GroupLaw A g (completion A s vt it f) := by
  refine ⟨hT, fun k hk => ?_, (SourceAssembly.balanced_iff _ _ _).mpr hsum⟩
  have hsrc : A.src k = g := (SourceAssembly.mem_members.mp hk).2
  have hg := hf k hk
  rw [SourceAssembly.branchLoop_iff]
  simp only [completion]
  rw [hsrc]
  rcases Bool.eq_false_or_eq_true (s k) with hs | hs
  · rw [hs, Arithmetic.gated_true] at hg
    unfold LinearResistanceLaw at hg
    simp [hs, hg]
  · rw [hs] at hg
    have := Arithmetic.gated_false_second hg
    simp [hs, this]

/-- **Interface.** For switch settings `s` and terminal values `vt`, `it`, the group law of `g`
holds of some situation with these settings and terminal values (for some switch drops, resistor
drops and branch currents) exactly when `(vt g, it g)` is an operating point of `groupSource A g`
and `groupLoad A g s`. No formation condition is used. -/
theorem inter_iff_exists_groupLaw [DecidableEq ι] [DecidableEq σ]
    (A : SourceAssembly.Assembly ι σ) (g : σ) (s : ι → Bool) (vt it : σ → Int) :
    (∃ w v i : ι → Int, SourceAssembly.GroupLaw A g ⟨s, vt, it, w, v, i⟩) ↔
      Arithmetic.Inter (groupSource A g) (groupLoad A g s) (vt g) (it g) := by
  constructor
  · rintro ⟨w, v, i, h⟩; exact groupLaw_inter h
  · rintro ⟨hT, f, hf, hsum⟩
    exact ⟨_, _, f, groupLaw_completion A s vt it f hT hf hsum⟩

/-- **What `Cascade.Arithmetic.Inter` hides is determined when `R > 0`.** For an attached branch with positive
resistance, two situations of the group with the same setting of that branch and the same terminal
drop have the same switch drop, resistor drop and current of that branch. -/
theorem branch_determined [DecidableEq ι] [DecidableEq σ] {A : SourceAssembly.Assembly ι σ}
    {g : σ} {x y : SourceAssembly.SwitchedSourceAssignment ι σ} {k : ι} (hk : k ∈ SourceAssembly.members A g)
    (hR : 0 < A.R k) (hx : SourceAssembly.GroupLaw A g x) (hy : SourceAssembly.GroupLaw A g y)
    (hs : x.switchSettings k = y.switchSettings k) (hv : x.vt g = y.vt g) :
    x.w k = y.w k ∧ x.v k = y.v k ∧ x.i k = y.i k := by
  cases hxs : x.switchSettings k
  · have hys : y.switchSettings k = false := by rw [← hs]; exact hxs
    have a := SourceAssembly.open_branch hx.2 hk hxs
    have b := SourceAssembly.open_branch hy.2 hk hys
    omega
  · have hys : y.switchSettings k = true := by rw [← hs]; exact hxs
    have a := SourceAssembly.closed_branch hx.2 hk hxs
    have b := SourceAssembly.closed_branch hy.2 hk hys
    have hi : x.i k = y.i k :=
      Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hR) (by rw [a.2.1, b.2.1, hv])
    omega

/-- **With a zero resistance the branch currents are not determined by the operating point.**
Two closed branches `LinearResistanceLaw 0` on the source `Arithmetic.AffineRelation 1 1` admit the operating point `(0, 1)` with the
branch flows `(1, 0)` and with `(0, 1)`. (`R = 0` is excluded by `WellFormed`.) -/
theorem zero_resistance_split :
    Arithmetic.Gated true (LinearResistanceLaw 0) 0 1 ∧ Arithmetic.Gated true (LinearResistanceLaw 0) 0 0 ∧
      Arithmetic.Inter (Arithmetic.AffineRelation 1 1) (Arithmetic.GatedSum [true, false] (fun _ => LinearResistanceLaw 0) (fun _ => true)) 0 1 := by
  refine ⟨by rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide, by rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide,
    by unfold Arithmetic.AffineRelation; decide, (Arithmetic.gatedSum_bool _ _ _ _).mpr ⟨1, 0, ?_, ?_, rfl⟩⟩
  · show Arithmetic.Gated true (LinearResistanceLaw 0) 0 1; rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide
  · show Arithmetic.Gated true (LinearResistanceLaw 0) 0 0; rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide

/-! ## Coupling inside one group, from the operating account -/

/-- **Closing more branches of a group never raises a nonnegative terminal drop**, derived from
`Cascade.Arithmetic.inter_gatedSum_close_more_first_le`. Conditions: `r > 0` (the source side is tight), every
attached branch resistance `≥ 0`, every branch closed in `x` closed in `y`, and `0 ≤ vt` in `x`.
No formation condition and no sign of the emf is used. -/
theorem group_close_more_never_raises [DecidableEq ι] [DecidableEq σ]
    {A : SourceAssembly.Assembly ι σ} {g : σ} {x y : SourceAssembly.SwitchedSourceAssignment ι σ} (hr : 0 < A.r g)
    (hR : ∀ k ∈ SourceAssembly.members A g, 0 ≤ A.R k)
    (hx : SourceAssembly.GroupLaw A g x) (hy : SourceAssembly.GroupLaw A g y)
    (hsub : ∀ k ∈ SourceAssembly.members A g, x.switchSettings k = true → y.switchSettings k = true)
    (hv0 : 0 ≤ x.vt g) : y.vt g ≤ x.vt g :=
  Arithmetic.inter_gatedSum_close_more_first_le_on (Arithmetic.affineRelation_pairAntitone _ (Int.le_of_lt hr)) (Arithmetic.affineRelation_pairTight _ hr)
    (fun k hk => linearResistanceLaw_pairMonotone (hR k hk)) (fun _ _ => lr_origin _) hsub hv0
    (groupLaw_inter hx) (groupLaw_inter hy)

/-- With zero internal resistance the terminal drop of any situation of the group is the
emf. -/
theorem vt_eq_emf_of_r_zero [DecidableEq σ] {A : SourceAssembly.Assembly ι σ} {g : σ}
    {x : SourceAssembly.SwitchedSourceAssignment ι σ} (hr : A.r g = 0) (h : SourceAssembly.GroupLaw A g x) :
    x.vt g = A.E g := by
  have hT := h.1
  unfold Arithmetic.AffineRelation at hT
  rw [hr, Int.zero_mul] at hT
  omega

/-- **The weak coupling statement of `SourceAssembly` recovered.** Under the hypotheses
of `SourceAssembly.enable_never_raises` (well-formed assembly, joint situations differing only in
branch `j`, `E ≥ 0` at its source), and without its hypothesis that `j` is enabled in the second
situation, the terminal drop of its source does not
rise and no already enabled branch on that source gets a larger voltage. The proof splits on
`r = 0` (`vt_eq_emf_of_r_zero`) and `r > 0` (`group_close_more_never_raises`, with `0 ≤ vt`
from `SourceAssembly.vt_nonneg`); it does not use `SourceAssembly.enable_never_raises`. -/
theorem enable_never_raises_recovered [DecidableEq ι] [DecidableEq σ]
    {A : SourceAssembly.Assembly ι σ} (hA : SourceAssembly.WellFormed A)
    {x y : SourceAssembly.SwitchedSourceAssignment ι σ} (hx : SourceAssembly.Joint A x)
    (hy : SourceAssembly.Joint A y) {j : ι} (hxj : x.switchSettings j = false)
    (hdiff : ∀ k, k ≠ j → x.switchSettings k = y.switchSettings k) (hE : 0 ≤ A.E (A.src j)) :
    y.vt (A.src j) ≤ x.vt (A.src j) ∧
      ∀ k ∈ SourceAssembly.members A (A.src j), x.switchSettings k = true → y.v k ≤ x.v k := by
  have hsub : ∀ k ∈ SourceAssembly.members A (A.src j), x.switchSettings k = true → y.switchSettings k = true := by
    intro k _ hk
    have hkj : k ≠ j := fun h => by rw [h, hxj] at hk; cases hk
    rw [← hdiff k hkj]; exact hk
  have hle : y.vt (A.src j) ≤ x.vt (A.src j) := by
    rcases Int.lt_or_eq_of_le (hA.r_nonneg (A.src j)) with hr | hr
    · exact group_close_more_never_raises hr (fun k _ => Int.le_of_lt (hA.R_pos k)) (hx _)
        (hy _) hsub (SourceAssembly.vt_nonneg (fun k _ => hA.R_pos k) (hA.r_nonneg _) hE (hx _))
    · rw [vt_eq_emf_of_r_zero hr.symm (hx _), vt_eq_emf_of_r_zero hr.symm (hy _)]
  refine ⟨hle, fun k hk hks => ?_⟩
  have a := SourceAssembly.closed_branch (hx _).2 hk hks
  have b := SourceAssembly.closed_branch (hy _).2 hk (hsub k hk hks)
  omega

/-- **Strictness needs positive branch resistance.** The hypotheses used by the operating
account (`Arithmetic.AffineRelation 1 1` drooping and tight, branches `LinearResistanceLaw 0` rising through `(0, 0)`, drop `0 ≥ 0`,
and here also `E > 0`, `r > 0`) hold, and enabling the second branch leaves the drop at `0`:
`SourceAssembly.enable_strictly_lowers` is not a consequence of these hypotheses. -/
theorem strict_needs_positive_resistance :
    Arithmetic.Inter (Arithmetic.AffineRelation 1 1) (Arithmetic.GatedSum [true, false] (fun _ => LinearResistanceLaw 0) (fun b => b)) 0 1 ∧
      Arithmetic.Inter (Arithmetic.AffineRelation 1 1) (Arithmetic.GatedSum [true, false] (fun _ => LinearResistanceLaw 0) (fun _ => true)) 0 1 := by
  refine ⟨⟨by unfold Arithmetic.AffineRelation; decide,
    (Arithmetic.gatedSum_bool _ _ _ _).mpr ⟨1, 0, ?_, ?_, rfl⟩⟩,
    zero_resistance_split.2.2⟩
  · show Arithmetic.Gated true (LinearResistanceLaw 0) 0 1; rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide
  · show Arithmetic.Gated false (LinearResistanceLaw 0) 0 0; exact (Arithmetic.gated_false_iff _ _ _).mpr ⟨rfl, 0, lr_origin 0⟩

/-! ## Joint situations and independent groups -/

/-- **Joint existence is groupwise operating points.** For switch settings `s` and terminal values
`vt`, `it`, a joint situation with these values exists (for some branch quantities) exactly when,
for every source `g`, `(vt g, it g)` is an operating point of `groupSource A g` and
`groupLoad A g s`. No formation condition is used. -/
theorem exists_joint_iff_inter [DecidableEq ι] [DecidableEq σ]
    (A : SourceAssembly.Assembly ι σ) (s : ι → Bool) (vt it : σ → Int) :
    (∃ w v i : ι → Int, SourceAssembly.Joint A ⟨s, vt, it, w, v, i⟩) ↔
      ∀ g, Arithmetic.Inter (groupSource A g) (groupLoad A g s) (vt g) (it g) := by
  constructor
  · rintro ⟨w, v, i, h⟩ g; exact groupLaw_inter (h g)
  · intro h
    have hc : ∀ g, ∃ f : ι → Int,
        (∀ k ∈ SourceAssembly.members A g, Arithmetic.Gated (s k) (LinearResistanceLaw (A.R k)) (vt g) (f k)) ∧
          it g = ((SourceAssembly.members A g).map f).sum := fun g => (h g).2
    obtain ⟨F, hF⟩ : ∃ F : σ → ι → Int, ∀ g,
        (∀ k ∈ SourceAssembly.members A g, Arithmetic.Gated (s k) (LinearResistanceLaw (A.R k)) (vt g) (F g k)) ∧
          it g = ((SourceAssembly.members A g).map (F g)).sum :=
      ⟨fun g => Classical.choose (hc g), fun g => Classical.choose_spec (hc g)⟩
    refine ⟨_, _, fun k => F (A.src k) k, fun g =>
      groupLaw_completion A s vt it (fun k => F (A.src k) k) (h g).1 ?_ ?_⟩
    · intro k hk
      have hsrc : A.src k = g := (SourceAssembly.mem_members.mp hk).2
      show Arithmetic.Gated (s k) (LinearResistanceLaw (A.R k)) (vt g) (F (A.src k) k)
      rw [hsrc]; exact (hF g).1 k hk
    · rw [(hF g).2]
      congr 1
      apply List.map_congr_left
      intro k hk
      show F g k = F (A.src k) k
      rw [(SourceAssembly.mem_members.mp hk).2]

/-- **Two sources are two independent operating points.** For an assembly on two sources
(`σ = Bool`), a joint situation with switch settings `s` and terminal values `vt`, `it` exists
exactly when the pair of port pairs is a joint operating point of the two groups placed side by
side with no shared quantity (`Cascade.Arithmetic.PairProduct`), i.e. the conjunction of two `Cascade.Arithmetic.Inter`. -/
theorem two_groups_iff [DecidableEq ι] (A : SourceAssembly.Assembly ι Bool) (s : ι → Bool)
    (vt it : Bool → Int) :
    (∃ w v i : ι → Int, SourceAssembly.Joint A ⟨s, vt, it, w, v, i⟩) ↔
      (Arithmetic.PairProduct (groupSource A true) (groupSource A false) (vt true, vt false)
          (it true, it false) ∧
        Arithmetic.PairProduct (groupLoad A true s) (groupLoad A false s) (vt true, vt false)
          (it true, it false)) := by
  rw [exists_joint_iff_inter, Arithmetic.pairProduct_inter_iff]
  constructor
  · intro h; exact ⟨h true, h false⟩
  · rintro ⟨a, b⟩ g
    cases g
    · exact b
    · exact a

/-- Branch `j` re-attached to source `g'`; everything else unchanged. -/
def reattach [DecidableEq ι] (A : SourceAssembly.Assembly ι σ) (j : ι) (g' : σ) :
    SourceAssembly.Assembly ι σ :=
  { A with src := fun k => if k = j then g' else A.src k }

/-- **Re-attachment leaves every other group's branch list unchanged.** For a source `h` that is
neither the old source of `j` nor the new one, the attached branches are the same. -/
theorem members_reattach_other [DecidableEq ι] [DecidableEq σ] (A : SourceAssembly.Assembly ι σ)
    (j : ι) (g' : σ) {h : σ} (h1 : h ≠ A.src j) (h2 : h ≠ g') :
    SourceAssembly.members (reattach A j g') h = SourceAssembly.members A h := by
  unfold SourceAssembly.members reattach
  apply List.filter_congr
  intro k _
  by_cases hk : k = j
  · subst hk; simp [Ne.symm h1, Ne.symm h2]
  · simp [hk]

/-- After re-attachment, branch `j` is attached to its new source `g'` and, when `g'` differs
from its old source, no longer to the old one. -/
theorem reattach_moves [DecidableEq ι] [DecidableEq σ] (A : SourceAssembly.Assembly ι σ)
    (hc : ∀ k, k ∈ A.branches) (j : ι) (g' : σ) :
    j ∈ SourceAssembly.members (reattach A j g') g' ∧
      (g' ≠ A.src j → j ∉ SourceAssembly.members (reattach A j g') (A.src j)) := by
  refine ⟨SourceAssembly.mem_members.mpr ⟨hc j, by simp [reattach]⟩, fun hne hm => ?_⟩
  have := (SourceAssembly.mem_members.mp hm).2
  simp [reattach] at this
  exact hne this

/-- **Re-attachment changes only the two groups involved.** A joint situation of the
re-attached assembly with settings `s` and terminal values `vt`, `it` exists exactly when every
group other than the old source of `j` and `g'` has, in the original assembly, the operating
point `(vt h, it h)`, and the two involved groups have theirs in the re-attached assembly. -/
theorem reattach_joint_iff [DecidableEq ι] [DecidableEq σ] (A : SourceAssembly.Assembly ι σ)
    (j : ι) (g' : σ) (s : ι → Bool) (vt it : σ → Int) :
    (∃ w v i : ι → Int, SourceAssembly.Joint (reattach A j g') ⟨s, vt, it, w, v, i⟩) ↔
      (∀ h, h ≠ A.src j → h ≠ g' →
          Arithmetic.Inter (groupSource A h) (groupLoad A h s) (vt h) (it h)) ∧
        Arithmetic.Inter (groupSource (reattach A j g') (A.src j)) (groupLoad (reattach A j g') (A.src j) s)
          (vt (A.src j)) (it (A.src j)) ∧
        Arithmetic.Inter (groupSource (reattach A j g') g') (groupLoad (reattach A j g') g' s)
          (vt g') (it g') := by
  rw [exists_joint_iff_inter]
  constructor
  · intro H
    refine ⟨fun h h1 h2 => ?_, H _, H _⟩
    have := H h
    simp only [groupLoad, members_reattach_other A j g' h1 h2] at this
    exact this
  · rintro ⟨H, H1, H2⟩ h
    by_cases h1 : h = A.src j
    · subst h1; exact H1
    · by_cases h2 : h = g'
      · subst h2; exact H2
      · have := H h h1 h2
        simp only [groupLoad, members_reattach_other A j g' h1 h2]
        exact this

end Interface

/-! ## Reference (gauge) reading -/

/-- **One-sided shift exhibit.** `Arithmetic.AffineRelation 6 1` with `LinearResistanceLaw 1` operates only at `(3, 3)`; shifting both
sides by `2` gives only `(5, 3)` (drop moved by `2`, same flow); shifting the source side alone
gives only `(4, 4)`, and the load side alone only `(4, 2)`: the flow changes. -/
theorem one_side_shiftFirst_exhibit :
    (∀ v i, Arithmetic.Inter (Arithmetic.AffineRelation 6 1) (LinearResistanceLaw 1) v i ↔ v = 3 ∧ i = 3) ∧
      (∀ v i, Arithmetic.Inter (Arithmetic.ShiftFirst 2 (Arithmetic.AffineRelation 6 1)) (Arithmetic.ShiftFirst 2 (LinearResistanceLaw 1)) v i ↔ v = 5 ∧ i = 3) ∧
      (∀ v i, Arithmetic.Inter (Arithmetic.ShiftFirst 2 (Arithmetic.AffineRelation 6 1)) (LinearResistanceLaw 1) v i ↔ v = 4 ∧ i = 4) ∧
      (∀ v i, Arithmetic.Inter (Arithmetic.AffineRelation 6 1) (Arithmetic.ShiftFirst 2 (LinearResistanceLaw 1)) v i ↔ v = 4 ∧ i = 2) := by
  refine ⟨fun v i => ?_, fun v i => ?_, fun v i => ?_, fun v i => ?_⟩ <;>
    simp only [Arithmetic.Inter, Arithmetic.ShiftFirst, Arithmetic.AffineRelation, Cascade.Arithmetic.AffineRelation, LinearResistanceLaw] <;> omega

/-! ## A fan feeding dampered ducts -/

/-- **Fan law** in load convention for the plenum drop: `v = P0 - K * i * |i|` (shut-off drop
`P0`, quadratic droop with coefficient `K`). A stated characteristic, not a device model. -/
def Fan (P0 K : Int) : ℤ → ℤ → Prop := fun v i => v = P0 - K * ssq i

/-- The fan law is the duct law with coefficient `-K`, read against the reference `P0`. -/
theorem fan_eq_shiftFirst (P0 K : Int) : Fan P0 K = Arithmetic.ShiftFirst P0 (Quad (-K)) := by
  funext v i
  apply propext
  unfold Fan Arithmetic.ShiftFirst Quad
  rw [Int.neg_mul]
  constructor <;> intro h <;> omega

/-- `Fan P0 K` droops for `K ≥ 0`. -/
theorem fan_pairAntitone (P0 : Int) {K : Int} (hK : 0 ≤ K) : Arithmetic.PairAntitone (Fan P0 K) :=
  Cascade.Arithmetic.graphFirst_offset_ssq_pairAntitone P0 hK

/-- `Fan P0 K` is tight for `K > 0`. -/
theorem fan_pairTight (P0 : Int) {K : Int} (hK : 0 < K) : Arithmetic.PairTight (Fan P0 K) :=
  Cascade.Arithmetic.graphFirst_offset_ssq_pairTight P0 hK

/-- **Opening dampers never raises a nonnegative plenum drop.** A fan `Fan P0 K` with `K > 0`
feeding ducts `Quad (Kd k)` with `Kd k ≥ 0` behind dampers: if every damper open in `s` is open
in `s'`, the operating plenum drop with `s'` is at most that with `s` when the latter is `≥ 0`
(`Cascade.Arithmetic.inter_gatedSum_close_more_first_le`). -/
theorem fan_open_more_never_raises {ι : Type} {ms : List ι} {Kd : ι → Int} {P0 K : Int}
    (hK : 0 < K) (hKd : ∀ k ∈ ms, 0 ≤ Kd k) {s s' : ι → Bool}
    (hss : ∀ k ∈ ms, s k = true → s' k = true) {v i v' i' : Int} (hv0 : 0 ≤ v)
    (h : Arithmetic.Inter (Fan P0 K) (Arithmetic.GatedSum ms (fun k => Quad (Kd k)) s) v i)
    (h' : Arithmetic.Inter (Fan P0 K) (Arithmetic.GatedSum ms (fun k => Quad (Kd k)) s') v' i') : v' ≤ v :=
  Arithmetic.inter_gatedSum_close_more_first_le_on (fan_pairAntitone P0 (Int.le_of_lt hK)) (fan_pairTight P0 hK)
    (fun k hk => quad_pairMonotone (hKd k hk)) (fun _ _ => quad_origin _) hss hv0 h h'

/-- **The fan–duct operating point is unique** for `K > 0` and `Kd k ≥ 0`, in every damper
setting. -/
theorem fan_point_unique {ι : Type} {ms : List ι} {Kd : ι → Int} {P0 K : Int} (hK : 0 < K)
    (hKd : ∀ k ∈ ms, 0 ≤ Kd k) (s : ι → Bool) {v i v' i' : Int}
    (h : Arithmetic.Inter (Fan P0 K) (Arithmetic.GatedSum ms (fun k => Quad (Kd k)) s) v i)
    (h' : Arithmetic.Inter (Fan P0 K) (Arithmetic.GatedSum ms (fun k => Quad (Kd k)) s) v' i') : v = v' ∧ i = i' :=
  Arithmetic.inter_unique_of_tight_left (fan_pairAntitone P0 (Int.le_of_lt hK)) (fan_pairTight P0 hK)
    (Arithmetic.gatedSum_pairMonotone s (fun k hk => quad_pairMonotone (hKd k hk))) h h'

/-- **Fan exhibit, one damper open.** `Fan 108 5` with two ducts `Quad 7`, only the first damper
open: the only operating point is `(63, 3)`. -/
theorem fan_one_open (v i : Int) :
    Arithmetic.Inter (Fan 108 5) (Arithmetic.GatedSum [true, false] (fun _ => Quad 7) (fun b => b)) v i ↔
      v = 63 ∧ i = 3 := by
  refine Arithmetic.inter_iff_of_point (fan_pairAntitone 108 (by decide)) (fan_pairTight 108 (by decide))
    (Arithmetic.gatedSum_pairMonotone _ (fun _ _ => quad_pairMonotone (by decide))) ?_ v i
  refine ⟨by unfold Fan ssq; decide, (Arithmetic.gatedSum_bool _ _ _ _).mpr ⟨3, 0, ?_, ?_, rfl⟩⟩
  · show Arithmetic.Gated true (Quad 7) 63 3; rw [Arithmetic.gated_true]; unfold Quad ssq; decide
  · show Arithmetic.Gated false (Quad 7) 63 0; exact (Arithmetic.gated_false_iff _ _ _).mpr ⟨rfl, 0, quad_origin 7⟩

/-- **Fan exhibit, both dampers open.** The only operating point is `(28, 4)`, each duct
carrying `2`. -/
theorem fan_both_open (v i : Int) :
    Arithmetic.Inter (Fan 108 5) (Arithmetic.GatedSum [true, false] (fun _ => Quad 7) (fun _ => true)) v i ↔
      v = 28 ∧ i = 4 := by
  refine Arithmetic.inter_iff_of_point (fan_pairAntitone 108 (by decide)) (fan_pairTight 108 (by decide))
    (Arithmetic.gatedSum_pairMonotone _ (fun _ _ => quad_pairMonotone (by decide))) ?_ v i
  refine ⟨by unfold Fan ssq; decide, (Arithmetic.gatedSum_bool _ _ _ _).mpr ⟨2, 2, ?_, ?_, rfl⟩⟩
  · show Arithmetic.Gated true (Quad 7) 28 2; rw [Arithmetic.gated_true]; unfold Quad ssq; decide
  · show Arithmetic.Gated true (Quad 7) 28 2; rw [Arithmetic.gated_true]; unfold Quad ssq; decide

/-- **Electrical exhibit, one switch closed.** `Arithmetic.AffineRelation 126 21` with two branches `LinearResistanceLaw 21`, only the
first closed: the only operating point is `(63, 3)`. -/
theorem elec_one_closed (v i : Int) :
    Arithmetic.Inter (Arithmetic.AffineRelation 126 21) (Arithmetic.GatedSum [true, false] (fun _ => LinearResistanceLaw 21) (fun b => b)) v i ↔
      v = 63 ∧ i = 3 := by
  refine Arithmetic.inter_iff_of_point (Arithmetic.affineRelation_pairAntitone 126 (by decide)) (Arithmetic.affineRelation_pairTight 126 (by decide))
    (Arithmetic.gatedSum_pairMonotone _ (fun _ _ => linearResistanceLaw_pairMonotone (by decide))) ?_ v i
  refine ⟨by unfold Arithmetic.AffineRelation; decide, (Arithmetic.gatedSum_bool _ _ _ _).mpr ⟨3, 0, ?_, ?_, rfl⟩⟩
  · show Arithmetic.Gated true (LinearResistanceLaw 21) 63 3; rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide
  · show Arithmetic.Gated false (LinearResistanceLaw 21) 63 0; exact (Arithmetic.gated_false_iff _ _ _).mpr ⟨rfl, 0, lr_origin 21⟩

/-- **Electrical exhibit, both switches closed.** The only operating point is `(42, 4)`, each
branch carrying `2`. -/
theorem elec_both_closed (v i : Int) :
    Arithmetic.Inter (Arithmetic.AffineRelation 126 21) (Arithmetic.GatedSum [true, false] (fun _ => LinearResistanceLaw 21) (fun _ => true)) v i ↔
      v = 42 ∧ i = 4 := by
  refine Arithmetic.inter_iff_of_point (Arithmetic.affineRelation_pairAntitone 126 (by decide)) (Arithmetic.affineRelation_pairTight 126 (by decide))
    (Arithmetic.gatedSum_pairMonotone _ (fun _ _ => linearResistanceLaw_pairMonotone (by decide))) ?_ v i
  refine ⟨by unfold Arithmetic.AffineRelation; decide, (Arithmetic.gatedSum_bool _ _ _ _).mpr ⟨2, 2, ?_, ?_, rfl⟩⟩
  · show Arithmetic.Gated true (LinearResistanceLaw 21) 42 2; rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide
  · show Arithmetic.Gated true (LinearResistanceLaw 21) 42 2; rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide

/-- **Same gating pattern, different coupling magnitude.** In the fan exhibit and the electrical
exhibit, the gating pattern (two identical branches, the second enabled), the operating point
before (`(63, 3)`) and the total flow after (`4`) are the same, but the drop after is `28` for
the fan and ducts and `42` for the linear source and resistors. The combinatorial pattern and the
sign of the effect (`fan_open_more_never_raises`, `group_close_more_never_raises`) do not fix
its size. -/
theorem same_pattern_different_coupling :
    Arithmetic.Inter (Fan 108 5) (Arithmetic.GatedSum [true, false] (fun _ => Quad 7) (fun b => b)) 63 3 ∧
      Arithmetic.Inter (Arithmetic.AffineRelation 126 21) (Arithmetic.GatedSum [true, false] (fun _ => LinearResistanceLaw 21) (fun b => b)) 63 3 ∧
      Arithmetic.Inter (Fan 108 5) (Arithmetic.GatedSum [true, false] (fun _ => Quad 7) (fun _ => true)) 28 4 ∧
      Arithmetic.Inter (Arithmetic.AffineRelation 126 21) (Arithmetic.GatedSum [true, false] (fun _ => LinearResistanceLaw 21) (fun _ => true)) 42 4 ∧
      (28 : Int) ≠ 42 :=
  ⟨(fan_one_open 63 3).mpr ⟨rfl, rfl⟩, (elec_one_closed 63 3).mpr ⟨rfl, rfl⟩,
    (fan_both_open 28 4).mpr ⟨rfl, rfl⟩, (elec_both_closed 42 4).mpr ⟨rfl, rfl⟩,
    by decide⟩

/-- **The duct law is not a linear law.** For `K > 0` there is no `c` with `Quad K = LinearResistanceLaw c`:
`Quad K` allows `(K, 1)` and `(4 * K, 2)`, which no single linear law allows together. -/
theorem quad_ne_lr {K : Int} (hK : 0 < K) (c : Int) : Quad K ≠ LinearResistanceLaw c := by
  intro h
  have h1 : LinearResistanceLaw c K 1 := by rw [← h]; unfold Quad ssq; simp
  have h2 : LinearResistanceLaw c (4 * K) 2 := by
    rw [← h]; unfold Quad ssq; simp; omega
  unfold LinearResistanceLaw at h1 h2
  omega

/-- **Non-identification, the stated case.** There is no `c` with `Quad 1 = LinearResistanceLaw c`. -/
theorem quad_one_ne_lr : ¬ ∃ c, Quad 1 = LinearResistanceLaw c := fun ⟨c, h⟩ => quad_ne_lr (by decide) c h

/-- **The fan law is not a linear source law.** For `K > 0` there are no `E`, `r` with
`Fan P0 K = Arithmetic.AffineRelation E r`: `Fan P0 K` allows `(P0, 0)`, `(P0 - K, 1)` and `(P0 - 4 * K, 2)`. -/
theorem fan_ne_affineRelation (P0 : Int) {K : Int} (hK : 0 < K) (E r : Int) :
    Fan P0 K ≠ Arithmetic.AffineRelation E r := by
  intro h
  have h0 : Arithmetic.AffineRelation E r P0 0 := by rw [← h]; unfold Fan ssq; simp
  have h1 : Arithmetic.AffineRelation E r (P0 - K) 1 := by rw [← h]; unfold Fan ssq; simp
  have h2 : Arithmetic.AffineRelation E r (P0 - 4 * K) 2 := by
    rw [← h]; unfold Fan ssq; simp; omega
  unfold Arithmetic.AffineRelation at h0 h1 h2
  omega

/-- **Same shape, different laws.** The duct `Quad 1` and the resistor `LinearResistanceLaw 1` are both rising,
tight and through `(0, 0)` (the hypotheses of the aggregate results), and they are different
relations. -/
theorem duct_and_resistor_same_shape :
    (Arithmetic.PairMonotone (Quad 1) ∧ Arithmetic.PairTight (Quad 1) ∧ Quad 1 0 0) ∧
      (Arithmetic.PairMonotone (LinearResistanceLaw 1) ∧ Arithmetic.PairTight (LinearResistanceLaw 1) ∧ LinearResistanceLaw 1 0 0) ∧
      Quad 1 ≠ LinearResistanceLaw 1 :=
  ⟨⟨quad_pairMonotone (by decide), quad_pairTight (by decide), quad_origin 1⟩,
    ⟨linearResistanceLaw_pairMonotone (by decide), linearResistanceLaw_pairTight (by decide), lr_origin 1⟩, quad_ne_lr (by decide) 1⟩

/-! ## A one-way branch in the aggregate -/

/-- A one-way element carries flow in one direction only: every point has `i ≥ 0`. -/
theorem thresholdOneWayLaw_flow_nonneg {θ v i : Int} (h : ThresholdOneWayLaw θ v i) : 0 ≤ i := by
  unfold ThresholdOneWayLaw at h; omega

/-- A one-way element with threshold `θ ≥ 0` passes through `(0, 0)`. -/
theorem thresholdOneWayLaw_origin {θ : Int} (hθ : 0 ≤ θ) : ThresholdOneWayLaw θ 0 0 := by
  unfold ThresholdOneWayLaw; omega

/-- The exhibit branches: `true` is `LinearResistanceLaw 3`, `false` is the one-way element `ThresholdOneWayLaw 6`. -/
def owLaw : Bool → ℤ → ℤ → Prop
  | true => LinearResistanceLaw 3
  | false => ThresholdOneWayLaw 6

/-- Both exhibit branches are rising and pass through `(0, 0)`. -/
theorem owLaw_shape : ∀ k ∈ [true, false], Arithmetic.PairMonotone (owLaw k) ∧ owLaw k 0 0 := by
  intro k _
  cases k
  · exact ⟨thresholdOneWayLaw_pairMonotone 6, thresholdOneWayLaw_origin (by decide)⟩
  · exact ⟨linearResistanceLaw_pairMonotone (by decide), lr_origin 3⟩

/-- **One-way exhibit.** On `Arithmetic.AffineRelation 12 1`, with only `LinearResistanceLaw 3` enabled the only operating point is
`(9, 3)`; with the one-way branch `ThresholdOneWayLaw 6` also enabled it is `(6, 6)`, the flow through
`LinearResistanceLaw 3` being `2` and the one-way branch carrying a nonnegative flow (`4` by balance, not stated
separately). The drop is lowered, as `Cascade.Arithmetic.inter_gatedSum_close_more_first_le` requires. -/
theorem oneway_exhibit :
    (∀ v i, Arithmetic.Inter (Arithmetic.AffineRelation 12 1) (Arithmetic.GatedSum [true, false] owLaw (fun b => b)) v i ↔
        v = 9 ∧ i = 3) ∧
      (∀ v i, Arithmetic.Inter (Arithmetic.AffineRelation 12 1) (Arithmetic.GatedSum [true, false] owLaw (fun _ => true)) v i ↔
        v = 6 ∧ i = 6) ∧
      (∀ c, ThresholdOneWayLaw 6 6 c ↔ 0 < c ∨ c = 0) ∧ (∀ a, LinearResistanceLaw 3 6 a ↔ a = 2) := by
  have hS := Arithmetic.affineRelation_pairAntitone 12 (r := 1) (by decide)
  have hT := Arithmetic.affineRelation_pairTight 12 (r := 1) (by decide)
  have hR : ∀ s, Arithmetic.PairMonotone (Arithmetic.GatedSum [true, false] owLaw s) :=
    fun s => Arithmetic.gatedSum_pairMonotone s (fun k hk => (owLaw_shape k hk).1)
  refine ⟨fun v i => Arithmetic.inter_iff_of_point hS hT (hR _) ?_ v i,
    fun v i => Arithmetic.inter_iff_of_point hS hT (hR _) ?_ v i, fun c => ?_, fun a => ?_⟩
  · refine ⟨by unfold Arithmetic.AffineRelation; decide,
      (Arithmetic.gatedSum_bool _ _ _ _).mpr ⟨3, 0, ?_, ?_, rfl⟩⟩
    · show Arithmetic.Gated true (LinearResistanceLaw 3) 9 3; rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide
    · show Arithmetic.Gated false (ThresholdOneWayLaw 6) 9 0
      exact (Arithmetic.gated_false_iff _ _ _).mpr ⟨rfl, 0, thresholdOneWayLaw_origin (by decide)⟩
  · refine ⟨by unfold Arithmetic.AffineRelation; decide,
      (Arithmetic.gatedSum_bool _ _ _ _).mpr ⟨2, 4, ?_, ?_, rfl⟩⟩
    · show Arithmetic.Gated true (LinearResistanceLaw 3) 6 2; rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide
    · show Arithmetic.Gated true (ThresholdOneWayLaw 6) 6 4; rw [Arithmetic.gated_true]; unfold ThresholdOneWayLaw; decide
  · unfold ThresholdOneWayLaw; omega
  · unfold LinearResistanceLaw; omega

/-- **The one-way branch blocks under a reversed source.** On `Arithmetic.AffineRelation (-12) 1` with both branches
enabled the only operating point is `(-9, -3)`, and the one-way branch carries no flow at that
drop. -/
theorem oneway_reverse_blocked :
    (∀ v i, Arithmetic.Inter (Arithmetic.AffineRelation (-12) 1) (Arithmetic.GatedSum [true, false] owLaw (fun _ => true)) v i ↔
        v = -9 ∧ i = -3) ∧ (∀ c, ThresholdOneWayLaw 6 (-9) c ↔ c = 0) := by
  refine ⟨fun v i => Arithmetic.inter_iff_of_point (Arithmetic.affineRelation_pairAntitone (-12) (r := 1) (by decide))
    (Arithmetic.affineRelation_pairTight (-12) (r := 1) (by decide))
    (Arithmetic.gatedSum_pairMonotone _ (fun k hk => (owLaw_shape k hk).1)) ?_ v i, fun c => ?_⟩
  · refine ⟨by unfold Arithmetic.AffineRelation; decide,
      (Arithmetic.gatedSum_bool _ _ _ _).mpr ⟨-3, 0, ?_, ?_, rfl⟩⟩
    · show Arithmetic.Gated true (LinearResistanceLaw 3) (-9) (-3); rw [Arithmetic.gated_true]; unfold LinearResistanceLaw; decide
    · show Arithmetic.Gated true (ThresholdOneWayLaw 6) (-9) 0; rw [Arithmetic.gated_true]; unfold ThresholdOneWayLaw; decide
  · unfold ThresholdOneWayLaw; omega

end Cascade.PortLaws.Operating.Bridge
