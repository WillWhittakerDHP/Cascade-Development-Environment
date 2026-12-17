import Cascade.Answer.Field
import Cascade.Family
import Cascade.Sufficiency
import Mathlib.Order.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic


/-!
# B3-A10 · Transfer test: the preparation's stage results on locked N-r2

Nothing here is adopted.  This module imports locked N-r2 and Mathlib only.

The body below is copied **byte for byte** from
`sources/BookIII-preparation/lean/BookIII/State/Stages.lean` (archive SHA-256
`7786b666a504c8c890c806f20a19df3fda4efbfe0b67e2a4e7c3ca516ed7a03d`), from the heading
"Splices and persistence" up to, and excluding, `identity_not_from_position`.  Only the module header
and the enclosing namespace differ.  That theorem is not transferred: it depends on the historical
`CascadePositive.DirectionPersistence` seat fixture, which N-r2 does not contain.  One later change
departs from the copy: the two readings of the last section, `atReportTime` and `atEvalTime` in the
preparation, are here the one reading `leaksAt` at stages `0` and `1`, and the two theorems about
them are stated over it.

Elaborating this file against N-r2 is a **transfer check**: the statements and proofs of the
transferred declarations (`oneStage_of_persist`, `reach_persists`, `Splice.spliced_route`,
`Splice.no_stage_has_route`, `Splice.exclusive_not_persistent`, `latestOnly_not_sufficient`,
`dated_sufficient`, `same_body_iff_no_replacement`, `body_field_open`, `body_field_dated`,
`Planks.stepwise_not_overlap`, `Planks.two_claimants`, `readings_agree_of_no_replacement`,
`readings_differ_under_replacement`) hold with N-r2's `Cascade.Answer.Field`,
`Cascade.Family.restrict` and `Cascade.Sufficiency.SuffOn` in place of the Second Assembly's.  The
interpretive scope stated in the original docstring (and in the stage-composition record: forward
persistence is a premise, not a stage theory) is unchanged by the transfer.
-/

set_option autoImplicit false

namespace CascadeResearch.Transfer.State

open Cascade.Answer Cascade.Family Cascade.Sufficiency

/-! ## Splices and persistence -/

section Staged
variable {C X : Type}

/-- Reachability with the stage forgotten: each link is taken from some stage. -/
def SplicedReach (R : C → X → X → Prop) (a b : X) : Prop := Relation.ReflTransGen (fun x y => ∃ c, R c x y) a b

/-- Reachability at one stage. -/
def StageReach (R : C → X → X → Prop) (a b : X) : Prop := ∃ c, Relation.ReflTransGen (R c) a b


theorem spliced_of_stage {R : C → X → X → Prop} {a b : X} (h : StageReach R a b) : SplicedReach R a b := by
  obtain ⟨c, hc⟩ := h
  exact Relation.ReflTransGen.mono (fun _ _ h => ⟨c, h⟩) _ _ hc

/-- **Forward persistence repairs reachability.**  Over linearly ordered stages, if every link persists to
later stages, a route assembled from links of different stages is a route at one stage (the latest used). -/
theorem oneStage_of_persist [LinearOrder C] [Nonempty C] {R : C → X → X → Prop}
    (hp : ∀ s s' a b, s ≤ s' → R s a b → R s' a b) {a b : X} (h : SplicedReach R a b) : StageReach R a b := by
  induction h with
  | refl => exact ⟨Classical.arbitrary C, Relation.ReflTransGen.refl⟩
  | tail _ hstep ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨c, hc⟩ := hstep
    exact ⟨max s c, (Relation.ReflTransGen.mono (fun x y h => hp s (max s c) x y (le_max_left _ _) h) _ _ hs).tail
      (hp c (max s c) _ _ (le_max_right _ _) hc)⟩

/-- Under forward persistence a route at a stage holds at every later stage. -/
theorem reach_persists [Preorder C] {R : C → X → X → Prop} (hp : ∀ s s' a b, s ≤ s' → R s a b → R s' a b)
    {s s' : C} (hss : s ≤ s') {a b : X} (h : Relation.ReflTransGen (R s) a b) :
    Relation.ReflTransGen (R s') a b :=
  Relation.ReflTransGen.mono (fun x y h => hp s s' x y hss h) _ _ h

end Staged

namespace Splice

/-- Two stages, three places: at stage `0` there is a link `0 → 1`; at stage `1` it is gone and there is a
link `1 → 2`. -/
def rerouted : Fin 2 → Fin 3 → Fin 3 → Prop := fun c a b => (c = 0 ∧ a = 0 ∧ b = 1) ∨ (c = 1 ∧ a = 1 ∧ b = 2)

/-- **A spliced route.**  With the stage forgotten, `0` reaches `2`. -/
theorem spliced_route : SplicedReach rerouted 0 2 :=
  (Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl, rfl⟩⟩).tail ⟨1, Or.inr ⟨rfl, rfl, rfl⟩⟩

/-- **No stage has the route.** -/
theorem no_stage_has_route : ¬ StageReach rerouted 0 2 := by
  rintro ⟨c, h⟩
  have key : ∀ y, Relation.ReflTransGen (rerouted c) 0 y → y = 0 ∨ (c = 0 ∧ y = 1) := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | tail _ hs ih =>
      rcases ih with rfl | ⟨rfl, rfl⟩
      · rcases hs with ⟨rfl, -, rfl⟩ | ⟨-, h0, -⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd h0 (by decide)
      · rcases hs with ⟨-, h0, -⟩ | ⟨h1, -, -⟩
        · exact absurd h0 (by decide)
        · exact absurd h1 (by decide)
  rcases key 2 h with h' | ⟨-, h'⟩ <;> exact absurd h' (by decide)

/-- A growing organization: at stage `0` the source `0` feeds `1`; at stage `1` it also feeds `2`. -/
def grown : Fin 2 → Fin 3 → Fin 3 → Prop := fun c a b => (a = 0 ∧ b = 1) ∨ (c = 1 ∧ a = 0 ∧ b = 2)

/-- **Persistence does not repair exclusivity.**  Links persist forward; at stage `0` the place `1` is the
sole receiver from `0`, at stage `1` it is not.  A "sole receiver" claim carried from an earlier stage needs
persistence of the ABSENCE of other links. -/
theorem exclusive_not_persistent :
    (∀ s s' a b, s ≤ s' → grown s a b → grown s' a b) ∧ (∀ b, grown 0 0 b → b = 1) ∧ ¬ ∀ b, grown 1 0 b → b = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro s s' a b hss (h | ⟨rfl, h⟩)
    · exact Or.inl h
    · have : s' = 1 := le_antisymm (Fin.le_last _) hss
      exact Or.inr ⟨this, h⟩
  · rintro b (⟨-, rfl⟩ | ⟨h, -⟩)
    · rfl
    · exact absurd h (by decide)
  · intro h
    exact absurd (h 2 (Or.inr ⟨rfl, rfl, rfl⟩)) (by decide)

end Splice

/-! ## A dated reference keeps its subject -/

/-- What a reference question reads of a two-stage history: the receiver at the earlier and at the later
stage (`true` for socket A). -/
abbrev TwoReceivers := Bool × Bool

/-- The subject of a record made at the earlier stage: the receiver then. -/
def earlierSubject (h : TwoReceivers) : Bool := h.1

/-- **A latest-only summary does not answer what the earlier record referred to.** -/
theorem latestOnly_not_sufficient :
    ¬ ∃ g : Bool → Bool, SuffOn (Set.univ : Set TwoReceivers) earlierSubject Prod.snd g := by
  rintro ⟨g, hg⟩
  have h1 := hg (true, false) trivial
  have h2 := hg (false, false) trivial
  simp only [earlierSubject] at h1 h2
  exact Bool.noConfusion (h1.trans h2.symm)

/-- **The dated pair does.** -/
theorem dated_sufficient : SuffOn (Set.univ : Set TwoReceivers) earlierSubject id Prod.fst := fun _ _ => rfl

/-! ## Socket and body -/

section Sockets
variable {S B : Type}

/-- Two records registered to the socket `σ`, at an earlier and a later stage, concern the same socket,
whatever was installed. -/
theorem same_socket_always (occ₀ occ₁ : S → B) (σ : S) : (σ, occ₀ σ).1 = (σ, occ₁ σ).1 := rfl

end Sockets

/-- The alternatives for one socket between two stages: the body was replaced, or not. -/
abbrev Replaced := Bool

/-- The body installed at the earlier stage (`0`) and at the later (`0` again, or the replacement `1`). -/
def bodyAt (r : Replaced) : Fin 2 → Fin 2 := fun stage => if stage = 1 ∧ r = true then 1 else 0

/-- Do the earlier and the later record concern the same body? -/
def sameBody (r : Replaced) : Bool := bodyAt r 0 == bodyAt r 1

/-- **Same body exactly when the occupant was not replaced.** -/
theorem same_body_iff_no_replacement (r : Replaced) : sameBody r = true ↔ r = false := by
  cases r <;> decide

/-- **Without dated evidence the body question is open** although the socket question is settled. -/
theorem body_field_open : Field (Set.univ : Set Replaced) sameBody = {true, false} := by
  ext b
  constructor
  · intro _; cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨false, trivial, by decide⟩
    · exact ⟨true, trivial, by decide⟩

/-- **Dated no-replacement evidence settles it.** -/
theorem body_field_dated : Field (restrict (Set.univ : Set Replaced) fun r => r = false) sameBody = {true} :=
  Field.determined_iff.1 ⟨⟨false, trivial, rfl⟩, fun r hr => by rw [show r = false from hr.2]; decide⟩

/-! ## Replacement and continuity criteria -/

namespace Planks

/-- A two-socket assembly over three stages: which plank is in each socket.  One plank is replaced at each
step. -/
def occ : Fin 3 → Bool → Fin 4
  | 0, false => 0 | 0, true => 1
  | 1, false => 2 | 1, true => 1
  | 2, false => 2 | 2, true => 3

/-- Two stages share a plank in place. -/
def SharePlank (s s' : Fin 3) : Prop := ∃ σ, occ s σ = occ s' σ

/-- **Stepwise continuity is not material overlap.**  Each consecutive pair of stages shares a plank in place;
the first and the last share none.  "The same assembly" holds along the chain of replacements and fails by
material overlap: identity through replacement is relative to a stated continuity criterion. -/
theorem stepwise_not_overlap : SharePlank 0 1 ∧ SharePlank 1 2 ∧ ¬ SharePlank 0 2 := by
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  rintro ⟨σ, h⟩
  cases σ <;> exact absurd h (by decide)

/-- The hull rebuilt from the discarded planks: the original planks, in their original sockets. -/
def gathered : Bool → Fin 4
  | false => 0 | true => 1

/-- A candidate hull continues the original **by material** when it holds the original planks in place. -/
def ByMaterial (c : Bool → Fin 4) : Prop := ∀ σ, c σ = occ 0 σ

/-- A candidate hull continues the original **by maintenance** when it is the last stage of a chain of stages
each sharing a plank in place with the next. -/
def ByMaintenance (c : Bool → Fin 4) : Prop := c = occ 2 ∧ SharePlank 0 1 ∧ SharePlank 1 2

/-- **Two hulls in the harbour, two criteria, two answers** (the Records of Theseus, "the ship of gathered
parts").  The gathered hull continues the original by material and not by maintenance; the maintained hull by
maintenance and not by material.  "Which one is the ship" is a question about the criterion, and the two
criteria select different claimants. -/
theorem two_claimants :
    ByMaterial gathered ∧ ¬ ByMaintenance gathered ∧ ByMaintenance (occ 2) ∧ ¬ ByMaterial (occ 2) := by
  refine ⟨fun σ => by cases σ <;> rfl, ?_, ⟨rfl, stepwise_not_overlap.1, stepwise_not_overlap.2.1⟩, ?_⟩
  · rintro ⟨h, _⟩
    exact absurd (congrFun h false) (by decide)
  · intro h
    exact absurd (h false) (by decide)

end Planks

/-! ## Reference under replacement: whose time? -/

/-- A two-stage record of one socket: the occupant at each stage, and whether each body ever leaked. -/
structure SocketLog where
  /-- The body in the socket at stage `0` and at stage `1`. -/
  occupant : Fin 2 → Fin 2
  /-- Whether a body leaks (a property of the body). -/
  leaks : Fin 2 → Bool

/-- "The valve leaks", read at stage `s`: about the body installed then.  Read at the stage the
report was made it is `leaksAt h 0`; read at the stage of evaluation, about the body installed now,
it is `leaksAt h 1`.  (The preparation named the two readings `atReportTime` and `atEvalTime`; they
are this one reading at the two stages.) -/
def leaksAt (h : SocketLog) (s : Fin 2) : Bool := h.leaks (h.occupant s)

/-- **The two readings agree on every log without replacement** … -/
theorem readings_agree_of_no_replacement (h : SocketLog) (hr : h.occupant 0 = h.occupant 1) :
    leaksAt h 0 = leaksAt h 1 := by
  unfold leaksAt; rw [hr]

/-- **… and come apart on a log with one** (Gen3 `U9C8`, item (ii)): the old valve leaked, it was replaced,
the new one does not.  A report about "the valve" registered to the socket does not say which reading it has;
the reading is a datum of the record. -/
theorem readings_differ_under_replacement :
    ∃ h : SocketLog, leaksAt h 0 = true ∧ leaksAt h 1 = false :=
  ⟨⟨fun s => s, fun b => b == 0⟩, by decide, by decide⟩

end CascadeResearch.Transfer.State
