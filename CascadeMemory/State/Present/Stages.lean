import CascadeMemory.State.Present.FreeBeyondOrganization
import CascadeMemory.Excursion.Pooling.PooledReach

/-!
# Organizations at stages: splices, persistence, replacement

A **staged organization** is a relation indexed by a stage, `R : C → X → X → Prop`.  `PooledStep R` forgets the stage
of each link, and `ReachInOne R` is reachability at one stage (`Excursion/Pooling/PooledReach.lean`).

* **Splices.**  Links at different stages can compose, with the stage forgotten, into a route (`Splice.spliced_route`)
  that exists at no stage (`Splice.no_stage_has_route`).
* **Persistence and exclusivity.**  When links persist forward, a sole receiver at one stage need not be sole later
  (`Splice.exclusive_not_persistent`).
* **Dated references.**  The latest stage alone does not determine the receiver at the earlier one
  (`latestOnly_not_sufficient`).
* **Continuity criteria.**  Consecutive stages can share a plank while the first and last share none
  (`Examples.Planks.stepwise_not_overlap`), and two criteria can select different claimants
  (`Examples.Planks.two_claimants`).  Two consistent criteria can agree on all positions and descriptions and disagree
  on which bearer a record continues (`seat_criteria`), so continuation is not a function of position and description
  (`identity_not_from_position`).
* **Stage of reading.**  "The valve leaks", read at the stage of the report or at the stage of evaluation, has one
  answer without replacement (`readings_agree_of_no_replacement`) and can have two with one
  (`readings_differ_under_replacement`).
-/

set_option autoImplicit false

namespace Cascade.State.Present.Stages

open Cascade.Answer Cascade.Family Cascade.Sufficiency Cascade.Excursion.Pooling

/-! ## Splices and persistence -/

namespace Splice

/-- Two stages, three places: at stage `0` there is a link `0 → 1`; at stage `1` it is gone and there is a
link `1 → 2`. -/
def rerouted : Fin 2 → Fin 3 → Fin 3 → Prop := fun c a b => (c = 0 ∧ a = 0 ∧ b = 1) ∨ (c = 1 ∧ a = 1 ∧ b = 2)

theorem spliced_route : Relation.ReflTransGen (PooledStep rerouted) 0 2 :=
  (Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl, rfl⟩⟩).tail ⟨1, Or.inr ⟨rfl, rfl, rfl⟩⟩

theorem no_stage_has_route : ¬ ReachInOne rerouted 0 2 := by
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

/-! ## Dated references -/

/-- The receiver at the earlier and at the later of two stages (`true` for socket A). -/
abbrev TwoReceivers := Bool × Bool

/-- The subject of a record made at the earlier stage: the receiver then. -/
def earlierSubject (h : TwoReceivers) : Bool := h.1

theorem latestOnly_not_sufficient :
    ¬ ∃ g : Bool → Bool, SuffOn (Set.univ : Set TwoReceivers) earlierSubject Prod.snd g := by
  rintro ⟨g, hg⟩
  have h1 := hg (true, false) trivial
  have h2 := hg (false, false) trivial
  simp only [earlierSubject] at h1 h2
  exact Bool.noConfusion (h1.trans h2.symm)

/-! ## Replacement and continuity criteria -/

namespace Examples.Planks

/-- A two-socket assembly over three stages: which plank is in each socket.  One plank is replaced at each
step. -/
def occ : Fin 3 → Bool → Fin 4
  | 0, false => 0 | 0, true => 1
  | 1, false => 2 | 1, true => 1
  | 2, false => 2 | 2, true => 3

/-- Two stages share a plank in place. -/
def SharePlank (s s' : Fin 3) : Prop := ∃ σ, occ s σ = occ s' σ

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

theorem two_claimants :
    ByMaterial gathered ∧ ¬ ByMaintenance gathered ∧ ByMaintenance (occ 2) ∧ ¬ ByMaterial (occ 2) := by
  refine ⟨fun σ => by cases σ <;> rfl, ?_, ⟨rfl, stepwise_not_overlap.1, stepwise_not_overlap.2.1⟩, ?_⟩
  · rintro ⟨h, _⟩
    exact absurd (congrFun h false) (by decide)
  · intro h
    exact absurd (h false) (by decide)

end Examples.Planks

/-! ## Reference under replacement -/

/-- A two-stage record of one socket: the occupant at each stage, and whether each body leaks. -/
structure SocketLog where
  /-- The body in the socket at stage `0` and at stage `1`. -/
  occupant : Fin 2 → Fin 2
  /-- Whether a body leaks (a property of the body). -/
  leaks : Fin 2 → Bool

/-- "The valve leaks", read at stage `s`: the body installed then leaks. -/
def leaksAt (h : SocketLog) (s : Fin 2) : Bool := h.leaks (h.occupant s)

theorem readings_agree_of_no_replacement (h : SocketLog) (hr : h.occupant 0 = h.occupant 1) :
    leaksAt h 0 = leaksAt h 1 := by
  unfold leaksAt; rw [hr]

theorem readings_differ_under_replacement :
    ∃ h : SocketLog, leaksAt h 0 = true ∧ leaksAt h 1 = «false» :=
  ⟨⟨fun s => s, fun b => b == 0⟩, by decide, by decide⟩

/-! ## Continuation by a criterion -/

/-- Earlier bearers `E` and later records `L`, each with a position in `S` and a description in `D`, and a supplied
criterion: `crit e l` says that the record `l` continues the bearer `e`. -/
structure Continuation (E L S D : Type) where
  slot₀ : E → S
  desc₀ : E → D
  slot₁ : L → S
  desc₁ : L → D
  crit : E → L → Bool

namespace Continuation
variable {E L S D : Type}

/-- No two records continue one bearer, and no record continues two. -/
def Consistent (P : Continuation E L S D) : Prop :=
  (∀ e l l', P.crit e l = true → P.crit e l' = true → l = l') ∧
    ∀ e e' l, P.crit e l = true → P.crit e' l = true → e = e'

/-- The positions and descriptions, without the criterion. -/
def data (P : Continuation E L S D) : (E → S) × (E → D) × (L → S) × (L → D) := (P.slot₀, P.desc₀, P.slot₁, P.desc₁)

end Continuation

/-- Two earlier bearers, `false` in the seat and `true` elsewhere, and one later record in the seat with the description
of `false`.  By custody of the seat the record continues `false`; by material it continues `true`. -/
def seat (byMaterial : Bool) : Continuation Bool Unit Bool Bool :=
  ⟨id, id, fun _ => false, fun _ => false, fun e _ => e == byMaterial⟩

theorem seat_criteria : (∀ m, (seat m).Consistent) ∧ (seat false).data = (seat true).data ∧
    ∀ m e, (seat m).crit e () = true ↔ e = m :=
  ⟨fun _ => ⟨fun _ _ _ _ _ => rfl, fun _ _ _ h h' => (beq_iff_eq.1 h).trans (beq_iff_eq.1 h').symm⟩, rfl,
    fun _ _ => beq_iff_eq⟩

theorem identity_not_from_position :
    ¬ ∃ g, SuffOn (Set.range seat) (fun P => P.crit false ()) Continuation.data g := by
  rintro ⟨g, hg⟩
  have h1 := hg (seat false) ⟨false, rfl⟩
  have h2 := hg (seat true) ⟨true, rfl⟩
  rw [seat_criteria.2.1] at h1
  exact Bool.noConfusion (h1.trans h2.symm)

end Cascade.State.Present.Stages
