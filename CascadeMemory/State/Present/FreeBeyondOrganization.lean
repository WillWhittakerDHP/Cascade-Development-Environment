import BookI.Families
import Cascade.Sufficiency
import Organization.Occurrence
import CascadeMemory.Histories.Time.Examples.FurnaceOrders
import CascadeMemory.Reference.Kinds.DegreesOfFreedom
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Questions free beyond an organization

* **A degree of freedom beyond the organization.**  `Reference.Kinds.DegreesOfFreedom.FreeOf Γ q org`: two admissible
  presents with the same organization answer `q` differently.  Equivalently `q` is underdetermined on some
  organizational fibre (`freeBeyond_iff_fibre`), and equivalently, on some fibre two values of `q` can be observed whose
  admitted families are nonempty and disjoint (`freeBeyond_iff_two_observations`).  There is none when the organization
  is injective on the family (`not_freeBeyond_of_injOn`).  Any variable that suffices for `q` together with the
  organization determines the answer on each fibre (`refines_of_pair_suff`).
* **An operable link.**  A present is a fixed arrangement with a mode (`Present`), and `effective` is its relation in
  effect.  Questions about what is connected factor through `effective` (`route_question_factors`), what is equipped
  does not (`equipped_not_recoverable`), and one arrangement can have different routes (`same_org_different_route`,
  `valve_freeBeyond`).
* **Ordered observations.**  "Adjacent, then connected" leaves open whether the link changed
  (`ordered_records_do_not_give_change`); it is settled once the first record excludes connection
  (`change_of_exclusion`).
* **A total and its parts.**  A total can leave a part open (`aggregate_leaves_parts_open`).
* **Occurrences without order.**  Two step sequences have isomorphic occurrence structures over their endpoints
  (`IsoOver`) and different first steps (`Examples.Furnace.same_occurrences_different_order`).
-/

set_option autoImplicit false

namespace Cascade.State.Present

open Relation (ReflTransGen)
open Cascade.Answer Cascade.Family Cascade.Sufficiency
open Cascade.Reference.Kinds.DegreesOfFreedom (FreeOf)

/-! ## A degree of freedom beyond the organization -/

section Freedom
variable {M Org A : Type}

/-! A degree of freedom beyond the organization `org`, for the question `q` on the family `Γ`, is `FreeOf Γ q org`: two
admissible presents with the same organization and different answers. -/

theorem freeBeyond_iff_fibre {Γ : Set M} {org : M → Org} {q : M → A} :
    FreeOf Γ q org ↔ ∃ o, Field.Underdetermined (restrict Γ fun m => org m = o) q :=
  ⟨fun ⟨m, hm, m', hm', e, hne⟩ => ⟨org m, m, ⟨hm, rfl⟩, m', ⟨hm', e.symm⟩, hne⟩,
    fun ⟨_, m, hm, m', hm', hne⟩ => ⟨m, hm.1, m', hm'.1, hm.2.trans hm'.2.symm, hne⟩⟩

theorem freeBeyond_iff_two_observations {Γ : Set M} {org : M → Org} {q : M → A} :
    FreeOf Γ q org ↔ ∃ o a a',
      let admits := fun v => restrict (restrict Γ fun m => org m = o) fun m => q m = v
      (admits a).Nonempty ∧ (admits a').Nonempty ∧ Disjoint (admits a) (admits a') := by
  constructor
  · rintro ⟨m, hm, m', hm', e, hne⟩
    exact ⟨org m, q m, q m', ⟨m, ⟨hm, rfl⟩, rfl⟩, ⟨m', ⟨hm', e.symm⟩, rfl⟩,
      Set.disjoint_left.2 fun _ h h' => hne (h.2.symm.trans h'.2)⟩
  · rintro ⟨o, a, a', ⟨m, hm, h⟩, ⟨m', hm', h'⟩, hd⟩
    exact ⟨m, hm.1, m', hm'.1, hm.2.trans hm'.2.symm, fun e =>
      Set.disjoint_left.1 hd ⟨hm, h⟩ ⟨hm, e.trans h'⟩⟩

theorem not_freeBeyond_of_injOn {Γ : Set M} {org : M → Org} (hinj : ∀ m ∈ Γ, ∀ m' ∈ Γ, org m = org m' → m = m')
    (q : M → A) : ¬ FreeOf Γ q org := fun ⟨m, hm, m', hm', e, hne⟩ => hne (congrArg q (hinj m hm m' hm' e))

theorem refines_of_pair_suff {S : Type} {Γ : Set M} {org : M → Org} {q : M → A} (s : M → S) (q' : Org × S → A)
    (h : SuffOn Γ q (fun m => (org m, s m)) q') {m m' : M} (hm : m ∈ Γ) (hm' : m' ∈ Γ) (eo : org m = org m')
    (es : s m = s m') : q m = q m' := by
  rw [h m hm, h m' hm']
  show q' (org m, s m) = q' (org m', s m')
  rw [eo, es]

end Freedom

/-! ## An operable link -/

section Operable
variable {N : Type}

/-- What an arrangement equips: the links that can carry. -/
structure Equipped (N : Type) where
  link : N → N → Prop

/-- A fixed arrangement and which of its links are exercised. -/
structure Present (N : Type) where
  org : Equipped N
  mode : N → N → Bool

/-- The relation in effect: the links that are equipped and exercised. -/
def effective (p : Present N) : N → N → Prop := fun a b => p.org.link a b ∧ p.mode a b = true

theorem route_question_factors (Γ : Set (Present N)) (a b : N) :
    Field Γ (fun p => ReflTransGen (effective p) a b) = Field (effective '' Γ) (fun R => ReflTransGen R a b) :=
  field_view (α := effective) (q' := fun R => ReflTransGen R a b) fun _ _ => rfl

/-- A closed valve between `0` and `1`. -/
def closedValve : Present (Fin 2) := ⟨⟨fun a b => a = 0 ∧ b = 1⟩, fun _ _ => false⟩
/-- The same valve, open. -/
def openValve : Present (Fin 2) := ⟨⟨fun a b => a = 0 ∧ b = 1⟩, fun _ _ => true⟩
/-- No link at all. -/
def noLink : Present (Fin 2) := ⟨⟨fun _ _ => False⟩, fun _ _ => true⟩

theorem same_org_different_route :
    closedValve.org = openValve.org ∧ ReflTransGen (effective openValve) 0 1 ∧
      ¬ ReflTransGen (effective closedValve) 0 1 := by
  refine ⟨rfl, ReflTransGen.single ⟨⟨rfl, rfl⟩, rfl⟩, fun h => ?_⟩
  rcases ReflTransGen.cases_head h with e | ⟨c, hc, -⟩
  · exact absurd e (by decide)
  · exact Bool.noConfusion hc.2

theorem valve_freeBeyond :
    FreeOf (Set.univ : Set (Present (Fin 2))) (fun p => ReflTransGen (effective p) 0 1) (fun p => p.org) :=
  ⟨openValve, trivial, closedValve, trivial, rfl, fun e =>
    same_org_different_route.2.2
      ((show ReflTransGen (effective openValve) 0 1 = ReflTransGen (effective closedValve) 0 1 from e) ▸
        same_org_different_route.2.1)⟩

theorem equipped_not_recoverable :
    effective closedValve = effective noLink ∧ closedValve.org.link 0 1 ∧ ¬ noLink.org.link 0 1 := by
  refine ⟨?_, ⟨rfl, rfl⟩, fun h => h⟩
  funext a b
  exact propext ⟨fun h => Bool.noConfusion h.2, fun h => h.1.elim⟩

end Operable

/-! ## Ordered observations -/

/-- Two stages of one operable link: whether it is exercised at the earlier and at the later observation. -/
abbrev TwoStages := Bool × Bool

/-- The ordered records "adjacent at the first observation, connected at the second": adjacency is the
equipped link, which both stages have, so the records constrain only the later stage. -/
def adjacentThenConnected : Set TwoStages := {s | s.2 = true}

/-- Whether the two observations of the link differ. -/
def changed (s : TwoStages) : Bool := s.1 != s.2

theorem ordered_records_do_not_give_change : Field adjacentThenConnected changed = {true, false} := by
  ext b
  constructor
  · intro _; cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨(false, true), rfl, rfl⟩
    · exact ⟨(true, true), rfl, rfl⟩

theorem change_of_exclusion :
    Field (restrict adjacentThenConnected fun s => s.1 = false) changed = {true} := by
  refine Field.determined_iff.1 ⟨⟨(false, true), rfl, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨hb, ha⟩
  simp only at ha hb
  subst ha
  subst hb
  rfl

/-! ## A total and its parts -/

/-- Presents of a two-leg junction: the flow in each leg, `0`, `1` or `2`. -/
abbrev TwoLegs := Fin 3 × Fin 3

/-- The total flow. -/
def aggregate (p : TwoLegs) : Nat := p.1.val + p.2.val

theorem aggregate_leaves_parts_open :
    Field (restrict (Set.univ : Set TwoLegs) fun p => aggregate p = 2) Prod.fst = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  fin_cases a
  · exact ⟨(0, 2), ⟨trivial, rfl⟩, rfl⟩
  · exact ⟨(1, 1), ⟨trivial, rfl⟩, rfl⟩
  · exact ⟨(2, 0), ⟨trivial, rfl⟩, rfl⟩

/-! ## Occurrences without order -/

namespace Examples.Furnace

open Histories.Time.Examples.FurnaceOrders _root_.Organization.Occurrence

/-- A waiting furnace whose call is released. -/
def released : Furnace := { waiting with call := false }
/-- A waiting furnace whose blower is off. -/
def blowerOff : Furnace := { waiting with blower := false }

/-- Release and restore the call, then switch the blower off and on. -/
def callFirst : List Op := [.callOff, .callOn, .blowerOff, .blowerOn]
/-- Switch the blower off and on, then release and restore the call. -/
def blowerFirst : List Op := [.blowerOff, .blowerOn, .callOff, .callOn]

/-- The occurrences of the first sequence from `waiting`, by position, with their endpoints. -/
def endsCall : Fin 4 → Furnace × Furnace :=
  ![(waiting, released), (released, waiting), (waiting, blowerOff), (blowerOff, waiting)]
/-- The occurrences of the second. -/
def endsBlower : Fin 4 → Furnace × Furnace :=
  ![(waiting, blowerOff), (blowerOff, waiting), (waiting, released), (released, waiting)]

theorem same_occurrences_different_order :
    run callFirst waiting = some waiting ∧ run blowerFirst waiting = some waiting ∧ IsoOver endsCall endsBlower ∧
      (endsCall 0).2.call = false ∧ (endsBlower 0).2.call = true := by
  refine ⟨by decide, by decide,
    ⟨⟨fun i => i + 2, fun i => i + 2, fun i => by fin_cases i <;> rfl, fun i => by fin_cases i <;> rfl⟩, ?_⟩,
    rfl, rfl⟩
  intro o
  fin_cases o <;> rfl

end Examples.Furnace

end Cascade.State.Present
