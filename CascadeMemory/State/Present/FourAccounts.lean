import CascadeMemory.State.Present.Stages
import Mathlib.Tactic.FinCases
import Organization.Incidence

/-!
# Four descriptions of a socket over three stages

One socket between two endpoints, over three stages.  At a stage the socket is `absent` (nothing installed), or holds
one of two bodies, `closed` or `opened`.  A **world** is a stage-indexed assignment (`World`).  The questions are
`installed s`, `connects s` and `sameBody s s'` (whether two dated observations concern the same installed body).

**(A) Equipment and mode** (`descA`).  Its components are the answers to `installed` and `connects`, and it does not see
a replacement (`replacement_invisible_to_A`).

**(B) The relation in effect** (`flip connects`).  It is the second component of (A) and does not separate
closed from absent (`closed_absent_collapse_B`).  On the worlds with no installed-and-closed stage it determines (A)
(`B_determines_A_of_noClosed`).

**(B⁺) Occupant and mode** (`descRich`).  It determines the world (`rich_injective`).  On the worlds where only body `0`
occurs, (A) determines it (`A_determines_rich_of_oneBody`).

**(C) Record profiles** (`Organization.Incidence.fib`).  A profile is the set of records a world
satisfies.  Records that say when something is installed and when it connects, and do not name the body, leave
`sameBody` open (`sameBody_free_beyond_profile`).

**(D) Coordinates, admission, order.**
* The admitted configurations of occupant and mode are not a product (`admitted_not_product`).
* Two families of worlds can have the same configurations at every stage and different answers to `sameBody`
  (`occurrences_do_not_give_sameBody`).
* A sequence that leaves a value and returns to it is monotone for no antisymmetric relation (`no_order_on_states`),
  such as `cycled`.

**Laws and records.**  "Connected at stages 0 and 2" determines "connected at stage 1" on the family in which the socket
does not change (`constant_by_law_determined`), and leaves it open on the family of all worlds
(`unobserved_between_open`).

**Different changes, the same later observation** (`different_changes_same_later`).  Closing and reopening differs from
no change under (A) and (B), with the same reading at the last stage.  Replacing the body is the same as no change under
(A), and differs from it under (B⁺).
-/

set_option autoImplicit false

namespace Cascade.State.Present.Accounts

open Cascade.Answer Cascade.Family
open _root_.Organization.Incidence (fib)

/-- The two bodies that can occupy the socket. -/
abbrev Body := Fin 2

/-- What is at the socket at a stage. -/
inductive Slot where
  | absent
  | closed (b : Body)
  | opened (b : Body)
  deriving DecidableEq

/-- A world: the socket at each of three stages. -/
abbrev World := Fin 3 → Slot

/-- The occupant, if any. -/
def Slot.body : Slot → Option Body
  | Slot.absent => none
  | Slot.closed b => some b
  | Slot.opened b => some b

/-- Whether a link is installed. -/
def Slot.inst : Slot → Bool
  | Slot.absent => false
  | _ => true

/-- Whether the link connects the endpoints. -/
def Slot.conn : Slot → Bool
  | Slot.opened _ => true
  | _ => false

/-- Whether a link is installed at stage `s`. -/
def installed (s : Fin 3) (w : Accounts.World) : Bool := (w s).inst

/-- Whether the endpoints are connected at stage `s`. -/
def connects (s : Fin 3) (w : Accounts.World) : Bool := (w s).conn

/-- Whether a body is installed at `s` and the same one at `s'`. -/
def sameBody (s s' : Fin 3) (w : Accounts.World) : Bool := decide ((w s).body ≠ none ∧ (w s).body = (w s').body)

/-! ## (A), (B), (B⁺) as descriptions -/

/-- (A): what is equipped, and its mode. -/
def descA (w : Accounts.World) : Fin 3 → Bool × Bool := fun s => ((w s).inst, (w s).conn)

/-! (B), the relation in effect, is the question `connects` read as a description:
`flip connects w : Fin 3 → Bool`. -/

/-- (B⁺): the occupant, if any, and its mode. -/
def descRich (w : Accounts.World) : Fin 3 → Option Body × Bool := fun s => ((w s).body, (w s).conn)

theorem rich_injective : Function.Injective descRich := by
  intro w w' h
  funext s
  have hs := congrFun h s
  simp only [descRich, Prod.mk.injEq] at hs
  cases hw : w s <;> cases hw' : w' s <;> simp_all [Slot.body, Slot.conn]

/-- A world whose socket holds body `0`, closed, at every stage. -/
def allClosed : Accounts.World := fun _ => Slot.closed 0

/-- A world with nothing installed. -/
def allAbsent : Accounts.World := fun _ => Slot.absent

theorem closed_absent_collapse_B :
    flip connects allClosed = flip connects allAbsent ∧ installed 0 allClosed ≠ installed 0 allAbsent ∧
      descA allClosed ≠ descA allAbsent :=
  ⟨rfl, by decide, fun h => absurd (congrFun h 0) (by decide)⟩

/-- No stage has a link installed and closed. -/
def NoClosed (w : Accounts.World) : Prop := ∀ s, ∀ b, w s ≠ Slot.closed b

theorem B_determines_A_of_noClosed {w w' : Accounts.World} (hw : NoClosed w) (hw' : NoClosed w')
    (h : flip connects w = flip connects w') :
    descA w = descA w' := by
  funext s
  have hs := congrFun h s
  have h1 := hw s
  have h2 := hw' s
  simp only [flip, connects] at hs
  simp only [descA]
  cases e : w s <;> cases e' : w' s <;> simp_all [Slot.inst, Slot.conn]

/-- Body `0` open throughout. -/
def kept : Accounts.World := fun _ => Slot.opened 0

/-- Body `0` open at stage `0`; replaced by body `1`, open, from stage `1`. -/
def replaced : Accounts.World := fun s => if s = 0 then Slot.opened 0 else Slot.opened 1

theorem replacement_invisible_to_A :
    descA kept = descA replaced ∧ sameBody 0 2 kept = true ∧ sameBody 0 2 replaced = false ∧
      descRich kept ≠ descRich replaced := by
  refine ⟨?_, by decide, by decide, fun h => absurd (congrFun h 2) (by decide)⟩
  funext s
  fin_cases s <;> rfl

/-- Only body `0` ever occupies the socket. -/
def OneBody (w : Accounts.World) : Prop := ∀ s, (w s).body = none ∨ (w s).body = some 0

theorem A_determines_rich_of_oneBody {w w' : Accounts.World} (hw : OneBody w) (hw' : OneBody w')
    (h : descA w = descA w') :
    descRich w = descRich w' := by
  funext s
  have hs := congrFun h s
  have h1 := hw s
  have h2 := hw' s
  simp only [descA, Prod.mk.injEq] at hs
  simp only [descRich]
  cases e : w s <;> cases e' : w' s <;> simp_all [Slot.inst, Slot.conn, Slot.body]

/-! ## Laws and records -/

/-- The law that the socket is the same at all three stages. -/
def keptByLaw : Set Accounts.World := {w | w 1 = w 0 ∧ w 2 = w 0}

/-- The record: connected at stage `0` and at stage `2`. -/
def openAtEnds (w : Accounts.World) : Prop := connects 0 w = true ∧ connects 2 w = true

theorem constant_by_law_determined : Field.Determined (restrict keptByLaw openAtEnds) (connects 1) «true» := by
  refine ⟨⟨kept, ⟨rfl, rfl⟩, rfl, rfl⟩, ?_⟩
  rintro w ⟨⟨h1, -⟩, h0, -⟩
  show (w 1).conn = true
  rw [h1]; exact h0

/-- Open, closed, open. -/
def cycled : Accounts.World := fun s => if s = 1 then Slot.closed 0 else Slot.opened 0

theorem unobserved_between_open :
    Field.Underdetermined (restrict (Set.univ : Set Accounts.World) openAtEnds) (connects 1) :=
  ⟨kept, ⟨trivial, rfl, rfl⟩, cycled, ⟨trivial, by decide, by decide⟩, by decide⟩

theorem different_changes_same_later :
    descA cycled ≠ descA kept ∧ flip connects cycled ≠ flip connects kept ∧ descA cycled 2 = descA kept 2 ∧
      descA replaced = descA kept ∧ descRich replaced 2 ≠ descRich kept 2 :=
  ⟨fun h => absurd (congrFun h 1) (by decide), fun h => absurd (congrFun h 1) (by decide), rfl,
    replacement_invisible_to_A.1.symm, by decide⟩

/-! ## (C) Records about the socket -/

/-- Dated records about the socket that do not name the body: "installed at `s`", "connected at `s`". -/
inductive SocketRec where
  | inst (s : Fin 3)
  | conn (s : Fin 3)

/-- What such a record says of a world. -/
def socketSem : SocketRec → Accounts.World → Prop
  | SocketRec.inst s, w => installed s w = true
  | SocketRec.conn s, w => connects s w = true

theorem sameBody_free_beyond_profile :
    fib socketSem kept = fib socketSem replaced ∧ sameBody 0 2 kept ≠ sameBody 0 2 replaced := by
  refine ⟨Set.ext fun r => ?_, by decide⟩
  cases r with
  | inst s => fin_cases s <;> exact Iff.rfl
  | conn s => fin_cases s <;> exact Iff.rfl

/-! ## (D) Coordinates, admission, order -/

/-- An occupant coordinate and a mode coordinate. -/
abbrev Config := Option Body × Bool

/-- An open mode is admitted only with an occupant. -/
def Admitted (c : Config) : Prop := c.1 = none → c.2 = false

theorem admitted_not_product :
    Admitted (none, false) ∧ Admitted (some 0, true) ∧ ¬ Admitted (none, true) :=
  ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd (h rfl) (by decide)⟩

theorem descRich_admitted (w : Accounts.World) (s : Fin 3) : Admitted (descRich w s) := by
  intro h
  simp only [descRich] at h ⊢
  cases e : w s <;> simp_all [Slot.body, Slot.conn]

/-- Body `1` open at stage `0`; replaced by body `0`, open, from stage `1`. -/
def replacedBack : Accounts.World := fun s => if s = 0 then Slot.opened 1 else Slot.opened 0

/-- Body `1` open throughout. -/
def keptOne : Accounts.World := fun _ => Slot.opened 1

theorem occurrences_do_not_give_sameBody :
    (∀ s, Field ({kept, keptOne} : Set Accounts.World) (fun w => descRich w s) =
        Field ({replaced, replacedBack} : Set Accounts.World) (fun w => descRich w s)) ∧
      Field.Determined ({kept, keptOne} : Set Accounts.World) (sameBody 0 2) true ∧
      Field.Determined ({replaced, replacedBack} : Set Accounts.World) (sameBody 0 2) «false» := by
  refine ⟨fun s => ?_, ⟨⟨kept, Or.inl rfl⟩, ?_⟩, ⟨⟨replaced, Or.inl rfl⟩, ?_⟩⟩
  · ext c
    constructor
    · rintro ⟨w, (rfl | rfl), rfl⟩
      · fin_cases s
        · exact ⟨replaced, Or.inl rfl, rfl⟩
        · exact ⟨replacedBack, Or.inr rfl, rfl⟩
        · exact ⟨replacedBack, Or.inr rfl, rfl⟩
      · fin_cases s
        · exact ⟨replacedBack, Or.inr rfl, rfl⟩
        · exact ⟨replaced, Or.inl rfl, rfl⟩
        · exact ⟨replaced, Or.inl rfl, rfl⟩
    · rintro ⟨w, (rfl | rfl), rfl⟩
      · fin_cases s
        · exact ⟨kept, Or.inl rfl, rfl⟩
        · exact ⟨keptOne, Or.inr rfl, rfl⟩
        · exact ⟨keptOne, Or.inr rfl, rfl⟩
      · fin_cases s
        · exact ⟨keptOne, Or.inr rfl, rfl⟩
        · exact ⟨kept, Or.inl rfl, rfl⟩
        · exact ⟨kept, Or.inl rfl, rfl⟩
  · rintro w (rfl | rfl) <;> decide
  · rintro w (rfl | rfl) <;> decide

theorem no_order_on_states {S : Type} (σ : Fin 3 → S) (h02 : σ 0 = σ 2) (h01 : σ 0 ≠ σ 1)
    (le : S → S → Prop) (antisymm : ∀ x y, le x y → le y x → x = y) : ¬ (le (σ 0) (σ 1) ∧ le (σ 1) (σ 2)) := by
  rintro ⟨h1, h2⟩
  exact h01 (antisymm _ _ h1 (h02 ▸ h2))

end Cascade.State.Present.Accounts
