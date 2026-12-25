import Cascade.Answer.Field
import CascadeMemory.ChoiceSystem.Viability.FormedPresents
import Mathlib.Data.Set.Image

/-!
# Correction, replacement and formed presents

A case pairs a world with a designation of the handles through which claims were made.  On a socket whose occupant may
be replaced, a correction of designations (`correct`) and a replacement give the same determined answer to whether two
records concern the same body, and admit disjoint sets of worlds (`same_answer_different_change`).

`Formed Adm Resp u` pairs an admissible condition with a response to the input `u`, which need not be admissible; it
is the expansion `Cascade.Family.expand` (`Presentations.Counterexamples.formed_eq_expand`).  Its conditions are the
admissible ones with a response (`formed_fst`, `formed_fst_eq_formedTo`).  A question about the condition has over
formed presents the field of the admissible conditions with a response (`field_formed`), which is the field over all
admissible conditions exactly when each answer given by one is given by one with a response (`field_formed_eq_iff`).
An answer can be lost where a condition has no response (`deadlock_answer_lost`), and the field depends on the input
(`formed_depends_on_input`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Designation.Change

open Cascade.Answer

/-! ## Operations on an inquiry -/

section Ops
variable {W D : Type}

/-- Apply a correction of designations. -/
def correct (Γ : Set (W × D)) (f : D → D) : Set (W × D) := (fun p => (p.1, f p.2)) '' Γ

end Ops

/-! ## A socket whose occupant may be replaced -/

section Socket

/-- A world: the body occupying the socket at stage 0 and at stage 1. -/
abbrev SWorld := Fin 2 × Fin 2

/-- A designation: the body each of the two records concerns. -/
abbrev SDesig := Fin 2 × Fin 2

/-- Registration to the socket: each record concerns the occupant at its stage. -/
def registered (w : SWorld) : SDesig := w

/-- Do the two records concern the same body? -/
def sameBody (p : SWorld × SDesig) : Bool := decide (p.2.1 = p.2.2)

/-- The occupant was replaced, and each record concerns the occupant at its stage. -/
def replaced : Set (SWorld × SDesig) := {p | p.1.1 ≠ p.1.2 ∧ p.2 = registered p.1}

/-- The occupant was not replaced, and the second record is corrected to concern the other body. -/
def corrected : Set (SWorld × SDesig) :=
  correct {p | p.1.1 = p.1.2 ∧ p.2 = registered p.1} fun d => (d.1, d.1 + 1)

theorem same_answer_different_change :
    Field replaced sameBody = {false} ∧ Field corrected sameBody = {false} ∧
      Disjoint (Prod.fst '' replaced) (Prod.fst '' corrected) := by
  refine ⟨?_, ?_, ?_⟩
  · ext b
    constructor
    · rintro ⟨⟨w, d⟩, ⟨hw, hd⟩, rfl⟩
      simp only [registered] at hd hw
      subst hd
      simp [sameBody, hw]
    · intro hb; rw [Set.mem_singleton_iff] at hb; subst hb
      exact ⟨((0, 1), (0, 1)), ⟨by decide, rfl⟩, rfl⟩
  · ext b
    constructor
    · rintro ⟨_, ⟨⟨w, d⟩, ⟨-, hd⟩, rfl⟩, rfl⟩
      have hne : ∀ a : Fin 2, a ≠ a + 1 := by decide
      simp [sameBody, hne]
    · intro hb; rw [Set.mem_singleton_iff] at hb; subst hb
      exact ⟨((0, 0), (0, 1)), ⟨((0, 0), (0, 0)), ⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · rw [Set.disjoint_left]
    rintro w ⟨⟨w', d⟩, ⟨hw, -⟩, rfl⟩ ⟨_, ⟨⟨w'', d'⟩, ⟨hw'', -⟩, rfl⟩, he⟩
    simp only at he
    subst he
    exact hw hw''

end Socket

/-! ## Formed presents and admissible conditions -/

section Formation
variable {C U A : Type}

/-- Formed presents at input `u`: an admissible condition together with a response `Resp` allows it, which need not
lie in `Adm`. -/
def Formed (Adm : Set C) (Resp : C → U → C → Prop) (u : U) : Set (C × C) :=
  {p | p.1 ∈ Adm ∧ Resp p.1 u p.2}

/-- The condition has a response at `u`; no admissible set is consulted. -/
def HasSucc (Resp : C → U → C → Prop) (u : U) (c : C) : Prop := ∃ c', Resp c u c'

theorem formed_fst (Adm : Set C) (Resp : C → U → C → Prop) (u : U) :
    Prod.fst '' Formed Adm Resp u = {c | c ∈ Adm ∧ HasSucc Resp u c} := by
  ext c
  constructor
  · rintro ⟨⟨c, c'⟩, ⟨hc, hr⟩, rfl⟩; exact ⟨hc, c', hr⟩
  · rintro ⟨hc, c', hr⟩; exact ⟨(c, c'), ⟨hc, hr⟩, rfl⟩

open Cascade.ChoiceSystem.Viability.FormedPresents (formedTo) in
theorem formed_fst_eq_formedTo (Adm : Set C) (Resp : C → U → C → Prop) (u : U) :
    Prod.fst '' Formed Adm Resp u = formedTo ⟨Adm, Resp⟩ Set.univ u := by
  rw [formed_fst]; ext c; simp [HasSucc, formedTo]

theorem field_formed (Adm : Set C) (Resp : C → U → C → Prop) (u : U) (q : C → A) :
    Field (Formed Adm Resp u) (q ∘ Prod.fst) = Field {c | c ∈ Adm ∧ HasSucc Resp u c} q := by
  rw [Field.comp, formed_fst]

theorem field_formed_eq_iff (Adm : Set C) (Resp : C → U → C → Prop) (u : U) (q : C → A) :
    Field (Formed Adm Resp u) (q ∘ Prod.fst) = Field Adm q ↔
      ∀ c ∈ Adm, ∃ c' ∈ Adm, HasSucc Resp u c' ∧ q c' = q c := by
  rw [field_formed]
  constructor
  · intro h c hc
    obtain ⟨c', ⟨hc', hs⟩, e⟩ := (show q c ∈ Field {c | c ∈ Adm ∧ HasSucc Resp u c} q from h ▸ ⟨c, hc, rfl⟩)
    exact ⟨c', hc', hs, e⟩
  · intro h
    apply Set.Subset.antisymm
    · exact Field.mono (Γ := {c | c ∈ Adm ∧ HasSucc Resp u c}) (fun _ hc => hc.1) q
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨c', hc', hs, e⟩ := h c hc
      exact ⟨c', ⟨hc', hs⟩, e⟩

/-- A valve that is free or jammed while shut, or opened. -/
inductive Valve where
  | shutFree
  | shutJammed
  | opened
  deriving DecidableEq

/-- Commands. -/
inductive Cmd where
  | openIt
  | hold
  deriving DecidableEq

/-- Responses: a free valve opens on command; under `hold` every condition persists; a jammed valve has no
response to `openIt` (a deadlock of the coupled formation). -/
def vResp : Valve → Cmd → Valve → Prop
  | .shutFree, .openIt, v => v = .opened
  | .opened, .openIt, v => v = .opened
  | .shutJammed, .openIt, _ => False
  | c, .hold, v => v = c

/-- "Is the valve jammed?" -/
def jammed (v : Valve) : Bool := v == .shutJammed

theorem deadlock_answer_lost :
    Field (Set.univ : Set Valve) jammed = Set.univ ∧
      Field (Formed Set.univ vResp .openIt) (jammed ∘ Prod.fst) = {false} := by
  refine ⟨?_, ?_⟩
  · ext b; simp only [Set.mem_univ, iff_true]
    cases b
    · exact ⟨.opened, trivial, rfl⟩
    · exact ⟨.shutJammed, trivial, rfl⟩
  · ext b
    constructor
    · rintro ⟨⟨c, c'⟩, ⟨-, hr⟩, rfl⟩
      cases c <;> simp_all [vResp, jammed]
    · intro hb; rw [Set.mem_singleton_iff] at hb; subst hb
      exact ⟨(.opened, .opened), ⟨trivial, rfl⟩, rfl⟩

theorem formed_depends_on_input :
    Field (Formed Set.univ vResp .hold) (jammed ∘ Prod.fst) ≠
      Field (Formed Set.univ vResp .openIt) (jammed ∘ Prod.fst) := by
  intro h
  have : true ∈ Field (Formed Set.univ vResp .hold) (jammed ∘ Prod.fst) :=
    ⟨(.shutJammed, .shutJammed), ⟨trivial, rfl⟩, rfl⟩
  rw [h, deadlock_answer_lost.2] at this
  exact absurd this (by simp)

end Formation

end Cascade.Reference.Designation.Change
