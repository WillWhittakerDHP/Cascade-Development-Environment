import Cascade.Answer.Field
import Cascade.Family
import Mathlib.Data.Set.Image

/-!
# Physical change, corrected identification, reinterpretation and formed presents

**B3-A07 research module on locked N-r2.**  Nothing here is adopted.

An inquiry's cases pair a physical **world** with a supplied **designation** of the handles through which
claims were made.  Three different operations can change an answer.

1. **Correction** changes designations and preserves the worlds the inquiry admits
   (`correct_preserves_worlds`).  A **physical-change hypothesis** restricts the worlds.  **Reinterpretation**
   changes the question and preserves the whole family.  On a socket whose occupant may be replaced, a
   correction and a replacement can give the *same* determined answer to "do the two records concern the same
   body?" while admitting disjoint sets of worlds (`same_answer_different_change`): the answer field does not
   say which kind of change occurred; the world projection does.
2. **An earlier assertion keeps its subject** only if its as-made designation is retained.  With separating
   evidence, re-reading every assertion about a handle under a corrected designation preserves its content
   exactly when the correction leaves that handle's designatum unchanged (`asMade_preserved_iff`).
3. **Formed presents are a derived, input-relative carrier.**  For a coupled formation with admissible
   conditions and an admissible response relation, the conditions underlying formed presents at an input are
   exactly the admissible conditions with a successor (`formed_fst`); questions about the present condition
   have, over formed presents, the field of the non-deadlocked conditions (`field_formed`), which equals the
   field over all admissible conditions exactly when every realized answer is realized without deadlock
   (`field_formed_eq_iff`).  A deadlocked admissible condition can carry an answer that no formed present has
   (`deadlock_answer_lost`), and one condition family yields different formed carriers at different inputs
   (`formed_depends_on_input`).  *Revised after criticism:* `Formed` is definitionally Book I §4.4's expansion
   (`Critic.formed_eq_expand`), and `formed_fst` is `fst_image_expand`; these results transfer the replay's
   `formed_iff_hasSucc` to Book I's expansion rather than introduce a new carrier.  They clarify, but do not by
   themselves decide, the dependency order PA-B04/G01 asks about.
-/

set_option autoImplicit false

namespace CascadeResearch.A07

open Cascade.Answer Cascade.Family

/-! ## Three operations on an inquiry -/

section Ops
variable {W D A : Type}

/-- Apply a correction of designations. -/
def correct (Γ : Set (W × D)) (f : D → D) : Set (W × D) := (fun p => (p.1, f p.2)) '' Γ

/-- **A correction preserves the admitted worlds.** -/
theorem correct_preserves_worlds (Γ : Set (W × D)) (f : D → D) : Prod.fst '' correct Γ f = Prod.fst '' Γ := by
  rw [correct, Set.image_image]

/-- A physical-change hypothesis restricts worlds and keeps designations where the world survives. -/
theorem hypothesis_restricts_worlds (Γ : Set (W × D)) (h : W → Prop) :
    Prod.fst '' restrict Γ (fun p => h p.1) ⊆ Prod.fst '' Γ := Set.image_mono fun _ hp => hp.1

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

/-- **Replacement**: the occupant was replaced; records follow the socket registration. -/
def replaced : Set (SWorld × SDesig) := {p | p.1.1 ≠ p.1.2 ∧ p.2 = registered p.1}

/-- **Correction**: no replacement, but the second record is corrected to concern the other body. -/
def corrected : Set (SWorld × SDesig) :=
  correct {p | p.1.1 = p.1.2 ∧ p.2 = registered p.1} fun d => (d.1, d.1 + 1)

/-- **The same answer from different changes.** -/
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

/-! ## Does an earlier assertion keep its subject? -/

section AsMade
variable {W H C : Type}

/-- The content of an assertion "the attribute of what handle `h` concerns has value `v`" under a designation. -/
def content (val : W → C → Bool) (d : H → C) (h : H) (v : Bool) (w : W) : Prop := val w (d h) = v

/-- **Retaining the subject.**  Suppose the admitted worlds separate candidates.  Then every assertion about `h`
has the same content under the as-made designation `d₀` and the corrected `d₁` exactly when the correction
leaves `h`'s designatum unchanged. -/
theorem asMade_preserved_iff (Γ : Set W) (val : W → C → Bool) (d₀ d₁ : H → C) (h : H)
    (hsep : ∀ c c' : C, c ≠ c' → ∃ w ∈ Γ, val w c ≠ val w c') :
    (∀ v, ∀ w ∈ Γ, content val d₀ h v w ↔ content val d₁ h v w) ↔ d₀ h = d₁ h := by
  constructor
  · intro hall
    by_contra hne
    obtain ⟨w, hw, hd⟩ := hsep _ _ hne
    exact hd ((hall (val w (d₀ h)) w hw).1 rfl).symm
  · intro he v w _
    simp only [content, he]

end AsMade

/-! ## Formed presents and admissible conditions -/

section Formation
variable {C U A : Type}

/-- Formed presents at input `u`: an admissible condition together with an admissible response. -/
def Formed (Adm : Set C) (Resp : C → U → C → Prop) (u : U) : Set (C × C) :=
  {p | p.1 ∈ Adm ∧ Resp p.1 u p.2}

/-- The condition has an admissible response at `u`. -/
def HasSucc (Resp : C → U → C → Prop) (u : U) (c : C) : Prop := ∃ c', Resp c u c'

/-- **The conditions underlying formed presents.** -/
theorem formed_fst (Adm : Set C) (Resp : C → U → C → Prop) (u : U) :
    Prod.fst '' Formed Adm Resp u = {c | c ∈ Adm ∧ HasSucc Resp u c} := by
  ext c
  constructor
  · rintro ⟨⟨c, c'⟩, ⟨hc, hr⟩, rfl⟩; exact ⟨hc, c', hr⟩
  · rintro ⟨hc, c', hr⟩; exact ⟨(c, c'), ⟨hc, hr⟩, rfl⟩

/-- **Present-condition questions see only non-deadlocked conditions.** -/
theorem field_formed (Adm : Set C) (Resp : C → U → C → Prop) (u : U) (q : C → A) :
    Field (Formed Adm Resp u) (q ∘ Prod.fst) = Field {c | c ∈ Adm ∧ HasSucc Resp u c} q := by
  rw [Field.comp, formed_fst]

/-- **Exactly when no answer is lost.** -/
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

/-- A valve that is either free or jammed; a command to open.  A jammed valve is an admissible condition with no
admissible response to the command. -/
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

/-- **A deadlocked admissible condition carries an answer no formed present has.** -/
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

/-- **The formed carrier depends on the input** while the condition family is fixed. -/
theorem formed_depends_on_input :
    Field (Formed Set.univ vResp .hold) (jammed ∘ Prod.fst) ≠
      Field (Formed Set.univ vResp .openIt) (jammed ∘ Prod.fst) := by
  intro h
  have : true ∈ Field (Formed Set.univ vResp .hold) (jammed ∘ Prod.fst) :=
    ⟨(.shutJammed, .shutJammed), ⟨trivial, rfl⟩, rfl⟩
  rw [h, deadlock_answer_lost.2] at this
  exact absurd this (by simp)

end Formation

end CascadeResearch.A07
