import ASIDyn.Dynamics01.Math.SharedEvent

/-!
# ASIDyn.Dynamics03.Math.PassiveEdit — a typed edit of a part's bearer at its current reference

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics03 construction.  Generic over the presents, the bearer, the reference and the operation type.

## The object

Dynamics01's `Reform` gives a part a `bearer` and a `ref`erence, and `Reform.Re` is the step that KEEPS the bearer
while the reference may change.  An idle-partner operation on that part is the opposite kind of step: the connector
value is not touched, so the reference is kept, and the BEARER changes.

* `BEdit B R J` — for each operation `j : J`, a **guard** `guard j β r` read on the bearer and the current reference,
  and a **bearer update** `upd j β`.
* `BEdit.Rel F Φ j x y` (**the edit step**): `x` and `y` are formed by the part's own law, the guard holds at `x`,
  the bearer of `y` is the updated bearer, and the reference is kept.

Whatever the present holds besides bearer and reference is its completion, re-established by the part's own
formation law, exactly as for `Reform.Re` (`rel_any_completion`; unique only under `Reform.Det`, `rel_unique`).  This
PERMISSIVENESS is part of the law and is used by the exchange theorems: any formed completion of the right bearer at
the right reference is a lawful successor.

## Results

* `rel_exists_iff`: an edit step exists from `x` exactly when `x` is formed, the guard holds, and the part's law is
  solvable at the UPDATED bearer and the kept reference.  `rel_blocked_guard`, `rel_blocked_solv`.
* `rel_not_re`: an edit that changes the bearer is not a re-formation.
* `GuardFrame`: the frame condition "the guard does not read the reference".
* `pfit`: replay of the edit at a retained key from three component premises — the key decides the guard, the
  updated bearer of the new start is solvable at its reference, and the key after is fixed by the key before.

Source comparison (not a dependency; nothing is imported, and no MathDev19 instance of `BEdit` is constructed or
checked).  Source: the MathDev19 return extract `ASIMath/ResponseBoundary/MemberEdits/Core.lean`, carried with the
Dynamics03 issue.  Its originating standing: MathDev19 is CLOSED with qualified partial fulfillment at its exact
returned scope (Owner acceptance of the Governor adjudication, November 11, 2026, recorded in the carried
ASI/MathDev CURRENT).  Its scope: an additive private candidate over the MathDev18 final tree and Cascade V2 (so
stated in the scope line of the carried MathDev19 Steward account), outside the V3 working tree; it is comparison
evidence here, not an accepted V3 dependency.

* Guarded operand-indexed edits.  There: `Edit` (`add n d`, `rem n d`, `rep n d d'`) with
  `Edit.guard : Edit → Bear → Prop`, `Edit.app : Edit → Bear → Bear`, the event `Step e p q` (the guard plus an
  inherited `OEvent` with the exogenous drive kept) and `step_bearer` (the successor bearer IS `e.app` of the
  predecessor's).  Here: `BEdit.guard`, `BEdit.upd`, `BEdit.Rel`, `Rel.bearer`, `Rel.ref`.  Same shape, for a
  `Reform` account.  Differences: the guard here may also read the reference; the bearer equation is part of the
  definition, where MathDev19 PROVES it from the event's transport of borne data (`step_bearer`; the converse fact
  `tr_app`, that the applied bearer is a valid transport, is its existence side, used in `exists_step`).  Neither
  transport argument is reproduced.
* Additive response summaries.  There: `sm b` (the finite fold of member laws) and `sm_app`
  (`sm (e.app b) = e.upd (sm b)`, under the edit's guard): the summary updates by the disclosed operand, and
  formation reads the members only through it.  Here there is NO summary object and no summary-update theorem at the generic level.  The nearest
  thing is in the thermal interpretation, where the retained key keeps the TOTAL cold conductance (an additive fold
  of the branches), `addCold` updates it by its operand (`Bearer.add_G`) and `resplit` is guarded to keep it.  That
  is an instance-level analogy, not a transfer of `sm_app`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics

open ASIMath

noncomputable section

/-- **A typed family of bearer edits.**  `guard j β r`: the operation `j` is permitted on the bearer `β` at the
reference `r`.  `upd j β`: the bearer after it. -/
structure BEdit (B R J : Type) where
  guard : J → B → R → Prop
  upd : J → B → B

namespace BEdit

variable {V B R J : Type} (E : BEdit B R J) (F : Reform V B R) (Φ : V → Prop)

/-- **The edit step.**  Formed before and after by the part's own law; guard at the present before; the bearer
updated; the reference kept. -/
def Rel (j : J) (x y : V) : Prop :=
  Φ x ∧ Φ y ∧ E.guard j (F.bearer x) (F.ref x) ∧ F.bearer y = E.upd j (F.bearer x) ∧ F.ref y = F.ref x

/-- **A frame condition on the guard**: the guard of `j` does not read the reference. -/
def GuardFrame (j : J) : Prop := ∀ (β : B) (r r' : R), E.guard j β r → E.guard j β r'

variable {E F Φ}

theorem Rel.pre {j : J} {x y : V} (h : E.Rel F Φ j x y) : Φ x := h.1

theorem Rel.post {j : J} {x y : V} (h : E.Rel F Φ j x y) : Φ y := h.2.1

theorem Rel.guarded {j : J} {x y : V} (h : E.Rel F Φ j x y) : E.guard j (F.bearer x) (F.ref x) := h.2.2.1

/-- The successor bearer is the update of the predecessor's. -/
theorem Rel.bearer {j : J} {x y : V} (h : E.Rel F Φ j x y) : F.bearer y = E.upd j (F.bearer x) := h.2.2.2.1

/-- The reference is kept. -/
theorem Rel.ref {j : J} {x y : V} (h : E.Rel F Φ j x y) : F.ref y = F.ref x := h.2.2.2.2

/-- An edit step witnesses solvability of the updated bearer at the kept reference. -/
theorem Rel.solv {j : J} {x y : V} (h : E.Rel F Φ j x y) : F.Solv Φ (E.upd j (F.bearer x)) (F.ref x) :=
  ⟨y, h.post, h.bearer, h.ref⟩

/-- **Introduction from the constituent laws**: a formed present, the guard, and solvability of the part's law at
the updated bearer and the kept reference. -/
theorem rel_intro {j : J} {x : V} (hx : Φ x) (hg : E.guard j (F.bearer x) (F.ref x))
    (hs : F.Solv Φ (E.upd j (F.bearer x)) (F.ref x)) : ∃ y, E.Rel F Φ j x y := by
  obtain ⟨y, hy, hb, hr⟩ := hs
  exact ⟨y, hx, hy, hg, hb, hr⟩

/-- **Exactly when an edit step exists.** -/
theorem rel_exists_iff {j : J} {x : V} :
    (∃ y, E.Rel F Φ j x y) ↔
      Φ x ∧ E.guard j (F.bearer x) (F.ref x) ∧ F.Solv Φ (E.upd j (F.bearer x)) (F.ref x) :=
  ⟨fun ⟨_, h⟩ => ⟨h.pre, h.guarded, h.solv⟩, fun ⟨hx, hg, hs⟩ => rel_intro hx hg hs⟩

/-- A failed guard admits no edit step. -/
theorem rel_blocked_guard {j : J} {x : V} (h : ¬ E.guard j (F.bearer x) (F.ref x)) : ¬ ∃ y, E.Rel F Φ j x y :=
  fun ⟨_, hy⟩ => h hy.guarded

/-- An unsolvable updated bearer admits no edit step. -/
theorem rel_blocked_solv {j : J} {x : V} (h : ¬ F.Solv Φ (E.upd j (F.bearer x)) (F.ref x)) :
    ¬ ∃ y, E.Rel F Φ j x y :=
  fun ⟨_, hy⟩ => h hy.solv

/-- **What the edit does not fix.**  Every formed completion of the updated bearer at the kept reference is a
successor. -/
theorem rel_any_completion {j : J} {x y y' : V} (h : E.Rel F Φ j x y) (hy : Φ y')
    (hb : F.bearer y' = E.upd j (F.bearer x)) (hr : F.ref y' = F.ref x) : E.Rel F Φ j x y' :=
  ⟨h.pre, hy, h.guarded, hb, hr⟩

/-- Under determinate formation the successor of an edit step is unique. -/
theorem rel_unique (hdet : F.Det Φ) {j : J} {x y y' : V} (h : E.Rel F Φ j x y) (h' : E.Rel F Φ j x y') :
    y' = y :=
  hdet y y' h.post h'.post (h'.bearer.trans h.bearer.symm) (h'.ref.trans h.ref.symm)

/-- **An edit that changes the bearer is not a re-formation**: the two kinds of passive step are different steps. -/
theorem rel_not_re {j : J} {x y : V} (h : E.Rel F Φ j x y) (hne : E.upd j (F.bearer x) ≠ F.bearer x) :
    ¬ F.Re Φ x y :=
  fun hre => hne (h.bearer.symm.trans hre.2.2)

/-- **Replay of an edit at a retained key, from component premises.**  `hguard`: the key decides the guard.
`hex`: the law of the new start is solvable at ITS updated bearer and ITS reference.  `hread`: the retained value
after an edit is fixed by the retained value before. -/
theorem pfit {K : Type} {π : V → K} {j : J}
    (hguard : ∀ x x' : V, Φ x → Φ x' → π x' = π x → E.guard j (F.bearer x) (F.ref x) →
      E.guard j (F.bearer x') (F.ref x'))
    (hex : ∀ x y x' : V, E.Rel F Φ j x y → Φ x' → π x' = π x →
      F.Solv Φ (E.upd j (F.bearer x')) (F.ref x'))
    (hread : ∀ x y x' y' : V, E.Rel F Φ j x y → E.Rel F Φ j x' y' → π x' = π x → π y' = π y) :
    PFit Φ (E.Rel F Φ) π j := by
  intro x y x' hA hx _ hx' hπ
  obtain ⟨y', hy', hb, hr⟩ := hex x y x' hA hx' hπ
  have hR : E.Rel F Φ j x' y' := ⟨hx', hy', hguard x x' hx hx' hπ hA.guarded, hb, hr⟩
  exact ⟨y', hR, hy', hread x y x' y' hA hR hπ⟩

end BEdit

end

end ASIMath.Dynamics
