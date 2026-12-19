import COMMISSIONS.«B3-A08».organized.Formation
import COMMISSIONS.«B3-A10».histories.Ladder

/-!
# B3-A11 · Formation — admitted conditions, enabled responses and continuation, as one system

Nothing here is adopted.  This module imports locked N-r2 and two returned modules by their
qualified identities: A08's `Formation.lean` (`Sys`, `formedTo`, `viabChoice`, `AInv`, …) and A10's
`Ladder.lean` (`formed`, `Deadlocked`, `formed_at_iff`, `formed_conservative_iff`).  A10's own
structure of admitted configurations and edges was A08's `Sys` under other field names; the two are
now one (`Sys`, with `step`), so both constructions below are read on the same system.

The two returns used the same word for different constructions.  A08's formed present requires an
**admitted successor**; A10's `formed` requires an **enabled edge** whose target need not be admitted.
Both are one operator `formedTo T K x` (A08's `Formation.lean`): admitted, with a response at `x`
into `K`.  A08's notion is `formedTo T T.adm x`; A10's formed presents at `x`, projected to their
configuration, are `formedTo T Set.univ x` (`a10_formed_proj_eq`).  They coincide exactly when every enabled input of an
admitted condition has an admitted response (`a08_eq_a10_iff`) — for instance when admission is closed
under response (`a08_eq_a10_of_closed`).

**Coverage is question-relative** (`formed_field_eq_iff`).  A10 proved that *every* configuration
question survives restriction to formed presents iff no admitted condition is deadlocked.  For one
fixed question, the field survives iff each answer value is realized by some non-deadlocked admitted
condition.  A10's theorem is the identity-question instance (`a10_from_question`).

**Quantifier patterns are not one chain** (`ainv_live_sub_viab`, `Example.deadlock_safe_not_viable`).
"Every response stays admitted" (`AInv`) holds vacuously at a deadlock, so it is not contained in
viability; adding liveness repairs exactly that.  A08 also proves `Inv ⊆ V (viabChoice T)` (the
viability kernel) for nonempty inputs; the kernel and `AInv` are otherwise incomparable.  Passive persistence (a stutter) is viable (A08's
`passive_viable`): passivity is not excluded by formation.  The pattern "I choose the input, nature
chooses the response" (`∃x ∀s'`) is developed by the independent critic (`Critic.rviabChoice`,
`Critic.Square.quantifier_square`): strictly inside viability and incomparable with A08's `Inv`.
-/

set_option autoImplicit false

namespace B3A11.Formation

open Cascade.Answer
open B3A08.Formation (Sys formedTo viabChoice subset_P_viabChoice_iff exists_step_of_mem_V AInv AInvDomain)
open B040.ChoicePredecessor (V)
open CascadeResearch.Histories (formed Deadlocked formed_at_iff formed_conservative_iff)

variable {S X : Type}

/-- A10's formed presents at an input, projected to their configuration, are the common operator
`formedTo` at `K = Set.univ` (A08's notion is `formedTo T T.adm x`). -/
theorem a10_formed_proj_eq (T : Sys S X) (x : X) :
    {s | ∃ y, (s, x, y) ∈ formed T} = formedTo T Set.univ x := by
  ext s
  simp only [formed_at_iff, formedTo, Set.mem_ofPred_eq, Set.mem_univ, and_true]

/-- **A08's and A10's formation coincide exactly when every enabled input of an admitted condition has
an admitted response.** -/
theorem a08_eq_a10_iff (T : Sys S X) :
    (∀ x, formedTo T T.adm x = formedTo T Set.univ x) ↔
      ∀ s ∈ T.adm, ∀ x, (∃ s', T.step s x s') → ∃ s', T.step s x s' ∧ s' ∈ T.adm := by
  constructor
  · intro h s hs x ⟨s', hst⟩
    have : s ∈ formedTo T Set.univ x := ⟨hs, s', hst, trivial⟩
    rw [← h x] at this
    exact this.2
  · intro h x
    ext s
    constructor
    · rintro ⟨hs, s', hst, -⟩; exact ⟨hs, s', hst, trivial⟩
    · rintro ⟨hs, s', hst, -⟩; exact ⟨hs, h s hs x ⟨s', hst⟩⟩

theorem a08_eq_a10_of_closed (T : Sys S X) (hc : ∀ s ∈ T.adm, ∀ x s', T.step s x s' → s' ∈ T.adm)
    (x : X) : formedTo T T.adm x = formedTo T Set.univ x :=
  (a08_eq_a10_iff T).2 (fun s hs x ⟨s', hst⟩ => ⟨s', hst, hc s hs x s' hst⟩) x

/-! ## Question-relative coverage -/

section Coverage
variable {I A : Type}

theorem not_deadlocked_iff {F : Sys X I} {s : X} (hs : s ∈ F.adm) :
    ¬ Deadlocked F s ↔ ∃ i y, F.step s i y := by
  unfold Deadlocked
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact h ⟨hs, hn⟩
  · rintro ⟨i, y, he⟩ ⟨-, hd⟩
    exact hd i y he

/-- **One question's field survives restriction to formed presents iff every answer value is realized
by a non-deadlocked admitted condition.** -/
theorem formed_field_eq_iff (F : Sys X I) (q : X → A) :
    Field (formed F) (fun e => q e.1) = Field F.adm q ↔
      ∀ s ∈ F.adm, ∃ s' ∈ F.adm, ¬ Deadlocked F s' ∧ q s' = q s := by
  constructor
  · intro h s hs
    have : q s ∈ Field (formed F) (fun e => q e.1) := h ▸ ⟨s, hs, rfl⟩
    obtain ⟨⟨s', i, y⟩, ⟨hs', he⟩, hq⟩ := this
    exact ⟨s', hs', (not_deadlocked_iff hs').2 ⟨i, y, he⟩, hq⟩
  · intro h
    apply Set.Subset.antisymm
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨e.1, he.1, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨s', hs', hnd, hq⟩ := h s hs
      obtain ⟨i, y, he⟩ := (not_deadlocked_iff hs').1 hnd
      exact ⟨(s', i, y), ⟨hs', he⟩, hq⟩


/-- The re-derivation agrees with A10's own statement. -/
example (F : Sys X I) :
    Cascade.Supply.Conservative F.adm (formed F) (fun e => e.1) ↔ ∀ x ∈ F.adm, ¬ Deadlocked F x :=
  formed_conservative_iff F

end Coverage

/-! ## Quantifier patterns -/

/-- **Safety plus liveness gives viability**: an `AInv` domain whose members are not deadlocked is a
viability domain. -/
theorem ainv_live_sub_viab (T : Sys S X) {D : Set S} (hD : AInvDomain T D)
    (hlive : ∀ s ∈ D, ∃ x s', T.step s x s') : D ⊆ V (viabChoice T) :=
  OrderHom.le_gfp _ ((subset_P_viabChoice_iff T).2 ⟨hD.1, fun s hs => by
    obtain ⟨x, s', hst⟩ := hlive s hs
    exact ⟨x, s', hst, hD.2 s hs x s' hst⟩⟩)

namespace Example

/-! The system in which `false` steps to `true`, `true` is deadlocked and both are admitted is A10's
`Toggle.F₂` (`COMMISSIONS/B3-A10/histories/Ladder.lean`). -/
open CascadeResearch.Histories.Toggle (F₂)

theorem true_ainv : true ∈ AInv F₂ :=
  ⟨{true}, ⟨Set.subset_univ _, fun s hs x s' h => by
    rw [Set.mem_singleton_iff] at hs; subst hs; exact absurd h.1 (by decide)⟩, rfl⟩

theorem true_not_viab : true ∉ V (viabChoice F₂) := by
  intro hm
  obtain ⟨x, s', h, -⟩ := exists_step_of_mem_V F₂ hm
  exact absurd h.1 (by decide)

/-- **A deadlocked admitted condition is vacuously safe and not viable.** -/
theorem deadlock_safe_not_viable :
    Deadlocked F₂ true ∧ true ∈ AInv F₂ ∧ true ∉ V (viabChoice F₂) :=
  ⟨⟨trivial, fun _ _ h => absurd h.1 (by decide)⟩, true_ainv, true_not_viab⟩

/-- In `F₂`, the two returns' formation differ at `false`: A10 forms it (the edge to `true` is
enabled), and so does A08, because `true` is admitted; restrict admission to `{false}` and A08 no
longer forms it. -/
def T' : Sys Bool Unit := ⟨{false}, fun s _ s' => s = false ∧ s' = true⟩

theorem a08_ne_a10 : false ∉ formedTo T' T'.adm () ∧ false ∈ formedTo T' Set.univ () := by
  constructor
  · rintro ⟨-, s', ⟨-, rfl⟩, h⟩
    exact absurd (Set.mem_singleton_iff.1 h) (by decide)
  · exact ⟨rfl, true, ⟨rfl, rfl⟩, trivial⟩

end Example

end B3A11.Formation
