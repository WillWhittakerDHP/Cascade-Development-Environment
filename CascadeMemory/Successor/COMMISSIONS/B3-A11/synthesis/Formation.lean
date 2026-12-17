import COMMISSIONS.«B3-A08».organized.Formation
import COMMISSIONS.«B3-A10».histories.Ladder

/-!
# B3-A11 · Formation — admitted conditions, enabled responses and continuation, as one system

Nothing here is adopted.  This module imports locked N-r2 and two returned modules **unchanged, by
their qualified identities**: A08's `Formation.lean` (`Sys`, `formedAt`, `Viab`, `AInv`, …) and A10's
`Ladder.lean` (`Formation`, `formed`, `Deadlocked`, `formed_at_iff`, `formed_conservative_iff`).

The two returns used the same word for different constructions.  A08's `formedAt` requires an
**admitted successor**; A10's `formed` requires an **enabled edge** whose target need not be admitted.
Both are instances of one operator `formedTo K x`: admitted, with a response at `x` into `K`
(`a08_formedAt_eq`, `a10_formed_proj_eq`).  They coincide exactly when every enabled input of an
admitted condition has an admitted response (`a08_eq_a10_iff`) — for instance when admission is closed
under response (`a08_eq_a10_of_closed`).

**Coverage is question-relative** (`formed_field_eq_iff`).  A10 proved that *every* configuration
question survives restriction to formed presents iff no admitted condition is deadlocked.  For one
fixed question, the field survives iff each answer value is realized by some non-deadlocked admitted
condition.  A10's theorem is the identity-question instance (`a10_from_question`).

**Quantifier patterns are not one chain** (`ainv_live_sub_viab`, `Example.deadlock_safe_not_viable`).
"Every response stays admitted" (`AInv`) holds vacuously at a deadlock, so it is not contained in
viability; adding liveness repairs exactly that.  A08 also proves `Inv ⊆ Viab` for nonempty inputs;
`Viab` and `AInv` are otherwise incomparable.  Passive persistence (a stutter) is viable (A08's
`passive_viable`): passivity is not excluded by formation.  The pattern "I choose the input, nature
chooses the response" (`∃x ∀s'`) is developed by the independent critic (`Critic.RViab`,
`Critic.Square.quantifier_square`): strictly inside viability and incomparable with A08's `Inv`.
-/

set_option autoImplicit false

namespace B3A11.Formation

open Cascade.Answer
open B3A08.Formation (Sys formedAt Viab ViabDomain AInv AInvDomain viab_largest)
open CascadeResearch.Histories (Formation formed Deadlocked formed_at_iff formed_conservative_iff)

variable {S X : Type}

/-- The same data as an A10 formation. -/
def toA10 (T : Sys S X) : Formation S X := ⟨T.adm, T.step⟩

/-- **The common operator**: admitted, with a response at `x` into `K`. -/
def formedTo (T : Sys S X) (K : Set S) (x : X) : Set S :=
  {s | s ∈ T.adm ∧ ∃ s', T.step s x s' ∧ s' ∈ K}

theorem a08_formedAt_eq (T : Sys S X) (x : X) : formedAt T x = formedTo T T.adm x := rfl

/-- A10's formed presents at an input, projected to their configuration. -/
def a10Proj (T : Sys S X) (x : X) : Set S := {s | ∃ y, (s, x, y) ∈ formed (toA10 T)}

theorem a10_formed_proj_eq (T : Sys S X) (x : X) : a10Proj T x = formedTo T Set.univ x := by
  ext s
  simp only [a10Proj, formed_at_iff, formedTo, Set.mem_ofPred_eq, Set.mem_univ, and_true]
  rfl

/-- **A08's and A10's formation coincide exactly when every enabled input of an admitted condition has
an admitted response.** -/
theorem a08_eq_a10_iff (T : Sys S X) :
    (∀ x, formedAt T x = a10Proj T x) ↔
      ∀ s ∈ T.adm, ∀ x, (∃ s', T.step s x s') → ∃ s', T.step s x s' ∧ s' ∈ T.adm := by
  constructor
  · intro h s hs x ⟨s', hst⟩
    have : s ∈ a10Proj T x := (a10_formed_proj_eq T x).symm ▸ ⟨hs, s', hst, trivial⟩
    rw [← h x] at this
    exact this.2
  · intro h x
    rw [a10_formed_proj_eq]
    ext s
    constructor
    · rintro ⟨hs, s', hst, -⟩; exact ⟨hs, s', hst, trivial⟩
    · rintro ⟨hs, s', hst, -⟩; exact ⟨hs, h s hs x ⟨s', hst⟩⟩

theorem a08_eq_a10_of_closed (T : Sys S X) (hc : ∀ s ∈ T.adm, ∀ x s', T.step s x s' → s' ∈ T.adm)
    (x : X) : formedAt T x = a10Proj T x :=
  (a08_eq_a10_iff T).2 (fun s hs x ⟨s', hst⟩ => ⟨s', hst, hc s hs x s' hst⟩) x

/-! ## Question-relative coverage -/

section Coverage
variable {I A : Type}

theorem not_deadlocked_iff {F : Formation X I} {s : X} (hs : s ∈ F.adm) :
    ¬ Deadlocked F s ↔ ∃ i y, F.edge s i y := by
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
theorem formed_field_eq_iff (F : Formation X I) (q : X → A) :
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

/-- **A10's all-questions theorem is the identity-question instance.** -/
theorem a10_from_question (F : Formation X I) :
    Cascade.Supply.Conservative F.adm (formed F) (fun e => e.1) ↔ ∀ x ∈ F.adm, ¬ Deadlocked F x := by
  have := formed_field_eq_iff F (fun x => x)
  simp only [Cascade.Answer.Field, Set.image_id'] at this
  rw [Cascade.Supply.Conservative, this]
  constructor
  · intro h s hs
    obtain ⟨s', -, hnd, rfl⟩ := h s hs
    exact hnd
  · intro h s hs
    exact ⟨s, hs, h s hs, rfl⟩

/-- The re-derivation agrees with A10's own statement. -/
example (F : Formation X I) :
    Cascade.Supply.Conservative F.adm (formed F) (fun e => e.1) ↔ ∀ x ∈ F.adm, ¬ Deadlocked F x :=
  formed_conservative_iff F

end Coverage

/-! ## Quantifier patterns -/

/-- **Safety plus liveness gives viability**: an `AInv` domain whose members are not deadlocked is a
viability domain. -/
theorem ainv_live_sub_viab (T : Sys S X) {D : Set S} (hD : AInvDomain T D)
    (hlive : ∀ s ∈ D, ∃ x s', T.step s x s') : D ⊆ Viab T :=
  viab_largest T ⟨hD.1, fun s hs => by
    obtain ⟨x, s', hst⟩ := hlive s hs
    exact ⟨x, s', hst, hD.2 s hs x s' hst⟩⟩

namespace Example

/-- `false` steps to `true`; `true` is deadlocked; both admitted. -/
def T : Sys Bool Unit := ⟨Set.univ, fun s _ s' => s = false ∧ s' = true⟩

theorem true_ainv : true ∈ AInv T :=
  ⟨{true}, ⟨Set.subset_univ _, fun s hs x s' h => by
    rw [Set.mem_singleton_iff] at hs; subst hs; exact absurd h.1 (by decide)⟩, rfl⟩

theorem true_not_viab : true ∉ Viab T := by
  rintro ⟨D, ⟨-, hD⟩, hm⟩
  obtain ⟨x, s', h, -⟩ := hD true hm
  exact absurd h.1 (by decide)

/-- **A deadlocked admitted condition is vacuously safe and not viable.** -/
theorem deadlock_safe_not_viable :
    Deadlocked (toA10 T) true ∧ true ∈ AInv T ∧ true ∉ Viab T :=
  ⟨⟨trivial, fun _ _ h => absurd h.1 (by decide)⟩, true_ainv, true_not_viab⟩

/-- In `T`, the two returns' formation differ at `false`: A10 forms it (the edge to `true` is
enabled), and so does A08, because `true` is admitted; restrict admission to `{false}` and A08 no
longer forms it. -/
def T' : Sys Bool Unit := ⟨{false}, fun s _ s' => s = false ∧ s' = true⟩

theorem a08_ne_a10 : false ∉ formedAt T' () ∧ false ∈ a10Proj T' () := by
  constructor
  · rintro ⟨-, s', ⟨-, rfl⟩, h⟩
    exact absurd (Set.mem_singleton_iff.1 h) (by decide)
  · exact ⟨true, rfl, rfl, rfl⟩

end Example

end B3A11.Formation
