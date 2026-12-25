import CascadeMemory.ChoiceSystem.Viability.FormedPresents
import CascadeMemory.Histories.Equivalence.SamePresent

/-!
# Admitted conditions, enabled responses and continuation, as one system

A condition can be *formed* at an input in two senses.  One requires an admitted successor
(`formedAdm`), the other only an enabled edge, whose target need not be admitted (`formed`; both in
`Histories/Equivalence/SamePresent.lean`).  Both are one operator, `formedTo T K x`: admitted, with a
response at `x` into `K`.  The first, projected to the condition, is `formedTo T T.adm x`
(`formedAdm_proj_eq`), the second `formedTo T Set.univ x` (`a10_formed_proj_eq`).  They coincide at every
input exactly when every enabled input of an admitted condition has an admitted response
(`a08_eq_a10_iff`).

The field of a question about conditions survives restriction to formed presents iff each answer value is
realized by some admitted condition that is not deadlocked (`formed_field_eq_iff`); every question
survives iff no admitted condition is deadlocked (`formed_conservative_iff`).  Reading the formed
presents of all inputs together can hide a deadlock at one input
(`Histories.Equivalence.formedAdm_conservative_not_at_each_input`).

A set of admitted states that every response keeps (`AInvDomain`) and in which every state has a response lies in the
viability kernel (`ainv_live_sub_rviab` and `rviab_sub_viab`).  The second condition is needed: a deadlocked
admitted condition is in `AInv` and not viable (`Examples.AdmittedSuccessor.deadlock_safe_not_viable`).
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Viability.FormedPresents.Comparison

open Cascade.Answer
open FormedPresents (Sys formedTo viabChoice subset_P_viabChoice_iff exists_step_of_mem_V AInv)
open Predecessor (V)
open Histories.Equivalence (formed formedAdm Deadlocked formed_at_iff)

variable {S X : Type}

theorem a10_formed_proj_eq (T : Sys S X) (x : X) :
    {s | ∃ y, (s, x, y) ∈ formed T} = formedTo T Set.univ x := by
  ext s
  simp only [formed_at_iff, formedTo, Set.mem_ofPred_eq, Set.mem_univ, and_true]

theorem formedAdm_proj_eq (T : Sys S X) (x : X) :
    {s | ∃ y, (s, x, y) ∈ formedAdm T} = formedTo T T.adm x := by
  ext s
  simp [formedAdm, formedTo]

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

/-! ## Coverage relative to a question -/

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

end Coverage

namespace Examples.AdmittedSuccessor

/-! In `Toggle.F₂` (`Histories/Equivalence/SamePresent.lean`) both conditions are admitted, `false` steps
to `true` and `true` is deadlocked. -/
open Histories.Equivalence.Examples.Toggle (F₂)

theorem true_ainv : true ∈ AInv F₂ :=
  ⟨{true}, ⟨Set.subset_univ _, fun s hs x s' h => by
    rw [Set.mem_singleton_iff] at hs; subst hs; exact absurd h.1 (by decide)⟩, rfl⟩

theorem true_not_viab : true ∉ V (viabChoice F₂) := by
  intro hm
  obtain ⟨x, s', h, -⟩ := exists_step_of_mem_V F₂ hm
  exact absurd h.1 (by decide)

theorem deadlock_safe_not_viable :
    Deadlocked F₂ true ∧ true ∈ AInv F₂ ∧ true ∉ V (viabChoice F₂) :=
  ⟨⟨trivial, fun _ _ h => absurd h.1 (by decide)⟩, true_ainv, true_not_viab⟩

/-- `F₂` with admission restricted to `{false}`.  The edge from `false` to `true` is still enabled, but
`true` is no longer admitted, so `false` has an enabled response and no admitted one. -/
def T' : Sys Bool Unit := ⟨{false}, fun s _ s' => s = false ∧ s' = true⟩

theorem a08_ne_a10 : false ∉ formedTo T' T'.adm () ∧ false ∈ formedTo T' Set.univ () := by
  constructor
  · rintro ⟨-, s', ⟨-, rfl⟩, h⟩
    exact absurd (Set.mem_singleton_iff.1 h) (by decide)
  · exact ⟨rfl, true, ⟨rfl, rfl⟩, trivial⟩

end Examples.AdmittedSuccessor

end Cascade.ChoiceSystem.Viability.FormedPresents.Comparison
