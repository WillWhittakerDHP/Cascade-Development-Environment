import Cascade.Answer.Field
import Organization.Lift
import CascadeMemory.Form.Splits.Hull.LocalHull
import Mathlib.Logic.Equiv.Basic

/-!
# Admissible, possible and warranted pairs in a family of complete pairings

An account is a function `f : α → β`, a complete matching when it is bijective, and a family `Γ` is any set of accounts.
A pair is admissible when the relation allows it, possible when some account of the family has it, and warranted when
there is an account and every one has it.

* `Possible`, `Warranted` are the answer field, and determination, of the question "what is `a` paired with?"
  (`possible_iff_field`, `warranted_iff_determined`).
* `possible_admissible`, `DeadPair.admissible_not_possible` — possible pairs are admissible; not conversely.
* `Traced.warranted_and_open` — one pair occurs in every complete matching while two complete matchings survive.
* `pooled` — the complete matchings inside the union of the possible pairs.  `pooled_eq_hull` identifies it
  with the bijections in the local hull (`Form.Splits.LocalHull.H`) for the one-point windows.
* `pooled_within` — the family of all complete matchings inside a relation is closed under pooling.
* `Rotations.pooled_invents` — a family need not be: the three rotations of three ends pool to every pair, and a
  transposition is a complete matching that is not in the family.
* `warranted_pooled` — a pair warranted in a family of complete matchings is warranted in the pooled family.
* `within_nonempty_iff_matching` — a complete matching inside `R` exists exactly when `Organization.Lift.Matching`
  holds on the whole carriers.
-/

namespace Cascade.Matching.Pooling
open Cascade.Answer

section General
variable {α β : Type}

/-- The complete matchings inside an admissibility relation. -/
def within (R : α → β → Prop) : Set (α → β) := {f | Function.Bijective f ∧ ∀ a, R a (f a)}

/-- The pair occurs in some account of the family. -/
def Possible (Γ : Set (α → β)) (a : α) (b : β) : Prop := ∃ f ∈ Γ, f a = b

/-- The pair occurs in every account, and there is one. -/
def Warranted (Γ : Set (α → β)) (a : α) (b : β) : Prop := Γ.Nonempty ∧ ∀ f ∈ Γ, f a = b

theorem possible_iff_field {Γ : Set (α → β)} {a : α} {b : β} :
    Pooling.Possible Γ a b ↔ b ∈ Field Γ (fun f => f a) := Field.mem_iff.symm

theorem warranted_iff_determined {Γ : Set (α → β)} {a : α} {b : β} :
    Warranted Γ a b ↔ Field.Determined Γ (fun f => f a) b := Iff.rfl

theorem Warranted.possible {Γ : Set (α → β)} {a : α} {b : β} (h : Warranted Γ a b) : Pooling.Possible Γ a b :=
  let ⟨f, hf⟩ := h.1; ⟨f, hf, h.2 f hf⟩

theorem Warranted.unique {Γ : Set (α → β)} {a : α} {b b' : β} (h : Warranted Γ a b) (h' : Pooling.Possible Γ a b') :
    b' = b := let ⟨f, hf, he⟩ := h'; he ▸ h.2 f hf

theorem possible_admissible {R : α → β → Prop} {Γ : Set (α → β)} (hΓ : Γ ⊆ within R) {a : α} {b : β}
    (h : Pooling.Possible Γ a b) : R a b := let ⟨_, hf, he⟩ := h; he ▸ (hΓ hf).2 a

/-- The complete matchings inside the union of the family's possible pairs. -/
def pooled (Γ : Set (α → β)) : Set (α → β) := {f | Function.Bijective f ∧ ∀ a, Pooling.Possible Γ a (f a)}

theorem subset_pooled {Γ : Set (α → β)} (hΓ : ∀ f ∈ Γ, Function.Bijective f) : Γ ⊆ pooled Γ :=
  fun f hf => ⟨hΓ f hf, fun _ => ⟨f, hf, rfl⟩⟩

theorem pooled_eq_hull (Γ : Set (α → β)) :
    pooled Γ = {f | Function.Bijective f} ∩ Form.Splits.LocalHull.H (fun a : α => {a}) Γ := by
  ext f
  simp [pooled, Possible, Form.Splits.LocalHull.H, Form.Splits.LocalHull.AgreeOn, eq_comm]

theorem pooled_within (R : α → β → Prop) : pooled (within R) = within R := by
  refine Set.Subset.antisymm (fun f hf => ⟨hf.1, fun a => ?_⟩) (subset_pooled fun _ hf => hf.1)
  exact possible_admissible (Set.Subset.refl _) (hf.2 a)

theorem warranted_pooled {Γ : Set (α → β)} (hΓ : ∀ f ∈ Γ, Function.Bijective f) {a : α} {b : β}
    (h : Warranted Γ a b) : Warranted (pooled Γ) a b :=
  ⟨h.1.mono (subset_pooled hΓ), fun _ hf => (h.unique (hf.2 a))⟩

theorem within_nonempty_iff_matching (R : α → β → Prop) :
    (within R).Nonempty ↔ Organization.Lift.Matching R Set.univ Set.univ := by
  constructor
  · rintro ⟨f, hb, hR⟩
    refine ⟨fun a => ⟨f a.1, trivial⟩, ⟨fun a a' h => ?_, fun b => ?_⟩, fun a => hR a.1⟩
    · exact Subtype.ext (hb.1 (congrArg Subtype.val h))
    · obtain ⟨a, ha⟩ := hb.2 b.1
      exact ⟨⟨a, trivial⟩, Subtype.ext ha⟩
  · rintro ⟨g, hb, hR⟩
    refine ⟨fun a => (g ⟨a, trivial⟩).1, ⟨fun a a' h => ?_, fun b => ?_⟩, fun a => hR ⟨a, trivial⟩⟩
    · exact congrArg Subtype.val (hb.1 (Subtype.ext h))
    · obtain ⟨a, ha⟩ := hb.2 ⟨b, trivial⟩
      exact ⟨a.1, congrArg Subtype.val ha⟩

end General

/-! ## An admissible pair in no complete matching -/

namespace Examples.DeadPair

/-- Two ends each side: `0` may pair with `0` or `1`; `1` only with `1`. -/
def R : Fin 2 → Fin 2 → Prop := fun a b => a = 0 ∨ b = 1

theorem admissible_not_possible : R 0 1 ∧ ¬ Pooling.Possible (within R) 0 1 := by
  refine ⟨Or.inl rfl, ?_⟩
  rintro ⟨f, ⟨hb, hR⟩, h0⟩
  have h1 : f 1 = 1 := by
    rcases hR 1 with h | h
    · exact absurd h (by decide)
    · exact h
  exact absurd (hb.1 (h0.trans h1.symm)) (by decide)

end Examples.DeadPair

/-! ## The traced pair among three ends each side -/

namespace Examples.Traced

/-- End `0` is traced to end `0`; the other two ends each side are untraced. -/
def R : Fin 3 → Fin 3 → Prop := fun a b => a = 0 ↔ b = 0

theorem id_mem : (id : Fin 3 → Fin 3) ∈ within R := ⟨Function.bijective_id, fun _ => Iff.rfl⟩

theorem swap_mem : (Equiv.swap (1 : Fin 3) 2 : Fin 3 → Fin 3) ∈ within R :=
  ⟨(Equiv.swap 1 2).bijective, by unfold R; decide⟩

theorem warranted_and_open :
    Warranted (within R) 0 0 ∧ ∃ f ∈ within R, ∃ g ∈ within R, f ≠ g := by
  refine ⟨⟨⟨id, id_mem⟩, fun f hf => (hf.2 0).1 rfl⟩, id, id_mem, _, swap_mem, fun h => ?_⟩
  have := congrFun h 1
  revert this; decide

theorem untraced_open :
    Pooling.Possible (within R) 1 1 ∧ Pooling.Possible (within R) 1 2 ∧ ¬ Warranted (within R) 1 1 := by
  refine ⟨⟨id, id_mem, rfl⟩, ⟨_, swap_mem, by decide⟩, fun h => ?_⟩
  have := h.2 _ swap_mem
  revert this; decide

end Examples.Traced

/-! ## Pooling possible pairs can invent a complete matching -/

namespace Examples.Rotations

/-- Three accounts: the three rotations of three ends. -/
def Γ : Set (Fin 3 → Fin 3) := {f | ∃ k : Fin 3, f = fun a => a + k}

theorem bijective_of_mem : ∀ f ∈ Γ, Function.Bijective f := by
  rintro _ ⟨k, rfl⟩
  constructor
  · intro a a' h
    revert h; revert a a' k; decide
  · intro b
    exact ⟨b - k, by revert b k; decide⟩

theorem all_possible (a b : Fin 3) : Pooling.Possible Γ a b := ⟨fun x => x + (b - a), ⟨b - a, rfl⟩, by
  revert a b; decide⟩

theorem pooled_invents : (Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3) ∈ pooled Γ ∧
    (Equiv.swap (0 : Fin 3) 1 : Fin 3 → Fin 3) ∉ Γ := by
  refine ⟨⟨(Equiv.swap 0 1).bijective, fun a => all_possible a _⟩, ?_⟩
  rintro ⟨k, hk⟩
  have h0 := congrFun hk 0
  have h2 := congrFun hk 2
  revert h0 h2; revert k; decide

theorem not_within (R : Fin 3 → Fin 3 → Prop) : Γ ≠ within R := by
  intro h
  have hp := pooled_within R
  rw [← h] at hp
  exact pooled_invents.2 (hp ▸ pooled_invents.1)

end Examples.Rotations

end Cascade.Matching.Pooling
