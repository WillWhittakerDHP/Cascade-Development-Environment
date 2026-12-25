import CascadeMemory.Answer.Field.Realization

/-!
# The fields of a supply that can create meanings

A supplier may make a meaning available, so availability grows with the standing suppliers.  A case with an available
meaning reads out the values of its meanings, and a case with none reads `none`, for *uninterpreted*.
`exists_supply_iff` says which fields arise: apart from the field that is always empty, those that are never empty,
whose values persist as suppliers are added, and whose `none` persists as suppliers are withdrawn.
Such a field comes from restricting one fixed family by premises exactly when its values do not depend on the
suppliers (`supply_is_restriction_iff`).  So a supplier can create a meaning and change the field, and the field still
be that of a restriction (`creative_restriction`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.CreativeSupply
open Realization

variable {P X M B : Type}

/-- The field at the standing suppliers `S`: `avail S x` holds the meanings available at the case `x`, and `r x m`
is the value of the case under the meaning. -/
def suppliedField (r : X → M → B) (avail : Set P → X → Set M) (S : Set P) : Set (Option B) :=
  {o | ∃ x, (∃ m ∈ avail S x, o = some (r x m)) ∨ (avail S x = ∅ ∧ o = none)}

theorem exists_supply_iff (F : Set P → Set (Option B)) :
    (∃ (X M : Type) (r : X → M → B) (avail : Set P → X → Set M), Monotone avail ∧ suppliedField r avail = F) ↔
      (∀ S, F S = ∅) ∨ (∀ S, (F S).Nonempty) ∧
        ∀ S T, S ⊆ T → (∀ b, some b ∈ F S → some b ∈ F T) ∧ (none ∈ F T → none ∈ F S) := by
  constructor
  · rintro ⟨X, M, r, avail, hm, rfl⟩
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
    · exact .inl fun S => Set.eq_empty_of_forall_notMem fun _ ⟨x, _⟩ => hX.false x
    refine .inr ⟨fun S => ?_, fun S T h => ⟨?_, ?_⟩⟩
    · rcases (avail S x).eq_empty_or_nonempty with he | ⟨m, hm⟩
      exacts [⟨none, x, .inr ⟨he, rfl⟩⟩, ⟨_, x, .inl ⟨m, hm, rfl⟩⟩]
    · rintro b ⟨x, ⟨m, hx, e⟩ | ⟨_, e⟩⟩
      exacts [⟨x, .inl ⟨m, hm h x hx, e⟩⟩, nomatch e]
    · rintro ⟨x, ⟨m, _, e⟩ | ⟨he, _⟩⟩
      exacts [(nomatch e), ⟨x, .inr ⟨Set.subset_eq_empty (hm h x) he, rfl⟩⟩]
  · rintro (h | ⟨hne, h⟩)
    · exact ⟨Empty, Empty, nofun, fun _ _ => ∅, fun _ _ _ => le_rfl,
        funext fun S => (h S).symm ▸ Set.eq_empty_of_forall_notMem fun _ ⟨x, _⟩ => x.elim⟩
    -- `true` reads every value and is uninterpreted when there is none; `false` is uninterpreted when `F` says so
    refine ⟨Bool, B × Set P, fun _ m => m.1,
      fun S x => {m | some m.1 ∈ F m.2 ∧ m.2 ⊆ S ∧ (x = false → none ∉ F S)},
      fun S T hST x m ⟨h1, h2, h3⟩ => ⟨h1, h2.trans hST, fun hx hn => h3 hx ((h S T hST).2 hn)⟩, ?_⟩
    funext S; ext o
    constructor
    · rintro ⟨x, ⟨m, ⟨h1, h2, -⟩, rfl⟩ | ⟨he, rfl⟩⟩
      · exact (h _ _ h2).1 _ h1
      · by_contra hn
        obtain ⟨_ | b, hb⟩ := hne S
        · exact hn hb
        · exact Set.eq_empty_iff_forall_notMem.1 he (b, S) ⟨hb, subset_rfl, fun _ => hn⟩
    · intro ho
      cases o with
      | some b => exact ⟨true, .inl ⟨(b, S), ⟨ho, subset_rfl, nofun⟩, rfl⟩⟩
      | none => exact ⟨false, .inr ⟨Set.eq_empty_of_forall_notMem fun m hm => hm.2.2 rfl ho, rfl⟩⟩

theorem supply_is_restriction_iff (r : X → M → B) {avail : Set P → X → Set M} (hm : Monotone avail) :
    (∃ (N : Type) (base : Set N) (prem : P → N → Prop) (q : N → Option B),
        ∀ S, Answer.Field (Support.fam base prem S) q = suppliedField r avail S) ↔
      ∀ S T b, some b ∈ suppliedField r avail S → some b ∈ suppliedField r avail T := by
  have up : ∀ S T, S ⊆ T → ∀ b, some b ∈ suppliedField r avail S → some b ∈ suppliedField r avail T := by
    rintro S T h b ⟨x, ⟨m, hx, e⟩ | ⟨_, e⟩⟩
    exacts [⟨x, .inl ⟨m, hm h x hx, e⟩⟩, nomatch e]
  constructor
  · rintro ⟨N, base, prem, q, h⟩ S T b hb
    have := up S _ (Set.subset_univ S) b hb
    rw [← h] at this ⊢
    exact Support.field_anti (Set.subset_univ T) this
  · refine fun h => field_anti_converse _ fun S T hST o ho => ?_
    cases o with
    | some b => exact h T S b ho
    | none =>
      obtain ⟨x, ⟨m, _, e⟩ | ⟨he, _⟩⟩ := ho
      exacts [(nomatch e), ⟨x, .inr ⟨Set.subset_eq_empty (hm hST x) he, rfl⟩⟩]

/-- One supplier, two cases with one possible meaning each; the supplier makes the meaning of case `false` available. -/
def avail (S : Set Unit) (x : Bool) : Set Unit := {_m | x = true ∨ () ∈ S}

theorem creative_restriction : Monotone avail ∧ avail ∅ false = ∅ ∧ () ∈ avail {()} false ∧
    suppliedField (fun _ _ => ()) avail ∅ ≠ suppliedField (fun _ _ => ()) avail {()} ∧
    ∃ (N : Type) (base : Set N) (prem : Unit → N → Prop) (q : N → Option Unit),
      ∀ S, Answer.Field (Support.fam base prem S) q = suppliedField (fun _ _ => ()) avail S := by
  have hm : Monotone avail := fun _ _ h _ _ hx => hx.imp id fun a => h a
  refine ⟨hm, by simp [avail], by simp [avail], fun h => ?_, (supply_is_restriction_iff _ hm).2 fun S T b _ =>
    ⟨true, .inl ⟨(), .inl rfl, rfl⟩⟩⟩
  have : none ∈ suppliedField (fun _ _ => ()) avail {()} := h ▸ ⟨false, .inr ⟨by simp [avail], rfl⟩⟩
  obtain ⟨x, ⟨_, _, e⟩ | ⟨e, _⟩⟩ := this
  · cases e
  · exact Set.eq_empty_iff_forall_notMem.1 e () (.inr rfl)

end Cascade.Answer.Field.CreativeSupply
