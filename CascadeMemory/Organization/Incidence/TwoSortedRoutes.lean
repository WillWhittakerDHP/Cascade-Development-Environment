import Organization.Incidence
import Mathlib.Logic.Relation

/-!
# Walks that alternate between participants and wholes

An incidence `I : M → W → Prop` is walked on `M ⊕ W`, in nonempty walks.  The theorems relate such walks to the two
projections `Organization.Incidence.ShareW` and `Organization.Incidence.ShareM`.  The projections decide connection
within either sort; `Examples.Swapped.projections_miss_mixed` shows that they do not decide it between the sorts.
`linked_from_member_iff` describes the walks from a participant that may also use given links between participants.
-/

namespace Cascade.Organization.Incidence.TwoSortedRoutes

open Relation _root_.Organization.Incidence

/-- One step between a participant and a whole, in either direction.  Two participants, or two wholes, are
never one step apart. -/
def Step {M W : Type*} (I : M → W → Prop) : M ⊕ W → M ⊕ W → Prop
  | .inl m, .inr w => I m w
  | .inr w, .inl m => I m w
  | _, _ => False

variable {M W : Type} {I : M → W → Prop}

theorem walk_of_shareW {m m' : M} (h : ShareW I m m') : TransGen (Step I) (.inl m) (.inl m') :=
  let ⟨w, h1, h2⟩ := h
  .tail (.single (show Step I (.inl m) (.inr w) from h1)) (show Step I (.inr w) (.inl m') from h2)

theorem linked_from_member_iff (L : M → M → Prop) {m : M} {p : M ⊕ W} :
    TransGen (fun p q => Step I p q ∨ Relation.Map L .inl .inl p q) (.inl m) p ↔ match p with
      | .inl m' => TransGen (fun x y => L x y ∨ ShareW I x y) m m'
      | .inr w => ∃ m', ReflTransGen (fun x y => L x y ∨ ShareW I x y) m m' ∧ I m' w := by
  have step {x y : M} (h : L x y ∨ ShareW I x y) :
      TransGen (fun p q => Step I p q ∨ Relation.Map L .inl .inl p q) (.inl x) (.inl y) :=
    h.elim (fun h => .single (.inr ⟨x, y, h, rfl, rfl⟩)) fun h => TransGen.mono (fun _ _ => .inl) _ _ (walk_of_shareW h)
  have walk {x y : M} (h : TransGen (fun x y => L x y ∨ ShareW I x y) x y) :
      TransGen (fun p q => Step I p q ∨ Relation.Map L .inl .inl p q) (.inl x) (.inl y) := by
    induction h with
    | single h => exact step h
    | tail _ h ih => exact ih.trans (step h)
  constructor
  · intro h
    induction h with
    | @single p h =>
      rcases p with m' | w <;> simp only [Relation.Map, Step, Sum.inl.injEq, reduceCtorEq] at h
      · exact .single (.inl (by simpa using h))
      · exact ⟨m, .refl, by simpa using h⟩
    | @tail p q _ h ih =>
      rcases p with a | w <;> rcases q with b | w' <;>
        simp only [Relation.Map, Step, Sum.inl.injEq, reduceCtorEq] at h
      · exact ih.tail (.inl (by simpa using h))
      · exact ⟨a, ih.to_reflTransGen, by simpa using h⟩
      · obtain ⟨a, ha, hw⟩ := ih
        exact .tail' ha (.inr ⟨w, hw, by simpa using h⟩)
      · simp at h
  · rcases p with m' | w
    · exact walk
    · rintro ⟨m', h, hw⟩
      obtain rfl | h := reflTransGen_iff_eq_or_transGen.1 h
      exacts [.single (.inl hw), (walk h).tail (.inl hw)]

theorem members_iff {m m' : M} : TransGen (Step I) (.inl m) (.inl m') ↔ TransGen (ShareW I) m m' := by
  simpa [Relation.Map] using linked_from_member_iff (I := I) (fun _ _ => False) (m := m) (p := .inl m')

theorem member_whole_iff {m : M} {w : W} :
    TransGen (Step I) (.inl m) (.inr w) ↔ ∃ m', ReflTransGen (ShareW I) m m' ∧ I m' w := by
  simpa [Relation.Map] using linked_from_member_iff (I := I) (fun _ _ => False) (m := m) (p := .inr w)

theorem wholes_iff {w w' : W} : TransGen (Step I) (.inr w) (.inr w') ↔ TransGen (ShareM I) w w' := by
  have swap : ∀ p q, Step I p q → Step (fun w m => I m w) p.swap q.swap := by
    rintro (_ | _) (_ | _) h <;> exact h
  have swap' : ∀ p q, Step (fun w m => I m w) p q → Step I p.swap q.swap := by
    rintro (_ | _) (_ | _) h <;> exact h
  have e : ∀ a b, ShareW (fun w m => I m w) a b ↔ ShareM I a b := fun a b => shareW_dual I a b
  have key := members_iff (I := fun w m => I m w) (m := w) (m' := w')
  constructor
  · intro h
    exact TransGen.mono (fun a b => (e a b).1) _ _ (key.1 (h.lift Sum.swap swap))
  · intro h
    exact (key.2 (TransGen.mono (fun a b => (e a b).2) _ _ h)).lift Sum.swap swap'

theorem member_self_iff {m : M} : TransGen (Step I) (.inl m) (.inl m) ↔ ∃ w, I m w := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => walk_of_shareW ⟨w, h, h⟩⟩
  obtain ⟨p, h, _⟩ := TransGen.head'_iff.1 h
  rcases p with m' | w
  · exact h.elim
  · exact ⟨w, h⟩

theorem whole_self_iff {w : W} : TransGen (Step I) (.inr w) (.inr w) ↔ ∃ m, I m w := by
  refine ⟨fun h => ?_, fun ⟨m, h⟩ => wholes_iff.2 (.single ⟨m, h, h⟩)⟩
  obtain ⟨p, h, _⟩ := TransGen.head'_iff.1 h
  rcases p with m | w'
  · exact ⟨m, h⟩
  · exact h.elim

namespace Examples.Swapped

def I₁ (m w : Bool) : Prop := m = w
def I₂ (m w : Bool) : Prop := m = !w

theorem projections_miss_mixed :
    (∀ a b, ShareW I₁ a b ↔ ShareW I₂ a b) ∧ (∀ a b, ShareM I₁ a b ↔ ShareM I₂ a b) ∧
      TransGen (Step I₁) (.inl true) (.inr true) ∧ ¬ TransGen (Step I₂) (.inl true) (.inr true) := by
  have s2 : ∀ a b, ShareW I₂ a b → a = b := by
    rintro a b ⟨w, h1, h2⟩
    exact h1.trans h2.symm
  refine ⟨?_, ?_, member_whole_iff.2 ⟨true, .refl, rfl⟩, ?_⟩
  · intro a b
    unfold ShareW I₁ I₂
    revert a b
    decide
  · intro a b
    unfold ShareM I₁ I₂
    revert a b
    decide
  · intro h
    obtain ⟨m, h, hw⟩ := member_whole_iff.1 h
    have key : ∀ z, ReflTransGen (ShareW I₂) true z → z = true := by
      intro z h
      induction h with
      | refl => rfl
      | tail _ h ih => exact (s2 _ _ h).symm.trans ih
    obtain rfl := key _ h
    exact absurd hw (by simp [I₂])

end Examples.Swapped

end Cascade.Organization.Incidence.TwoSortedRoutes
