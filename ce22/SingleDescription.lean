import Mathlib
import Cascade.Sufficiency

/-!
# CE-22 — answer preservation with one description is the release's `Recognizes`

`E`, `R`, `LocallySettled` and `preserves_all_iff` are verbatim copies (statement and proof) of
`Research.B026.AnswerPreservation` at exp:88dc060a47c07bea86bf39e3471fbe3f121609bf, which is not
importable here.  With a single description `α`, `R S α (E α A)` is the `α`-saturation of `A` in `S`,
and uniform preservation of a question's field under saturation is kernel inclusion on `S`
(`single_preserves_all_iff`); for Prop-valued evidence this is exactly the release predicate
`Cascade.Sufficiency.Recognizes` (`single_preserves_all_iff_recognizes`).
-/

set_option autoImplicit false

namespace CE22.Single

variable {X ι Ω : Type} {L : ι → Type}

def E (r : ∀ i, X → L i) (A : Set X) : ∀ i, Set (L i) := fun i => r i '' A

def R (S : Set X) (r : ∀ i, X → L i) (e : ∀ i, Set (L i)) : Set X :=
  {x | x ∈ S ∧ ∀ i, r i x ∈ e i}

def LocallySettled (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) : Prop :=
  ∀ x ∈ S, ∃ i, ∀ a ∈ S, r i a = r i x → v a = v x

/-- Copy of `Research.B026.AnswerPreservation.preserves_all_iff`. -/
theorem preserves_all_iff (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) :
    (∀ A ⊆ S, v '' R S r (E r A) ⊆ v '' A) ↔ LocallySettled S r v := by
  constructor
  · intro h x hx
    by_contra hcon
    push_neg at hcon
    choose a haS har hav using hcon
    have hxR : x ∈ R S r (E r (Set.range a)) :=
      ⟨hx, fun i => ⟨a i, ⟨i, rfl⟩, har i⟩⟩
    obtain ⟨_, ⟨i, rfl⟩, hvi⟩ :=
      h (Set.range a) (by rintro _ ⟨i, rfl⟩; exact haS i) ⟨x, hxR, rfl⟩
    exact hav i hvi
  · rintro h A hA _ ⟨x, ⟨hxS, hxe⟩, rfl⟩
    obtain ⟨i, hi⟩ := h x hxS
    obtain ⟨a, haA, hax⟩ := hxe i
    exact ⟨a, haA, hi a (hA haA) hax⟩

/-- **One description**: every field of `v` survives saturation along `α` for every admitted family
iff `v` is constant on the `α`-fibres within `S`. -/
theorem single_preserves_all_iff (S : Set X) {V : Type} (α : X → V) (v : X → Ω) :
    (∀ A ⊆ S, v '' R (L := fun _ : Unit => V) S (fun _ => α) (E (fun _ => α) A) ⊆ v '' A) ↔
      ∀ m ∈ S, ∀ m' ∈ S, α m = α m' → v m = v m' := by
  refine (preserves_all_iff (L := fun _ : Unit => V) S (fun _ => α) v).trans ?_
  constructor
  · intro h m hm m' hm' hα
    obtain ⟨_, hi⟩ := h m' hm'
    exact hi m hm hα
  · intro h x hx
    exact ⟨(), fun a ha hα => h a ha x hx hα⟩

/-- For Prop-valued evidence the condition is the release's `Cascade.Sufficiency.Recognizes`. -/
theorem single_preserves_all_iff_recognizes (S : Set X) {V : Type} (α : X → V) (e : X → Prop) :
    (∀ A ⊆ S, e '' R (L := fun _ : Unit => V) S (fun _ => α) (E (fun _ => α) A) ⊆ e '' A) ↔
      Cascade.Sufficiency.Recognizes S α e := by
  refine (single_preserves_all_iff S α e).trans ?_
  constructor
  · intro h m hm m' hm' hα
    rw [h m hm m' hm' hα]
  · intro h m hm m' hm' hα
    exact propext (h m hm m' hm' hα)

end CE22.Single
