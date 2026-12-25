import Mathlib
import CascadeMemory.Agreement.Rejoining.Reconstruction

/-!
# Which answers survive reconstruction from local descriptions

Reconstructing a family inside a carrier from its images under local descriptions loses no answer to a view
(`image_subset_image_R_E`), but it can add some.  It adds none, for any family inside the carrier, iff at each admitted
case some single description settles the view among the admitted cases (`preserves_all_iff`).  For several questions at
once, the joint profile is preserved iff at each case one description settles all of them (`profile_preserves_all_iff`),
while for the separate fields the description may depend on the question (`each_preserves_all_iff`).  Two Boolean
coordinates, each read by its own description, separate the two conditions (`Examples.Rectangle`).  On three
coordinates, the windows `{0, 1}` and `{1, 2}` do not settle whether `x₀ = x₂` (`Examples.Diagonal`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.AnswerPreservation

open Reconstruction (E R le_R_E)

variable {X ι Ω : Type} {L : ι → Type}

theorem image_subset_image_R_E (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) {A : Set X}
    (hA : A ⊆ S) : v '' A ⊆ v '' R S r (E r A) :=
  Set.image_mono (le_R_E hA)

/-- At each admitted case some single description settles the view among admitted cases. -/
def LocallySettled (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) : Prop :=
  ∀ x ∈ S, ∃ i, ∀ a ∈ S, r i a = r i x → v a = v x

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

theorem preserves_all_iff_eq (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) :
    (∀ A ⊆ S, v '' R S r (E r A) = v '' A) ↔ LocallySettled S r v := by
  rw [← preserves_all_iff]
  exact ⟨fun h A hA => (h A hA).le,
    fun h A hA => le_antisymm (h A hA) (image_subset_image_R_E S r v hA)⟩

/-! ## Joint profiles and separate fields -/

variable {Q : Type} {Ans : Q → Type}

/-- The joint profile of a family of questions. -/
def profile (w : ∀ q, X → Ans q) : X → ∀ q, Ans q := fun x q => w q x

theorem profile_preserves_all_iff (S : Set X) (r : ∀ i, X → L i) (w : ∀ q, X → Ans q) :
    (∀ A ⊆ S, profile w '' R S r (E r A) ⊆ profile w '' A) ↔
      ∀ x ∈ S, ∃ i, ∀ a ∈ S, r i a = r i x → ∀ q, w q a = w q x := by
  rw [preserves_all_iff]
  refine forall₂_congr fun x _ => exists_congr fun i => forall₂_congr fun a _ =>
    imp_congr_right fun _ => ?_
  exact ⟨fun h q => congrFun h q, fun h => funext h⟩

theorem each_preserves_all_iff (S : Set X) (r : ∀ i, X → L i) (w : ∀ q, X → Ans q) :
    (∀ q, ∀ A ⊆ S, w q '' R S r (E r A) ⊆ w q '' A) ↔
      ∀ q, ∀ x ∈ S, ∃ i, ∀ a ∈ S, r i a = r i x → w q a = w q x :=
  forall_congr' fun q => preserves_all_iff S r (w q)

end Cascade.Agreement.Rejoining.AnswerPreservation

/-! ## Every field survives, the joint profile does not -/

namespace Cascade.Agreement.Rejoining.Examples.Rectangle
open Cascade.Agreement.Rejoining.Reconstruction (E R le_R_E)
variable {X ι Ω : Type} {L : ι → Type}
variable {Q : Type} {Ans : Q → Type}

/-- Two Boolean coordinates; description `i` reads coordinate `i`; question `q` asks coordinate `q`. -/
def r : Fin 2 → (Fin 2 → Bool) → Bool := fun i x => x i
def w : Fin 2 → (Fin 2 → Bool) → Bool := fun q x => x q

theorem each_field_preserved :
    ∀ q, ∀ A ⊆ (Set.univ : Set (Fin 2 → Bool)),
      w q '' R Set.univ r (E r A) ⊆ w q '' A :=
  (AnswerPreservation.each_preserves_all_iff (L := fun _ => Bool) Set.univ r w).2
    fun q x _ => ⟨q, fun a _ h => h⟩

def A : Set (Fin 2 → Bool) := {x | x 0 = x 1}

theorem joint_profile_lost :
    ¬ AnswerPreservation.profile w '' R Set.univ r (E r A) ⊆ AnswerPreservation.profile w '' A := by
  intro h
  have hx : (![true, false] : Fin 2 → Bool) ∈ R Set.univ r (E (L := fun _ => Bool) r A) := by
    refine ⟨trivial, fun i => ?_⟩
    fin_cases i
    · exact ⟨![true, true], rfl, rfl⟩
    · exact ⟨![false, false], rfl, rfl⟩
  obtain ⟨a, ha, hav⟩ := h ⟨_, hx, rfl⟩
  have h0 := congrFun hav 0
  have h1 := congrFun hav 1
  simp only [AnswerPreservation.profile, w] at h0 h1
  have : a 0 = a 1 := ha
  simp [h0, h1] at this

end Cascade.Agreement.Rejoining.Examples.Rectangle

/-! ## The local-hull example as a lost answer -/

namespace Cascade.Agreement.Rejoining.Examples.Diagonal
open Cascade.Agreement.Rejoining.Reconstruction (E R le_R_E)
variable {X ι Ω : Type} {L : ι → Type}
variable {Q : Type} {Ans : Q → Type}

abbrev Cfg := Fin 3 → Bool

/-- Windows `{0,1}` and `{1,2}`, read as pairs. -/
def r : Bool → Cfg → Bool × Bool
  | false => fun x => (x 0, x 1)
  | true => fun x => (x 1, x 2)

/-- The question "is `x₀ = x₂`?". -/
def v : Cfg → Bool := fun x => decide (x 0 = x 2)

def A : Set Cfg := {x | x 0 = x 2}

theorem answer_lost : ¬ v '' R Set.univ r (E (L := fun _ => Bool × Bool) r A) ⊆ v '' A := by
  intro h
  have hx : (![true, false, false] : Cfg) ∈ R Set.univ r (E (L := fun _ => Bool × Bool) r A) := by
    refine ⟨trivial, fun i => ?_⟩
    cases i
    · exact ⟨![true, false, true], rfl, rfl⟩
    · exact ⟨![false, false, false], rfl, rfl⟩
  obtain ⟨a, ha, hav⟩ := h ⟨_, hx, rfl⟩
  have : a 0 = a 2 := ha
  simp [v, this] at hav

theorem not_locallySettled : ¬ AnswerPreservation.LocallySettled (L := fun _ => Bool × Bool) Set.univ r v := by
  intro h
  exact answer_lost ((AnswerPreservation.preserves_all_iff (L := fun _ => Bool × Bool) Set.univ r v).2 h A
    (Set.subset_univ _))

end Cascade.Agreement.Rejoining.Examples.Diagonal
