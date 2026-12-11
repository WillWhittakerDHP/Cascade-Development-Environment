import Mathlib

/-!
# Which answers survive reconstruction from local descriptions

Carrier `S : Set X`, local descriptions `r i : X → L i` (any index), and a question view
`v : X → Ω`.  Extraction `E A i = r i '' A`; reconstruction
`R e = {x ∈ S | ∀ i, r i x ∈ e i}`.  For `A ⊆ S`, `A ⊆ R (E A)`, so `v '' A ⊆ v '' R (E A)`;
the view is *preserved* at `A` when the converse inclusion holds.

* `preserves_all_iff`: the view is preserved for every `A ⊆ S` iff every admitted case `x`
  has one description `r i` that settles `v` at `x` among admitted cases.  The settling
  description may depend on `x`.
* `profile_preserves_all_iff`: for a family of questions, the joint profile is preserved for
  every `A` iff at each `x` one description settles all the questions at once;
  `each_preserves_all_iff`: preserving each question's field separately needs only a
  description per question and per case.
* `Rect.*`: two Boolean coordinates, each question settled by its own coordinate, every field
  preserved, joint profile lost for `A = {(f,f),(t,t)}`.
* `Diag.*`: three Boolean coordinates, windows `{0,1}`, `{1,2}`, question `x₀ = x₂`: lost for
  `A = {x | x₀ = x₂}`.
-/

set_option autoImplicit false

namespace Research.B026.AnswerPreservation

variable {X ι Ω : Type} {L : ι → Type}

/-- Extraction of local families. -/
def E (r : ∀ i, X → L i) (A : Set X) : ∀ i, Set (L i) := fun i => r i '' A

/-- Reconstruction: the greatest admitted family with local families inside the given ones. -/
def R (S : Set X) (r : ∀ i, X → L i) (e : ∀ i, Set (L i)) : Set X :=
  {x | x ∈ S ∧ ∀ i, r i x ∈ e i}

theorem subset_R_E (S : Set X) (r : ∀ i, X → L i) {A : Set X} (hA : A ⊆ S) :
    A ⊆ R S r (E r A) := fun x hx => ⟨hA hx, fun _ => ⟨x, hx, rfl⟩⟩

/-- The view always gains nothing it can lose: `v '' A ⊆ v '' R (E A)`. -/
theorem image_subset_image_R_E (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) {A : Set X}
    (hA : A ⊆ S) : v '' A ⊆ v '' R S r (E r A) :=
  Set.image_mono (subset_R_E S r hA)

/-- At each admitted case some single description settles the view among admitted cases. -/
def LocallySettled (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) : Prop :=
  ∀ x ∈ S, ∃ i, ∀ a ∈ S, r i a = r i x → v a = v x

/-- **Uniform answer preservation is pointwise single-description settlement.** -/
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

/-- **Joint profile**: preserved for every family iff at each case one description settles every
question at once. -/
theorem profile_preserves_all_iff (S : Set X) (r : ∀ i, X → L i) (w : ∀ q, X → Ans q) :
    (∀ A ⊆ S, profile w '' R S r (E r A) ⊆ profile w '' A) ↔
      ∀ x ∈ S, ∃ i, ∀ a ∈ S, r i a = r i x → ∀ q, w q a = w q x := by
  rw [preserves_all_iff]
  refine forall₂_congr fun x _ => exists_congr fun i => forall₂_congr fun a _ =>
    imp_congr_right fun _ => ?_
  exact ⟨fun h q => congrFun h q, fun h => funext h⟩

/-- **Separate fields**: each question's field is preserved for every family iff for each question
and case some description (depending on both) settles that question. -/
theorem each_preserves_all_iff (S : Set X) (r : ∀ i, X → L i) (w : ∀ q, X → Ans q) :
    (∀ q, ∀ A ⊆ S, w q '' R S r (E r A) ⊆ w q '' A) ↔
      ∀ q, ∀ x ∈ S, ∃ i, ∀ a ∈ S, r i a = r i x → w q a = w q x :=
  forall_congr' fun q => preserves_all_iff S r (w q)

/-! ## Separating example: every field survives, the joint profile does not -/

namespace Rect

/-- Two Boolean coordinates; description `i` reads coordinate `i`; question `q` asks coordinate `q`. -/
def r : Fin 2 → (Fin 2 → Bool) → Bool := fun i x => x i
def w : Fin 2 → (Fin 2 → Bool) → Bool := fun q x => x q

theorem each_field_preserved :
    ∀ q, ∀ A ⊆ (Set.univ : Set (Fin 2 → Bool)),
      w q '' R Set.univ r (E r A) ⊆ w q '' A :=
  (each_preserves_all_iff (L := fun _ => Bool) Set.univ r w).2
    fun q x _ => ⟨q, fun a _ h => h⟩

def A : Set (Fin 2 → Bool) := {x | x 0 = x 1}

theorem joint_profile_lost :
    ¬ profile w '' R Set.univ r (E r A) ⊆ profile w '' A := by
  intro h
  have hx : (![true, false] : Fin 2 → Bool) ∈ R Set.univ r (E (L := fun _ => Bool) r A) := by
    refine ⟨trivial, fun i => ?_⟩
    fin_cases i
    · exact ⟨![true, true], rfl, rfl⟩
    · exact ⟨![false, false], rfl, rfl⟩
  obtain ⟨a, ha, hav⟩ := h ⟨_, hx, rfl⟩
  have h0 := congrFun hav 0
  have h1 := congrFun hav 1
  simp only [profile, w] at h0 h1
  have : a 0 = a 1 := ha
  simp [h0, h1] at this

end Rect

/-! ## The local-hull example as a lost answer -/

namespace Diag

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

theorem not_locallySettled : ¬ LocallySettled (L := fun _ => Bool × Bool) Set.univ r v := by
  intro h
  exact answer_lost ((preserves_all_iff (L := fun _ => Bool × Bool) Set.univ r v).2 h A
    (Set.subset_univ _))

end Diag

end Research.B026.AnswerPreservation
