import Cascade.Family

/-!
# Cascade.Agreement — sameness of situations relative to a question language

A **question language** on situations `M` is a family of observations `obs : ι → M → α`.  Two
situations **agree** on it when every observation takes the same value on both (`Agree`).  Agreement
is the kernel of the **joint observation view** `view obs : M → (ι → α)` (`agree_iff_view`), so it is
an equivalence (`agree_equivalence`), and everything this section says is a statement about one
view.

* **Smaller languages identify more.**  Agreement on a language implies agreement on every
  sublanguage (`agree_comap`); a finer observation can separate situations that agree on the
  smaller language (`Separating.finer_observation`).  Agreement on the questions asked so far is not
  sameness for the next question.
* **What a language determines.**  A question is a function of the joint view exactly when it is
  constant on agreement classes (`factors_iff`).  For such a question the answer field over a
  family depends only on the image of the family under the joint view (`field_eq_of_image`), and
  equality of those images is exactly equality of the fields of all questions read through the view
  (`image_eq_iff_fields`).
* **Correlation.**  Equal fields for each observation separately do not give equal images: two
  families with the same field for each observation can differ on their joint view and on a
  combination of the observations (`Separating.marginals_not_joint`).
* **Operations.**  Admitting evidence stated in the language acts on images (`image_restrict`).  An
  operation on situations that respects agreement descends to an operation on views
  (`respects_iff_descends`); one that moves an unobserved coordinate into an observed one does not
  (`Separating.not_respects`).

Nothing here chooses an identity of situations: agreement is relative to the stated language, and
enlarging the language can only refine it.
-/

namespace Cascade.Agreement
open Cascade.Answer Cascade.Family

variable {M ι α : Type}

/-- The joint observation view of a question language. -/
def view (obs : ι → M → α) (m : M) : ι → α := fun i => obs i m

/-- **Agreement on a question language**: every observation takes the same value. -/
def Agree (obs : ι → M → α) (m m' : M) : Prop := ∀ i, obs i m = obs i m'

theorem agree_iff_view {obs : ι → M → α} {m m' : M} : Agree obs m m' ↔ view obs m = view obs m' :=
  ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem agree_equivalence (obs : ι → M → α) : Equivalence (Agree obs) :=
  ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h h' i => (h i).trans (h' i)⟩

/-- Agreement on a language implies agreement on every sublanguage (read through `j`). -/
theorem agree_comap {ι' : Type} (j : ι' → ι) {obs : ι → M → α} {m m' : M} (h : Agree obs m m') :
    Agree (fun i' => obs (j i')) m m' := fun i' => h (j i')

/-- **A question is a function of the joint view iff it is constant on agreement classes.** -/
theorem factors_iff {β : Type} [Nonempty β] (obs : ι → M → α) (q : M → β) :
    (∃ g : (ι → α) → β, ∀ m, q m = g (view obs m)) ↔ ∀ m m', Agree obs m m' → q m = q m' := by
  constructor
  · rintro ⟨g, hg⟩ m m' h; rw [hg m, hg m', agree_iff_view.1 h]
  · intro h
    classical
    refine ⟨fun v => if hv : ∃ m, view obs m = v then q hv.choose else Classical.arbitrary β,
      fun m => ?_⟩
    have hv : ∃ m', view obs m' = view obs m := ⟨m, rfl⟩
    simp only [hv, dite_true]
    exact (h _ _ (agree_iff_view.2 hv.choose_spec)).symm

/-- **The field of a question read through the view depends only on the image of the family.** -/
theorem field_eq_of_image {β : Type} (obs : ι → M → α) (g : (ι → α) → β) {Γ Γ' : Set M}
    (h : view obs '' Γ = view obs '' Γ') : Field Γ (g ∘ view obs) = Field Γ' (g ∘ view obs) := by
  unfold Field; rw [Set.image_comp, Set.image_comp, h]

/-- For a question constant on agreement classes, the same. -/
theorem field_eq_of_image' {β : Type} [Nonempty β] (obs : ι → M → α) (q : M → β)
    (hq : ∀ m m', Agree obs m m' → q m = q m') {Γ Γ' : Set M} (h : view obs '' Γ = view obs '' Γ') :
    Field Γ q = Field Γ' q := by
  obtain ⟨g, hg⟩ := (factors_iff obs q).2 hq
  have e : q = g ∘ view obs := funext hg
  rw [e]; exact field_eq_of_image obs g h

/-- **Equal images iff equal fields of every question read through the view** (yes/no questions
suffice). -/
theorem image_eq_iff_fields (obs : ι → M → α) (Γ Γ' : Set M) :
    view obs '' Γ = view obs '' Γ' ↔
      ∀ g : (ι → α) → Prop, Field Γ (g ∘ view obs) = Field Γ' (g ∘ view obs) := by
  constructor
  · intro h g; exact field_eq_of_image obs g h
  · intro h
    ext v
    have key := h (fun w => w = v)
    have e : ∀ Δ : Set M, v ∈ view obs '' Δ ↔ True ∈ Field Δ ((fun w => w = v) ∘ view obs) := by
      intro Δ
      simp only [Field, Set.mem_image, Function.comp]
      constructor
      · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, by simp⟩
      · rintro ⟨m, hm, he⟩; exact ⟨m, hm, by simpa using he⟩
    rw [e Γ, e Γ', key]

/-- **Evidence stated in the language acts on images.** -/
theorem image_restrict (obs : ι → M → α) (Γ : Set M) (e : (ι → α) → Prop) :
    view obs '' restrict Γ (e ∘ view obs) = {v ∈ view obs '' Γ | e v} := by
  ext v
  simp only [restrict, Set.mem_image, Set.mem_ofPred_eq, Function.comp]
  constructor
  · rintro ⟨m, ⟨hm, he⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, he⟩
  · rintro ⟨⟨m, hm, rfl⟩, he⟩; exact ⟨m, ⟨hm, he⟩, rfl⟩

/-- An operation on situations **respects** agreement when it maps agreeing situations to agreeing
situations. -/
def Respects (obs : ι → M → α) (f : M → M) : Prop :=
  ∀ m m', Agree obs m m' → Agree obs (f m) (f m')

/-- **An operation respects agreement iff it descends to an operation on views.** -/
theorem respects_iff_descends (obs : ι → M → α) (f : M → M) :
    Respects obs f ↔ ∃ F : (ι → α) → (ι → α), ∀ m, view obs (f m) = F (view obs m) := by
  constructor
  · intro h
    classical
    refine ⟨fun v => if hv : ∃ m, view obs m = v then view obs (f hv.choose) else v, fun m => ?_⟩
    have hv : ∃ m', view obs m' = view obs m := ⟨m, rfl⟩
    simp only [hv, dite_true]
    exact (agree_iff_view.1 (h _ _ (agree_iff_view.2 hv.choose_spec))).symm
  · rintro ⟨F, hF⟩ m m' h
    rw [agree_iff_view, hF m, hF m', agree_iff_view.1 h]

/-- The image of a family under an operation that descends is computed from the image. -/
theorem image_of_descends (obs : ι → M → α) {f : M → M} {F : (ι → α) → (ι → α)}
    (hF : ∀ m, view obs (f m) = F (view obs m)) (Γ : Set M) :
    view obs '' (f '' Γ) = F '' (view obs '' Γ) := by
  rw [← Set.image_comp, ← Set.image_comp]
  exact Set.image_congr (fun m _ => hF m)

/-! ## Separating examples -/

namespace Separating

/-- The two coordinates of a pair of bits, as a question language. -/
def coord : Bool → Bool × Bool → Bool := fun i p => if i then p.2 else p.1

/-- **A finer observation separates what a smaller language identifies**: `(true, false)` and
`(true, true)` agree on the first coordinate and not on both. -/
theorem finer_observation :
    Agree (fun (_ : Unit) (p : Bool × Bool) => p.1) (true, false) (true, true) ∧
      ¬ Agree coord (true, false) (true, true) :=
  ⟨fun _ => rfl, fun h => absurd (h true) (by decide)⟩

/-- The diagonal and the antidiagonal. -/
def diag : Set (Bool × Bool) := {p | p.1 = p.2}
def anti : Set (Bool × Bool) := {p | p.1 ≠ p.2}

theorem field_coord (Γ : Set (Bool × Bool)) (hΓ : Γ = diag ∨ Γ = anti) (i : Bool) :
    Field Γ (coord i) = Set.univ := by
  ext b
  simp only [Field, Set.mem_image, Set.mem_univ, iff_true]
  rcases hΓ with rfl | rfl <;> cases i <;> cases b
  all_goals first
    | exact ⟨(false, false), rfl, rfl⟩ | exact ⟨(true, true), rfl, rfl⟩
    | exact ⟨(false, true), by simp [anti], rfl⟩ | exact ⟨(true, false), by simp [anti], rfl⟩

/-- **Equal fields of each observation, different joint view**: the diagonal and the antidiagonal
give every coordinate the field `{false, true}`, yet they have disjoint images under the joint view
and opposite determined answers to "do the coordinates differ?". -/
theorem marginals_not_joint :
    (∀ i, Field diag (coord i) = Field anti (coord i)) ∧ view coord '' diag ≠ view coord '' anti ∧
      Field diag (fun p => p.1 != p.2) = {false} ∧ Field anti (fun p => p.1 != p.2) = {true} := by
  refine ⟨fun i => by rw [field_coord diag (Or.inl rfl), field_coord anti (Or.inr rfl)], ?_, ?_, ?_⟩
  · intro h
    have : view coord (false, false) ∈ view coord '' anti := h ▸ ⟨(false, false), rfl, rfl⟩
    obtain ⟨p, hp, he⟩ := this
    have h1 := congrFun he false; have h2 := congrFun he true
    simp only [view, coord] at h1 h2
    exact hp (h1.trans h2.symm)
  · ext b; simp only [Field, Set.mem_image, Set.mem_singleton_iff, diag, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩; simp [hp]
    · rintro rfl; exact ⟨(false, false), rfl, rfl⟩
  · ext b; simp only [Field, Set.mem_image, Set.mem_singleton_iff, anti, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, y⟩, hp, rfl⟩; cases x <;> cases y <;> simp_all
    · rintro rfl; exact ⟨(false, true), by simp, rfl⟩

/-- **An operation that does not descend**: with only the first coordinate observed, swapping the
coordinates maps the agreeing `(true, false)` and `(true, true)` to disagreeing situations. -/
theorem not_respects :
    ¬ Respects (fun (_ : Unit) (p : Bool × Bool) => p.1) Prod.swap := by
  intro h
  have := h (true, false) (true, true) (fun _ => rfl) ()
  exact absurd this (by decide)

end Separating

end Cascade.Agreement
