import Cascade.Assembly.JoinTree
import Form.OpenGlue

/-!
# CE-22: cuts, joins and amalgamation — the common theorem, its correct transfer, and separations

Release 1.0.1.  Everything here is a consequence of release declarations; nothing is assumed.
-/

namespace CE22
open Cascade.Assembly

variable {M X Y I : Type}

/-- The pair of readouts of a situation. -/
def pairOf {Γ : Set M} (S : PreSurgery Γ X Y I) (m : M) : X × Y := (S.ins m, S.out m)

/-- **(G1) The common theorem: amalgamation is the fibre-product property of the realized halves.**
For any pre-surgery, the family's image is the join of its projected halves over interface equality
iff the family amalgamates. -/
theorem image_eq_join_iff_amalg {Γ : Set M} (S : PreSurgery Γ X Y I) :
    pairOf S '' Γ = join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) ↔ Amalg S := by
  constructor
  · intro h m hm m' hm' he
    have : (S.ins m, S.out m') ∈ pairOf S '' Γ := by
      rw [h]; exact ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
    obtain ⟨m'', hm'', e⟩ := this
    simp only [pairOf, Prod.mk.injEq] at e
    exact ⟨m'', hm'', e.1, e.2⟩
  · intro hA
    ext ⟨x, y⟩
    constructor
    · rintro ⟨m, hm, e⟩
      simp only [pairOf, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨⟨m, hm, rfl⟩, ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', rfl⟩, he⟩
      obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he
      exact ⟨m'', hm'', by simp [pairOf, e1, e2]⟩

/-- **(G2) The correct transfer to independently specified halves.**  The image is the join of
arbitrary side families `Γ₁`, `Γ₂` over interface equality iff the realized halves lie in them and
every compatible pair from `Γ₁ × Γ₂` is realized together (`Glue`).  Amalgamation is not among the
conditions: it follows (`amalg_of_image_eq_join`), and it does not suffice (`Counter`). -/
theorem image_eq_join_iff {Γ : Set M} (S : PreSurgery Γ X Y I) (Γ₁ : Set X) (Γ₂ : Set Y) :
    pairOf S '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) ↔
      (S.ins '' Γ ⊆ Γ₁ ∧ S.out '' Γ ⊆ Γ₂) ∧
        ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, S.ι x = S.κ y → ∃ m ∈ Γ, S.ins m = x ∧ S.out m = y := by
  constructor
  · intro h
    have sub : ∀ m ∈ Γ, S.ins m ∈ Γ₁ ∧ S.out m ∈ Γ₂ := by
      intro m hm
      have : pairOf S m ∈ join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y) := h ▸ ⟨m, hm, rfl⟩
      exact ⟨this.1, this.2.1⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨m, hm, rfl⟩; exact (sub m hm).1
    · rintro _ ⟨m, hm, rfl⟩; exact (sub m hm).2
    · intro x hx y hy he
      have : (x, y) ∈ pairOf S '' Γ := by rw [h]; exact ⟨hx, hy, he⟩
      obtain ⟨m, hm, e⟩ := this
      simp only [pairOf, Prod.mk.injEq] at e
      exact ⟨m, hm, e.1, e.2⟩
  · rintro ⟨⟨h₁, h₂⟩, hg⟩
    ext ⟨x, y⟩
    constructor
    · rintro ⟨m, hm, e⟩
      simp only [pairOf, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨h₁ ⟨m, hm, rfl⟩, h₂ ⟨m, hm, rfl⟩, S.compat m hm⟩
    · rintro ⟨hx, hy, he⟩
      obtain ⟨m, hm, e1, e2⟩ := hg x hx y hy he
      exact ⟨m, hm, by simp [pairOf, e1, e2]⟩

/-- **(G3) Any join description over interface equality forces amalgamation.** -/
theorem amalg_of_image_eq_join {Γ : Set M} (S : PreSurgery Γ X Y I) {Γ₁ : Set X} {Γ₂ : Set Y}
    (h : pairOf S '' Γ = join Γ₁ Γ₂ (fun x y => S.ι x = S.κ y)) : Amalg S := by
  obtain ⟨⟨h₁, h₂⟩, hg⟩ := (image_eq_join_iff S Γ₁ Γ₂).1 h
  intro m hm m' hm' he
  obtain ⟨m'', hm'', e1, e2⟩ := hg _ (h₁ ⟨m, hm, rfl⟩) _ (h₂ ⟨m', hm', rfl⟩) he
  exact ⟨m'', hm'', e1, e2⟩

/-! ## P2 as proposed is false -/

namespace Counter

/-- One situation; inside parts `Bool`, outside parts `Unit`, a one-point interface. -/
def Γ : Set (Bool × Unit) := {(false, ())}

def S : PreSurgery Γ Bool Unit Unit := ⟨Prod.fst, Prod.snd, fun _ => (), id, fun _ _ => rfl⟩

/-- **The proposed transfer fails.**  `Amalg S` holds; `Γ₁ = univ` and `Γ₂ = univ` contain the
realized halves; their interface values agree with each other and with the realized ones
(all `{()}`); yet the image is not the join of `Γ₁` and `Γ₂` over interface equality. -/
theorem proposal_false :
    Amalg S ∧ S.ins '' Γ ⊆ Set.univ ∧ S.out '' Γ ⊆ Set.univ ∧
      S.ι '' (Set.univ : Set Bool) = S.κ '' (Set.univ : Set Unit) ∧
      S.ι '' (Set.univ : Set Bool) = S.ι '' (S.ins '' Γ) ∧
      pairOf S '' Γ ≠ join (Set.univ : Set Bool) (Set.univ : Set Unit) (fun x y => S.ι x = S.κ y) := by
  refine ⟨?_, Set.subset_univ _, Set.subset_univ _, ?_, ?_, ?_⟩
  · rintro m hm m' hm' -
    have e : m = (false, ()) := hm
    have e' : m' = (false, ()) := hm'
    subst e; subst e'
    exact ⟨(false, ()), rfl, rfl, rfl⟩
  · ext u; simp [S]
  · ext u; simp [S, Γ]
  · intro h
    have : (true, ()) ∈ pairOf S '' Γ := by rw [h]; exact ⟨trivial, trivial, rfl⟩
    obtain ⟨m, hm, e⟩ := this
    have hm' : m = (false, ()) := hm
    subst hm'
    simp [pairOf, S] at e

end Counter

/-! ## Tree families: the reversal, and why P2's hypotheses do not even apply -/

open Cascade.TreeFamily

/-- **`Tree.amalg_cut` is a corollary of `Tree.cut_image`** (the release proves them separately). -/
theorem amalg_cut_of_cut_image {α : Type} (vals : List α) (F G : Forest α) :
    Amalg (Tree.cut ⟨vals, F.append G⟩ F.len) :=
  amalg_of_image_eq_join _ (Tree.cut_image vals F G)

/-- The independently specified halves of a tree cut need not have the same interface values:
root values `{0, 1}`, one subtree in the inside group whose values are only compatible with `0`,
no subtree in the outside group.  The inside half's root values are `{0}`, the outside half's
`{0, 1}`. -/
theorem halves_differ :
    let F : Forest ℕ := .cons (fun p _ => p == 0) [5] .nil .nil
    (1, Labels.nil) ∈ {y : ℕ × Labels ℕ | (⟨[0, 1], Forest.nil⟩ : Tree ℕ).Fits y} ∧
      ∀ l, ¬ (⟨[0, 1], F⟩ : Tree ℕ).Fits (1, l) := by
  intro F
  refine ⟨by simp [Tree.Fits, Forest.Fits], ?_⟩
  intro l h
  cases l with
  | nil => exact h.2
  | cons a ka ra => simp [F, Tree.Fits, Forest.Fits] at h

/-! ## The edge cut is a root cut with the edge's compatibility moved into the inside half -/

/-- A one-child forest fits exactly when the child fits and the edge's compatibility holds. -/
theorem single_fits {α : Type} (c : α → α → Bool) (t : Tree α) (p a : α) (ka : Labels α) :
    (Forest.cons c t.vals t.kids .nil).Fits p (.cons a ka .nil) ↔ c p a = true ∧ t.Fits (a, ka) := by
  simp only [Forest.Fits, Tree.Fits]
  tauto

end CE22
