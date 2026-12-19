import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Reach

/-!
# Book I · A supplied relation inside or outside a route grammar; gated relations; relabelling and
# reindexing invariance (2March08)

STATUS: 2March08 Steward construction, proposed, **not seated**. Imports Book I `Reach`. Generic relation
lemmas only: no organization, membership, adjacency vocabulary or physical reading. They are placed in
Book I because they are statable with a vertex type, relations and families alone (Formulation routine
v0.1.3, step 3); the Book II consumer is `CascadeGen9.Books.II.AdjConn`.

## Contents

* **§1 Inside versus outside a grammar.** A relation contained in the undirected steps of a grammar `g`
  implies `Reach.Linked g` (`linked_of_le_connected`). Hence a pair that holds in a relation `A` and is
  not linked in `g` is a pair at which `A` is *not* a `g`-step (`not_connected_of_not_linked`): "holds,
  yet not reached" is only possible for a relation kept outside the grammar.
* **§2 Gated relations.** `Gated J f L` says `L` holds exactly where `J` and a further relation `f` hold.
  Under it `L ≤ J` and `J ⊓ f ≤ L` (`Gated.le`, `Gated.of_and`); without it the three are independent.
  The gate is a named premise, never derived here.
* **§3 Relabelling.** `linked_map_iff`: reach is invariant under a bijection of vertices that preserves
  the steps. This is what makes a reading "label-free" in Book II.
* **§4 Closed sets.** `not_linked_of_closed`: a set closed under undirected steps separates reach (a
  restatement of `Reach.not_linked_iff_cut` for direct use).
* **§5 Reindexing a family.** The four statuses are invariant under any bijection of the account index
  (`entailed_reindex`, `excluded_reindex`, `mixed_reindex`, `inconsistent_reindex`). The statuses therefore
  ignore any order among accounts: a before/after reading of a family is not supplied by its statuses and
  needs added structure (a Book III dependency, not constructed here).
* **§6 Pooling across accounts.** `pooled_gate_not_account`: a gate condition and its relation recorded
  in different accounts pool to a gated step that no account contains.

No axiom, `sorry` or placeholder is used.
-/

set_option autoImplicit false

namespace CascadeGen9.BookI.Layers

open Cascade.QuestionStatus CascadeGen9.BookI.OneStep CascadeGen9.BookI.Reach

universe u v w

/-! ## §1 Inside versus outside a grammar -/

section Inside

variable {α : Type u}

/-- **A relation inside the undirected steps of a grammar implies reach in that grammar.** -/
theorem linked_of_le_connected {A g : α → α → Prop} (hA : ∀ x y, A x y → Connected g x y) {x y : α}
    (h : A x y) : Linked g x y :=
  .single (hA x y h)

/-- **Holds yet not reached ⇒ not a step.** If `A x y` holds and `x, y` are not linked in `g`, the pair
is not an undirected `g`-step; so `A` is not contained in `Connected g`. -/
theorem not_connected_of_not_linked {g : α → α → Prop} {x y : α} (hn : ¬ Linked g x y) :
    ¬ Connected g x y :=
  fun h => hn (.single h)

end Inside

/-! ## §2 Gated relations -/

section Gate

variable {α : Type u}

/-- **`L` is `J` gated by `f`**: `L x y` holds exactly when `J x y` and `f x y` hold. A named premise. -/
def Gated (J f L : α → α → Prop) : Prop := ∀ x y, L x y ↔ J x y ∧ f x y

theorem Gated.le {J f L : α → α → Prop} (h : Gated J f L) {x y : α} (hl : L x y) : J x y :=
  ((h x y).mp hl).1

theorem Gated.gate {J f L : α → α → Prop} (h : Gated J f L) {x y : α} (hl : L x y) : f x y :=
  ((h x y).mp hl).2

theorem Gated.of_and {J f L : α → α → Prop} (h : Gated J f L) {x y : α} (hj : J x y) (hf : f x y) :
    L x y :=
  (h x y).mpr ⟨hj, hf⟩

/-- Under a gate, `J` without `f` at a pair is `J` without `L` there. -/
theorem Gated.not_of_not_gate {J f L : α → α → Prop} (h : Gated J f L) {x y : α} (hf : ¬ f x y) :
    ¬ L x y :=
  fun hl => hf (h.gate hl)

end Gate

/-! ## §3 Relabelling -/

section Relabel

variable {α : Type u}

/-- **Reach is invariant under a step-preserving bijection.** -/
theorem linked_map_iff {g : α → α → Prop} (e : α ≃ α) (he : ∀ x y, g (e x) (e y) ↔ g x y) {x y : α} :
    Linked g (e x) (e y) ↔ Linked g x y := by
  have fwd : ∀ (e : α ≃ α), (∀ x y, g (e x) (e y) ↔ g x y) → ∀ {x y : α},
      Linked g x y → Linked g (e x) (e y) := by
    intro e he x y h
    induction h with
    | refl => exact .refl
    | tail _ hs ih =>
      exact ih.tail (hs.elim (fun h => Or.inl ((he _ _).mpr h)) (fun h => Or.inr ((he _ _).mpr h)))
  refine ⟨fun h => ?_, fwd e he⟩
  have he' : ∀ x y, g (e.symm x) (e.symm y) ↔ g x y := fun x y => by
    rw [← he (e.symm x) (e.symm y)]; simp
  simpa using fwd e.symm he' h

end Relabel

/-! ## §4 Closed sets -/

section Closed

variable {α : Type u}

/-- A Boolean set closed under undirected steps separates reach. -/
theorem not_linked_of_closed {g : α → α → Prop} (S : α → Bool)
    (hS : ∀ x y, S x = true → Connected g x y → S y = true) {a b : α} (ha : S a = true)
    (hb : S b = false) : ¬ Linked g a b :=
  not_linked_iff_cut.mpr ⟨{x | S x = true}, fun x y hx hxy => hS x y hx hxy, ha, by simp [hb]⟩

end Closed

/-! ## §5 Reindexing a family: no order among accounts -/

section Reindex

variable {σ : Type u} {τ : Type v}

theorem entailed_reindex (e : τ ≃ σ) (F φ : σ → Prop) :
    Entailed (F ∘ e) (φ ∘ e) ↔ Entailed F φ := by
  constructor
  · rintro ⟨⟨t, ht⟩, h⟩
    exact ⟨⟨e t, ht⟩, fun s hs => by simpa using h (e.symm s) (by simpa using hs)⟩
  · rintro ⟨⟨s, hs⟩, h⟩
    exact ⟨⟨e.symm s, by simpa using hs⟩, fun t ht => h (e t) ht⟩

theorem excluded_reindex (e : τ ≃ σ) (F φ : σ → Prop) :
    Excluded (F ∘ e) (φ ∘ e) ↔ Excluded F φ := by
  constructor
  · rintro ⟨⟨t, ht⟩, h⟩
    exact ⟨⟨e t, ht⟩, fun s hs => by simpa using h (e.symm s) (by simpa using hs)⟩
  · rintro ⟨⟨s, hs⟩, h⟩
    exact ⟨⟨e.symm s, by simpa using hs⟩, fun t ht => h (e t) ht⟩

theorem inconsistent_reindex (e : τ ≃ σ) (F : σ → Prop) :
    Inconsistent (F ∘ e) ↔ Inconsistent F := by
  constructor
  · rintro h ⟨s, hs⟩; exact h ⟨e.symm s, by simpa using hs⟩
  · rintro h ⟨t, ht⟩; exact h ⟨e t, ht⟩

theorem mixed_reindex (e : τ ≃ σ) (F φ : σ → Prop) :
    MixedAnswers (F ∘ e) (φ ∘ e) ↔ MixedAnswers F φ := by
  constructor
  · rintro ⟨⟨t, ht⟩, ⟨t', ht'⟩⟩
    exact ⟨⟨e t, ht⟩, ⟨e t', ht'⟩⟩
  · rintro ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩
    exact ⟨⟨e.symm s, by simpa using hs⟩, ⟨e.symm s', by simpa using hs'⟩⟩

/-- **A family's four statuses do not depend on which account is listed first.** For a two-account
index, swapping the accounts preserves every status: the statuses ignore any order of the accounts. -/
theorem status_swap (F φ : Bool → Prop) :
    (Entailed (F ∘ not) (φ ∘ not) ↔ Entailed F φ) ∧ (Excluded (F ∘ not) (φ ∘ not) ↔ Excluded F φ) ∧
      (MixedAnswers (F ∘ not) (φ ∘ not) ↔ MixedAnswers F φ) ∧
      (Inconsistent (F ∘ not) ↔ Inconsistent F) := by
  let e : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩
  exact ⟨entailed_reindex e F φ, excluded_reindex e F φ, mixed_reindex e F φ,
    inconsistent_reindex e F⟩

end Reindex

/-! ## §6 Pooling a gate across accounts -/

section Pool

variable {σ : Type u} {α : Type v}

/-- **A pooled gate manufactures a step no account contains.** If in every account `L` is `J` gated by
`f`, an account with `J` at the pair but not `f`, and an account with `f` but not `J`, pool to "`J` holds
somewhere and `f` holds somewhere" while `L` holds in neither account. -/
theorem pooled_gate_not_account {J f L : σ → α → α → Prop} (hg : ∀ s, Gated (J s) (f s) (L s))
    {s₀ s₁ : σ} {x y : α} (hJ : J s₀ x y) (hf0 : ¬ f s₀ x y) (hf : f s₁ x y) (hJ1 : ¬ J s₁ x y) :
    (∃ s, J s x y) ∧ (∃ s, f s x y) ∧ ¬ L s₀ x y ∧ ¬ L s₁ x y :=
  ⟨⟨s₀, hJ⟩, ⟨s₁, hf⟩, (hg s₀).not_of_not_gate hf0, fun hl => hJ1 ((hg s₁).le hl)⟩

end Pool

end CascadeGen9.BookI.Layers
