import Mathlib
import Cascade.Assembly

/-!
# CE-22 bridge: mode (box-cover) representations and their two-part forms

Self-contained restatements. `B3A12.Modes` (memory card cy559xr7) and
`Research.PatternLadder` (akn89d8z), `Duty` (axp6q42f) are experimental and not importable
from a main-based workspace, so their definitions are restated here from the cards' text.
The only release declaration used is `Cascade.Assembly.Rect` (1.0.1).
-/

namespace CE22
open Set

/-! ## General form (cy559xr7 §1) -/

/-- A mode reading represents a criterion: `g ∈ Cr ↔ ∃ m, ∀ p, R m p (g p)`. -/
def Represents {P Mode : Type} {V : P → Type} (R : Mode → ∀ p, V p → Prop)
    (Cr : Set (∀ p, V p)) : Prop :=
  ∀ g, g ∈ Cr ↔ ∃ m, ∀ p, R m p (g p)

/-- The box of a mode. -/
def box {P Mode : Type} {V : P → Type} (R : Mode → ∀ p, V p → Prop) (m : Mode) :
    Set (∀ p, V p) :=
  Set.pi univ (fun p => {v | R m p v})

theorem represents_iff_boxes {P Mode : Type} {V : P → Type}
    (R : Mode → ∀ p, V p → Prop) (Cr : Set (∀ p, V p)) :
    Represents R Cr ↔ Cr = ⋃ m, box R m := by
  constructor
  · intro h; ext g; simp [box, h g]
  · intro h g; rw [h]; simp [box]

/-! ## Two-part form (akn89d8z, axp6q42f §2, n3tdcmj8, tdz2bzw3 §2) -/

/-- Two-part mode reading on pairs: one test per side, the mode shared. -/
def RepresentsPair {A B Mode : Type} (Ra : Mode → A → Prop) (Rb : Mode → B → Prop)
    (Cr : Set (A × B)) : Prop :=
  ∀ x y, (x, y) ∈ Cr ↔ ∃ m, Ra m x ∧ Rb m y

/-- Two-part case of the general definition, read through `Bool`-indexing is routine;
here the pair form is related to the general one through the equivalence
`(A × B) ≃ ∀ b : Bool, Bool.rec A B b` would add only bookkeeping, so we state the pair
form directly and prove the pair analogue of each result. -/
theorem representsPair_iff_rectUnion {A B ι : Type} (Ra : ι → A → Prop) (Rb : ι → B → Prop)
    (Cr : Set (A × B)) :
    RepresentsPair Ra Rb Cr ↔ Cr = ⋃ i, {x | Ra i x} ×ˢ {y | Rb i y} := by
  constructor
  · intro h; ext ⟨x, y⟩; simp [h x y]
  · intro h x y; rw [h]; simp

/-- akn89d8z's "realized by k constituents" (constituent i carries A i ⊆ A, B i ⊆ B, realized
pairs are the union of the rectangles) is a `Fin k`-moded representation, and conversely. -/
theorem realized_iff_represents {A B : Type} (Cr : Set (A × B)) (k : ℕ) :
    (∃ (a : Fin k → Set A) (b : Fin k → Set B), Cr = ⋃ i, a i ×ˢ b i) ↔
    (∃ (Ra : Fin k → A → Prop) (Rb : Fin k → B → Prop), RepresentsPair Ra Rb Cr) := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨fun i x => x ∈ a i, fun i y => y ∈ b i, ?_⟩
    rw [representsPair_iff_rectUnion]; exact h
  · rintro ⟨Ra, Rb, h⟩
    exact ⟨fun i => {x | Ra i x}, fun i => {y | Rb i y}, (representsPair_iff_rectUnion _ _ _).1 h⟩

/-- Each rectangle of a representation lies inside the criterion (the "contained in R" clause
of akn89d8z's `realizable_iff_rectCover` is automatic for an exact union). -/
theorem rect_subset {A B ι : Type} {Ra : ι → A → Prop} {Rb : ι → B → Prop} {Cr : Set (A × B)}
    (h : RepresentsPair Ra Rb Cr) (i : ι) : {x | Ra i x} ×ˢ {y | Rb i y} ⊆ Cr := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩; exact (h x y).2 ⟨i, hx, hy⟩

/-- Points as modes (cy559xr7 `represents_points`; exclusive witnesses of n3tdcmj8). -/
theorem representsPair_points {A B : Type} (Cr : Set (A × B)) :
    RepresentsPair (Mode := Cr) (fun m x => x = m.1.1) (fun m y => y = m.1.2) Cr := by
  intro x y
  constructor
  · intro h; exact ⟨⟨(x, y), h⟩, rfl, rfl⟩
  · rintro ⟨⟨⟨x', y'⟩, hm⟩, rfl, rfl⟩; exact hm

/-- One mode suffices exactly for a rectangle in the release's sense
(cy559xr7 `represents_unit_iff`+`box_iff_closed` for two parts;
axp6q42f `product_separable_iff_mixing`; via `Cascade.Assembly.rect_iff_product`
also `product_separable_iff_rect` and tdz2bzw3 `twoTrial_imp_oneTrial_iff_rectangle`). -/
theorem unit_iff_rect {A B : Type} (Cr : Set (A × B)) :
    (∃ (Ra : Unit → A → Prop) (Rb : Unit → B → Prop), RepresentsPair Ra Rb Cr) ↔
    Cascade.Assembly.Rect Cr := by
  constructor
  · rintro ⟨Ra, Rb, h⟩ p hp p' hp'
    obtain ⟨⟨⟩, ha, -⟩ := (h p.1 p.2).1 hp
    obtain ⟨⟨⟩, -, hb⟩ := (h p'.1 p'.2).1 hp'
    exact (h p.1 p'.2).2 ⟨(), ha, hb⟩
  · intro hR
    refine ⟨fun _ x => ∃ y, (x, y) ∈ Cr, fun _ y => ∃ x, (x, y) ∈ Cr, ?_⟩
    intro x y
    constructor
    · intro h; exact ⟨(), ⟨y, h⟩, ⟨x, h⟩⟩
    · rintro ⟨-, ⟨y', hy'⟩, ⟨x', hx'⟩⟩
      exact hR (x, y') hy' (x', y) hx'

/-- The same, as the release's product form. -/
theorem unit_iff_product {A B : Type} (Cr : Set (A × B)) :
    (∃ (Ra : Unit → A → Prop) (Rb : Unit → B → Prop), RepresentsPair Ra Rb Cr) ↔
    Cr = (Prod.fst '' Cr) ×ˢ (Prod.snd '' Cr) :=
  (unit_iff_rect Cr).trans (Cascade.Assembly.rect_iff_product Cr)

/-! ## Equality (cy559xr7 §3) -/

def diag (X : Type) : Set (X × X) := {p | p.1 = p.2}

/-- Any representation of the diagonal yields an injection `X → Mode`
(cy559xr7 `matched_modes_injective`, pair form). -/
theorem diag_injective {X Mode : Type} {Ra Rb : Mode → X → Prop}
    (h : RepresentsPair Ra Rb (diag X)) : ∃ f : X → Mode, Function.Injective f := by
  have hx : ∀ x, ∃ m, Ra m x ∧ Rb m x := fun x => (h x x).1 rfl
  choose f hf using hx
  refine ⟨f, fun x y hxy => ?_⟩
  have : (x, y) ∈ diag X := (h x y).2 ⟨f x, (hf x).1, hxy ▸ (hf y).2⟩
  exact this

/-- Every rectangle inside the diagonal has at most one point: this is why the
diagonal's rectangle cover is the exclusive (singleton) case of n3tdcmj8 / akn89d8z
`exclusive_realizable_iff`, and the least mode number is `|X|`. -/
theorem diag_rect_subsingleton {X : Type} (a b : Set X) (h : a ×ˢ b ⊆ diag X) :
    ∀ x ∈ a, ∀ y ∈ b, ∀ x' ∈ a, ∀ y' ∈ b, x = y' ∧ x' = y := by
  intro x hx y hy x' hx' y' hy'
  exact ⟨h (Set.mk_mem_prod hx hy'), h (Set.mk_mem_prod hx' hy)⟩

theorem diag_upper (X : Type) :
    RepresentsPair (Mode := X) (fun m x => x = m) (fun m y => y = m) (diag X) := by
  intro x y
  constructor
  · intro h; exact ⟨x, rfl, h.symm⟩
  · rintro ⟨m, rfl, rfl⟩; rfl

/-! ## Threshold / minimal routes (cy559xr7 §4 vs jpm9hqx8): the box lemma that
    distinguishes them. A box contained in an upward-closed criterion on `Set F`
    (coordinates `f ∈ W`) that contains a minimal accepted set `S` accepts only supersets
    of `S`; so it cannot contain two distinct minimal accepted sets. jpm9hqx8 proves this
    only for principal boxes `{W | s ⊆ W}`. -/

/-- A box on `F → Prop` (membership of each coordinate), given by per-coordinate allowed sets. -/
theorem box_minimal_forces {F : Type} (C : Set (F → Prop))
    (allow : F → Set Prop) (hbox : Set.pi univ allow ⊆ C)
    (S : F → Prop) (hS : S ∈ Set.pi univ allow)
    (hmin : ∀ W ∈ C, (∀ f, W f → S f) → W = S) :
    ∀ W ∈ Set.pi univ allow, ∀ f, S f → W f := by
  classical
  intro W hW f hf
  by_contra hWf
  -- the meet `M f' := S f' ∧ W f'` lies in the box (each coordinate takes S's or W's value)
  have hM : (fun f' => S f' ∧ W f') ∈ Set.pi univ allow := by
    intro f' _
    show (S f' ∧ W f') ∈ allow f'
    by_cases hs : S f'
    · by_cases hw : W f'
      · have : (S f' ∧ W f') = W f' := propext ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩
        rw [this]; exact hW f' trivial
      · have : (S f' ∧ W f') = W f' := propext ⟨fun h => h.2, fun h => absurd h hw⟩
        rw [this]; exact hW f' trivial
    · have : (S f' ∧ W f') = S f' := propext ⟨fun h => h.1, fun h => absurd h hs⟩
      rw [this]; exact hS f' trivial
  have hEq := hmin _ (hbox hM) (fun f' h => h.1)
  have : (S f ∧ W f) = S f := congrFun hEq f
  exact hWf (this ▸ hf).2

end CE22
