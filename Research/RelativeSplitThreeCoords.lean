import Mathlib

/-!
# Relative AND / OR splits of a partial criterion on a threefold product

A *partial criterion* on `X1 × X2 × X3` is an admitted set `Γ` and a verdict
`Q : X1 × X2 × X3 → Bool`, meaningful only on `Γ`.

* `AndSplit1/2/3`, `OrSplit1/2/3`: relative AND / OR splits along `{i} | rest`.
* `AndSplitFine`, `OrSplitFine`: splits along the three-block partition
  `{1}|{2}|{3}`; these coarsen to each two-block split (`AndSplitFine.coarsen`).
* `Flip1/2/3`: two admitted points differing only in coordinate `i`, with
  different verdicts.

Results (B035, formalizer-1):
1. `structure_and1_or2`, `splits_of_structure12`, `and1_or2_iff_structure`.
2. `three_values_of_and1_or1`, `bool_not_flip1_and_flip23`.
3. `Ternary.*` : the separating example on `Fin 3 × Bool × Bool`.
4. `Bool3.classification` : the Boolean three-bit classification.
-/

namespace RelativeSplit

/-! ## Pure Boolean facts (all by `decide`) -/

theorem bool_mixed : ∀ l g1 g2 p q1 q2 : Bool, (l && g1) ≠ (l && g2) →
    (l && g1) = (p || q1) → (l && g2) = (p || q2) → l = true ∧ p = false := by decide

theorem bool_flip : ∀ l1 l2 p1 p2 g q : Bool, (l1 && g) ≠ (l2 && g) →
    (l1 && g) = (p1 || q) → (l2 && g) = (p2 || q) →
    (l1 = true ∧ p1 = true ∧ l2 = false ∧ p2 = false) ∨
    (l2 = true ∧ p2 = true ∧ l1 = false ∧ p1 = false) := by decide

theorem bool_pol (f : Bool → Bool) (a b : Bool) (h : f a ≠ f b) :
    ∃ p, ∀ t, f t = xor p t := by
  refine ⟨f false, fun t => ?_⟩
  cases t
  · simp
  · cases a <;> cases b <;> cases h1 : f true <;> cases h0 : f false <;> simp_all

theorem bool_no_three (L P : Bool → Bool) (u v w : Bool) (h1 : L u = true) (h2 : P u = false)
    (h3 : L v = true) (h4 : P v = true) (h5 : L w = false) (h6 : P w = false) : False := by
  cases u <;> cases v <;> cases w <;> simp_all

section General

variable {X1 X2 X3 : Type*}

/-! ## Definitions -/

/-- Relative AND split along `{1} | {2,3}`. -/
def AndSplit1 (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (L : X1 → Bool) (g : X2 → X3 → Bool), ∀ x ∈ Γ, Q x = (L x.1 && g x.2.1 x.2.2)

/-- Relative AND split along `{2} | {1,3}`. -/
def AndSplit2 (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (L : X2 → Bool) (g : X1 → X3 → Bool), ∀ x ∈ Γ, Q x = (L x.2.1 && g x.1 x.2.2)

/-- Relative AND split along `{3} | {1,2}`. -/
def AndSplit3 (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (L : X3 → Bool) (g : X1 → X2 → Bool), ∀ x ∈ Γ, Q x = (L x.2.2 && g x.1 x.2.1)

/-- Relative OR split along `{1} | {2,3}`. -/
def OrSplit1 (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (P : X1 → Bool) (q : X2 → X3 → Bool), ∀ x ∈ Γ, Q x = (P x.1 || q x.2.1 x.2.2)

/-- Relative OR split along `{2} | {1,3}`. -/
def OrSplit2 (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (P : X2 → Bool) (q : X1 → X3 → Bool), ∀ x ∈ Γ, Q x = (P x.2.1 || q x.1 x.2.2)

/-- Relative OR split along `{3} | {1,2}`. -/
def OrSplit3 (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (P : X3 → Bool) (q : X1 → X2 → Bool), ∀ x ∈ Γ, Q x = (P x.2.2 || q x.1 x.2.1)

/-- Relative AND split along the three-block partition `{1}|{2}|{3}`. -/
def AndSplitFine (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (a : X1 → Bool) (b : X2 → Bool) (c : X3 → Bool), ∀ x ∈ Γ, Q x = (a x.1 && b x.2.1 && c x.2.2)

/-- Relative OR split along the three-block partition `{1}|{2}|{3}`. -/
def OrSplitFine (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (a : X1 → Bool) (b : X2 → Bool) (c : X3 → Bool), ∀ x ∈ Γ, Q x = (a x.1 || b x.2.1 || c x.2.2)

/-- Flip witness for coordinate 1. -/
def Flip1 (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (a a' : X1) (b : X2) (c : X3), (a, b, c) ∈ Γ ∧ (a', b, c) ∈ Γ ∧ Q (a, b, c) ≠ Q (a', b, c)

/-- Flip witness for coordinate 2. -/
def Flip2 (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (a : X1) (b b' : X2) (c : X3), (a, b, c) ∈ Γ ∧ (a, b', c) ∈ Γ ∧ Q (a, b, c) ≠ Q (a, b', c)

/-- Flip witness for coordinate 3. -/
def Flip3 (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool) : Prop :=
  ∃ (a : X1) (b : X2) (c c' : X3), (a, b, c) ∈ Γ ∧ (a, b, c') ∈ Γ ∧ Q (a, b, c) ≠ Q (a, b, c')

variable {Γ : Set (X1 × X2 × X3)} {Q : X1 × X2 × X3 → Bool}

/-- The only proper partition of three coordinates other than the three `{i}|rest`
ones is `{1}|{2}|{3}`, and a split along it coarsens to all three. -/
theorem AndSplitFine.coarsen (h : AndSplitFine Γ Q) :
    AndSplit1 Γ Q ∧ AndSplit2 Γ Q ∧ AndSplit3 Γ Q := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨⟨a, fun y z => b y && c z, fun x hx => ?_⟩, ⟨b, fun y z => a y && c z, fun x hx => ?_⟩,
    ⟨c, fun y z => a y && b z, fun x hx => ?_⟩⟩ <;>
  · rw [h x hx]; dsimp only; cases a x.1 <;> cases b x.2.1 <;> cases c x.2.2 <;> rfl

theorem OrSplitFine.coarsen (h : OrSplitFine Γ Q) :
    OrSplit1 Γ Q ∧ OrSplit2 Γ Q ∧ OrSplit3 Γ Q := by
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨⟨a, fun y z => b y || c z, fun x hx => ?_⟩, ⟨b, fun y z => a y || c z, fun x hx => ?_⟩,
    ⟨c, fun y z => a y || b z, fun x hx => ?_⟩⟩ <;>
  · rw [h x hx]; dsimp only; cases a x.1 <;> cases b x.2.1 <;> cases c x.2.2 <;> rfl

/-! ## 1. Structure lemma: AND along `{1}`, OR along `{2}` -/

/-- The structure conditions on `Γ` for singleton predicates `L` (coordinate 1),
`H` (coordinate 2) and residual functions `g`, `q`. -/
def Structure12 (Γ : Set (X1 × X2 × X3)) (Q : X1 × X2 × X3 → Bool)
    (L : X1 → Bool) (H : X2 → Bool) (g : X2 → X3 → Bool) (q : X1 → X3 → Bool) : Prop :=
  ∀ x ∈ Γ, (H x.2.1 = true → L x.1 = true) ∧ (H x.2.1 = true → Q x = true) ∧
    (L x.1 = false → Q x = false) ∧
    (L x.1 = true → H x.2.1 = false → Q x = g x.2.1 x.2.2 ∧ Q x = q x.1 x.2.2)

theorem structure_and1_or2 {L : X1 → Bool} {g : X2 → X3 → Bool} {H : X2 → Bool}
    {q : X1 → X3 → Bool}
    (hA : ∀ x ∈ Γ, Q x = (L x.1 && g x.2.1 x.2.2))
    (hO : ∀ x ∈ Γ, Q x = (H x.2.1 || q x.1 x.2.2)) :
    Structure12 Γ Q L H g q := by
  intro x hx
  have a := hA x hx
  have o := hO x hx
  revert a o
  generalize Q x = r
  generalize L x.1 = l
  generalize H x.2.1 = h
  generalize g x.2.1 x.2.2 = gg
  generalize q x.1 x.2.2 = qq
  revert r l h gg qq
  decide

/-- Converse: the structure conditions give both splits, with the same singleton
predicates `L`, `H` and modified residuals `H || g`, `L && q`. -/
theorem splits_of_structure12 {L : X1 → Bool} {H : X2 → Bool} {g : X2 → X3 → Bool}
    {q : X1 → X3 → Bool} (hS : Structure12 Γ Q L H g q) :
    (∀ x ∈ Γ, Q x = (L x.1 && (H x.2.1 || g x.2.1 x.2.2))) ∧
    (∀ x ∈ Γ, Q x = (H x.2.1 || (L x.1 && q x.1 x.2.2))) := by
  constructor <;>
  · intro x hx
    have s := hS x hx
    revert s
    generalize Q x = r
    generalize L x.1 = l
    generalize H x.2.1 = h
    generalize g x.2.1 x.2.2 = gg
    generalize q x.1 x.2.2 = qq
    revert r l h gg qq
    decide

theorem and1_or2_iff_structure :
    (AndSplit1 Γ Q ∧ OrSplit2 Γ Q) ↔ ∃ L H g q, Structure12 Γ Q L H g q := by
  constructor
  · rintro ⟨⟨L, g, hA⟩, ⟨H, q, hO⟩⟩
    exact ⟨L, H, g, q, structure_and1_or2 hA hO⟩
  · rintro ⟨L, H, g, q, hS⟩
    obtain ⟨h1, h2⟩ := splits_of_structure12 hS
    exact ⟨⟨L, fun y z => H y || g y z, h1⟩, ⟨H, fun y z => L y && q y z, h2⟩⟩

/-! ## 2. Same-singleton exclusion -/

theorem mixed_of_flip2 {L P : X1 → Bool} {g q : X2 → X3 → Bool}
    (hA : ∀ x ∈ Γ, Q x = (L x.1 && g x.2.1 x.2.2))
    (hO : ∀ x ∈ Γ, Q x = (P x.1 || q x.2.1 x.2.2)) (h : Flip2 Γ Q) :
    ∃ u, L u = true ∧ P u = false := by
  obtain ⟨a, b, b', c, h1, h2, hne⟩ := h
  refine ⟨a, bool_mixed _ (g b c) (g b' c) _ (q b c) (q b' c) ?_
    ((hA _ h1).symm.trans (hO _ h1)) ((hA _ h2).symm.trans (hO _ h2))⟩
  rw [hA _ h1, hA _ h2] at hne; exact hne

theorem mixed_of_flip3 {L P : X1 → Bool} {g q : X2 → X3 → Bool}
    (hA : ∀ x ∈ Γ, Q x = (L x.1 && g x.2.1 x.2.2))
    (hO : ∀ x ∈ Γ, Q x = (P x.1 || q x.2.1 x.2.2)) (h : Flip3 Γ Q) :
    ∃ u, L u = true ∧ P u = false := by
  obtain ⟨a, b, c, c', h1, h2, hne⟩ := h
  refine ⟨a, bool_mixed _ (g b c) (g b c') _ (q b c) (q b c') ?_
    ((hA _ h1).symm.trans (hO _ h1)) ((hA _ h2).symm.trans (hO _ h2))⟩
  rw [hA _ h1, hA _ h2] at hne; exact hne

theorem split_of_flip1 {L P : X1 → Bool} {g q : X2 → X3 → Bool}
    (hA : ∀ x ∈ Γ, Q x = (L x.1 && g x.2.1 x.2.2))
    (hO : ∀ x ∈ Γ, Q x = (P x.1 || q x.2.1 x.2.2)) (h : Flip1 Γ Q) :
    ∃ v w, L v = true ∧ P v = true ∧ L w = false ∧ P w = false := by
  obtain ⟨a, a', b, c, h1, h2, hne⟩ := h
  rw [hA _ h1, hA _ h2] at hne
  rcases bool_flip (L a) (L a') (P a) (P a') (g b c) (q b c) hne
    ((hA _ h1).symm.trans (hO _ h1)) ((hA _ h2).symm.trans (hO _ h2)) with
    ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · exact ⟨a, a', e1, e2, e3, e4⟩
  · exact ⟨a', a, e1, e2, e3, e4⟩

/-- General form of target 2: AND and OR splits along the same partition `{1}|{2,3}`
together with flips in coordinate 1 and in coordinate 2 or 3 force three distinct
values of `X1`. -/
theorem three_values_of_and1_or1 (hA : AndSplit1 Γ Q) (hO : OrSplit1 Γ Q) (h1 : Flip1 Γ Q)
    (h23 : Flip2 Γ Q ∨ Flip3 Γ Q) : ∃ u v w : X1, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  obtain ⟨L, g, hA⟩ := hA
  obtain ⟨P, q, hO⟩ := hO
  obtain ⟨u, hu1, hu2⟩ : ∃ u, L u = true ∧ P u = false :=
    h23.elim (mixed_of_flip2 hA hO) (mixed_of_flip3 hA hO)
  obtain ⟨v, w, hv1, hv2, hw1, hw2⟩ := split_of_flip1 hA hO h1
  refine ⟨u, v, w, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp_all

/-- Target 2: with `X1 = Bool`, AND and OR splits along the same partition
`{1}|{2,3}` exclude having flip witnesses for coordinate 1 and for coordinate 2 or 3. -/
theorem bool_not_flip1_and_flip23 {Γ : Set (Bool × X2 × X3)} {Q : Bool × X2 × X3 → Bool}
    (hA : AndSplit1 Γ Q) (hO : OrSplit1 Γ Q) : ¬ (Flip1 Γ Q ∧ (Flip2 Γ Q ∨ Flip3 Γ Q)) := by
  rintro ⟨h1, h23⟩
  obtain ⟨u, v, w, huv, huw, hvw⟩ := three_values_of_and1_or1 hA hO h1 h23
  cases u <;> cases v <;> cases w <;> simp_all

end General

/-! ## 3. The ternary separating example -/

namespace Ternary

def L3 : Fin 3 → Bool := ![true, true, false]
def P3 : Fin 3 → Bool := ![false, true, false]
def g3 (x y : Bool) : Bool := xor x y
def q3 (x y : Bool) : Bool := !x && y

def Γ3 : Set (Fin 3 × Bool × Bool) :=
  {x | (L3 x.1 && g3 x.2.1 x.2.2) = (P3 x.1 || q3 x.2.1 x.2.2)}

def Q3 (x : Fin 3 × Bool × Bool) : Bool := L3 x.1 && g3 x.2.1 x.2.2

theorem and1 : AndSplit1 Γ3 Q3 := ⟨L3, g3, fun _ _ => rfl⟩

theorem or1 : OrSplit1 Γ3 Q3 := ⟨P3, q3, fun _ hx => hx⟩

theorem flip1 : Flip1 Γ3 Q3 :=
  ⟨1, 2, true, false, by unfold Γ3; decide, by unfold Γ3; decide, by decide⟩

theorem flip2 : Flip2 Γ3 Q3 :=
  ⟨0, false, true, true, by unfold Γ3; decide, by unfold Γ3; decide, by decide⟩

theorem flip3 : Flip3 Γ3 Q3 :=
  ⟨0, false, false, true, by unfold Γ3; decide, by unfold Γ3; decide, by decide⟩

/-- All three flip witnesses coexist with AND and OR splits along `{1}|{2,3}` when
`X1` has three values: the Bool hypothesis of `bool_not_flip1_and_flip23` is needed. -/
theorem separating : AndSplit1 Γ3 Q3 ∧ OrSplit1 Γ3 Q3 ∧ Flip1 Γ3 Q3 ∧ Flip2 Γ3 Q3 ∧ Flip3 Γ3 Q3 :=
  ⟨and1, or1, flip1, flip2, flip3⟩

end Ternary

/-! ## 4. The Boolean three-bit classification -/

namespace Bool3

abbrev B3 := Bool × Bool × Bool

/-- Coordinate `i` of a point. -/
def crd (i : Fin 3) (x : B3) : Bool :=
  match i with
  | ⟨0, _⟩ => x.1
  | ⟨1, _⟩ => x.2.1
  | _ => x.2.2

/-- Replace coordinate `i` of `x` by `b`. -/
def setc (i : Fin 3) (x : B3) (b : Bool) : B3 :=
  match i with
  | ⟨0, _⟩ => (b, x.2.1, x.2.2)
  | ⟨1, _⟩ => (x.1, b, x.2.2)
  | _ => (x.1, x.2.1, b)

theorem crd_setc_self : ∀ (i : Fin 3) (x : B3) (b : Bool), crd i (setc i x b) = b := by decide

theorem crd_setc_ne : ∀ (i m : Fin 3) (x : B3) (b : Bool), m ≠ i →
    crd m (setc i x b) = crd m x := by decide

theorem setc_crd_self : ∀ (i : Fin 3) (x : B3), setc i x (crd i x) = x := by decide

theorem fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

@[simp] theorem crd_zero (x : B3) : crd 0 x = x.1 := rfl
@[simp] theorem crd_one (x : B3) : crd 1 x = x.2.1 := rfl
@[simp] theorem crd_two (x : B3) : crd 2 x = x.2.2 := rfl
@[simp] theorem setc_zero (x : B3) (b : Bool) : setc 0 x b = (b, x.2.1, x.2.2) := rfl
@[simp] theorem setc_one (x : B3) (b : Bool) : setc 1 x b = (x.1, b, x.2.2) := rfl
@[simp] theorem setc_two (x : B3) (b : Bool) : setc 2 x b = (x.1, x.2.1, b) := rfl

theorem setc_eq_of_crd (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y : B3)
    (h1 : crd a x = crd a y) (h2 : crd b x = crd b y) : setc c y (crd c x) = x := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
    rcases fin3_cases c with rfl | rfl | rfl <;> simp_all

theorem fin3_cover : ∀ i j k m : Fin 3, i ≠ j → i ≠ k → j ≠ k → m = i ∨ m = j ∨ m = k := by
  decide

theorem fin3_third : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j := by decide

theorem fin3_other : ∀ i : Fin 3, ∃ m, m ≠ i := by decide

theorem xor_cancel : ∀ p a b : Bool, xor p a = xor p b → a = b := by decide

/-- Index-generic relative AND split along `{i} | rest`. -/
def AndAt (Γ : Set B3) (Q : B3 → Bool) (i : Fin 3) : Prop :=
  ∃ (L : Bool → Bool) (g : B3 → Bool), (∀ x b, g (setc i x b) = g x) ∧
    ∀ x ∈ Γ, Q x = (L (crd i x) && g x)

/-- Index-generic relative OR split along `{i} | rest`. -/
def OrAt (Γ : Set B3) (Q : B3 → Bool) (i : Fin 3) : Prop :=
  ∃ (P : Bool → Bool) (q : B3 → Bool), (∀ x b, q (setc i x b) = q x) ∧
    ∀ x ∈ Γ, Q x = (P (crd i x) || q x)

/-- Index-generic flip witness. -/
def FlipAt (Γ : Set B3) (Q : B3 → Bool) (i : Fin 3) : Prop :=
  ∃ x ∈ Γ, ∃ b, setc i x b ∈ Γ ∧ Q (setc i x b) ≠ Q x

variable {Γ : Set B3} {Q : B3 → Bool}

/-! ### Bridges to the product-form definitions -/

theorem andAt0_iff : AndAt Γ Q 0 ↔ AndSplit1 Γ Q := by
  constructor
  · rintro ⟨L, g, hg, h⟩
    refine ⟨L, fun y z => g (false, y, z), fun x hx => ?_⟩
    have := hg x false
    rw [h x hx]
    show (L x.1 && g x) = (L x.1 && g (false, x.2.1, x.2.2))
    rw [← this]; rfl
  · rintro ⟨L, g, h⟩
    exact ⟨L, fun x => g x.2.1 x.2.2, fun x b => rfl, h⟩

theorem andAt1_iff : AndAt Γ Q 1 ↔ AndSplit2 Γ Q := by
  constructor
  · rintro ⟨L, g, hg, h⟩
    refine ⟨L, fun y z => g (y, false, z), fun x hx => ?_⟩
    have := hg x false
    rw [h x hx]
    show (L x.2.1 && g x) = (L x.2.1 && g (x.1, false, x.2.2))
    rw [← this]; rfl
  · rintro ⟨L, g, h⟩
    exact ⟨L, fun x => g x.1 x.2.2, fun x b => rfl, h⟩

theorem andAt2_iff : AndAt Γ Q 2 ↔ AndSplit3 Γ Q := by
  constructor
  · rintro ⟨L, g, hg, h⟩
    refine ⟨L, fun y z => g (y, z, false), fun x hx => ?_⟩
    have := hg x false
    rw [h x hx]
    show (L x.2.2 && g x) = (L x.2.2 && g (x.1, x.2.1, false))
    rw [← this]; rfl
  · rintro ⟨L, g, h⟩
    exact ⟨L, fun x => g x.1 x.2.1, fun x b => rfl, h⟩

theorem orAt0_iff : OrAt Γ Q 0 ↔ OrSplit1 Γ Q := by
  constructor
  · rintro ⟨L, g, hg, h⟩
    refine ⟨L, fun y z => g (false, y, z), fun x hx => ?_⟩
    have := hg x false
    rw [h x hx]
    show (L x.1 || g x) = (L x.1 || g (false, x.2.1, x.2.2))
    rw [← this]; rfl
  · rintro ⟨L, g, h⟩
    exact ⟨L, fun x => g x.2.1 x.2.2, fun x b => rfl, h⟩

theorem orAt1_iff : OrAt Γ Q 1 ↔ OrSplit2 Γ Q := by
  constructor
  · rintro ⟨L, g, hg, h⟩
    refine ⟨L, fun y z => g (y, false, z), fun x hx => ?_⟩
    have := hg x false
    rw [h x hx]
    show (L x.2.1 || g x) = (L x.2.1 || g (x.1, false, x.2.2))
    rw [← this]; rfl
  · rintro ⟨L, g, h⟩
    exact ⟨L, fun x => g x.1 x.2.2, fun x b => rfl, h⟩

theorem orAt2_iff : OrAt Γ Q 2 ↔ OrSplit3 Γ Q := by
  constructor
  · rintro ⟨L, g, hg, h⟩
    refine ⟨L, fun y z => g (y, z, false), fun x hx => ?_⟩
    have := hg x false
    rw [h x hx]
    show (L x.2.2 || g x) = (L x.2.2 || g (x.1, x.2.1, false))
    rw [← this]; rfl
  · rintro ⟨L, g, h⟩
    exact ⟨L, fun x => g x.1 x.2.1, fun x b => rfl, h⟩

theorem flipAt0_iff : FlipAt Γ Q 0 ↔ Flip1 Γ Q := by
  constructor
  · rintro ⟨x, hx, b, hb, hne⟩
    exact ⟨x.1, b, x.2.1, x.2.2, hx, hb, fun h => hne h.symm⟩
  · rintro ⟨a, a', b, c, h1, h2, hne⟩
    exact ⟨(a, b, c), h1, a', h2, fun h => hne h.symm⟩

theorem flipAt1_iff : FlipAt Γ Q 1 ↔ Flip2 Γ Q := by
  constructor
  · rintro ⟨x, hx, b, hb, hne⟩
    exact ⟨x.1, x.2.1, b, x.2.2, hx, hb, fun h => hne h.symm⟩
  · rintro ⟨a, b, b', c, h1, h2, hne⟩
    exact ⟨(a, b, c), h1, b', h2, fun h => hne h.symm⟩

theorem flipAt2_iff : FlipAt Γ Q 2 ↔ Flip3 Γ Q := by
  constructor
  · rintro ⟨x, hx, b, hb, hne⟩
    exact ⟨x.1, x.2.1, x.2.2, b, hx, hb, fun h => hne h.symm⟩
  · rintro ⟨a, b, c, c', h1, h2, hne⟩
    exact ⟨(a, b, c), h1, c', h2, fun h => hne h.symm⟩

theorem and_iff_exists :
    (AndSplit1 Γ Q ∨ AndSplit2 Γ Q ∨ AndSplit3 Γ Q) ↔ ∃ i, AndAt Γ Q i := by
  constructor
  · rintro (h | h | h)
    · exact ⟨0, andAt0_iff.2 h⟩
    · exact ⟨1, andAt1_iff.2 h⟩
    · exact ⟨2, andAt2_iff.2 h⟩
  · rintro ⟨i, h⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl (andAt0_iff.1 h)
    · exact Or.inr (Or.inl (andAt1_iff.1 h))
    · exact Or.inr (Or.inr (andAt2_iff.1 h))

theorem or_iff_exists :
    (OrSplit1 Γ Q ∨ OrSplit2 Γ Q ∨ OrSplit3 Γ Q) ↔ ∃ i, OrAt Γ Q i := by
  constructor
  · rintro (h | h | h)
    · exact ⟨0, orAt0_iff.2 h⟩
    · exact ⟨1, orAt1_iff.2 h⟩
    · exact ⟨2, orAt2_iff.2 h⟩
  · rintro ⟨i, h⟩
    rcases fin3_cases i with rfl | rfl | rfl
    · exact Or.inl (orAt0_iff.1 h)
    · exact Or.inr (Or.inl (orAt1_iff.1 h))
    · exact Or.inr (Or.inr (orAt2_iff.1 h))

theorem flips_iff_forall : (Flip1 Γ Q ∧ Flip2 Γ Q ∧ Flip3 Γ Q) ↔ ∀ m, FlipAt Γ Q m := by
  constructor
  · rintro ⟨h1, h2, h3⟩ m
    rcases fin3_cases m with rfl | rfl | rfl
    · exact flipAt0_iff.2 h1
    · exact flipAt1_iff.2 h2
    · exact flipAt2_iff.2 h3
  · intro h
    exact ⟨flipAt0_iff.1 (h 0), flipAt1_iff.1 (h 1), flipAt2_iff.1 (h 2)⟩

/-! ### Exclusion of a common singleton (index-generic form of target 2) -/

theorem excl_at {i m : Fin 3} (hA : AndAt Γ Q i) (hO : OrAt Γ Q i) (fi : FlipAt Γ Q i)
    (fm : FlipAt Γ Q m) (hm : m ≠ i) : False := by
  obtain ⟨L, g, hgi, hA⟩ := hA
  obtain ⟨P, q, hqi, hO⟩ := hO
  obtain ⟨u, hu1, hu2⟩ : ∃ u, L u = true ∧ P u = false := by
    obtain ⟨x, hx, b, hb, hne⟩ := fm
    have hi : crd i (setc m x b) = crd i x := crd_setc_ne m i x b (Ne.symm hm)
    have e1 := hA _ hx
    have e2 := hA _ hb
    have o1 := hO _ hx
    have o2 := hO _ hb
    rw [hi] at e2 o2
    exact ⟨_, bool_mixed _ _ _ _ _ _ (by rw [← e1, ← e2]; exact fun h => hne h.symm)
      (e1.symm.trans o1) (e2.symm.trans o2)⟩
  obtain ⟨x, hx, b, hb, hne⟩ := fi
  have e1 := hA _ hx
  have e2 := hA _ hb
  have o1 := hO _ hx
  have o2 := hO _ hb
  rw [crd_setc_self, hgi] at e2
  rw [crd_setc_self, hqi] at o2
  rcases bool_flip _ _ _ _ _ _ (by rw [← e1, ← e2]; exact fun h => hne h.symm)
      (e1.symm.trans o1) (e2.symm.trans o2) with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact bool_no_three L P u _ _ hu1 hu2 h1 h2 h3 h4
  · exact bool_no_three L P u _ _ hu1 hu2 h1 h2 h3 h4

/-! ### Role form -/

/-- Oriented role bit: coordinate `i` read with polarity `p`. -/
abbrev ori (p : Bool) (i : Fin 3) (x : B3) : Bool := xor p (crd i x)

/-- Roles `ℓ = i`, `h = j`, `z = k` with polarities `pl ph pz`: on `Γ`, `H → L` and
`Q = L && (H || Z)`, and `Γ` contains the rows `(L,H,Z) = 001, 100, 101, 110`. -/
def RoleForm (Γ : Set B3) (Q : B3 → Bool) (i j k : Fin 3) (pl ph pz : Bool) : Prop :=
  (∀ x ∈ Γ, (ori ph j x = true → ori pl i x = true) ∧
      Q x = (ori pl i x && (ori ph j x || ori pz k x))) ∧
  (∃ x ∈ Γ, ori pl i x = false ∧ ori ph j x = false ∧ ori pz k x = true) ∧
  (∃ x ∈ Γ, ori pl i x = true ∧ ori ph j x = false ∧ ori pz k x = false) ∧
  (∃ x ∈ Γ, ori pl i x = true ∧ ori ph j x = false ∧ ori pz k x = true) ∧
  (∃ x ∈ Γ, ori pl i x = true ∧ ori ph j x = true ∧ ori pz k x = false)

theorem bool_universal : ∀ r l h z gg qq : Bool, r = (l && gg) → r = (h || qq) →
    (l = true → h = false → r = z) → (h = true → l = true) ∧ r = (l && (h || z)) := by decide

theorem bool_row_l : ∀ l1 l2 h z : Bool, (h = true → l1 = true) → (h = true → l2 = true) →
    (l1 && (h || z)) ≠ (l2 && (h || z)) →
    (l1 = false ∧ h = false ∧ z = true) ∨ (l2 = false ∧ h = false ∧ z = true) := by
  intro l1 l2 h z; cases l1 <;> cases l2 <;> cases h <;> cases z <;> decide

theorem bool_row_h : ∀ l h1 h2 z : Bool, (h1 = true → l = true) → (h2 = true → l = true) →
    (l && (h1 || z)) ≠ (l && (h2 || z)) →
    l = true ∧ z = false ∧ ((h1 = false ∧ h2 = true) ∨ (h1 = true ∧ h2 = false)) := by decide

theorem bool_row_z : ∀ l h z1 z2 : Bool, (l && (h || z1)) ≠ (l && (h || z2)) →
    l = true ∧ h = false ∧ ((z1 = false ∧ z2 = true) ∨ (z1 = true ∧ z2 = false)) := by decide

theorem bool_and_or_swap : ∀ l h z : Bool, (h = true → l = true) →
    (l && (h || z)) = (h || (l && z)) := by decide

theorem bool_majority : ∀ l h z : Bool, (h = true → l = true) →
    (l && (h || z)) = ((l && h) || (l && z) || (h && z)) := by decide

/-- On `Γ`, a role form's verdict is the majority of the three oriented role bits. -/
theorem RoleForm.majority {i j k : Fin 3} {pl ph pz : Bool}
    (hR : RoleForm Γ Q i j k pl ph pz) : ∀ x ∈ Γ,
    Q x = ((ori pl i x && ori ph j x) || (ori pl i x && ori pz k x) ||
      (ori ph j x && ori pz k x)) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hR.1 x hx
  rw [h2]; exact bool_majority _ _ _ h1

/-- Forward direction, index-generic: an AND split along `{i}`, an OR split along `{j}`
(`i ≠ j`) and flips in all three coordinates give a role form. -/
theorem roleForm_of_splits {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hA : AndAt Γ Q i) (hO : OrAt Γ Q j) (fi : FlipAt Γ Q i) (fj : FlipAt Γ Q j)
    (fk : FlipAt Γ Q k) : ∃ pl ph pz, RoleForm Γ Q i j k pl ph pz := by
  obtain ⟨L, g, hgi, hA⟩ := hA
  obtain ⟨H, q, hqj, hO⟩ := hO
  obtain ⟨pl, hpl⟩ : ∃ p, ∀ t, L t = xor p t := by
    obtain ⟨x, hx, b, hb, hne⟩ := fi
    apply bool_pol L b (crd i x)
    intro hL
    apply hne
    rw [hA _ hb, hA _ hx, crd_setc_self, hgi, hL]
  obtain ⟨ph, hph⟩ : ∃ p, ∀ t, H t = xor p t := by
    obtain ⟨x, hx, b, hb, hne⟩ := fj
    apply bool_pol H b (crd j x)
    intro hH
    apply hne
    rw [hO _ hb, hO _ hx, crd_setc_self, hqj, hH]
  obtain ⟨x0, hx0, b0, hb0, hne0⟩ := fk
  have hi0 : crd i (setc k x0 b0) = crd i x0 := crd_setc_ne k i x0 b0 hik
  have hj0 : crd j (setc k x0 b0) = crd j x0 := crd_setc_ne k j x0 b0 hjk
  obtain ⟨hL0, hH0⟩ : L (crd i x0) = true ∧ H (crd j x0) = false := by
    have e1 := hA _ hx0
    have e2 := hA _ hb0
    have o1 := hO _ hx0
    have o2 := hO _ hb0
    rw [hi0] at e2
    rw [hj0] at o2
    exact bool_mixed _ _ _ _ _ _ (by rw [← e1, ← e2]; exact fun h => hne0 h.symm)
      (e1.symm.trans o1) (e2.symm.trans o2)
  obtain ⟨pz, hpz⟩ : ∃ p, ∀ t, g (setc k x0 t) = xor p t := by
    apply bool_pol (fun t => g (setc k x0 t)) b0 (crd k x0)
    intro hZ
    simp only [setc_crd_self] at hZ
    apply hne0
    have e1 := hA _ hx0
    have e2 := hA _ hb0
    rw [hi0, hL0] at e2
    rw [hL0] at e1
    rw [e2, e1, hZ]
  have hU : ∀ x ∈ Γ, (ori ph j x = true → ori pl i x = true) ∧
      Q x = (ori pl i x && (ori ph j x || ori pz k x)) := by
    intro x hx
    have e := hA x hx
    have o := hO x hx
    rw [hpl] at e
    rw [hph] at o
    refine bool_universal (Q x) _ _ _ (g x) (q x) e o ?_
    intro hl hh
    have hxi : crd i x = crd i x0 :=
      xor_cancel pl _ _ (hl.trans (by rw [← hpl]; exact hL0.symm))
    have hxj : crd j x = crd j x0 :=
      xor_cancel ph _ _ (hh.trans (by rw [← hph]; exact hH0.symm))
    have hxeq : setc k x0 (crd k x) = x := setc_eq_of_crd i j k hij hik hjk x x0 hxi hxj
    calc Q x = (L (crd i x) && g x) := hA x hx
      _ = g (setc k x0 (crd k x)) := by rw [hxi, hL0, hxeq, Bool.true_and]
      _ = ori pz k x := hpz _
  -- rows from the flip in coordinate i
  have row001 : ∃ x ∈ Γ, ori pl i x = false ∧ ori ph j x = false ∧ ori pz k x = true := by
    obtain ⟨x, hx, b, hb, hne⟩ := fi
    have hj' : ori ph j (setc i x b) = ori ph j x := by
      unfold ori; rw [crd_setc_ne i j x b (Ne.symm hij)]
    have hk' : ori pz k (setc i x b) = ori pz k x := by
      unfold ori; rw [crd_setc_ne i k x b (Ne.symm hik)]
    have u1 := hU x hx
    have u2 := hU _ hb
    rw [hj', hk'] at u2
    rcases bool_row_l (ori pl i x) (ori pl i (setc i x b)) (ori ph j x) (ori pz k x) u1.1 u2.1 (by rw [← u1.2, ← u2.2]; exact fun h => hne h.symm) with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨x, hx, h1, h2, h3⟩
    · exact ⟨_, hb, h1, by rw [hj']; exact h2, by rw [hk']; exact h3⟩
  -- rows from the flip in coordinate j
  have rowsH : (∃ x ∈ Γ, ori pl i x = true ∧ ori ph j x = false ∧ ori pz k x = false) ∧
      (∃ x ∈ Γ, ori pl i x = true ∧ ori ph j x = true ∧ ori pz k x = false) := by
    obtain ⟨x, hx, b, hb, hne⟩ := fj
    have hi' : ori pl i (setc j x b) = ori pl i x := by
      unfold ori; rw [crd_setc_ne j i x b hij]
    have hk' : ori pz k (setc j x b) = ori pz k x := by
      unfold ori; rw [crd_setc_ne j k x b (Ne.symm hjk)]
    have u1 := hU x hx
    have u2 := hU _ hb
    rw [hi', hk'] at u2
    obtain ⟨hl, hz, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ :=
      bool_row_h (ori pl i x) (ori ph j x) (ori ph j (setc j x b)) (ori pz k x) u1.1 u2.1 (by rw [← u1.2, ← u2.2]; exact fun h => hne h.symm)
    · exact ⟨⟨x, hx, hl, h1, hz⟩, ⟨_, hb, by rw [hi']; exact hl, h2, by rw [hk']; exact hz⟩⟩
    · exact ⟨⟨_, hb, by rw [hi']; exact hl, h2, by rw [hk']; exact hz⟩, ⟨x, hx, hl, h1, hz⟩⟩
  -- row 101 from the flip in coordinate k
  have row101 : ∃ x ∈ Γ, ori pl i x = true ∧ ori ph j x = false ∧ ori pz k x = true := by
    have hi' : ori pl i (setc k x0 b0) = ori pl i x0 := by unfold ori; rw [hi0]
    have hj' : ori ph j (setc k x0 b0) = ori ph j x0 := by unfold ori; rw [hj0]
    have u1 := hU x0 hx0
    have u2 := hU _ hb0
    rw [hi', hj'] at u2
    obtain ⟨hl, hh, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ :=
      bool_row_z (ori pl i x0) (ori ph j x0) (ori pz k x0) (ori pz k (setc k x0 b0)) (by rw [← u1.2, ← u2.2]; exact fun h => hne0 h.symm)
    · exact ⟨_, hb0, by rw [hi']; exact hl, by rw [hj']; exact hh, h2⟩
    · exact ⟨x0, hx0, hl, hh, h1⟩
  exact ⟨pl, ph, pz, hU, row001, rowsH.1, row101, rowsH.2⟩

/-- Converse direction, index-generic. -/
theorem splits_of_roleForm {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {pl ph pz : Bool} (hR : RoleForm Γ Q i j k pl ph pz) :
    AndAt Γ Q i ∧ OrAt Γ Q j ∧ FlipAt Γ Q i ∧ FlipAt Γ Q j ∧ FlipAt Γ Q k := by
  obtain ⟨hU, ⟨x1, hx1, a1, b1, c1⟩, ⟨x2, hx2, a2, b2, c2⟩, ⟨x3, hx3, a3, b3, c3⟩,
    ⟨x4, hx4, a4, b4, c4⟩⟩ := hR
  refine ⟨⟨fun t => xor pl t, fun x => ori ph j x || ori pz k x, ?_, ?_⟩,
    ⟨fun t => xor ph t, fun x => ori pl i x && ori pz k x, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x b
    simp only [ori, crd_setc_ne i j x b (Ne.symm hij), crd_setc_ne i k x b (Ne.symm hik)]
  · intro x hx; exact (hU x hx).2
  · intro x b
    simp only [ori, crd_setc_ne j i x b hij, crd_setc_ne j k x b (Ne.symm hjk)]
  · intro x hx
    obtain ⟨h1, h2⟩ := hU x hx
    rw [h2]; exact bool_and_or_swap _ _ _ h1
  · -- flip in i: rows 001 (x1) and 101 (x3)
    have e : setc i x1 (crd i x3) = x3 :=
      setc_eq_of_crd j k i hjk (Ne.symm hij) (Ne.symm hik) x3 x1
        (xor_cancel ph _ _ (b3.trans b1.symm)) (xor_cancel pz _ _ (c3.trans c1.symm))
    refine ⟨x1, hx1, crd i x3, by rw [e]; exact hx3, ?_⟩
    rw [e, (hU x3 hx3).2, (hU x1 hx1).2, a1, b1, c1, a3, b3, c3]; decide
  · -- flip in j: rows 100 (x2) and 110 (x4)
    have e : setc j x2 (crd j x4) = x4 :=
      setc_eq_of_crd i k j hik hij (Ne.symm hjk) x4 x2
        (xor_cancel pl _ _ (a4.trans a2.symm)) (xor_cancel pz _ _ (c4.trans c2.symm))
    refine ⟨x2, hx2, crd j x4, by rw [e]; exact hx4, ?_⟩
    rw [e, (hU x4 hx4).2, (hU x2 hx2).2, a2, b2, c2, a4, b4, c4]; decide
  · -- flip in k: rows 100 (x2) and 101 (x3)
    have e : setc k x2 (crd k x3) = x3 :=
      setc_eq_of_crd i j k hij hik hjk x3 x2
        (xor_cancel pl _ _ (a3.trans a2.symm)) (xor_cancel ph _ _ (b3.trans b2.symm))
    refine ⟨x2, hx2, crd k x3, by rw [e]; exact hx3, ?_⟩
    rw [e, (hU x3 hx3).2, (hU x2 hx2).2, a2, b2, c2, a3, b3, c3]; decide

/-- Target 4: the Boolean three-bit classification. A partial criterion on
`Bool × Bool × Bool` has a proper relative AND split, a proper relative OR split and
flip witnesses in all three coordinates iff there are distinct coordinates `i j k`
(roles `ℓ, h, z`) and polarities with `H → L` and `Q = L && (H || Z)` on `Γ`, and `Γ`
containing the rows `(L,H,Z) = 001, 100, 101, 110`. -/
theorem classification (Γ : Set B3) (Q : B3 → Bool) :
    ((AndSplit1 Γ Q ∨ AndSplit2 Γ Q ∨ AndSplit3 Γ Q) ∧
      (OrSplit1 Γ Q ∨ OrSplit2 Γ Q ∨ OrSplit3 Γ Q) ∧
      Flip1 Γ Q ∧ Flip2 Γ Q ∧ Flip3 Γ Q) ↔
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ∃ pl ph pz : Bool, RoleForm Γ Q i j k pl ph pz := by
  rw [and_iff_exists, or_iff_exists, flips_iff_forall]
  constructor
  · rintro ⟨⟨i, hA⟩, ⟨j, hO⟩, hF⟩
    by_cases hij : i = j
    · subst hij
      exfalso
      obtain ⟨m, hm⟩ := fin3_other i
      exact excl_at hA hO (hF i) (hF m) hm
    · obtain ⟨k, hki, hkj⟩ := fin3_third i j hij
      exact ⟨i, j, k, hij, Ne.symm hki, Ne.symm hkj,
        roleForm_of_splits hij (Ne.symm hki) (Ne.symm hkj) hA hO (hF i) (hF j) (hF k)⟩
  · rintro ⟨i, j, k, hij, hik, hjk, pl, ph, pz, hR⟩
    obtain ⟨hA, hO, fi, fj, fk⟩ := splits_of_roleForm hij hik hjk hR
    refine ⟨⟨i, hA⟩, ⟨j, hO⟩, fun m => ?_⟩
    rcases fin3_cover i j k m hij hik hjk with rfl | rfl | rfl
    exacts [fi, fj, fk]

end Bool3

end RelativeSplit
