import CascadeMemory.Assembly.Surgery.DifunctionalReplacement

/-!
# When the view of a middle relation is difunctional, and when it has a difunctional replacement

`Seen R K S` is what ends attached by `R` and `S` see of a middle relation `K`. If `R` and `S` are difunctional,
whether the view is difunctional depends on `R` and `S` only through which middle points are seen from a common end
(`seen_difunctional_iff`, `seen_difunctional_congr`). A composite of two difunctional relations is difunctional iff a
step between points with a common right end and then one between points with a common left end can be made in the
other order (`comp_difunctional_iff`); it is if the first is functional or the second injective.

`K` has a difunctional replacement iff some relation shows the ends all that `K` does and has its least difunctional
extension inside the saturation of `K` (`replaceable_iff`). For the smallest relation that is not difunctional this is
a finite condition at any ends (`corner_replaceable_iff`). A replacement need neither extend to one containing `K`
(`replaceable_not_containing`) nor restrict to one inside `K` (`replaceable_not_inside`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Surgery.SeenDifunctional

open Cascade.Assembly DifunctionalReplacement

variable {A X Y B : Type} {R : A → X → Prop} {K : X → Y → Prop} {S : Y → B → Prop}

/-- `x` and `y` are seen from ends that see a pair of `K`. -/
def Blocks (R : A → X → Prop) (K : X → Y → Prop) (S : Y → B → Prop) (x : X) (y : Y) : Prop :=
  ∃ x' y', Relation.Comp (Function.swap R) R x x' ∧ K x' y' ∧ Relation.Comp S (Function.swap S) y' y

theorem blocks_iff {x : X} {y : Y} : Blocks R K S x y ↔ ∃ a b, R a x ∧ Seen R K S a b ∧ S y b :=
  ⟨fun ⟨x', y', ⟨a, h1, h2⟩, hK, b, h3, h4⟩ => ⟨a, b, h1, ⟨x', y', h2, hK, h3⟩, h4⟩,
    fun ⟨a, b, h1, ⟨x', y', h2, hK, h3⟩, h4⟩ => ⟨x', y', ⟨a, h1, h2⟩, hK, b, h3, h4⟩⟩

theorem seen_difunctional_iff (hR : Difunctional R) (hS : Difunctional S) :
    Difunctional (Seen R K S) ↔ Difunctional (Blocks R K S) := by
  -- ends with a common middle point see the same
  have left : ∀ {a a' x b}, R a x → R a' x → Seen R K S a b → Seen R K S a' b :=
    fun h h' ⟨x', y, h1, hK, h2⟩ => ⟨x', y, hR _ _ _ _ h' h h1, hK, h2⟩
  have right : ∀ {a b b' y}, S y b → S y b' → Seen R K S a b → Seen R K S a b' :=
    fun h h' ⟨x, y', h1, hK, h2⟩ => ⟨x, y', h1, hK, hS _ _ _ _ h2 h h'⟩
  constructor
  · intro h x x' y y' h1 h2 h3
    rw [blocks_iff] at *
    obtain ⟨a, b, hx, h1, hy⟩ := h1
    obtain ⟨a₂, b₂, hx', h2, hy₂⟩ := h2
    obtain ⟨a₃, b₃, hx₃, h3, hy'⟩ := h3
    exact ⟨a, b₃, hx, h _ _ _ _ h1 (right hy₂ hy h2) (left hx₃ hx' h3), hy'⟩
  · intro h a a' b b' h1 h2 h3
    have ⟨x, y, hx, _, hy⟩ := h1
    have ⟨x', _, hx', _, _⟩ := h2
    have ⟨_, y', _, _, hy'⟩ := h3
    obtain ⟨a₀, b₀, h4, h5, h6⟩ := blocks_iff.1 (h x x' y y' (blocks_iff.2 ⟨a, b, hx, h1, hy⟩)
      (blocks_iff.2 ⟨a', b, hx', h2, hy⟩) (blocks_iff.2 ⟨a', b', hx', h3, hy'⟩))
    exact left h4 hx (right h6 hy' h5)

theorem seen_difunctional_congr {A' B' : Type} {R' : A' → X → Prop} {S' : Y → B' → Prop} (hR : Difunctional R)
    (hS : Difunctional S) (hR' : Difunctional R') (hS' : Difunctional S')
    (eR : Relation.Comp (Function.swap R) R = Relation.Comp (Function.swap R') R')
    (eS : Relation.Comp S (Function.swap S) = Relation.Comp S' (Function.swap S')) :
    Difunctional (Seen R K S) ↔ Difunctional (Seen R' K S') := by
  rw [seen_difunctional_iff hR hS, seen_difunctional_iff hR' hS']
  unfold Blocks
  rw [eR, eS]

section Composition
variable {K : A → X → Prop} {L : X → B → Prop}

theorem comp_difunctional_iff (hK : Difunctional K) (hL : Difunctional L) :
    Difunctional (Relation.Comp K L) ↔
      ∀ x y z, (∃ a, K a x) → (∃ b, L x b ∧ L y b) → (∃ a, K a y ∧ K a z) → (∃ b, L z b) →
        ∃ w, (∃ a, K a x ∧ K a w) ∧ ∃ b, L w b ∧ L z b := by
  constructor
  · rintro h x y z ⟨a, h1⟩ ⟨b, h2, h3⟩ ⟨a', h4, h5⟩ ⟨b', h6⟩
    obtain ⟨w, h7, h8⟩ := h a a' b b' ⟨x, h1, h2⟩ ⟨y, h4, h3⟩ ⟨z, h5, h6⟩
    exact ⟨w, ⟨a, h1, h7⟩, b', h8, h6⟩
  · rintro h a a' b b' ⟨x, h1, h2⟩ ⟨y, h4, h3⟩ ⟨z, h5, h6⟩
    obtain ⟨w, ⟨a₀, h7, h8⟩, b₀, h9, h10⟩ := h x y z ⟨a, h1⟩ ⟨b, h2, h3⟩ ⟨a', h4, h5⟩ ⟨b', h6⟩
    exact ⟨w, hK _ _ _ _ h1 h7 h8, hL _ _ _ _ h9 h10 h6⟩

theorem comp_of_rightUnique (hK : Relator.RightUnique K) (hL : Difunctional L) :
    Difunctional (Relation.Comp K L) := by
  rintro a a' b b' ⟨x, h1, h2⟩ ⟨y, h3, h4⟩ ⟨z, h5, h6⟩
  obtain rfl := hK h3 h5
  exact ⟨x, h1, hL _ _ _ _ h2 h4 h6⟩

theorem comp_of_leftUnique (hK : Difunctional K) (hL : Relator.LeftUnique L) :
    Difunctional (Relation.Comp K L) := by
  rintro a a' b b' ⟨x, h1, h2⟩ ⟨y, h3, h4⟩ ⟨z, h5, h6⟩
  obtain rfl := hL h2 h4
  exact ⟨z, hK _ _ _ _ h1 h3 h5, h6⟩

end Composition

/-! ## Replacement -/

theorem seen_saturation (R : A → X → Prop) (K : X → Y → Prop) (S : Y → B → Prop) (a : A) (b : B) :
    Seen R (saturation R K S) S a b ↔ Seen R K S a b :=
  ⟨fun ⟨_, _, h1, h, h2⟩ => h a b h1 h2, fun ⟨x, y, h1, h, h2⟩ => ⟨x, y, h1, fun _ _ h3 h4 => ⟨x, y, h3, h, h4⟩, h2⟩⟩

theorem replaceable_iff :
    Replaceable R K S ↔
      ∃ E, (∀ a b, Seen R K S a b → Seen R E S a b) ∧ ∀ x y, Closure E x y → saturation R K S x y := by
  constructor
  · rintro ⟨D, hD, h⟩
    exact ⟨D, fun a b => (h a b).2, fun x y hc =>
      seen_le_iff.1 (fun a b => (h a b).1) x y (closure_least hD (fun _ _ => id) hc)⟩
  · rintro ⟨E, h1, h2⟩
    exact ⟨Closure E, closure_difunctional E, fun a b => ⟨seen_le_iff.2 h2 a b, fun h =>
      let ⟨x, y, ha, hE, hb⟩ := h1 a b h
      ⟨x, y, ha, .base hE, hb⟩⟩⟩

theorem corner_replaceable_iff {R : A → Bool → Prop} {S : Bool → B → Prop} :
    Replaceable R NonDifunctional.K S ↔
      saturation R NonDifunctional.K S true false ∨
        ∃ x y, NonDifunctional.K x y ∧ ∀ a b, Seen R NonDifunctional.K S a b →
          Seen R (fun u v => NonDifunctional.K u v ∧ ¬ (u = x ∧ v = y)) S a b := by
  constructor
  · rintro ⟨D, hD, h⟩
    by_cases h0 : D true false
    · exact .inl (seen_le_iff.1 (fun a b => (h a b).1) _ _ h0)
    · have hDK : ∀ x y, D x y → NonDifunctional.K x y := by rintro x y hd ⟨rfl, rfl⟩; exact h0 hd
      have : ∃ x y, NonDifunctional.K x y ∧ ¬ D x y := by
        by_contra hn
        push Not at hn
        exact h0 (hD true false true false (hn _ _ (by simp [NonDifunctional.K]))
          (hn _ _ (by simp [NonDifunctional.K])) (hn _ _ (by simp [NonDifunctional.K])))
      obtain ⟨x, y, h1, h2⟩ := this
      refine .inr ⟨x, y, h1, fun a b hs => ?_⟩
      obtain ⟨u, v, hu, hd, hv⟩ := (h a b).2 hs
      exact ⟨u, v, hu, ⟨hDK _ _ hd, by rintro ⟨rfl, rfl⟩; exact h2 hd⟩, hv⟩
  · rintro (h | ⟨x, y, hxy, h⟩)
    · refine ⟨fun _ _ => True, fun _ _ _ _ _ _ _ => trivial, fun a b => ⟨?_, fun ⟨x, y, h1, _, h2⟩ =>
        ⟨x, y, h1, trivial, h2⟩⟩⟩
      rintro ⟨x, y, h1, -, h2⟩
      by_cases e : x = true ∧ y = false
      · obtain ⟨rfl, rfl⟩ := e; exact h a b h1 h2
      · exact ⟨x, y, h1, e, h2⟩
    · refine ⟨fun u v => NonDifunctional.K u v ∧ ¬ (u = x ∧ v = y), ?_, fun a b =>
        ⟨fun ⟨u, v, h1, h, h2⟩ => ⟨u, v, h1, h.1, h2⟩, h a b⟩⟩
      have key : ∀ x y : Bool, ¬ (x = true ∧ y = false) → ∀ u u' v v' : Bool,
          (¬ (u = true ∧ v = false) ∧ ¬ (u = x ∧ v = y)) → (¬ (u' = true ∧ v = false) ∧ ¬ (u' = x ∧ v = y)) →
          (¬ (u' = true ∧ v' = false) ∧ ¬ (u' = x ∧ v' = y)) → ¬ (u = true ∧ v' = false) ∧ ¬ (u = x ∧ v' = y) := by
        decide
      exact key x y hxy

theorem replaceable_not_containing :
    let R : Unit → Bool → Prop := fun _ x => x = true
    let K : Bool → Bool → Prop := fun x y => x = false ∨ y = true
    Replaceable R K Eq ∧
      ¬ ∃ D, Difunctional D ∧ (∀ x y, K x y → D x y) ∧ ∀ a b, Seen R D Eq a b ↔ Seen R K Eq a b := by
  refine ⟨⟨fun x y => x = true ∧ y = true, fun _ _ _ _ h1 _ h3 => ⟨h1.1, h3.2⟩, fun _ b => ?_⟩, ?_⟩
  · constructor
    · rintro ⟨x, y, hx, ⟨-, hy⟩, e⟩; exact ⟨x, y, hx, .inr hy, e⟩
    · rintro ⟨x, y, rfl, h, e⟩; exact ⟨_, y, rfl, ⟨rfl, h.resolve_left (by decide)⟩, e⟩
  · rintro ⟨D, hD, hK, h⟩
    have h0 : D true false := hD true false true false (hK _ _ (.inr rfl)) (hK _ _ (.inl rfl)) (hK _ _ (.inl rfl))
    obtain ⟨x, y, rfl, hxy, rfl⟩ := (h () false).1 ⟨_, _, rfl, h0, rfl⟩
    simp at hxy

theorem replaceable_not_inside :
    let K : Bool → Option Bool → Prop := fun x y => ∃ b, y = some b ∧ (x = false ∨ b = true)
    let S : Option Bool → Bool → Prop := fun y b => y.getD true = b
    Replaceable Eq K S ∧
      ¬ ∃ D, Difunctional D ∧ (∀ x y, D x y → K x y) ∧ ∀ a b, Seen Eq D S a b ↔ Seen Eq K S a b := by
  refine ⟨⟨fun x y => x = y.isNone, fun _ _ _ _ h1 h2 h3 => h1.trans (h2.symm.trans h3), ?_⟩, ?_⟩
  · intro a c
    constructor
    · rintro ⟨x, y, e, h, h'⟩
      cases y with
      | none => exact ⟨x, some true, e, ⟨_, rfl, .inr rfl⟩, h'⟩
      | some b => exact ⟨x, some b, e, ⟨_, rfl, .inl h⟩, h'⟩
    · rintro ⟨x, _, e, ⟨b, rfl, h⟩, h'⟩
      cases x with
      | false => exact ⟨false, some b, e, rfl, h'⟩
      | true => exact ⟨true, none, e, rfl, by obtain rfl := h.resolve_left (by decide); exact h'⟩
  · rintro ⟨D, hD, hK, h⟩
    have pick : ∀ x b, x = false ∨ b = true → D x (some b) := by
      intro x b hx
      obtain ⟨_, y, rfl, hd, hy⟩ := (h x b).2 ⟨x, some b, rfl, ⟨b, rfl, hx⟩, rfl⟩
      obtain ⟨b', rfl, -⟩ := hK _ _ hd
      exact (show b' = b from hy) ▸ hd
    obtain ⟨b, e, h⟩ := hK _ _ (hD true false (some true) (some false) (pick _ _ (.inr rfl)) (pick _ _ (.inl rfl))
      (pick _ _ (.inl rfl)))
    cases e
    simp at h

end Cascade.Assembly.Surgery.SeenDifunctional
