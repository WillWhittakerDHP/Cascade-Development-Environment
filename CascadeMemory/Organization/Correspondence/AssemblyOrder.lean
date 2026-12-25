import Organization.Correspondence
import Cascade.Assembly
import Organization.Incidence
import CascadeMemory.Organization.Correspondence.CoParticipation

/-!
# Assembly order as transport exactness

* `tH C₁ C₂ K` — heterogeneous transport `C₁ᵒᵖ ; K ; C₂` (`transR C = tH C C` by `rfl`);
  `push2 f g K` is its graph case (by `rfl`); `Δ Γ` is the diagonal of a family.
* `tH_diag`: the transport of a family's diagonal is overlap of coarse elements, which is a diagonal for every family
  iff the correspondence is functional (`tH_diag_eq_iff_functional`).
* `assembleThen_iff`, `thenAssemble_iff`, `diag_image`, `thenAssemble_image_iff`:
  `assembleThen = push2 f g (Δ Γ₁ ; K ; Δ Γ₂)` and
  `thenAssemble (image K) = push2 f f (Δ Γ₁) ; push2 f g K ; push2 g g (Δ Γ₂)`.
* `exact3_iff_order`: the order of assembly and redescription is exact, for the image compatibility, iff three-factor
  transport is exact.  This is incomparable with exactness at the two junctions: both binary exactnesses can hold while
  the three-factor one fails (`Examples.BinaryCounter.bin_not_exact3`), and the three-factor one can hold while both
  binary ones fail (`exact3_not_binX_not_binY`, `AssemblyReadings.lean`).  `exact3_of_binX_chainY`: the *chained* pair
  implies it; `exact3_iff_binX_of_univ`: with `Γ₂ = univ` it is the binary exactness at `X'`.
* `comp_tH_le_iff`: the composite of two transported relations lies below a given relation `Y` iff `ExchangeVia` leads
  into `Y`, with co-participation as the identification at the middle.
* `tH_comp_exact_iff` (binary, generalizes `transR_exact_iff_via`) and `tH_comp3_exact_iff` (three factors): exactness
  of a transported composite is `ExchangeVia` with co-participation as the identification at each middle.  For assembly
  along correspondences this gives `orderC_exact_iff_via` and, spelled out, `orderC_exact_iff_explicit`; for maps it is
  the two-sided exchange of `order_exact_iff_image` (`orderC_graph_iff_image`).
* The variant with families transported as sets and then joined: `joinExact_iff`, which for maps is
  `order_exact_iff_image` (`joinExact_graph_iff`), and `joinExact_of_compExact`.
  `joinExact_iff_compExact_of_difunctional`: the two agree for difunctional correspondences, so for functional ones
  (partial maps, `difunctional_of_rightUnique`).  For a seam the join-based one is strictly weaker
  (`Examples.SeamCounter.join_not_comp`).
-/

namespace Cascade.Organization.Correspondence.AssemblyOrder
open Cascade.Relational _root_.Organization.Incidence _root_.Organization.Correspondence Cascade.Assembly
open CoParticipation (LeftF RightF)

/-! ## Definitions -/

/-- Heterogeneous transport along two correspondences: `C₁ᵒᵖ ; K ; C₂`. -/
def tH {X X' Y Y' : Type} (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (K : X → Y → Prop)
    (x' : X') (y' : Y') : Prop :=
  ∃ x y, C₁ x x' ∧ C₂ y y' ∧ K x y

/-- Heterogeneous image along two maps. -/
def push2 {X X' Y Y' : Type} (f : X → X') (g : Y → Y') (K : X → Y → Prop) (x' : X') (y' : Y') :
    Prop :=
  ∃ x y, f x = x' ∧ g y = y' ∧ K x y

/-- The diagonal of a family. -/
def Δ {X : Type} (Γ : Set X) (x x' : X) : Prop := x ∈ Γ ∧ x = x'

/-! ## Transport exactness of composites along correspondences -/

section General
variable {U V W Z U' V' W' Z' : Type}

theorem comp_tH_le_iff (Cu : U → U' → Prop) (Cv : V → V' → Prop) (Cw : W → W' → Prop)
    (P : U → V → Prop) (Q : V → W → Prop) (Y : U' → W' → Prop) :
    (∀ u' w', comp (tH Cu Cv P) (tH Cv Cw Q) u' w' → Y u' w') ↔
      ExchangeVia (LeftF Cu P) (ShareW Cv) (RightF Cw Q) Y := by
  constructor
  · rintro H u' w' ⟨b', ⟨b, ⟨a, ha, hp⟩, ⟨v', hb, hb'⟩⟩, ⟨c, hq, hc⟩⟩
    exact H u' w' ⟨v', ⟨a, b, ha, hb, hp⟩, ⟨b', c, hb', hc, hq⟩⟩
  · rintro H u' w' ⟨v', ⟨a, b, ha, hb, hp⟩, ⟨b', c, hb', hc, hq⟩⟩
    exact H u' w' ⟨b', ⟨b, ⟨a, ha, hp⟩, ⟨v', hb, hb'⟩⟩, ⟨c, hq, hc⟩⟩

theorem tH_comp_exact_iff (Cu : U → U' → Prop) (Cv : V → V' → Prop) (Cw : W → W' → Prop)
    (P : U → V → Prop) (Q : V → W → Prop) :
    (∀ u' w', comp (tH Cu Cv P) (tH Cv Cw Q) u' w' → tH Cu Cw (comp P Q) u' w') ↔
      ExchangeVia (LeftF Cu P) (ShareW Cv) (RightF Cw Q) (tH Cu Cw (comp P Q)) := by
  constructor
  · rintro H u' w' ⟨b', ⟨b, ⟨a, ha, hp⟩, ⟨v', hb, hb'⟩⟩, ⟨c, hq, hc⟩⟩
    exact H u' w' ⟨v', ⟨a, b, ha, hb, hp⟩, ⟨b', c, hb', hc, hq⟩⟩
  · rintro H u' w' ⟨v', ⟨a, b, ha, hb, hp⟩, ⟨b', c, hb', hc, hq⟩⟩
    exact H u' w' ⟨b', ⟨b, ⟨a, ha, hp⟩, ⟨v', hb, hb'⟩⟩, ⟨c, hq, hc⟩⟩


theorem tH_comp3_exact_iff (Cu : U → U' → Prop) (Cv : V → V' → Prop) (Cw : W → W' → Prop)
    (Cz : Z → Z' → Prop) (P : U → V → Prop) (Q : V → W → Prop) (S : W → Z → Prop) :
    (∀ u' z', comp (comp (tH Cu Cv P) (tH Cv Cw Q)) (tH Cw Cz S) u' z' →
        tH Cu Cz (comp (comp P Q) S) u' z') ↔
      ExchangeVia (comp (comp (LeftF Cu P) (ShareW Cv)) Q) (ShareW Cw) (RightF Cz S)
        (tH Cu Cz (comp (comp P Q) S)) := by
  constructor
  · rintro H u' z' ⟨c', ⟨c, ⟨b', ⟨b, ⟨a, ha, hp⟩, ⟨v', hb, hb'⟩⟩, hq⟩, ⟨w', hc, hc'⟩⟩, ⟨d, hs, hd⟩⟩
    exact H u' z' ⟨w', ⟨v', ⟨a, b, ha, hb, hp⟩, ⟨b', c, hb', hc, hq⟩⟩, ⟨c', d, hc', hd, hs⟩⟩
  · rintro H u' z' ⟨w', ⟨v', ⟨a, b, ha, hb, hp⟩, ⟨b', c, hb', hc, hq⟩⟩, ⟨c', d, hc', hd, hs⟩⟩
    exact H u' z' ⟨c', ⟨c, ⟨b', ⟨b, ⟨a, ha, hp⟩, ⟨v', hb, hb'⟩⟩, hq⟩, ⟨w', hc, hc'⟩⟩, ⟨d, hs, hd⟩⟩

end General

/-! ## Transport of a diagonal -/

theorem tH_diag {X X' : Type} (C : X → X' → Prop) (Γ : Set X) (a b : X') :
    tH C C (Δ Γ) a b ↔ ∃ x ∈ Γ, C x a ∧ C x b := by
  constructor
  · rintro ⟨x, _, ha, hb, hx, rfl⟩; exact ⟨x, hx, ha, hb⟩
  · rintro ⟨x, hx, ha, hb⟩; exact ⟨x, x, ha, hb, hx, rfl⟩

theorem tH_diag_eq_iff_functional {X X' : Type} (C : X → X' → Prop) :
    (∀ Γ : Set X, ∀ a b, tH C C (Δ Γ) a b ↔ Δ (Organization.Incidence.exImg C Γ) a b) ↔
      ∀ x a b, C x a → C x b → a = b := by
  constructor
  · intro h x a b ha hb
    exact ((h {x} a b).1 ⟨x, x, ha, hb, rfl, rfl⟩).2
  · intro hf Γ a b
    rw [tH_diag]
    constructor
    · rintro ⟨x, hx, ha, hb⟩; exact ⟨⟨x, hx, ha⟩, hf x a b ha hb⟩
    · rintro ⟨⟨x, hx, ha⟩, rfl⟩; exact ⟨x, hx, ha, ha⟩

/-! ## Assembly order as transports -/

section Maps
variable {X Y X' Y' : Type} {f : X → X'} {g : Y → Y'}

theorem assembleThen_iff (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) (p : X' × Y') :
    p ∈ assembleThen f g Γ₁ Γ₂ K ↔ push2 f g (comp (comp (Δ Γ₁) K) (Δ Γ₂)) p.1 p.2 := by
  obtain ⟨x', y'⟩ := p
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hk⟩, he⟩
    simp only [Prod.map, Prod.mk.injEq] at he
    exact ⟨x, y, he.1, he.2, y, ⟨x, ⟨hx, rfl⟩, hk⟩, ⟨hy, rfl⟩⟩
  · rintro ⟨x, y, h1, h2, n, ⟨m, ⟨hx, e1⟩, hk⟩, ⟨hy, e2⟩⟩
    refine ⟨⟨x, y⟩, ⟨hx, e2 ▸ hy, ?_⟩, by simp [Prod.map, h1, h2]⟩
    show K x y
    rw [e1, ← e2]; exact hk

theorem thenAssemble_iff (Γ₁ : Set X) (Γ₂ : Set Y) (K' : X' → Y' → Prop) (p : X' × Y') :
    p ∈ thenAssemble f g Γ₁ Γ₂ K' ↔ comp (comp (Δ (f '' Γ₁)) K') (Δ (g '' Γ₂)) p.1 p.2 := by
  obtain ⟨x', y'⟩ := p
  constructor
  · rintro ⟨hx, hy, hk⟩; exact ⟨y', ⟨x', ⟨hx, rfl⟩, hk⟩, ⟨hy, rfl⟩⟩
  · rintro ⟨_, ⟨_, ⟨hx, rfl⟩, hk⟩, ⟨hy, rfl⟩⟩; exact ⟨hx, hy, hk⟩

theorem diag_image (f : X → X') (Γ : Set X) : Δ (f '' Γ) = push2 f f (Δ Γ) := by
  funext a b; apply propext
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, x, rfl, rfl, hx, rfl⟩
  · rintro ⟨x, _, rfl, rfl, hx, rfl⟩; exact ⟨⟨x, hx, rfl⟩, rfl⟩

theorem thenAssemble_image_iff (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) (p : X' × Y') :
    p ∈ thenAssemble f g Γ₁ Γ₂ (push2 f g K) ↔
      comp (comp (push2 f f (Δ Γ₁)) (push2 f g K)) (push2 g g (Δ Γ₂)) p.1 p.2 := by
  rw [thenAssemble_iff, diag_image, diag_image]

/-! ## Three-factor exactness -/

/-- Three-factor transport exactness. -/
def Exact3 (f : X → X') (g : Y → Y') (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) : Prop :=
  ∀ x' y', comp (comp (push2 f f (Δ Γ₁)) (push2 f g K)) (push2 g g (Δ Γ₂)) x' y' →
    push2 f g (comp (comp (Δ Γ₁) K) (Δ Γ₂)) x' y'

/-- Binary exactness at `X'` (first junction). -/
def BinX (f : X → X') (g : Y → Y') (Γ₁ : Set X) (K : X → Y → Prop) : Prop :=
  ∀ x' y', comp (push2 f f (Δ Γ₁)) (push2 f g K) x' y' → push2 f g (comp (Δ Γ₁) K) x' y'

/-- Binary exactness at `Y'` (second junction). -/
def BinY (f : X → X') (g : Y → Y') (Γ₂ : Set Y) (K : X → Y → Prop) : Prop :=
  ∀ x' y', comp (push2 f g K) (push2 g g (Δ Γ₂)) x' y' → push2 f g (comp K (Δ Γ₂)) x' y'

/-- Chained exactness at `Y'`: the second junction after the first has been made exact. -/
def ChainY (f : X → X') (g : Y → Y') (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) : Prop :=
  ∀ x' y', comp (push2 f g (comp (Δ Γ₁) K)) (push2 g g (Δ Γ₂)) x' y' →
    push2 f g (comp (comp (Δ Γ₁) K) (Δ Γ₂)) x' y'

theorem exact3_iff_order {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    Exact3 f g Γ₁ Γ₂ K ↔ thenAssemble f g Γ₁ Γ₂ (push2 f g K) ⊆ assembleThen f g Γ₁ Γ₂ K := by
  constructor
  · intro h p hp
    exact (assembleThen_iff Γ₁ Γ₂ K p).2 (h p.1 p.2 ((thenAssemble_image_iff Γ₁ Γ₂ K p).1 hp))
  · intro h x' y' hc
    exact (assembleThen_iff Γ₁ Γ₂ K (x', y')).1 (h ((thenAssemble_image_iff Γ₁ Γ₂ K (x', y')).2 hc))

theorem exact3_iff_exchange {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    Exact3 f g Γ₁ Γ₂ K ↔ ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, ∀ x₀ y₀, f x₀ = f x → g y₀ = g y → K x₀ y₀ →
        ∃ x' ∈ Γ₁, ∃ y' ∈ Γ₂, f x' = f x ∧ g y' = g y ∧ K x' y' := by
  rw [exact3_iff_order]; exact order_exact_iff_image

theorem exact3_of_binX_chainY {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop}
    (h1 : BinX f g Γ₁ K) (h2 : ChainY f g Γ₁ Γ₂ K) : Exact3 f g Γ₁ Γ₂ K := by
  rintro x' y' ⟨m, hm, h3⟩
  exact h2 x' y' ⟨m, h1 x' m hm, h3⟩

theorem exact3_iff_binX_of_univ {Γ₁ : Set X} {K : X → Y → Prop} :
    Exact3 f g Γ₁ Set.univ K ↔ BinX f g Γ₁ K := by
  constructor
  · rintro h x' y' hc
    obtain ⟨m, hm, ⟨x₀, y₀, h1, h2, hk⟩⟩ := hc
    obtain ⟨a, b, e1, e2, n, ⟨x₁, ⟨hx, ex⟩, hk'⟩, ⟨-, en⟩⟩ :=
      h x' y' ⟨y', ⟨m, hm, ⟨x₀, y₀, h1, h2, hk⟩⟩, ⟨y₀, y₀, h2, h2, trivial, rfl⟩⟩
    refine ⟨a, b, e1, e2, x₁, ⟨hx, ex⟩, ?_⟩
    rw [← en]; exact hk'
  · rintro h x' y' ⟨m, hc, ⟨a, b, e1, e2, -, eab⟩⟩
    have hm : m = y' := by rw [← e1, eab, e2]
    rw [hm] at hc
    obtain ⟨a', b', e1', e2', n, ⟨hx, ex⟩, hk⟩ := h x' y' hc
    exact ⟨a', b', e1', e2', b', ⟨n, ⟨hx, ex⟩, hk⟩, ⟨trivial, rfl⟩⟩

end Maps

/-! **Both binary exactnesses hold, three-factor exactness fails**:
`f, g` constant on `Bool`, `Γ₁ = {false}`, `Γ₂ = {true}`, `K = (=)`. -/
namespace Examples.BinaryCounter
def f : Bool → Unit := fun _ => ()
def Γ₁ : Set Bool := {false}
def Γ₂ : Set Bool := {true}
def K : Bool → Bool → Prop := fun x y => x = y

theorem bin_not_exact3 : BinX f f Γ₁ K ∧ BinY f f Γ₂ K ∧ ¬ Exact3 f f Γ₁ Γ₂ K := by
  refine ⟨fun _ _ _ => ⟨false, false, rfl, rfl, false, ⟨rfl, rfl⟩, rfl⟩,
    fun _ _ _ => ⟨true, true, rfl, rfl, true, rfl, ⟨rfl, rfl⟩⟩, fun h => ?_⟩
  have p1 : push2 f f (Δ Γ₁) () () := ⟨false, false, rfl, rfl, rfl, rfl⟩
  have p2 : push2 f f K () () := ⟨true, true, rfl, rfl, rfl⟩
  have p3 : push2 f f (Δ Γ₂) () () := ⟨true, true, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, b, _, _, n, ⟨m, ⟨hx, e1⟩, hk⟩, ⟨hy, e2⟩⟩ := h () () ⟨(), ⟨(), p1, p2⟩, p3⟩
  have ha : a = «false» := hx
  have hn : n = «true» := hy
  have hk' : m = n := hk
  exact absurd (ha.symm.trans (e1.trans (hk'.trans hn))) (by decide)
end Examples.BinaryCounter

/-! ## Assembly order along correspondences -/

section Corr
variable {X Y X' Y' : Type}

/-- Composite-of-transports exactness for assembly along correspondences.  The join-based exactness is the inclusion of
`thenAssembleC` in `assembleThenC`; both extend the case of maps. -/
def CompExactC (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) : Prop :=
  ∀ x' y', comp (comp (tH C₁ C₁ (Δ Γ₁)) (tH C₁ C₂ K)) (tH C₂ C₂ (Δ Γ₂)) x' y' →
    tH C₁ C₂ (comp (comp (Δ Γ₁) K) (Δ Γ₂)) x' y'

theorem orderC_exact_iff_via (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X)
    (Γ₂ : Set Y) (K : X → Y → Prop) :
    CompExactC C₁ C₂ Γ₁ Γ₂ K ↔
      ExchangeVia (comp (comp (LeftF C₁ (Δ Γ₁)) (ShareW C₁)) K) (ShareW C₂) (RightF C₂ (Δ Γ₂))
        (tH C₁ C₂ (comp (comp (Δ Γ₁) K) (Δ Γ₂))) :=
  tH_comp3_exact_iff C₁ C₁ C₂ C₂ (Δ Γ₁) K (Δ Γ₂)

theorem orderC_exact_iff_explicit (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X)
    (Γ₂ : Set Y) (K : X → Y → Prop) :
    CompExactC C₁ C₂ Γ₁ Γ₂ K ↔
      ∀ x'' y'' x x₀ y₀ y, x ∈ Γ₁ → C₁ x x'' → ShareW C₁ x x₀ → K x₀ y₀ → ShareW C₂ y₀ y →
        y ∈ Γ₂ → C₂ y y'' → ∃ x₁ ∈ Γ₁, ∃ y₁ ∈ Γ₂, C₁ x₁ x'' ∧ C₂ y₁ y'' ∧ K x₁ y₁ := by
  constructor
  · rintro H x'' y'' x x₀ y₀ y hx hxc ⟨x', h1, h2⟩ hk ⟨y', h3, h4⟩ hy hyc
    obtain ⟨x₁, y₁, c1, c2, n, ⟨m, ⟨hx₁, e1⟩, hk₁⟩, ⟨hy₁, e2⟩⟩ :=
      H x'' y'' ⟨y', ⟨x', ⟨x, x, hxc, h1, hx, rfl⟩, ⟨x₀, y₀, h2, h3, hk⟩⟩, ⟨y, y, h4, hyc, hy, rfl⟩⟩
    refine ⟨x₁, hx₁, y₁, e2 ▸ hy₁, c1, c2, ?_⟩
    rw [e1, ← e2]; exact hk₁
  · rintro H x'' y'' ⟨y', ⟨x', ⟨x, _, hxc, h1, hx, rfl⟩, ⟨x₀, y₀, h2, h3, hk⟩⟩,
      ⟨y, _, h4, hyc, hy, rfl⟩⟩
    obtain ⟨x₁, hx₁, y₁, hy₁, c1, c2, hk₁⟩ :=
      H x'' y'' x x₀ y₀ y hx hxc ⟨x', h1, h2⟩ hk ⟨y', h3, h4⟩ hy hyc
    exact ⟨x₁, y₁, c1, c2, y₁, ⟨x₁, ⟨hx₁, rfl⟩, hk₁⟩, ⟨hy₁, rfl⟩⟩

end Corr

section GraphCase
variable {X Y X' Y' : Type} {f : X → X'} {g : Y → Y'}

theorem compExact_graph_iff {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    CompExactC (fun x x' => f x = x') (fun y y' => g y = y') Γ₁ Γ₂ K ↔
      thenAssemble f g Γ₁ Γ₂ (fun x' y' => ∃ x₀ y₀, f x₀ = x' ∧ g y₀ = y' ∧ K x₀ y₀) ⊆
        assembleThen f g Γ₁ Γ₂ K :=
  exact3_iff_order (f := f) (g := g)

theorem orderC_graph_iff_image {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    ExchangeVia (comp (comp (LeftF (fun x x' => f x = x') (Δ Γ₁)) (ShareW (fun x x' => f x = x'))) K)
        (ShareW (fun y y' => g y = y')) (RightF (fun y y' => g y = y') (Δ Γ₂))
        (tH (fun x x' => f x = x') (fun y y' => g y = y') (comp (comp (Δ Γ₁) K) (Δ Γ₂))) ↔
      ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, ∀ x₀ y₀, f x₀ = f x → g y₀ = g y → K x₀ y₀ →
        ∃ x' ∈ Γ₁, ∃ y' ∈ Γ₂, f x' = f x ∧ g y' = g y ∧ K x' y' := by
  rw [← orderC_exact_iff_via, compExact_graph_iff, order_exact_iff_image]

end GraphCase

/-! ### The join-based variant (families transported as sets) -/

section Join
variable {X Y X' Y' : Type}


/-- Assemble, then transport. -/
def assembleThenC (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) : Set (X' × Y') :=
  {p | tH C₁ C₂ (comp (comp (Δ Γ₁) K) (Δ Γ₂)) p.1 p.2}

/-- Transport each family, then assemble under a coarse compatibility. -/
def thenAssembleC (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X) (Γ₂ : Set Y)
    (K' : X' → Y' → Prop) : Set (X' × Y') :=
  join (Organization.Incidence.exImg C₁ Γ₁) (Organization.Incidence.exImg C₂ Γ₂) K'


theorem assembleThenC_graph (f : X → X') (g : Y → Y') (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) :
    assembleThenC (fun x x' => f x = x') (fun y y' => g y = y') Γ₁ Γ₂ K =
      assembleThen f g Γ₁ Γ₂ K := by
  ext p; exact (assembleThen_iff Γ₁ Γ₂ K p).symm

theorem joinExact_iff (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) :
    thenAssembleC C₁ C₂ Γ₁ Γ₂ (tH C₁ C₂ K) ⊆ assembleThenC C₁ C₂ Γ₁ Γ₂ K ↔
      ∀ x' y', ∀ x ∈ Γ₁, C₁ x x' → ∀ y ∈ Γ₂, C₂ y y' → ∀ x₀ y₀, C₁ x₀ x' → C₂ y₀ y' →
        K x₀ y₀ → ∃ x₁ ∈ Γ₁, ∃ y₁ ∈ Γ₂, C₁ x₁ x' ∧ C₂ y₁ y' ∧ K x₁ y₁ := by
  constructor
  · intro H x' y' x hx hxc y hy hyc x₀ y₀ h1 h2 hk
    obtain ⟨x₁, y₁, c1, c2, n, ⟨m, ⟨hx₁, e1⟩, hk₁⟩, ⟨hy₁, e2⟩⟩ :=
      H (show (x', y') ∈ thenAssembleC C₁ C₂ Γ₁ Γ₂ (tH C₁ C₂ K) from
        ⟨⟨x, hx, hxc⟩, ⟨y, hy, hyc⟩, ⟨x₀, y₀, h1, h2, hk⟩⟩)
    refine ⟨x₁, hx₁, y₁, e2 ▸ hy₁, c1, c2, ?_⟩
    rw [e1, ← e2]; exact hk₁
  · rintro H ⟨x', y'⟩ ⟨⟨x, hx, hxc⟩, ⟨y, hy, hyc⟩, ⟨x₀, y₀, h1, h2, hk⟩⟩
    obtain ⟨x₁, hx₁, y₁, hy₁, c1, c2, hk₁⟩ := H x' y' x hx hxc y hy hyc x₀ y₀ h1 h2 hk
    exact ⟨x₁, y₁, c1, c2, y₁, ⟨x₁, ⟨hx₁, rfl⟩, hk₁⟩, ⟨hy₁, rfl⟩⟩

theorem joinExact_graph_iff (f : X → X') (g : Y → Y') (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) :
    thenAssembleC (fun x x' => f x = x') (fun y y' => g y = y') Γ₁ Γ₂
        (tH (fun x x' => f x = x') (fun y y' => g y = y') K) ⊆
      assembleThenC (fun x x' => f x = x') (fun y y' => g y = y') Γ₁ Γ₂ K ↔
    thenAssemble f g Γ₁ Γ₂ (fun x' y' => ∃ x₀ y₀, f x₀ = x' ∧ g y₀ = y' ∧ K x₀ y₀) ⊆
      assembleThen f g Γ₁ Γ₂ K := by
  rw [assembleThenC_graph]; rfl

theorem joinExact_of_compExact {C₁ : X → X' → Prop} {C₂ : Y → Y' → Prop} {Γ₁ : Set X}
    {Γ₂ : Set Y} {K : X → Y → Prop} (h : CompExactC C₁ C₂ Γ₁ Γ₂ K) :
    thenAssembleC C₁ C₂ Γ₁ Γ₂ (tH C₁ C₂ K) ⊆ assembleThenC C₁ C₂ Γ₁ Γ₂ K := by
  rw [joinExact_iff]
  intro x' y' x hx hxc y hy hyc x₀ y₀ h1 h2 hk
  exact (orderC_exact_iff_explicit C₁ C₂ Γ₁ Γ₂ K).1 h x' y' x x₀ y₀ y hx hxc ⟨x', hxc, h1⟩ hk
    ⟨y', h2, hyc⟩ hy hyc

theorem difunctional_of_rightUnique {C : X → X' → Prop} (h : Relator.RightUnique C) : Difunctional C :=
  fun _ _ _ _ h1 h2 h3 => h h2 h3 ▸ h1

theorem joinExact_iff_compExact_of_difunctional {C₁ : X → X' → Prop} {C₂ : Y → Y' → Prop}
    (h₁ : Difunctional C₁) (h₂ : Difunctional C₂) {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    thenAssembleC C₁ C₂ Γ₁ Γ₂ (tH C₁ C₂ K) ⊆ assembleThenC C₁ C₂ Γ₁ Γ₂ K ↔ CompExactC C₁ C₂ Γ₁ Γ₂ K := by
  refine ⟨fun H => ?_, joinExact_of_compExact⟩
  rw [joinExact_iff] at H
  rw [orderC_exact_iff_explicit]
  rintro x'' y'' x x₀ y₀ y hx hxc ⟨x', h1, h2⟩ hk ⟨y', h3, h4⟩ hy hyc
  exact H x'' y'' x hx hxc y hy hyc x₀ y₀ (h₁ _ _ _ _ h2 h1 hxc) (h₂ _ _ _ _ h3 h4 hyc) hk

end Join

/-! **A seam separates the two**: `X = Bool` with `false` the seam portion (in regions `false`
and `true`) and `true` only in region `true`; all of `X` realized; one-point outside; `K x _ :=
x = true`.  Join-based exactness holds; composite exactness fails at region `false`, reached by
the seam. -/
namespace Examples.SeamCounter
def C₁ : Bool → Bool → Prop := fun x x' => x = false ∨ x' = true
def C₂ : Unit → Unit → Prop := fun _ _ => True
def K : Bool → Unit → Prop := fun x _ => x = true

theorem join_not_comp :
    thenAssembleC C₁ C₂ Set.univ Set.univ (tH C₁ C₂ K) ⊆ assembleThenC C₁ C₂ Set.univ Set.univ K ∧
      ¬ CompExactC C₁ C₂ Set.univ Set.univ K := by
  constructor
  · rw [joinExact_iff]
    intro x' y' x _ hxc y _ _ x₀ y₀ h1 _ hk
    have hx₀ : x₀ = «true» := hk
    subst hx₀
    have hx' : x' = «true» := by
      rcases h1 with h | h
      · exact absurd h (by decide)
      · exact h
    subst hx'
    exact ⟨true, trivial, (), trivial, Or.inr rfl, trivial, rfl⟩
  · rw [orderC_exact_iff_explicit]
    intro H
    obtain ⟨x₁, _, _, _, c1, _, hk⟩ := H false () false true () () trivial (Or.inl rfl)
      ⟨true, Or.inl rfl, Or.inr rfl⟩ rfl ⟨(), trivial, trivial⟩ trivial trivial
    have : x₁ = «true» := hk
    subst this
    rcases c1 with h | h <;> exact absurd h (by decide)
end Examples.SeamCounter

end Cascade.Organization.Correspondence.AssemblyOrder
