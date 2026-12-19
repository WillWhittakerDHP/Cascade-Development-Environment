import Organization.Correspondence
import Cascade.Assembly

/-!
# A003 (B) — Assembly order as transport exactness

* `tH C₁ C₂ K` — heterogeneous transport `C₁ᵒᵖ ; K ; C₂` (`transR C = tH C C` by `rfl`);
  `push2 f g K` is its graph case (by `rfl`); `Δ Γ` is the diagonal of a family.
* **B1** `assembleThen_iff`, `thenAssemble_iff`, `diag_image`, `thenAssemble_image_iff`:
  `assembleThen = push2 f g (Δ Γ₁ ; K ; Δ Γ₂)` and
  `thenAssemble (image K) = push2 f f (Δ Γ₁) ; push2 f g K ; push2 g g (Δ Γ₂)`.
* **B2** `exact3_iff_order`: release order exactness is three-factor transport exactness.
  `BinCounter.bin_not_exact3`: both binary exactnesses hold, three-factor fails.
  `EmptyCounter.exact3_not_binX`: three-factor holds, binary at `X'` fails.  So the two are
  incomparable.  `exact3_of_binX_chainY`: the *chained* pair implies it;
  `exact3_iff_binX_of_univ`: with `Γ₂ = univ` it is the binary exactness at `X'`.
* **B3** `tH_comp_exact_iff` (binary, generalizes `transR_exact_iff_via`), `tH_comp3_exact_iff`
  (three factors, two middle identifications), `orderC_exact_iff_via`,
  `orderC_exact_iff_explicit`, graph case `orderC_graph_iff_image` (recovers
  `order_exact_iff_image`).  Join-based variant: `joinExact_iff`, `joinExact_of_compExact`,
  `joinExact_iff_compExact_of_functional`, `SeamCounter.join_not_comp` (strict for a seam).
-/

namespace A003.AssemblyOrder
open Cascade.Relational Organization.Incidence Organization.Correspondence Cascade.Assembly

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

theorem transR_eq_tH {A B : Type} (C : A → B → Prop) (R : A → A → Prop) :
    transR C R = tH C C R := rfl

theorem push2_eq_tH {X X' Y Y' : Type} (f : X → X') (g : Y → Y') (K : X → Y → Prop) :
    push2 f g K = tH (fun x x' => f x = x') (fun y y' => g y = y') K := rfl

/-- Left factor `C₁ᵒᵖ ; P`. -/
def LeftH {U U' V : Type} (C : U → U' → Prop) (P : U → V → Prop) (u' : U') (b : V) : Prop :=
  ∃ a, C a u' ∧ P a b
/-- Right factor `S ; C`. -/
def RightH {W Z Z' : Type} (C : Z → Z' → Prop) (S : W → Z → Prop) (c : W) (z' : Z') : Prop :=
  ∃ d, S c d ∧ C d z'

/-! ## B3 general: transport exactness of composites along correspondences -/

section General
variable {U V W Z U' V' W' Z' : Type}

/-- **Binary heterogeneous transport exactness** is `ExchangeVia` with co-participation in the
middle correspondence as the middle identification.  Generalizes
`Organization.Correspondence.transR_exact_iff_via` (all three correspondences equal). -/
theorem tH_comp_exact_iff (Cu : U → U' → Prop) (Cv : V → V' → Prop) (Cw : W → W' → Prop)
    (P : U → V → Prop) (Q : V → W → Prop) :
    (∀ u' w', comp (tH Cu Cv P) (tH Cv Cw Q) u' w' → tH Cu Cw (comp P Q) u' w') ↔
      ExchangeVia (LeftH Cu P) (ShareW Cv) (RightH Cw Q) (tH Cu Cw (comp P Q)) := by
  constructor
  · rintro H u' w' ⟨b', ⟨b, ⟨a, ha, hp⟩, ⟨v', hb, hb'⟩⟩, ⟨c, hq, hc⟩⟩
    exact H u' w' ⟨v', ⟨a, b, ha, hb, hp⟩, ⟨b', c, hb', hc, hq⟩⟩
  · rintro H u' w' ⟨v', ⟨a, b, ha, hb, hp⟩, ⟨b', c, hb', hc, hq⟩⟩
    exact H u' w' ⟨b', ⟨b, ⟨a, ha, hp⟩, ⟨v', hb, hb'⟩⟩, ⟨c, hq, hc⟩⟩

/-- The release theorem is the homogeneous instance. -/
theorem transR_exact_iff_via' {A B : Type} {C : A → B → Prop} {R R' : A → A → Prop} :
    (∀ x z, comp (transR C R) (transR C R') x z → transR C (fun a c => comp R R' a c) x z) ↔
      ExchangeVia (fun x b => ∃ a, C a x ∧ R a b) (ShareW C) (fun b' z => ∃ c, R' b' c ∧ C c z)
        (transR C (fun a c => comp R R' a c)) :=
  tH_comp_exact_iff C C C R R'

/-- **Three-factor transport exactness** is `ExchangeVia` with two middle identifications,
co-participation in `Cv` and in `Cw`. -/
theorem tH_comp3_exact_iff (Cu : U → U' → Prop) (Cv : V → V' → Prop) (Cw : W → W' → Prop)
    (Cz : Z → Z' → Prop) (P : U → V → Prop) (Q : V → W → Prop) (S : W → Z → Prop) :
    (∀ u' z', comp (comp (tH Cu Cv P) (tH Cv Cw Q)) (tH Cw Cz S) u' z' →
        tH Cu Cz (comp (comp P Q) S) u' z') ↔
      ExchangeVia (comp (comp (LeftH Cu P) (ShareW Cv)) Q) (ShareW Cw) (RightH Cz S)
        (tH Cu Cz (comp (comp P Q) S)) := by
  constructor
  · rintro H u' z' ⟨c', ⟨c, ⟨b', ⟨b, ⟨a, ha, hp⟩, ⟨v', hb, hb'⟩⟩, hq⟩, ⟨w', hc, hc'⟩⟩, ⟨d, hs, hd⟩⟩
    exact H u' z' ⟨w', ⟨v', ⟨a, b, ha, hb, hp⟩, ⟨b', c, hb', hc, hq⟩⟩, ⟨c', d, hc', hd, hs⟩⟩
  · rintro H u' z' ⟨w', ⟨v', ⟨a, b, ha, hb, hp⟩, ⟨b', c, hb', hc, hq⟩⟩, ⟨c', d, hc', hd, hs⟩⟩
    exact H u' z' ⟨c', ⟨c, ⟨b', ⟨b, ⟨a, ha, hp⟩, ⟨v', hb, hb'⟩⟩, hq⟩, ⟨w', hc, hc'⟩⟩, ⟨d, hs, hd⟩⟩

end General

/-! ## B1: assembly order as transports -/

section Maps
variable {X Y X' Y' : Type} {f : X → X'} {g : Y → Y'}

/-- **B1 (assemble then redescribe)** is the transport of the three-factor composite. -/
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

/-- **B1 (redescribe then assemble)**, for any coarse compatibility `K'`. -/
theorem thenAssemble_iff (Γ₁ : Set X) (Γ₂ : Set Y) (K' : X' → Y' → Prop) (p : X' × Y') :
    p ∈ thenAssemble f g Γ₁ Γ₂ K' ↔ comp (comp (Δ (f '' Γ₁)) K') (Δ (g '' Γ₂)) p.1 p.2 := by
  obtain ⟨x', y'⟩ := p
  constructor
  · rintro ⟨hx, hy, hk⟩; exact ⟨y', ⟨x', ⟨hx, rfl⟩, hk⟩, ⟨hy, rfl⟩⟩
  · rintro ⟨_, ⟨_, ⟨hx, rfl⟩, hk⟩, ⟨hy, rfl⟩⟩; exact ⟨hx, hy, hk⟩

/-- The diagonal of an image is the image of the diagonal. -/
theorem diag_image (f : X → X') (Γ : Set X) : Δ (f '' Γ) = push2 f f (Δ Γ) := by
  funext a b; apply propext
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, x, rfl, rfl, hx, rfl⟩
  · rintro ⟨x, _, rfl, rfl, hx, rfl⟩; exact ⟨⟨x, hx, rfl⟩, rfl⟩

/-- **B1 (image compatibility)**: redescribing then assembling under the image of `K` is the
composite of the three transports. -/
theorem thenAssemble_image_iff (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop) (p : X' × Y') :
    p ∈ thenAssemble f g Γ₁ Γ₂ (push2 f g K) ↔
      comp (comp (push2 f f (Δ Γ₁)) (push2 f g K)) (push2 g g (Δ Γ₂)) p.1 p.2 := by
  rw [thenAssemble_iff, diag_image, diag_image]

/-! ## B2 -/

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

/-- **B2.** The release's order exactness (with image compatibility) is three-factor transport
exactness. -/
theorem exact3_iff_order {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    Exact3 f g Γ₁ Γ₂ K ↔ thenAssemble f g Γ₁ Γ₂ (push2 f g K) ⊆ assembleThen f g Γ₁ Γ₂ K := by
  constructor
  · intro h p hp
    exact (assembleThen_iff Γ₁ Γ₂ K p).2 (h p.1 p.2 ((thenAssemble_image_iff Γ₁ Γ₂ K p).1 hp))
  · intro h x' y' hc
    exact (assembleThen_iff Γ₁ Γ₂ K (x', y')).1 (h ((thenAssemble_image_iff Γ₁ Γ₂ K (x', y')).2 hc))

/-- Hence (with the release) the two-sided exchange of `order_exact_iff_image`. -/
theorem exact3_iff_exchange {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    Exact3 f g Γ₁ Γ₂ K ↔ ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, ∀ x₀ y₀, f x₀ = f x → g y₀ = g y → K x₀ y₀ →
        ∃ x' ∈ Γ₁, ∃ y' ∈ Γ₂, f x' = f x ∧ g y' = g y ∧ K x' y' := by
  rw [exact3_iff_order]; exact order_exact_iff_image

/-- The chained pair suffices. -/
theorem exact3_of_binX_chainY {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop}
    (h1 : BinX f g Γ₁ K) (h2 : ChainY f g Γ₁ Γ₂ K) : Exact3 f g Γ₁ Γ₂ K := by
  rintro x' y' ⟨m, hm, h3⟩
  exact h2 x' y' ⟨m, h1 x' m hm, h3⟩

/-- With the outside family unrestricted, three-factor exactness is binary exactness at `X'`. -/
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

/-! **B2, counterexample 1**: both binary exactnesses hold, three-factor exactness fails.
`f, g` constant on `Bool`, `Γ₁ = {false}`, `Γ₂ = {true}`, `K = (=)`. -/
namespace BinCounter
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
  have ha : a = false := hx
  have hn : n = true := hy
  have hk' : m = n := hk
  exact absurd (ha.symm.trans (e1.trans (hk'.trans hn))) (by decide)
end BinCounter

/-! **B2, counterexample 2**: three-factor exactness holds (vacuously, `Γ₂ = ∅`), binary exactness
at `X'` fails. -/
namespace EmptyCounter
def f : Bool → Unit := fun _ => ()
def Γ₁ : Set Bool := {false}
def K : Bool → Bool → Prop := fun x _ => x = true

theorem exact3_not_binX : Exact3 f f Γ₁ ∅ K ∧ ¬ BinX f f Γ₁ K := by
  constructor
  · rintro _ _ ⟨_, _, _, _, _, _, hy, _⟩
    exact absurd hy (Set.notMem_empty _)
  · intro h
    have p1 : push2 f f (Δ Γ₁) () () := ⟨false, false, rfl, rfl, rfl, rfl⟩
    have p2 : push2 f f K () () := ⟨true, true, rfl, rfl, rfl⟩
    obtain ⟨a, _, _, _, m, ⟨hx, e1⟩, hk⟩ := h () () ⟨(), p1, p2⟩
    have ha : a = false := hx
    have hm : m = true := hk
    exact absurd (ha.symm.trans (e1.trans hm)) (by decide)
end EmptyCounter

/-! ## B3: assembly order along correspondences -/

section Corr
variable {X Y X' Y' : Type}

/-- Composite-of-transports exactness for assembly along correspondences. -/
def CompExactC (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) : Prop :=
  ∀ x' y', comp (comp (tH C₁ C₁ (Δ Γ₁)) (tH C₁ C₂ K)) (tH C₂ C₂ (Δ Γ₂)) x' y' →
    tH C₁ C₂ (comp (comp (Δ Γ₁) K) (Δ Γ₂)) x' y'

/-- **B3.** Order exactness along correspondences is `ExchangeVia` with `ShareW C₁` and
`ShareW C₂` as the middle identifications. -/
theorem orderC_exact_iff_via (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X)
    (Γ₂ : Set Y) (K : X → Y → Prop) :
    CompExactC C₁ C₂ Γ₁ Γ₂ K ↔
      ExchangeVia (comp (comp (LeftH C₁ (Δ Γ₁)) (ShareW C₁)) K) (ShareW C₂) (RightH C₂ (Δ Γ₂))
        (tH C₁ C₂ (comp (comp (Δ Γ₁) K) (Δ Γ₂))) :=
  tH_comp3_exact_iff C₁ C₁ C₂ C₂ (Δ Γ₁) K (Δ Γ₂)

/-- **B3, explicit form**: a realized `x` in `x''`, co-participating with `x₀`, `K x₀ y₀`, `y₀`
co-participating with a realized `y` in `y''`, can be exchanged for a realized compatible pair in
`(x'', y'')`. -/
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

/-- For graphs, composite-of-transports exactness is the release's order exactness. -/
theorem compExact_graph_iff {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    CompExactC (fun x x' => f x = x') (fun y y' => g y = y') Γ₁ Γ₂ K ↔
      thenAssemble f g Γ₁ Γ₂ (fun x' y' => ∃ x₀ y₀, f x₀ = x' ∧ g y₀ = y' ∧ K x₀ y₀) ⊆
        assembleThen f g Γ₁ Γ₂ K :=
  exact3_iff_order (f := f) (g := g)

/-- **B3, map case recovers `order_exact_iff_image`**: for graphs, the `ExchangeVia` with
`ShareW (graph f)`, `ShareW (graph g)` is exactly the two-sided exchange of the release. -/
theorem orderC_graph_iff_image {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    ExchangeVia (comp (comp (LeftH (fun x x' => f x = x') (Δ Γ₁)) (ShareW (fun x x' => f x = x'))) K)
        (ShareW (fun y y' => g y = y')) (RightH (fun y y' => g y = y') (Δ Γ₂))
        (tH (fun x x' => f x = x') (fun y y' => g y = y') (comp (comp (Δ Γ₁) K) (Δ Γ₂))) ↔
      ∀ x ∈ Γ₁, ∀ y ∈ Γ₂, ∀ x₀ y₀, f x₀ = f x → g y₀ = g y → K x₀ y₀ →
        ∃ x' ∈ Γ₁, ∃ y' ∈ Γ₂, f x' = f x ∧ g y' = g y ∧ K x' y' := by
  rw [← orderC_exact_iff_via, compExact_graph_iff, order_exact_iff_image]

end GraphCase

/-! ### The join-based variant (families transported as sets) -/

section Join
variable {X Y X' Y' : Type}

/-- Existential transport of a family (`Organization.Grain.coarsen`, as a set). -/
def imC (C : X → X' → Prop) (Γ : Set X) : Set X' := {x' | ∃ x ∈ Γ, C x x'}

/-- Assemble, then transport. -/
def assembleThenC (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) : Set (X' × Y') :=
  {p | tH C₁ C₂ (comp (comp (Δ Γ₁) K) (Δ Γ₂)) p.1 p.2}

/-- Transport each family, then assemble under a coarse compatibility. -/
def thenAssembleC (C₁ : X → X' → Prop) (C₂ : Y → Y' → Prop) (Γ₁ : Set X) (Γ₂ : Set Y)
    (K' : X' → Y' → Prop) : Set (X' × Y') :=
  join (imC C₁ Γ₁) (imC C₂ Γ₂) K'

theorem imC_graph (f : X → X') (Γ : Set X) : imC (fun x x' => f x = x') Γ = f '' Γ := rfl

theorem thenAssembleC_graph (f : X → X') (g : Y → Y') (Γ₁ : Set X) (Γ₂ : Set Y)
    (K' : X' → Y' → Prop) :
    thenAssembleC (fun x x' => f x = x') (fun y y' => g y = y') Γ₁ Γ₂ K' =
      thenAssemble f g Γ₁ Γ₂ K' := rfl

theorem assembleThenC_graph (f : X → X') (g : Y → Y') (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) :
    assembleThenC (fun x x' => f x = x') (fun y y' => g y = y') Γ₁ Γ₂ K =
      assembleThen f g Γ₁ Γ₂ K := by
  ext p; exact (assembleThen_iff Γ₁ Γ₂ K p).symm

/-- Join-based order exactness is a fibrewise exchange over each coarse pair. -/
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

/-- The map case of `joinExact_iff` is `order_exact_iff_image` (both sides literally agree). -/
theorem joinExact_graph_iff (f : X → X') (g : Y → Y') (Γ₁ : Set X) (Γ₂ : Set Y)
    (K : X → Y → Prop) :
    thenAssembleC (fun x x' => f x = x') (fun y y' => g y = y') Γ₁ Γ₂
        (tH (fun x x' => f x = x') (fun y y' => g y = y') K) ⊆
      assembleThenC (fun x x' => f x = x') (fun y y' => g y = y') Γ₁ Γ₂ K ↔
    thenAssemble f g Γ₁ Γ₂ (fun x' y' => ∃ x₀ y₀, f x₀ = x' ∧ g y₀ = y' ∧ K x₀ y₀) ⊆
      assembleThen f g Γ₁ Γ₂ K := by
  rw [thenAssembleC_graph, assembleThenC_graph]; rfl

/-- Composite-of-transports exactness implies join-based exactness. -/
theorem joinExact_of_compExact {C₁ : X → X' → Prop} {C₂ : Y → Y' → Prop} {Γ₁ : Set X}
    {Γ₂ : Set Y} {K : X → Y → Prop} (h : CompExactC C₁ C₂ Γ₁ Γ₂ K) :
    thenAssembleC C₁ C₂ Γ₁ Γ₂ (tH C₁ C₂ K) ⊆ assembleThenC C₁ C₂ Γ₁ Γ₂ K := by
  rw [joinExact_iff]
  intro x' y' x hx hxc y hy hyc x₀ y₀ h1 h2 hk
  exact (orderC_exact_iff_explicit C₁ C₂ Γ₁ Γ₂ K).1 h x' y' x x₀ y₀ y hx hxc ⟨x', hxc, h1⟩ hk
    ⟨y', h2, hyc⟩ hy hyc

/-- A correspondence is functional if each fine element lies in at most one coarse element. -/
def Functional (C : X → X' → Prop) : Prop := ∀ x a b, C x a → C x b → a = b

/-- **For functional correspondences (partial maps) the two notions coincide.** -/
theorem joinExact_iff_compExact_of_functional {C₁ : X → X' → Prop} {C₂ : Y → Y' → Prop}
    (hf₁ : Functional C₁) (hf₂ : Functional C₂) {Γ₁ : Set X} {Γ₂ : Set Y} {K : X → Y → Prop} :
    thenAssembleC C₁ C₂ Γ₁ Γ₂ (tH C₁ C₂ K) ⊆ assembleThenC C₁ C₂ Γ₁ Γ₂ K ↔
      CompExactC C₁ C₂ Γ₁ Γ₂ K := by
  refine ⟨fun H => ?_, joinExact_of_compExact⟩
  rw [joinExact_iff] at H
  rw [orderC_exact_iff_explicit]
  rintro x'' y'' x x₀ y₀ y hx hxc ⟨x', h1, h2⟩ hk ⟨y', h3, h4⟩ hy hyc
  obtain rfl := hf₁ x x'' x' hxc h1
  obtain rfl := hf₂ y y'' y' hyc h4
  exact H x'' y'' x hx hxc y hy hyc x₀ y₀ h2 h3 hk

end Join

/-! **A seam separates the two**: `X = Bool` with `false` the seam portion (in regions `false`
and `true`) and `true` only in region `true`; all of `X` realized; one-point outside; `K x _ :=
x = true`.  Join-based exactness holds; composite exactness fails at region `false`, reached by
the seam. -/
namespace SeamCounter
def C₁ : Bool → Bool → Prop := fun x x' => x = false ∨ x' = true
def C₂ : Unit → Unit → Prop := fun _ _ => True
def K : Bool → Unit → Prop := fun x _ => x = true

theorem join_not_comp :
    thenAssembleC C₁ C₂ Set.univ Set.univ (tH C₁ C₂ K) ⊆ assembleThenC C₁ C₂ Set.univ Set.univ K ∧
      ¬ CompExactC C₁ C₂ Set.univ Set.univ K := by
  constructor
  · rw [joinExact_iff]
    intro x' y' x _ hxc y _ _ x₀ y₀ h1 _ hk
    have hx₀ : x₀ = true := hk
    subst hx₀
    have hx' : x' = true := by
      rcases h1 with h | h
      · exact absurd h (by decide)
      · exact h
    subst hx'
    exact ⟨true, trivial, (), trivial, Or.inr rfl, trivial, rfl⟩
  · rw [orderC_exact_iff_explicit]
    intro H
    obtain ⟨x₁, _, _, _, c1, _, hk⟩ := H false () false true () () trivial (Or.inl rfl)
      ⟨true, Or.inl rfl, Or.inr rfl⟩ rfl ⟨(), trivial, trivial⟩ trivial trivial
    have : x₁ = true := hk
    subst this
    rcases c1 with h | h <;> exact absurd h (by decide)
end SeamCounter

end A003.AssemblyOrder
