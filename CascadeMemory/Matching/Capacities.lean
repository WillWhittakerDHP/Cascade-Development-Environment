import CascadeMemory.Assembly.Surgery.DifunctionalReplacement
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Embedding.Basic

/-!
# Assignments with capacities, and relations realized by agreement of parts

`capacity_iff_hall` follows from Mathlib's `Finset.all_card_le_biUnion_card_iff_exists_injective`, applied to as many
copies of each target as it has capacity.  `Cascade.Matching.Assignment` treats capacity one.

In `realized_iff_cover` the ends `A`, `C` have parts `X`, `Y`, attached by maps, and parts carry labels.  When every
end has one part this is agreement of two readouts (`Cascade.Assembly.eqRep_iff_difunctional`).
-/

namespace Cascade.Matching.Capacities

section Hall
variable {A B : Type*} [DecidableEq B]

theorem capacity_iff_hall (N : A → Finset B) (cap : B → ℕ) :
    (∃ f : A → B, (∀ a, f a ∈ N a) ∧ ∀ (s : Finset A) (b : B), (s.filter (f · = b)).card ≤ cap b) ↔
      ∀ s : Finset A, s.card ≤ ∑ b ∈ s.biUnion N, cap b := by
  classical
  constructor
  · rintro ⟨f, hN, hc⟩ s
    calc s.card = ∑ b ∈ s.biUnion N, (s.filter (f · = b)).card :=
          Finset.card_eq_sum_card_fiberwise fun a ha => Finset.mem_biUnion.2 ⟨a, ha, hN a⟩
      _ ≤ _ := Finset.sum_le_sum fun b _ => hc s b
  · intro h
    -- give every target as many copies as it has capacity
    let t : A → Finset (Σ b, Fin (cap b)) := fun a => (N a).sigma fun _ => Finset.univ
    have ht : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
      intro s
      have e : s.biUnion t = (s.biUnion N).sigma fun _ => Finset.univ := by
        ext ⟨b, i⟩; simp [t]
      rw [e, Finset.card_sigma]
      simpa using h s
    obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 ht
    refine ⟨fun a => (g a).1, fun a => (Finset.mem_sigma.1 (hgt a)).1, fun s b => ?_⟩
    calc (s.filter fun a => (g a).1 = b).card
        = ((s.filter fun a => (g a).1 = b).image g).card :=
          (Finset.card_image_of_injective _ hg).symm
      _ ≤ (Finset.univ.map (Function.Embedding.sigmaMk (β := fun b => Fin (cap b)) b)).card := by
          refine Finset.card_le_card fun p hp => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
          obtain rfl := (Finset.mem_filter.1 ha).2
          exact Finset.mem_map.2 ⟨(g a).2, Finset.mem_univ _, rfl⟩
      _ = cap b := by simp

end Hall

section Labels
universe a c x y
variable {A : Type a} {C : Type c} {X : Type x} {Y : Type y}

theorem realized_iff_cover (p : X → A) (q : Y → C) (T : A → C → Prop) :
    (∃ (U : Type (max x y)) (l : X → U) (r : Y → U),
        ∀ a c, T a c ↔ ∃ x y, p x = a ∧ q y = c ∧ l x = r y) ↔
      ∃ (I : Type (max x y)) (L : I → Set A) (K : I → Set C),
        (∀ a c, T a c ↔ ∃ i, a ∈ L i ∧ c ∈ K i) ∧
        (∀ a, Nonempty ({i // a ∈ L i} ↪ {x // p x = a})) ∧
        ∀ c, Nonempty ({i // c ∈ K i} ↪ {y // q y = c}) := by
  classical
  constructor
  · rintro ⟨U, l, r, h⟩
    refine ⟨U, fun u => {a | ∃ x, p x = a ∧ l x = u}, fun u => {c | ∃ y, q y = c ∧ r y = u},
      fun a c => (h a c).trans ⟨?_, ?_⟩, fun a => ?_, fun c => ?_⟩
    · rintro ⟨x, y, hx, hy, e⟩
      exact ⟨l x, ⟨x, hx, rfl⟩, ⟨y, hy, e.symm⟩⟩
    · rintro ⟨u, ⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
      exact ⟨x, y, hx, hy, e.symm⟩
    · choose f hf using fun i : {u // ∃ x, p x = a ∧ l x = u} => i.2
      exact ⟨⟨fun i => ⟨f i, (hf i).1⟩, fun i j e => Subtype.ext
        ((hf i).2.symm.trans ((congrArg l (congrArg Subtype.val e)).trans (hf j).2))⟩⟩
    · choose f hf using fun i : {u // ∃ y, q y = c ∧ r y = u} => i.2
      exact ⟨⟨fun i => ⟨f i, (hf i).1⟩, fun i j e => Subtype.ext
        ((hf i).2.symm.trans ((congrArg r (congrArg Subtype.val e)).trans (hf j).2))⟩⟩
  · rintro ⟨I, L, K, hT, hL, hK⟩
    -- a part chosen for a rectangle shows that rectangle; every other part shows itself
    let l : X → I ⊕ (X ⊕ Y) := fun x =>
      if h : ∃ i : {i // p x ∈ L i}, ((hL (p x)).some i).1 = x then .inl h.choose.1 else .inr (.inl x)
    let r : Y → I ⊕ (X ⊕ Y) := fun y =>
      if h : ∃ i : {i // q y ∈ K i}, ((hK (q y)).some i).1 = y then .inl h.choose.1 else .inr (.inr y)
    have hl : ∀ a i (h : a ∈ L i), l ((hL a).some ⟨i, h⟩).1 = .inl i := by
      intro a i h
      obtain ⟨x, hx⟩ : ∃ x, x = (hL a).some ⟨i, h⟩ := ⟨_, rfl⟩
      rw [← hx]
      obtain ⟨x, rfl⟩ := x
      have ex : ∃ j : {i // p x ∈ L i}, ((hL (p x)).some j).1 = x :=
        ⟨⟨i, h⟩, (congrArg Subtype.val hx).symm⟩
      have : ex.choose = ⟨i, h⟩ :=
        (hL (p x)).some.injective (Subtype.ext (ex.choose_spec.trans (congrArg Subtype.val hx)))
      simp only [l, dite_eq_left ex, this]
    have hr : ∀ c i (h : c ∈ K i), r ((hK c).some ⟨i, h⟩).1 = .inl i := by
      intro c i h
      obtain ⟨y, hy⟩ : ∃ y, y = (hK c).some ⟨i, h⟩ := ⟨_, rfl⟩
      rw [← hy]
      obtain ⟨y, rfl⟩ := y
      have ex : ∃ j : {i // q y ∈ K i}, ((hK (q y)).some j).1 = y :=
        ⟨⟨i, h⟩, (congrArg Subtype.val hy).symm⟩
      have : ex.choose = ⟨i, h⟩ :=
        (hK (q y)).some.injective (Subtype.ext (ex.choose_spec.trans (congrArg Subtype.val hy)))
      simp only [r, dite_eq_left ex, this]
    refine ⟨I ⊕ (X ⊕ Y), l, r, fun a c => (hT a c).trans ⟨?_, ?_⟩⟩
    · rintro ⟨i, ha, hc⟩
      exact ⟨_, _, ((hL a).some ⟨i, ha⟩).2, ((hK c).some ⟨i, hc⟩).2, (hl a i ha).trans (hr c i hc).symm⟩
    · rintro ⟨x, y, rfl, rfl, e⟩
      by_cases h1 : ∃ i : {i // p x ∈ L i}, ((hL (p x)).some i).1 = x
      · by_cases h2 : ∃ i : {i // q y ∈ K i}, ((hK (q y)).some i).1 = y
        · simp only [l, r, dite_eq_left h1, dite_eq_left h2, Sum.inl.injEq] at e
          exact ⟨h1.choose.1, h1.choose.2, e ▸ h2.choose.2⟩
        · simp only [l, r, dite_eq_left h1, dite_eq_right h2, reduceCtorEq] at e
      · by_cases h2 : ∃ i : {i // q y ∈ K i}, ((hK (q y)).some i).1 = y
        · simp only [l, r, dite_eq_right h1, dite_eq_left h2, reduceCtorEq] at e
        · simp only [l, r, dite_eq_right h1, dite_eq_right h2, Sum.inr.injEq, reduceCtorEq] at e

open Cascade.Assembly Cascade.Assembly.Surgery.DifunctionalReplacement in
theorem replaceable_iff_cover {A C X Y : Type} (p : X → A) (q : Y → C) (K : X → Y → Prop) :
    Replaceable (fun a x => p x = a) K (fun y c => q y = c) ↔
      ∃ (I : Type) (L : I → Set A) (M : I → Set C),
        (∀ a c, Seen (fun a x => p x = a) K (fun y c => q y = c) a c ↔ ∃ i, a ∈ L i ∧ c ∈ M i) ∧
        (∀ a, Nonempty ({i // a ∈ L i} ↪ {x // p x = a})) ∧
        ∀ c, Nonempty ({i // c ∈ M i} ↪ {y // q y = c}) := by
  rw [← realized_iff_cover p q]
  constructor
  · rintro ⟨D, hD, h⟩
    obtain ⟨U, l, r, e⟩ := (eqRep_iff_difunctional D).2 hD
    refine ⟨U, l, r, fun a c => (h a c).symm.trans ?_⟩
    simp only [Seen, e]
    exact ⟨fun ⟨x, y, a, b, c⟩ => ⟨x, y, a, c, b⟩, fun ⟨x, y, a, b, c⟩ => ⟨x, y, a, c, b⟩⟩
  · rintro ⟨U, l, r, h⟩
    refine ⟨fun x y => l x = r y, (eqRep_iff_difunctional _).1 ⟨U, l, r, fun _ _ => Iff.rfl⟩,
      fun a c => ((h a c).trans ?_).symm⟩
    exact ⟨fun ⟨x, y, a, b, c⟩ => ⟨x, y, a, c, b⟩, fun ⟨x, y, a, b, c⟩ => ⟨x, y, a, c, b⟩⟩

end Labels

namespace Examples.Corner

/-- All pairs of ends but `(false, false)`. -/
def T (a c : Bool) : Prop := a = true ∨ c = true

theorem not_one_part : ¬ ∃ (U : Type) (l r : Bool → U), ∀ a c, T a c ↔ l a = r c := by
  rintro ⟨U, l, r, h⟩
  have h1 := (h false true).1 (.inr rfl)
  have h2 := (h true true).1 (.inl rfl)
  have h3 := (h true false).1 (.inl rfl)
  simpa [T] using (h false false).2 (h1.trans (h2.symm.trans h3))

theorem two_parts : ∃ (l r : Option Bool → Fin 3),
    ∀ a c, T a c ↔ ∃ x y : Option Bool, x.isSome = a ∧ y.isSome = c ∧ l x = r y := by
  refine ⟨fun | none => 0 | some false => 1 | some true => 2,
    fun | none => 1 | some false => 0 | some true => 2, ?_⟩
  unfold T
  decide

end Examples.Corner

end Cascade.Matching.Capacities
