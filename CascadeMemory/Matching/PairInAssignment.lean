import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Defs.Unbundled

/-!
# A pair used by some assignment

Each source `x` has a finite set `N x` of allowed targets.  An allowed pair `a ↦ b` extends to an assignment of all
sources exactly when Hall's condition holds for the other sources with `b` removed.  If the sources are finite in number
and have an assignment at all, this is also when the pair lies in a maximum matching; if they have none, a pair can lie
in a maximum matching and not extend.  `possible_iff_hall_remainder` treats bijections.
-/

set_option autoImplicit false

namespace Cascade.Matching

variable {A B : Type*}

theorem exists_through_iff_hall [DecidableEq B] (N : A → Finset B) (a : A) (b : B) :
    (∃ f : A → B, Function.Injective f ∧ (∀ x, f x ∈ N x) ∧ f a = b) ↔
      b ∈ N a ∧ ∀ s : Finset A, a ∉ s → s.card ≤ ((s.biUnion N).erase b).card := by
  classical
  constructor
  · rintro ⟨f, hf, h, rfl⟩
    refine ⟨h a, fun s hs => ?_⟩
    rw [← Finset.card_image_of_injective s hf]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_erase.2 ⟨fun e => hs (hf e ▸ hx), Finset.mem_biUnion.2 ⟨x, hx, h x⟩⟩
  · rintro ⟨hb, h⟩
    obtain ⟨g, hg, hN⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      fun x : {x // x ≠ a} => (N x).erase b).1 fun s => by
        have := h (s.map (Function.Embedding.subtype _)) (by simp)
        rw [Finset.card_map] at this
        convert this using 2
        ext y; simp; tauto
    refine ⟨fun x => if hx : x = a then b else g ⟨x, hx⟩, fun x y e => ?_, fun x => ?_, by simp⟩
    · have hne := fun z => (Finset.mem_erase.1 (hN z)).1
      by_cases hx : x = a <;> by_cases hy : y = a <;> simp only [hx, hy, dite_true, dite_false] at e ⊢
      · exact absurd e.symm (hne _)
      · exact absurd e (hne _)
      · exact congrArg Subtype.val (hg e)
    · by_cases hx : x = a
      · simpa [hx] using hb
      · simpa [hx] using (Finset.mem_erase.1 (hN ⟨x, hx⟩)).2

/-- A set of allowed pairs, no two sharing a source or a target. -/
def IsPartialAssignment (N : A → Finset B) (M : Finset (A × B)) : Prop :=
  (∀ p ∈ M, p.2 ∈ N p.1) ∧ Set.InjOn Prod.fst (M : Set (A × B)) ∧ Set.InjOn Prod.snd (M : Set (A × B))

theorem exists_through_iff_maximum [Fintype A] {N : A → Finset B}
    (h : ∃ f : A → B, Function.Injective f ∧ ∀ x, f x ∈ N x) (a : A) (b : B) :
    (∃ f : A → B, Function.Injective f ∧ (∀ x, f x ∈ N x) ∧ f a = b) ↔
      ∃ M, MaximalFor (IsPartialAssignment N) Finset.card M ∧ (a, b) ∈ M := by
  classical
  have le : ∀ M, IsPartialAssignment N M → M.card ≤ Fintype.card A := fun M hM => by
    rw [← Finset.card_image_of_injOn hM.2.1]; exact Finset.card_le_univ _
  have graph : ∀ f : A → B, Function.Injective f → (∀ x, f x ∈ N x) →
      IsPartialAssignment N (Finset.univ.image fun x => (x, f x)) ∧
        (Finset.univ.image fun x => (x, f x)).card = Fintype.card A := fun f hf hN =>
    ⟨⟨by simpa using hN, by intro p; simp +contextual [Prod.ext_iff], by
      rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq e
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, Prod.mk.injEq] at hp hq e
      grind [Function.Injective]⟩, Finset.card_image_of_injective _ fun _ _ e => congrArg Prod.fst e⟩
  constructor
  · rintro ⟨f, hf, hN, rfl⟩
    obtain ⟨hp, hc⟩ := graph f hf hN
    exact ⟨_, ⟨hp, fun M hM _ => (le M hM).trans hc.ge⟩, by simp⟩
  · rintro ⟨M, ⟨hM, hmax⟩, hab⟩
    obtain ⟨f, hf, hN⟩ := h
    obtain ⟨hp, hc⟩ := graph f hf hN
    have hcard : (M.image Prod.fst).card = Fintype.card A := by
      rw [Finset.card_image_of_injOn hM.2.1]
      exact (le M hM).antisymm (hc ▸ (le_total _ _).elim id (hmax hp))
    have hall : ∀ x, ∃ y, (x, y) ∈ M := fun x => by
      have := (Finset.card_eq_iff_eq_univ _).1 hcard
      simpa using this.ge (Finset.mem_univ x)
    choose g hg using hall
    exact ⟨g, fun x y e => congrArg Prod.fst (hM.2.2 (hg x) (hg y) e), fun x => hM.1 _ (hg x),
      congrArg Prod.snd (hM.2.1 (hg a) hab rfl)⟩

theorem maximum_not_extends :
    let N : Bool → Finset Unit := fun _ => Finset.univ
    MaximalFor (IsPartialAssignment N) Finset.card {(true, ())} ∧ ¬ ∃ f : Bool → Unit, Function.Injective f := by
  refine ⟨⟨⟨by simp, by simp, by simp⟩, fun M hM _ => ?_⟩, fun ⟨f, hf⟩ => absurd (@hf true false rfl) (by decide)⟩
  rw [← Finset.card_image_of_injOn hM.2.2]
  exact Finset.card_le_univ _

end Cascade.Matching
