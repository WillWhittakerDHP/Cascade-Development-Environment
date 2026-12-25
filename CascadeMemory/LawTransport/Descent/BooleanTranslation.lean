import CascadeMemory.LawTransport.Descent.Algebra
import CascadeMemory.LawTransport.Descent.DefinableTranslation
import Mathlib.Order.BooleanSubalgebra

/-!
# Translation by Boolean combinations of view-wise predicates

By `exists_translation_iff` a law has a translation in a supplied language of coarse sets iff it descends and a member
of the language cuts the lawful coarse family out of the coarse family. For conjunctions of view-wise predicates the
second condition is the hull condition of `relLocal_iff`. For Boolean combinations it is constancy on fibres: of
finite colourings of finitely many views when the combinations are finite (`exists_boolean_iff`), of the joint view
when arbitrary unions and intersections are allowed (`exists_completeBoolean_iff`; complements add nothing, since the
complement of a view-wise predicate is one). A disjunction of part checks need not be a conjunction of them
(`disjunction_not_local`), and equality of two coordinates in `ℕ` is no finite Boolean combination of them
(`diagonal_not_boolean`).
-/

set_option autoImplicit false

namespace Cascade.LawTransport

open Set

variable {Y ι : Type*} {Z : ι → Type*}

/-- The predicates read through one view. -/
def viewChecks (π : ∀ u, Y → Z u) : Set (Set Y) := {S | ∃ u A, S = π u ⁻¹' A}

theorem exists_boolean_iff (π : ∀ u, Y → Z u) (Ω K : Set Y) :
    (∃ S ∈ BooleanSubalgebra.closure (viewChecks π), ∀ y ∈ Ω, y ∈ K ↔ y ∈ S) ↔
      ∃ (F : Finset ι) (n : ℕ) (c : ∀ u, Z u → Fin n), Descends Ω (fun y (u : F) => c u (π u y)) K := by
  classical
  constructor
  · rintro ⟨S, hS, h⟩
    suffices H : ∃ (F : Finset ι) (n : ℕ) (c : ∀ u, Z u → Fin n), Descends univ (fun y (u : F) => c u (π u y)) S by
      obtain ⟨F, n, c, S', h'⟩ := H
      exact ⟨F, n, c, S', fun y hy => (h y hy).trans (h' y trivial)⟩
    clear h
    induction hS using BooleanSubalgebra.closure_bot_sup_induction with
    | mem _ hx =>
      obtain ⟨u, A, rfl⟩ := hx
      refine ⟨{u}, 2, fun v z => if ∃ e : v = u, e ▸ z ∈ A then 1 else 0, (descends_iff_fibre ..).2 ?_⟩
      intro y _ y' _ e
      have := congrFun e ⟨u, by simp⟩
      by_cases h1 : π u y ∈ A <;> by_cases h2 : π u y' ∈ A <;> simp_all
    | bot => exact ⟨∅, 1, fun _ _ => 0, ∅, fun _ _ => Iff.rfl⟩
    | compl _ _ h => obtain ⟨F, n, c, h⟩ := h; exact ⟨F, n, c, descends_compl h⟩
    | sup S _ T _ h h' =>
      obtain ⟨F, n, c, h⟩ := h
      obtain ⟨F', n', c', h'⟩ := h'
      refine ⟨F ∪ F', n * n', fun u z => finProdFinEquiv (c u z, c' u z), (descends_iff_fibre ..).2 ?_⟩
      intro y hy y' hy' e
      have e u (hu : u ∈ F ∪ F') : c u (π u y) = c u (π u y') ∧ c' u (π u y) = c' u (π u y') := by
        simpa using congrFun e ⟨u, hu⟩
      exact or_congr
        ((descends_iff_fibre ..).1 h y hy y' hy' (funext fun u => (e u (Finset.mem_union_left _ u.2)).1))
        ((descends_iff_fibre ..).1 h' y hy y' hy' (funext fun u => (e u (Finset.mem_union_right _ u.2)).2))
  · rintro ⟨F, n, c, h⟩
    let t (p : F × Fin n) : Set Y := π p.1 ⁻¹' (c p.1 ⁻¹' {p.2})
    refine (definable_descends_iff (𝓛 := BooleanSubalgebra.closure (viewChecks π)) BooleanSubalgebra.bot_mem
      BooleanSubalgebra.top_mem (fun _ h _ h' => BooleanSubalgebra.inf_mem h h')
      (fun _ h _ h' => BooleanSubalgebra.sup_mem h h') Ω id K).2 ⟨range t, finite_range t, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      exact BooleanSubalgebra.subset_closure ⟨_, _, rfl⟩
    · exact fun y hy hK y' hy' e => ((descends_iff_fibre ..).1 h y hy y' hy'
        (funext fun u => (e _ ⟨(u, c u (π u y)), rfl⟩ rfl).symm)).1 hK

theorem exists_completeBoolean_iff (π : ∀ u, Y → Z u) (Ω K : Set Y) :
    (∃ S, (∀ 𝓛 : Set (Set Y), viewChecks π ⊆ 𝓛 → (∀ s ⊆ 𝓛, ⋃₀ s ∈ 𝓛) → (∀ s ⊆ 𝓛, ⋂₀ s ∈ 𝓛) → S ∈ 𝓛) ∧
      ∀ y ∈ Ω, y ∈ K ↔ y ∈ S) ↔ Descends Ω (fun y u => π u y) K := by
  constructor
  · rintro ⟨S, hS, h⟩
    obtain ⟨S', h'⟩ : Descends univ (fun y u => π u y) S := by
      refine hS {S | Descends univ (fun y u => π u y) S} ?_ (fun s hs => ?_) (fun s hs => ?_)
      · rintro _ ⟨u, A, rfl⟩; exact ⟨{z | z u ∈ A}, fun _ _ => Iff.rfl⟩
      · rw [sUnion_eq_iUnion]; exact descends_iUnion fun i => hs i.2
      · rw [sInter_eq_iInter]; exact descends_iInter fun i => hs i.2
    exact ⟨S', fun y hy => (h y hy).trans (h' y trivial)⟩
  · intro h
    refine ⟨⋃₀ ((fun k => ⋂₀ range fun u => π u ⁻¹' {π u k}) '' (Ω ∩ K)), fun 𝓛 hv hU hI => hU _ ?_, fun y hy => ?_⟩
    · rintro _ ⟨k, -, rfl⟩
      exact hI _ (range_subset_iff.2 fun u => hv ⟨u, _, rfl⟩)
    · refine ⟨fun hK => ⟨_, ⟨y, ⟨hy, hK⟩, rfl⟩, by simp⟩, ?_⟩
      rintro ⟨_, ⟨k, ⟨hk, hK⟩, rfl⟩, e⟩
      exact ((descends_iff_fibre ..).1 h k hk y hy (funext fun u => (e _ ⟨u, rfl⟩).symm)).1 hK

theorem disjunction_not_local : let K : Set (Bool × Bool) := {p | p.1 = false ∨ p.2 = false}
    K ∈ BooleanSubalgebra.closure (viewChecks (marginals Bool Bool)) ∧ ¬ Local (marginals Bool Bool) K := by
  have h₁ : {p : Bool × Bool | p.1 = false} ∈ viewChecks (marginals Bool Bool) :=
    ⟨false, {.inl false}, by ext; simp [marginals]⟩
  have h₂ : {p : Bool × Bool | p.2 = false} ∈ viewChecks (marginals Bool Bool) :=
    ⟨true, {.inr false}, by ext; simp [marginals]⟩
  refine ⟨BooleanSubalgebra.sup_mem (BooleanSubalgebra.subset_closure h₁) (BooleanSubalgebra.subset_closure h₂),
    fun h => ?_⟩
  have := hull_least _ h Subset.rfl (show (true, true) ∈ _ by
    rw [hull_marginals]; exact ⟨⟨(true, false), by simp⟩, ⟨(false, true), by simp⟩⟩)
  simp at this

theorem diagonal_not_boolean : ¬ ∃ S ∈ BooleanSubalgebra.closure (viewChecks (marginals ℕ ℕ)),
    ∀ p ∈ univ, p ∈ {p : ℕ × ℕ | p.1 = p.2} ↔ p ∈ S := by
  rw [exists_boolean_iff]
  rintro ⟨F, n, c, h⟩
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℕ => c false (.inl m)
  refine hab.symm (((descends_iff_fibre ..).1 h (a, a) trivial (b, a) trivial (funext fun u => ?_)).1 rfl)
  obtain ⟨_ | _, _⟩ := u
  · exact e
  · rfl

end Cascade.LawTransport
