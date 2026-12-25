import CascadeMemory.Settling.Obstructions.AdversarySystems
import CascadeMemory.Settling.Strategies.FreeAccess

/-!
# Settling within an allowance from explicit tables

With a response available, a strategy settling a family within `n` readings needs only the nodes some case of the
family enters: there are at most `|Γ| · n` of them (`exists_settles_encard_nodes_le`).

Set cover is a case of settling: with the elements and one extra point as cases, "is it the extra point?" as demand and
membership in the sets as tests, the family is settleable within `n` readings iff at most `n` of the accessible sets
cover (`settleable_isNone_iff_cover`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

open Settling Remedies
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

/-- The internal nodes of a strategy, named by the outcomes that lead to them. -/
def nodes : Tree ι O Y → Set (List O)
  | .done _ => ∅
  | .ask _ k => insert [] (⋃ o, (o :: ·) '' nodes (k o))

/-- The outcomes read along the branch `x` follows. -/
def trace (t : ι → X → O) : Tree ι O Y → X → List O
  | .done _, _ => []
  | .ask i k, x => t i x :: trace t (k (t i x)) x

open Classical in
/-- Replace by a stop every subtree that no case of `Γ` enters. -/
noncomputable def prune [Nonempty Y] (t : ι → X → O) : Tree ι O Y → Set X → Tree ι O Y
  | .done y, _ => .done y
  | .ask i k, Γ => if Γ.Nonempty then .ask i fun o => prune t (k o) (cell t Γ i o) else .done (Classical.arbitrary Y)

section

variable [Nonempty Y] {R : X → Y → Prop} {t : ι → X → O} {A : Set ι}

theorem prune_spec : ∀ (σ : Tree ι O Y) (n : ℕ) (Γ : Set X), σ.Within A n → settles R t σ Γ →
    (prune t σ Γ).Within A n ∧ settles R t (prune t σ Γ) Γ ∧
      ∀ p ∈ nodes (prune t σ Γ), ∃ x ∈ Γ, p.length < (trace t (prune t σ Γ) x).length ∧
        (trace t (prune t σ Γ) x).take p.length = p
  | .done y, _, _, hw, hs => ⟨hw, hs, fun _ h => h.elim⟩
  | .ask i k, 0, _, hw, _ => hw.elim
  | .ask i k, n + 1, Γ, hw, hs => by
    by_cases hΓ : Γ.Nonempty
    · have ih o := prune_spec (k o) n (cell t Γ i o) (hw.2 o) (hs o)
      simp only [prune, if_pos hΓ]
      refine ⟨⟨hw.1, fun o => (ih o).1⟩, fun o => (ih o).2.1, ?_⟩
      rintro _ (rfl | ⟨_, ⟨o, rfl⟩, q, hq, rfl⟩)
      · obtain ⟨x, hx⟩ := hΓ; exact ⟨x, hx, by simp [trace]⟩
      · obtain ⟨x, ⟨hx, rfl⟩, h1, h2⟩ := (ih _).2.2 q hq
        exact ⟨x, hx, by simpa [trace] using h1, by simpa [trace] using h2⟩
    · simp only [prune, if_neg hΓ]
      exact ⟨trivial, fun x hx => (hΓ ⟨x, hx⟩).elim, fun _ h => h.elim⟩

omit [Nonempty Y] in
theorem length_trace_le (x : X) : ∀ (σ : Tree ι O Y) (n : ℕ), σ.Within A n → (trace t σ x).length ≤ n
  | .done _, _, _ => Nat.zero_le _
  | .ask _ _, 0, hw => hw.elim
  | .ask i k, n + 1, hw => by simpa [trace] using length_trace_le x (k (t i x)) n (hw.2 _)

theorem exists_settles_encard_nodes_le {n : ℕ} {Γ : Set X} (h : Settleable R t A n Γ) :
    ∃ σ : Tree ι O Y, σ.Within A n ∧ settles R t σ Γ ∧
      (∀ p ∈ nodes σ, ∃ x ∈ Γ, p <+: trace t σ x) ∧ (nodes σ).encard ≤ Γ.encard * n := by
  obtain ⟨σ, hw, hs⟩ := h
  obtain ⟨hw', hs', hp⟩ := prune_spec σ n Γ hw hs
  have hsub : nodes (prune t σ Γ) ⊆
      (fun q : X × ℕ => (trace t (prune t σ Γ) q.1).take q.2) '' (Γ ×ˢ ↑(Finset.range n)) := fun p hp' => by
    obtain ⟨x, hx, h1, h2⟩ := hp p hp'
    exact ⟨(x, p.length), ⟨hx, by simpa using h1.trans_le (length_trace_le x _ n hw')⟩, h2⟩
  refine ⟨_, hw', hs', fun p hp' => ?_, (Set.encard_le_encard hsub).trans ((Set.encard_image_le _ _).trans ?_)⟩
  · obtain ⟨x, hx, -, h2⟩ := hp p hp'
    exact ⟨x, hx, List.prefix_iff_eq_take.2 h2.symm⟩
  · rw [Set.encard_prod, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

end

theorem settleable_isNone_iff_cover {U : Type} (S : ι → Set U) (A : Set ι) (n : ℕ) :
    Settleable (fun x b => Option.isNone x = b) (fun j (x : Option U) => ∃ u, x = some u ∧ u ∈ S j) A n Set.univ ↔
      ∃ B : Finset ι, ↑B ⊆ A ∧ B.card ≤ n ∧ ∀ u, ∃ j ∈ B, u ∈ S j := by
  classical
  set t := fun j (x : Option U) => ∃ u, x = some u ∧ u ∈ S j
  constructor
  · suffices ∀ n (Γ : Set (Option U)), none ∈ Γ → Settleable (fun x b => Option.isNone x = b) t A n Γ →
        ∃ B : Finset ι, ↑B ⊆ A ∧ B.card ≤ n ∧ ∀ u, some u ∈ Γ → ∃ j ∈ B, u ∈ S j from
      fun h => (this n _ trivial h).imp fun B ⟨h1, h2, h3⟩ => ⟨h1, h2, fun u => h3 u trivial⟩
    intro n
    induction n with
    | zero =>
      intro Γ hΓ h
      obtain ⟨b, hb⟩ := (Settling.settleable_zero_iff ..).1 h
      exact ⟨∅, by simp, by simp, fun u hu => absurd ((hb _ hu).trans (hb _ hΓ).symm) (by simp)⟩
    | succ n ih =>
      intro Γ hΓ h
      rcases (Settling.settleable_succ_iff ..).1 h with ⟨b, hb⟩ | ⟨j, hj, h⟩
      · exact ⟨∅, by simp, by simp, fun u hu => absurd ((hb _ hu).trans (hb _ hΓ).symm) (by simp)⟩
      obtain ⟨B, hBA, hBn, hB⟩ := ih _ (show none ∈ cell t Γ j (t j none) from ⟨hΓ, rfl⟩) (h (t j none))
      refine ⟨insert j B, by simpa [Set.insert_subset_iff] using ⟨hj, hBA⟩, (Finset.card_insert_le _ _).trans
        (by omega), fun u hu => ?_⟩
      by_cases huj : u ∈ S j
      · exact ⟨j, Finset.mem_insert_self _ _, huj⟩
      · obtain ⟨i, hi, hu⟩ := hB u ⟨hu, by simp [t, huj]⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hu⟩
  · rintro ⟨B, hBA, hBn, hB⟩
    refine settleable_mono _ _ subset_rfl (by simpa using hBn) subset_rfl
      (FreeAccess.settleable_readAll _ t A B.toList (fun i hi => hBA (by simpa using hi)) _ fun x _ => ⟨x.isNone, ?_⟩)
    intro x' _ hag
    cases x with
    | none =>
      cases x' with
      | none => rfl
      | some u => obtain ⟨j, hj, hu⟩ := hB u; simpa [t, hu] using hag j (by simpa using hj)
    | some u =>
      obtain ⟨j, hj, hu⟩ := hB u
      have := hag j (by simpa using hj)
      cases x' <;> simp_all [t]

end Cascade.Settling.Obstructions
