import CascadeMemory.Excursion.Pooling.OneExcursion

/-!
# For which route questions the union of a family is exact

Among the classes "at most `m` excursions", union pooling is exact on all nonempty families for `m ≤ 1` alone
(`pool_exact_iff_le_one`).  A question that some route without excursions answers is exact on every nonempty family,
whatever the budget (`pool_exact_of_inside`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Pooling

theorem pool_exact_iff_le_one {m : ℕ} :
    (∀ (V : Type) (Ein : V → V → Prop) (Fm : Set (ℕ → V → V → Prop)) (S T : V → Prop) (ℓ : ℕ), Fm.Nonempty →
      (RouteC Ein (pool Fm) S T ℓ m ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ m)) ↔ m ≤ 1 := by
  constructor
  · intro h
    by_contra hm
    obtain ⟨hp, hn⟩ := Examples.Correlated.not_exact_of_two_le (m := m) (by omega)
    exact hn ((h _ _ _ _ _ _ ⟨_, Or.inl rfl⟩).1 hp)
  · exact fun hm V Ein Fm S T ℓ hne => union_exact_one hne hm

theorem pool_exact_of_inside {V : Type} {Ein : V → V → Prop} {Fm : Set (ℕ → V → V → Prop)}
    (hne : Fm.Nonempty) {S T : V → Prop} {ℓ : ℕ} (h : RouteC Ein (fun _ _ _ => False) S T ℓ 0) :
    (∀ m, RouteC Ein (pool Fm) S T ℓ m ↔ ∃ σ ∈ Fm, RouteC Ein σ S T ℓ m) ∧
      (RouteW (Summary Ein (pool Fm)) S T ℓ ↔ ∃ σ ∈ Fm, RouteW (Summary Ein σ) S T ℓ) := by
  have key σ m : RouteC Ein σ S T ℓ m := (h.mono_exc fun _ _ _ => False.elim).mono_budget (Nat.zero_le m)
  have keyW σ : RouteW (Summary Ein σ) S T ℓ := routeW_iff_exists_routeC.2 ⟨0, key σ 0⟩
  exact ⟨fun m => ⟨fun _ => hne.imp fun σ hσ => ⟨hσ, key σ m⟩, fun _ => key _ m⟩,
    fun _ => hne.imp fun σ hσ => ⟨hσ, keyW σ⟩, fun _ => keyW _⟩

end Cascade.Excursion.Pooling
