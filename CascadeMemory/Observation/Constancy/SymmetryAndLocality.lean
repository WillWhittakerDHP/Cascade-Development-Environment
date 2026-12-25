import Cascade.Observation

/-!
# What symmetric records and local views leave open

Let a set of transformations keep a family and its complement.  A question is resolved on the family by some observation
that the transformations do not change iff they do not change its answer on the family
(`exists_invariant_resolves_iff`).

## Position and dependence

A configuration here is a pair `(p, D)`: `p` puts each component at a place, and `D x y` says that `y` depends on `x`.
Let a view show the places, and the dependence of the pairs that `K` chooses by their places; for near pairs
`K p x y` is `near (p x) (p y)`.  When every dependence is possible at each placement, the view resolves the
dependence of a pair iff it chooses that pair at every placement (`resolves_dependence_iff`).
-/

set_option autoImplicit false

namespace Cascade.Observation

theorem not_resolves_of_invariant {M A O : Type} {Γ : Set M} {t : M → M} (hΓ : ∀ m ∈ Γ, t m ∈ Γ) {q : M → A}
    (hq : ∃ m ∈ Γ, q (t m) ≠ q m) {obs : M → O} (hobs : ∀ m, obs (t m) = obs m) : ¬ Resolves Γ obs q :=
  let ⟨m, hm, hne⟩ := hq; fun h => hne (h _ (hΓ m hm) m hm (hobs m))

theorem exists_invariant_resolves_iff {M A : Type} {Γ : Set M} {T : Set (M → M)}
    (hΓ : ∀ t ∈ T, ∀ m, t m ∈ Γ ↔ m ∈ Γ) (q : M → A) :
    (∃ (O : Type) (obs : M → O), (∀ t ∈ T, ∀ m, obs (t m) = obs m) ∧ Resolves Γ obs q) ↔
      ∀ t ∈ T, ∀ m ∈ Γ, q (t m) = q m := by
  constructor
  · rintro ⟨O, obs, hobs, h⟩ t ht m hm
    exact h _ ((hΓ t ht m).2 hm) m hm (hobs t ht m)
  · refine fun h => ⟨Set A, fun m => {a | m ∈ Γ ∧ q m = a}, fun t ht m => Set.ext fun a => ?_, fun m hm m' _ e => ?_⟩
    · exact and_congr (hΓ t ht m) Iff.rfl |>.trans (and_congr_right fun hm => by rw [h t ht m hm])
    · exact ((Set.ext_iff.1 e (q m)).1 ⟨hm, rfl⟩).2.symm

theorem resolves_dependence_iff {V X : Type} (P : Set (V → X)) (K : (V → X) → V → V → Prop) (a b : V) :
    Resolves {c : (V → X) × (V → V → Prop) | c.1 ∈ P} (fun c => (c.1, fun x y => K c.1 x y ∧ c.2 x y))
      (fun c => c.2 a b) ↔ ∀ p ∈ P, K p a b := by
  constructor
  · intro h p hp
    by_contra hK
    have := h (p, fun _ _ => False) hp (p, fun x y => x = a ∧ y = b) hp
      (Prod.ext rfl (funext₂ fun x y => propext (by constructor <;> rintro ⟨h, h'⟩ <;> simp_all)))
    simp at this
  · rintro h ⟨p, D⟩ hp ⟨p', D'⟩ _ e
    obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
    simpa [h p hp] using congrFun₂ e a b

end Cascade.Observation
