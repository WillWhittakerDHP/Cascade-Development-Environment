import CascadeMemory.PartialClassification.Marginals.WarrantCollapse

/-!
# Warrants as laws across situations

A uniform warrant is a warrant in every situation of a set `S`.  Every determined negative that arises in `S` excludes
the target positives of its situation iff the warrant holds in the situations of `S` where a determined negative arises
(`negatives_exclude_iff`).  That does not require a warrant in all of `S` (`not_uniformWarrant_of_negatives_exclude`).
-/

set_option autoImplicit false

namespace Cascade.PartialClassification.NegativeWarrant

open Answer.Polar.Statuses (Excluded)

variable {σ τ X : Type*}

/-- The warrant holds in every situation `s` of `S`, where the targets are `T s` and the represented family is `Γ s`. -/
def UniformWarrant (S : Set σ) (T : σ → Set τ) (p : σ → τ → Prop) (R : σ → τ → X → Prop) (Γ : σ → Set X)
    (q : X → Prop) : Prop :=
  ∀ s ∈ S, Warrant (T s) (p s) (R s) (Γ s) q

theorem warrant_of_map {T : Set τ} {p : τ → Prop} {Γ : Set X} {q : X → Prop} {f : τ → X} (hΓ : f '' T ⊆ Γ)
    (hf : ∀ t ∈ T, p t → q (f t)) : Warrant T p (fun t x => x = f t) Γ q :=
  fun t ht hp => ⟨f t, hΓ ⟨t, ht, rfl⟩, rfl, hf t ht hp⟩

theorem negatives_exclude_iff (S : Set σ) (T : σ → Set τ) (p : σ → τ → Prop) (R : σ → τ → X → Prop) (Γ : σ → Set X)
    (q : X → Prop) :
    (∀ s ∈ S, Excluded (Γ s) q → ∀ t ∈ T s, ¬ p s t) ↔ UniformWarrant {s ∈ S | Excluded (Γ s) q} T p R Γ q :=
  ⟨fun h s hs => (Marginals.WarrantCollapse.warrant_iff_excludes _ hs.2.2).2 (h s hs.1 hs.2),
    fun h s hs hn => excludes (h s ⟨hs, hn⟩) hn.2⟩

theorem not_uniformWarrant_of_negatives_exclude :
    let T : Bool → Set Unit := fun _ => Set.univ
    let p : Bool → Unit → Prop := fun s _ => s = true
    let R : Bool → Unit → Bool → Prop := fun _ _ _ => False
    let Γ : Bool → Set Bool := fun s => {s}
    (∃ s, Excluded (Γ s) (· = true)) ∧ UniformWarrant {s | Excluded (Γ s) (· = true)} T p R Γ (· = true) ∧
      ¬ UniformWarrant Set.univ T p R Γ (· = true) := by
  simp [UniformWarrant, Warrant, Excluded]

end Cascade.PartialClassification.NegativeWarrant
