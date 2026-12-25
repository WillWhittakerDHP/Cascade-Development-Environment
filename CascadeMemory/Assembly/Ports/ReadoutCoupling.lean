import CascadeMemory.Assembly.Ports.Junctions

/-!
# Readout couplings among junctions

A readout coupling is the junction of a supply whose law leaves the total flow free.  With at least one reader, these
are exactly the supplies whose interface values stay the same under every change of load, when each reader admits every
value (`values_frozen_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

variable {V I κ : Type*}

/-- One member fixes the shared value, somewhere in `A`, and the readers `S k` copy it: no flows are summed.  With
several slots, each fixed by a member of its own, `V` is a type of functions on them and `A` is the product
`{v | ∀ s, v s ∈ B s}` of the sets `B s` in which those members fix their slots. -/
def ReadoutCoupling (A : Set V) (S : κ → Set (V × I)) : Set (V × (κ → I)) :=
  {m | m.1 ∈ A ∧ ∀ k, (m.1, m.2 k) ∈ S k}

theorem values_readoutCoupling {A : Set V} {S : κ → Set (V × I)} (hS : ∀ k v, ∃ i, (v, i) ∈ S k) :
    Prod.fst '' ReadoutCoupling A S = A := by
  ext v
  constructor
  · rintro ⟨m, h, rfl⟩
    exact h.1
  · intro hv
    choose j hj using fun k => hS k v
    exact ⟨(v, j), ⟨hv, hj⟩, rfl⟩

variable [Fintype κ] [AddCommMonoid I]

theorem readoutCoupling_eq_junction (A : Set V) (S : κ → Set (V × I)) :
    ReadoutCoupling A S = Junction (A ×ˢ Set.univ) S := by
  ext m; simp [ReadoutCoupling, Junction]

theorem values_frozen_iff [Nonempty κ] {W : Set (V × I)} :
    (∀ S S' : κ → Set (V × I), (∀ k v, ∃ i, (v, i) ∈ S k) → (∀ k v, ∃ i, (v, i) ∈ S' k) →
      Prod.fst '' Junction W S = Prod.fst '' Junction W S') ↔ ∃ A : Set V, W = A ×ˢ Set.univ := by
  classical
  constructor
  · intro h
    refine ⟨Prod.fst '' W, Set.Subset.antisymm (fun p hp => ⟨⟨p, hp, rfl⟩, trivial⟩) ?_⟩
    rintro ⟨_, i⟩ ⟨⟨⟨v, i₀⟩, h₀, rfl⟩, -⟩
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    let S (i : I) (k : κ) : Set (V × I) := {p | p.2 = (Pi.single k₀ i : κ → I) k}
    have hS (i : I) (k : κ) (v : V) : ∃ j, (v, j) ∈ S i k := ⟨_, rfl⟩
    have hv : v ∈ Prod.fst '' Junction W (S i₀) := ⟨(v, Pi.single k₀ i₀), ⟨by simpa using h₀, fun _ => rfl⟩, rfl⟩
    rw [h _ (S i) (hS i₀) (hS i)] at hv
    obtain ⟨⟨_, j⟩, ⟨hW, hj⟩, rfl⟩ := hv
    obtain rfl : j = Pi.single k₀ i := funext hj
    simpa using hW
  · rintro ⟨A, rfl⟩ S S' hS hS'
    simp only [← readoutCoupling_eq_junction, values_readoutCoupling hS, values_readoutCoupling hS']

end Cascade.Assembly.Ports
