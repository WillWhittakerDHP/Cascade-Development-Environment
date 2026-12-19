import COMMISSIONS.«B1-A05».Relevance

/-!
# B1-A05 critic-1: boundary witnesses for F1–F3 and O1 (research Lean, not adopted)

1. `infinite_relevant_fails`: the finiteness hypothesis of `B1B90.Relevance.flip_least_of_finite`
   does real work.
2. `Or2.gate0_sound`, `Or2.gate0_accepts_departure`, `Or2.no_relK`, `Or2.empty_gate_unsound`: for the box
   of `B1A05.Or2`, a per-coordinate gate *can* soundly remove one conservative refusal (gate `{0}`
   accepts `(true,false)`, which the relevant gate refuses); the contract-relative per-instance gate is
   empty (with the other slot held in its contract neither slot matters) and is unsound.
3. `departure_set_insufficient`: exactness is not a function of the departure set alone.
4. `Alt.flip_not_essential`: in Book I §9.4's own alternatives example each premise is single-flip
   sensitive (§14.3 shape) and not essential.
-/

namespace B1A05.Critic1
open B1A05
open B1B90.Relevance (Within GateSound Flip Determines)

/-! ## 1. The finite determining set is needed -/

/-- Eventually true: no single flip changes it, yet it is not constant. -/
def ev : (ℕ → Bool) → Prop := fun σ => ∃ n, ∀ m, n ≤ m → σ m = true

theorem ev_not_relevant (i : ℕ) : ¬ Flip Set.univ ev i := by
  rintro ⟨σ, -, σ', -, hag, hne⟩
  apply hne
  have key : ∀ τ τ' : ℕ → Bool, (∀ j, j ≠ i → τ j = τ' j) → ev τ → ev τ' := by
    rintro τ τ' h ⟨n, hn⟩
    refine ⟨max n (i + 1), fun m hm => ?_⟩
    rw [← h m (by omega)]
    exact hn m (by omega)
  exact propext ⟨key σ σ' hag, key σ' σ (fun j hj => (hag j hj).symm)⟩

theorem infinite_relevant_fails :
    (∀ i, ¬ Flip Set.univ ev i) ∧ ¬ Determines Set.univ ev {i | Flip Set.univ ev i} := by
  refine ⟨ev_not_relevant, fun h => ?_⟩
  have e := h (fun _ => true) trivial (fun _ => false) trivial
    (fun j hj => absurd hj (ev_not_relevant j))
  have h1 : ev (fun _ => true) := ⟨0, fun _ _ => rfl⟩
  rw [e] at h1
  obtain ⟨n, hn⟩ := h1
  exact absurd (hn n le_rfl) (by simp)

/-! ## 2. Per-coordinate gates for the `T1 ∨ T2` box -/

namespace Or2
open B1A05.Or2

/-- The gate `{0}` is sound for the box. -/
theorem gate0_sound : GateSound B1B90.Relevance.Or2.ff {0} K := by
  intro σ₀ h
  have h0 : σ₀ 0 = true := h 0 rfl
  exact (faithful_iff σ₀).2 (by simp [B1B90.Relevance.Or2.ff, h0])

/-- It accepts `(true, false)`, which the relevant gate refuses. -/
theorem gate0_accepts_departure : (∀ i ∈ ({0} : Set (Fin 2)), K i (![true, false] i)) ∧
    ¬ (∀ i ∈ {i | Flip Set.univ B1B90.Relevance.Or2.ff i}, K i (![true, false] i)) := by
  refine ⟨fun i hi => by simp at hi; subst hi; rfl, fun h => ?_⟩
  have := h 1 (B1B90.Relevance.Or2.flip_both 1)
  simp [K] at this

/-- Contract-relative single-flip relevance: the other coordinates range within the box. -/
def RelK (g : (Fin 2 → Bool) → Bool) (Kb : Fin 2 → Bool → Prop) (i : Fin 2) : Prop :=
  ∃ σ σ' : Fin 2 → Bool, (∀ j, j ≠ i → σ j = σ' j) ∧ (∀ j, j ≠ i → Kb j (σ j)) ∧ g σ ≠ g σ'

theorem no_relK (i : Fin 2) : ¬ RelK B1B90.Relevance.Or2.ff K i := by
  rintro ⟨σ, σ', hag, hK, hne⟩
  fin_cases i
  · have a : σ 1 = true := hK 1 (by decide)
    have b : σ' 1 = true := (hag 1 (by decide)) ▸ a
    exact hne (by simp [B1B90.Relevance.Or2.ff, a, b])
  · have a : σ 0 = true := hK 0 (by decide)
    have b : σ' 0 = true := (hag 0 (by decide)) ▸ a
    exact hne (by simp [B1B90.Relevance.Or2.ff, a, b])

/-- The contract-relative gate is empty, and the empty gate is unsound. -/
theorem empty_gate_unsound : ¬ GateSound B1B90.Relevance.Or2.ff ∅ K := by
  intro h
  have := (faithful_iff _).1 (h ![false, false] (fun _ hi => absurd hi (Set.notMem_empty _)))
  simp [B1B90.Relevance.Or2.ff] at this

end Or2

/-! ## 3. Exactness is not a function of the departure set -/

def K3 : Unit → Fin 3 → Prop := fun _ b => b = 1
def f3 : (Unit → Fin 3) → Bool := fun σ => decide (σ () ≠ 0)

theorem departure_set_insufficient :
    (∀ i, K3 i ((fun _ => (2 : Fin 3)) i) ↔ K3 i ((fun _ => (0 : Fin 3)) i)) ∧
    (∃ τ, Within K3 τ ∧ f3 τ = f3 (fun _ => 2)) ∧
    ¬ (∃ τ, Within K3 τ ∧ f3 τ = f3 (fun _ => 0)) := by
  refine ⟨fun _ => by simp [K3], ⟨fun _ => 1, fun _ => rfl, by decide⟩, ?_⟩
  rintro ⟨τ, hτ, he⟩
  have : τ () = 1 := hτ ()
  simp [f3, this] at he

/-! ## 4. §9.4's alternatives: flip-sensitive, not essential -/

namespace Alt
open Cascade.Support Cascade.Support.Alternatives

theorem flip_not_essential (i : Fin 2) :
    (∃ S : Finset (Fin 2), i ∉ S ∧ Excludes Set.univ prem q X ↑(insert i S) ∧
        ¬ Excludes Set.univ prem q X ↑S) ∧
      ¬ Essential Set.univ prem q X C i := by
  refine ⟨⟨∅, by simp, ?_, ?_⟩, not_essential i⟩
  · simpa using excludes_each i
  · simpa using removing_both_loses

end Alt

end B1A05.Critic1
