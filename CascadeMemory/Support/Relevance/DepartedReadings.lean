import CascadeMemory.Support.Relevance.Limits

/-!
# What the coordinates at which a reading departs settle

A reading is faithful to an inhabited contract box when the box attains its value.  The set of departed coordinates
settles faithfulness for every two-valued question exactly when a nonempty set of departures leaves one reading
(`departures_decide_iff`); point contracts over `Bool` suffice for this (`eq_of_departures_bool`) and are not necessary
(`departures_decide_without_points`).

The gate `Demanded` depends on the other coordinates of the supplied reading and not on the one it judges
(`demanded_update`), and it is unchanged by renaming the instances and recoding their values (`demanded_recode`).  It is
sound (`demanded_gate_sound`) and, when finitely many coordinates determine the question, refuses no more than the flip
gate does (`demanded_gate_of_flip_gate`).  For the disjunction box it is exact (`Limits.OrBox.demanded_gate_exact`), and
there the sound sets of coordinates are the nonempty ones (`Limits.OrBox.gateSound_iff`), so no least one exists
(`Limits.OrBox.no_least_gate`).  It is not exact in general: on a single
coordinate, a sound gate that ignores the value there must refuse a harmless departure (`Limits.blind_gate_not_exact`).
-/

set_option autoImplicit false

namespace Cascade.Support.Relevance

variable {ι β γ : Type}

theorem departures_decide_iff {K : ι → β → Prop} (hK : ∀ i, ∃ b, K i b) :
    (∀ (f : (ι → β) → Bool) (σ σ' : ι → β), (∀ i, K i (σ i) ↔ K i (σ' i)) →
        (Faithful f K σ ↔ Faithful f K σ')) ↔
      ∀ σ σ' : ι → β, ¬ Within K σ → (∀ i, K i (σ i) ↔ K i (σ' i)) → σ = σ' := by
  classical
  constructor
  · intro h σ σ' hσ hs
    by_contra hne
    choose τ hτ using hK
    have h' : Faithful (fun ρ => decide (ρ = σ)) K σ' :=
      ⟨τ, hτ, by simp [show τ ≠ σ from fun e => hσ (e ▸ hτ), Ne.symm hne]⟩
    obtain ⟨ρ, hρ, e⟩ := (h _ σ σ' hs).2 h'
    exact hσ ((show ρ = σ by simpa using e) ▸ hρ)
  · intro h f σ σ' hs
    by_cases hσ : Within K σ
    · exact iff_of_true ⟨σ, hσ, rfl⟩ ⟨σ', fun i => (hs i).1 (hσ i), rfl⟩
    · rw [h σ σ' hσ hs]

theorem eq_of_departures_bool {k σ σ' : ι → Bool} (h : ∀ i, σ i = k i ↔ σ' i = k i) : σ = σ' :=
  funext fun i => by have := h i; revert this; cases σ i <;> cases σ' i <;> cases k i <;> simp

theorem departures_decide_without_points (f : (Unit → Fin 3) → Bool) (σ σ' : Unit → Fin 3)
    (h : ∀ i, σ i ≠ 2 ↔ σ' i ≠ 2) :
    Faithful f (fun _ b => b ≠ 2) σ ↔ Faithful f (fun _ b => b ≠ 2) σ' := by
  refine (departures_decide_iff (K := fun _ b => b ≠ 2) fun _ => ⟨0, by decide⟩).2 (fun σ σ' hσ hs => ?_) f σ σ' h
  obtain ⟨⟨⟩, h2⟩ : ∃ x, σ x = 2 := by simpa [Within] using hσ
  have h3 : σ' () = 2 := by simpa [h2] using hs ()
  exact funext fun _ => h2.trans h3.symm

/-! ## Demands that depend on the other coordinates of the reading -/

section Demand
variable [DecidableEq ι]

/-- With the other coordinates as supplied, some value at `i` would make the reading unfaithful.  The other coordinates
may depart from their contracts. -/
def Demanded (f : (ι → β) → γ) (K : ι → β → Prop) (σ : ι → β) (i : ι) : Prop :=
  ∃ b, ¬ Faithful f K (Function.update σ i b)

theorem demanded_update {f : (ι → β) → γ} {K : ι → β → Prop} {σ : ι → β} {i : ι} (b : β) :
    Demanded f K (Function.update σ i b) i ↔ Demanded f K σ i := by
  simp [Demanded]

theorem demanded_gate_sound {f : (ι → β) → γ} {K : ι → β → Prop} {σ : ι → β}
    (h : ∀ i, Demanded f K σ i → K i (σ i)) : Faithful f K σ := by
  by_contra hn
  exact hn ⟨σ, fun i => h i ⟨σ i, by rwa [Function.update_eq_self]⟩, rfl⟩

theorem demanded_gate_of_flip_gate {f : (ι → β) → γ} {K : ι → β → Prop} (hK : ∀ i, ∃ b, K i b) (R : Finset ι)
    (hR : Determines Set.univ f ↑R) {σ : ι → β} (h : ∀ i, Flip Set.univ f i → K i (σ i)) (i : ι)
    (hi : Demanded f K σ i) : K i (σ i) := by
  obtain ⟨b, hb⟩ := hi
  by_cases hf : Flip Set.univ f i
  · exact h i hf
  · refine absurd ?_ hb
    obtain ⟨τ, hτ, e⟩ := flip_gate_sound R hR K hK σ h
    refine ⟨τ, hτ, e.trans (by_contra fun hne => hf ⟨σ, trivial, _, trivial, fun j hj => ?_, hne⟩)⟩
    simp [hj]

theorem demanded_recode {κ α : Type} [DecidableEq κ] (e : κ ≃ ι) (v : ι → α ≃ β) (f : (ι → β) → γ)
    (K : ι → β → Prop) (σ : κ → α) (k : κ) :
    Demanded (fun ρ : κ → α => f fun i => v i (ρ (e.symm i))) (fun k a => K (e k) (v (e k) a)) σ k ↔
      Demanded f K (fun i => v i (σ (e.symm i))) (e k) := by
  have hf (ρ : κ → α) : Faithful (fun ρ : κ → α => f fun i => v i (ρ (e.symm i))) (fun k a => K (e k) (v (e k) a)) ρ ↔
      Faithful f K fun i => v i (ρ (e.symm i)) := by
    constructor
    · rintro ⟨τ, hτ, h⟩
      exact ⟨_, fun i => by simpa using hτ (e.symm i), h⟩
    · rintro ⟨τ, hτ, h⟩
      exact ⟨fun k => (v (e k)).symm (τ (e k)), fun k => by simpa using hτ (e k), by simpa using h⟩
  have hu (a : α) : (fun i => v i (Function.update σ k a (e.symm i))) =
      Function.update (fun i => v i (σ (e.symm i))) (e k) (v (e k) a) := by
    funext i
    by_cases h : i = e k
    · subst h; simp
    · simp [h, Equiv.symm_apply_eq]
  simp only [Demanded, hf, hu]
  exact (v (e k)).exists_congr_left.trans (by simp)

end Demand

theorem Limits.blind_gate_not_exact {D : (Unit → Fin 3) → Unit → Prop}
    (hD : ∀ σ i b, D (Function.update σ i b) i ↔ D σ i)
    (hs : ∀ σ, (∀ i, D σ i → K3 i (σ i)) → Faithful f3 K3 σ) :
    Faithful f3 K3 (fun _ => 2) ∧ ¬ ∀ i, D (fun _ => 2) i → K3 i 2 := by
  obtain ⟨-, h2, h0⟩ := departure_set_insufficient
  refine ⟨h2, fun h => h0 (hs _ fun i hi => ?_)⟩
  have e : Function.update (fun _ : Unit => (2 : Fin 3)) i 0 = fun _ => 0 := by funext j; simp
  exact absurd (h i ((hD _ i 0).1 (e ▸ hi))) (by simp [K3])

theorem Limits.demanded_gate_not_exact :
    Faithful f3 K3 (fun _ => 2) ∧ ¬ ∀ i, Demanded f3 K3 (fun _ => 2) i → K3 i 2 :=
  blind_gate_not_exact (fun _ _ b => demanded_update b) fun _ => demanded_gate_sound

namespace Limits.OrBox
open Examples.Disjunction SingleFlip.Examples.OrBox

theorem gateSound_iff {E : Set (Fin 2)} : GateSound ff E K ↔ E.Nonempty := by
  constructor
  · rw [Set.nonempty_iff_ne_empty]
    rintro h rfl
    exact empty_gate_unsound h
  · rintro ⟨i, hi⟩ σ h
    have := h i hi
    exact (faithful_iff σ).2 (by fin_cases i <;> simp_all [K, ff])

theorem no_least_gate : ¬ ∃ E, IsLeast {E | GateSound ff E K} E := by
  rintro ⟨E, hE, hl⟩
  have h (i : Fin 2) : E ⊆ {i} := hl (gateSound_iff.2 ⟨i, rfl⟩)
  obtain ⟨i, hi⟩ := gateSound_iff.1 hE
  exact absurd ((h 0 hi).symm.trans (h 1 hi)) (by decide)

theorem eq_univ_of_swap {E : Set (Fin 2)} (h : GateSound ff E K) (hs : ∀ i ∈ E, Equiv.swap 0 1 i ∈ E) :
    E = Set.univ := by
  obtain ⟨i, hi⟩ := gateSound_iff.1 h
  have := hs i hi
  ext j; fin_cases i <;> fin_cases j <;> simp_all

theorem demanded_gate_exact (σ : Fin 2 → Bool) :
    (∀ i, Demanded ff K σ i → K i (σ i)) ↔ Faithful ff K σ := by
  refine ⟨demanded_gate_sound, fun h i ⟨b, hb⟩ => ?_⟩
  rw [Faithful, faithful_iff] at h hb
  revert h hb
  fin_cases i <;> cases h0 : σ 0 <;> cases h1 : σ 1 <;> simp [ff, K, h0, h1]

end Limits.OrBox

end Cascade.Support.Relevance
