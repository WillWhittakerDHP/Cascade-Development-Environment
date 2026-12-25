import CascadeMemory.Inspection.Reach.Basic

/-!
# What all-quiet watches exclude, for any detection rule, uncertain placement and a deadline

A property of events is excluded exactly when every admitted event having it is detected by some watch, in every family
of watches possible for that event (`excluded_iff_detected`), for an arbitrary detection rule.  A threshold of `τ`
instants still has a hitting form, on sets of `τ` instants in place of instants (`detected_iff_contacts_meet`), and the
union of the watches does not determine what they exclude (`exclusion_not_from_union`).  In continuous time, with a
threshold of positive length, an event must meet the union of the watches in positive length to be detected
(`meets_union_of_contact`), and that is not sufficient at any such threshold (`continuous_union_insufficient`).

With a positive threshold `τ`, a present time `p` and a deadline `d`, all watches made before `p`, an open answer to
"was there a response before `d`?" is pending if `p < d`, and elapsed and unobserved if `d ≤ p`.  While an admitted
response could still fall wholly between `p` and `d`, no watches made so far close the question (`pending_open`).
Watches made by `p` could have excluded a response in time exactly when every admitted one already had `τ` instants
before `p` (`closable_by_now_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inspection.Reach

open MeasureTheory Finset

theorem excluded_iff_detected {ω ε : Type*} (D : ω → ε → Prop) (L : ε → Set (Set ω)) (Ev : Set ε) (Q : ε → Prop) :
    (∀ E ∈ Ev, (∃ Ws ∈ L E, ∀ W ∈ Ws, ¬ D W E) → ¬ Q E) ↔ ∀ E ∈ Ev, Q E → ∀ Ws ∈ L E, ∃ W ∈ Ws, D W E := by
  refine forall₂_congr fun E _ => ?_
  rw [imp_not_comm]
  push Not
  rfl

section Threshold
variable {β : Type*} [DecidableEq β]

theorem detected_iff_contacts_meet (τ : ℕ) (Ws : Finset (Finset β)) (E : Finset β) :
    (∃ W ∈ Ws, Detects τ W E) ↔ (E.powersetCard τ ∩ Ws.biUnion (powersetCard τ)).Nonempty := by
  constructor
  · rintro ⟨W, hW, h⟩
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h
    have := subset_inter_iff.1 hT
    exact ⟨T, by simp only [mem_inter, mem_powersetCard, mem_biUnion]; exact ⟨⟨this.1, hc⟩, W, hW, this.2, hc⟩⟩
  · rintro ⟨T, hT⟩
    simp only [mem_inter, mem_powersetCard, mem_biUnion] at hT
    obtain ⟨⟨hE, hc⟩, W, hW, hTW, -⟩ := hT
    exact ⟨W, hW, hc ▸ card_le_card (subset_inter hE hTW)⟩

theorem exclusion_not_from_union :
    ({{0, 1}, {2, 3}} : Finset (Finset ℕ)).biUnion id = ({{0, 1, 2, 3}} : Finset (Finset ℕ)).biUnion id ∧
      quietCompat 2 {{0, 1}, {2, 3}} {({1, 2} : Finset ℕ)} ≠ ∅ ∧
      quietCompat 2 {{0, 1, 2, 3}} {({1, 2} : Finset ℕ)} = ∅ := by
  simp only [ne_eq, quiet_excludes_iff, Set.mem_singleton_iff, forall_eq, Detects]
  decide

end Threshold

theorem meets_union_of_contact {β : Type*} [MeasurableSpace β] (μ : Measure β) {τ : ENNReal} (hτ : 0 < τ)
    {Ws : Set (Set β)} {W E : Set β} (hW : W ∈ Ws) (h : τ ≤ μ (E ∩ W)) : 0 < μ (E ∩ ⋃₀ Ws) :=
  hτ.trans_le (h.trans (measure_mono (Set.inter_subset_inter_right E (Set.subset_sUnion_of_mem hW))))

theorem continuous_union_insufficient {τ : ENNReal} (hτ : 0 < τ) :
    ∃ W : Set ℝ, 0 < volume (W ∩ ⋃₀ {W}) ∧ ¬ τ ≤ volume (W ∩ W) := by
  obtain ⟨r, h0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hτ
  exact ⟨Set.Icc 0 r, by simpa using h0, by simpa using hr⟩

theorem pending_open {τ p d : ℕ} (hτ : 0 < τ) {Ws : Finset (Finset ℕ)} (hWs : ∀ W ∈ Ws, W ⊆ range p)
    {Ev : Set (Finset ℕ)} {E : Finset ℕ} (hE : E ∈ Ev) (hEd : E ⊆ Ico p d) : E ∈ quietCompat τ Ws Ev := by
  refine ⟨hE, fun W hW h => ?_⟩
  have : E ∩ W = ∅ := by
    ext x
    have := @hEd x
    have := @hWs W hW x
    grind
  simp [Detects, this] at h
  omega

theorem closable_by_now_iff (τ p d : ℕ) (Ev : Set (Finset ℕ)) :
    (∃ Ws : Finset (Finset ℕ), (∀ W ∈ Ws, W ⊆ range p) ∧ quietCompat τ Ws {E ∈ Ev | ∃ s ∈ E, s < d} = ∅) ↔
      ∀ E ∈ Ev, (∃ s ∈ E, s < d) → τ ≤ (E ∩ range p).card := by
  simp only [quiet_excludes_iff]
  constructor
  · rintro ⟨Ws, hWs, h⟩ E hE hd
    obtain ⟨W, hW, h⟩ := h E ⟨hE, hd⟩
    exact h.trans (card_le_card (inter_subset_inter_left (hWs W hW)))
  · exact fun h => ⟨{range p}, by simp, fun E hE => ⟨_, mem_singleton_self _, h E hE.1 hE.2⟩⟩

end Cascade.Inspection.Reach
