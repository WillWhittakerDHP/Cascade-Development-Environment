import CascadeMemory.Settling.Obstructions.AdversarySystems
import CascadeMemory.Inquiry.Issues.ObstructionBreaking

/-!
# Failure to settle shows in few cases

If every state without a common acceptable response has a part of at most `m` cases without one, and at most `k ≥ 1`
tests are accessible at any time, then every state that cannot be settled by `n` tests has a part of at most `m * k ^ n`
cases that cannot (`kWitnessed_settleableFrom`; for one fixed access, `kWitnessed_settleable`).  At each stage every
accessible test leaves some cell unsettled, and one cell for each test is enough.  With `m` responses in all the first
condition holds (`kWitnessed_mentionSome_natCard`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions.FewCases

open Settling Settling.Remedies _root_.Inquiry.Resolution Inquiry.Issues.ObstructionBreaking
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O Q : Type} {R : X → Y → Prop} {t : ι → X → O}

theorem kWitnessed_mentionSome_natCard [Finite Y] (R : X → Y → Prop) :
    KWitnessed (Nat.card Y) (mentionSome R) := by
  intro Γ h
  by_contra hn
  have hx (y : Y) : ∃ x ∈ Γ, ¬ R x y := by
    by_contra! hc
    exact hn ⟨y, hc⟩
  choose x hx hr using hx
  obtain ⟨y, hy⟩ := h (Set.range x) (Set.range_subset_iff.2 hx) (by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by rw [Set.encard_univ, ENat.card_eq_coe_natCard]))
  exact hr y (hy _ ⟨y, rfl⟩)

theorem kWitnessed_settleableFrom {acc : Q → Set ι} {next : Q → ι → O → Q} {m k : ℕ}
    (hm : KWitnessed m (mentionSome R)) (hk : 1 ≤ k) (hacc : ∀ q, (acc q).encard ≤ k) (q : Q) (n : ℕ) :
    KWitnessed (m * k ^ n) {Γ | SettleableFrom R t acc next q n Γ} := by
  induction n generalizing q with
  | zero =>
    intro Γ h
    obtain ⟨y, hy⟩ := hm Γ fun T hT hc => by
      obtain ⟨σ, hw, hs⟩ := h T hT (by simpa using hc)
      cases σ with
      | done y => exact ⟨y, hs⟩
      | ask => exact hw.elim
    exact ⟨.done y, trivial, hy⟩
  | succ n ih =>
    intro Γ h
    by_contra hn
    have hΓ : Γ ∉ mentionSome R := fun ⟨y, hy⟩ => hn ⟨.done y, trivial, hy⟩
    obtain ⟨T₀, h₀, hc₀, hT₀⟩ : ∃ T ⊆ Γ, T.encard ≤ m ∧ T ∉ mentionSome R := by
      by_contra! hc; exact hΓ (hm Γ hc)
    -- for every accessible test, a small part of one of its cells that cannot be settled
    have key (i : acc q) : ∃ o, ∃ T ⊆ cell t Γ i o, T.encard ≤ (m * k ^ n : ℕ) ∧
        ¬ SettleableFrom R t acc next (next q i o) n T := by
      by_contra! hc
      obtain ⟨c, hc⟩ := settlesFrom_ask_iff.2 ⟨i.2, fun o => ih (next q i o) _ (hc o)⟩
      exact hn ⟨_, hc⟩
    choose o T hT hcT hnT using key
    obtain he | ⟨i₀, hi₀⟩ := (acc q).eq_empty_or_nonempty
    · obtain ⟨σ, hw, hs⟩ := h T₀ h₀ (hc₀.trans (by exact_mod_cast Nat.le_mul_of_pos_right m (by positivity)))
      cases σ with
      | done y => exact hT₀ ⟨y, hs⟩
      | ask i c => exact (he ▸ hw.1 : i ∈ (∅ : Set ι)).elim
    · have hU : (⋃ i, T i).encard ≤ (m * k ^ (n + 1) : ℕ) := by
        have hf := Set.finite_of_encard_le_coe (hacc q)
        have := hf.to_subtype
        have := Fintype.ofFinite (acc q)
        have hc : (acc q).encard = Fintype.card (acc q) := by rw [← ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card]
        calc (⋃ i, T i).encard ≤ ∑ i, (T i).encard := Set.encard_iUnion_le_of_fintype _
          _ ≤ ∑ _i : acc q, ((m * k ^ n : ℕ) : ℕ∞) := Finset.sum_le_sum fun i _ => hcT i
          _ = (acc q).encard * (m * k ^ n : ℕ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
          _ ≤ k * (m * k ^ n : ℕ) := by gcongr; exact hacc q
          _ = _ := by rw [← Nat.cast_mul]; congr 1; ring
      obtain ⟨σ, hw, hs⟩ := h _ (Set.iUnion_subset fun i => (hT i).trans fun _ hx => hx.1) hU
      cases σ with
      | done y =>
        exact hnT ⟨i₀, hi₀⟩ ⟨.done y, trivial, fun x hx => hs x (Set.mem_iUnion_of_mem _ hx)⟩
      | ask i c =>
        refine hnT ⟨i, hw.1⟩ ⟨c (o ⟨i, hw.1⟩), hw.2 _, settles_mono R t _ (fun x hx => ?_) (hs (o ⟨i, hw.1⟩))⟩
        exact ⟨Set.mem_iUnion_of_mem _ hx, (hT _ hx).2⟩

theorem kWitnessed_settleable {A : Set ι} {m k : ℕ} (hm : KWitnessed m (mentionSome R)) (hk : 1 ≤ k)
    (hA : A.encard ≤ k) (n : ℕ) : KWitnessed (m * k ^ n) {Γ | Settleable R t A n Γ} := by
  simp only [settleable_iff_settleableFrom]
  exact kWitnessed_settleableFrom hm hk (fun _ => hA) () n

end Cascade.Settling.Obstructions.FewCases
