import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Settling.Obstructions.PointTests

/-!
# Certificate size and adaptive depth

If at every assignment of freely varying bits at most `k` of them certify the value of a two-valued function, then
`k * k` adaptive readings settle the function (`settleable_sq_of_certificates`).

For relations no function of the certificate size bounds adaptive depth, even when the demand is pairwise witnessed
(`depth_unbounded_of_pairwiseWitnessed`). A sequence of bits
taken to start at 0 and to end at 1 steps from 0 to 1 somewhere. Two readings certify a step, and as the sequences
lengthen no fixed number of readings finds one.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.Limits.CertificateDepth

open _root_.Inquiry.Resolution MentionSome Settling Choice.Transversal

/-- With bit `0` taken as 0 and bit `N + 1` as 1, the bits step from 0 to 1 at `i`. -/
def Step (N : ℕ) (x : ℕ → Bool) (i : ℕ) : Prop :=
  i ≤ N ∧ (i = 0 ∨ x i = false) ∧ (i = N ∨ x (i + 1) = true)

/-- Every two sequences in the state step together somewhere. -/
def sharedStep (N : ℕ) : Issue (ℕ → Bool) := {Γ | ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ i, Step N x i ∧ Step N y i}

theorem exists_step (N : ℕ) (x : ℕ → Bool) : ∃ i, Step N x i := by
  classical
  have h : ∃ i, i = N ∨ x (i + 1) = true := ⟨N, .inl rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (.inl rfl), ?_, Nat.find_spec h⟩
  rcases hj : Nat.find h with _ | j
  · exact .inl rfl
  · have := Nat.find_min h (m := j) (by omega)
    simp_all

theorem not_settleable_of_gap {Y : Type} {R : (ℕ → Bool) → Y → Prop} {N : ℕ} (hR : mentionSome R = sharedStep N)
    (k : ℕ) : ∀ {a b : ℕ} {Γ : Set (ℕ → Bool)}, a + 2 ^ k < b → b ≤ N + 1 →
      {x | (∀ i ≤ a, x i = false) ∧ ∀ i, b ≤ i → x i = true} ⊆ Γ →
      ¬ Settleable R (fun i x => x i) Set.univ k Γ := by
  have base : ∀ {a b : ℕ} {Γ : Set (ℕ → Bool)}, a + 1 < b → b ≤ N + 1 →
      {x | (∀ i ≤ a, x i = false) ∧ ∀ i, b ≤ i → x i = true} ⊆ Γ → Γ ∉ mentionSome R := by
    intro a b Γ hab hb hΓ h
    rw [hR] at h
    obtain ⟨i, ⟨_, h1, h2⟩, _, h3, h4⟩ := h (fun i => decide (a < i)) (hΓ (by simp; omega))
      (fun i => decide (b ≤ i)) (hΓ (by simp; omega))
    simp at h1 h2 h3 h4
    omega
  induction k with
  | zero => exact fun hab hb hΓ h => base hab hb hΓ ((settleable_zero_iff ..).1 h)
  | succ k ih =>
    intro a b Γ hab hb hΓ h
    have hk : 0 < 2 ^ k := by positivity
    rw [pow_succ] at hab
    obtain h | ⟨j, -, h⟩ := (settleable_succ_iff ..).1 h
    · exact base (by omega) hb hΓ h
    · by_cases hj : a + 2 ^ k < j
      · refine ih (a := a) (b := min j b) (by omega) (by omega) (fun x hx => ?_) (h true)
        exact ⟨hΓ ⟨hx.1, fun i hi => hx.2 i (by omega)⟩, hx.2 j (by omega)⟩
      · refine ih (a := max j a) (b := b) (by omega) hb (fun x hx => ?_) (h false)
        exact ⟨hΓ ⟨fun i hi => hx.1 i (by omega), hx.2⟩, hx.1 j (by omega)⟩

theorem depth_unbounded_of_pairwiseWitnessed (k : ℕ) :
    ∃ (Y : Type) (R : (ℕ → Bool) → Y → Prop), PairwiseWitnessed (mentionSome R) ∧
      (∀ x, ∃ F : Finset ℕ, F.card ≤ 2 ∧ jointCell (fun i x => x i) (F : Set ℕ) Set.univ x ∈ mentionSome R) ∧
      ¬ Settleable R (fun i x => x i) Set.univ k Set.univ := by
  have hR := eq_mentionSome_mem (sharedStep (2 ^ k)) fun s t h hs x hx y hy => hs x (h hx) y (h hy)
  refine ⟨_, _, hR ▸ fun Γ h x hx y hy => h x hx y hy x (by simp) y (by simp), fun x => ?_,
    not_settleable_of_gap hR.symm k (a := 0) (by omega) le_rfl (Set.subset_univ _)⟩
  obtain ⟨i, hi, h1, h2⟩ := exists_step (2 ^ k) x
  refine ⟨{i, i + 1}, Finset.card_le_two, hR ▸ fun y hy z hz => ⟨i, ?_, ?_⟩⟩
  · exact ⟨hi, by simpa [hy.2 i (by simp)] using h1, by simpa [hy.2 (i + 1) (by simp)] using h2⟩
  · exact ⟨hi, by simpa [hz.2 i (by simp)] using h1, by simpa [hz.2 (i + 1) (by simp)] using h2⟩

/-! ## Two-valued functions -/

section Square

variable {ι : Type}

theorem settleable_sq_of_certificates (f : (ι → Bool) → Bool) (k : ℕ)
    (h : ∀ x, ∃ F : Finset ι, F.card ≤ k ∧
      jointCell (fun i x => x i) (F : Set ι) Set.univ x ∈ mentionSome fun x b => f x = b) :
    Settleable (fun x b => f x = b) (fun i x => x i) Set.univ (k * k) Set.univ := by
  have key x : ∃ F : Finset ι, F.card ≤ k ∧ Obstructions.Certifies f F x := by
    obtain ⟨F, hF, b, hb⟩ := h x
    exact ⟨F, hF, fun y hy => (hb y ⟨trivial, hy⟩).trans (hb x ⟨trivial, fun _ _ => rfl⟩).symm⟩
  exact Obstructions.settleable_mul_of_certificates (fun x _ => key x) fun x _ => key x

end Square

end Cascade.Inquiry.Issues.Limits.CertificateDepth
