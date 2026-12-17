import Cascade.Answer.Field
import Cascade.Assembly
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# B1-A02 critic-2 probes

(A1) The full table of Book I §4.5 — monotone, unions, trace, locality — together with the empty
     and singleton laws, does not characterize the field, even when the laws are read as laws of a
     functional `Ψ Γ q` over all questions (so that trace and locality are statable).
(A2) The empty law is not idle in `finite_field_iff`.
(B1) Ignoring a coupling over a NONEMPTY join can make the `{b} → several` step (false
     underdetermination), so the coupling error is not confined to `∅ → {b}`.
(B2) Ignoring a coupling over an empty join can also make the `∅ → several` step.
(B3) Verdict-level optimality of the hull: the hull is determined iff every family with the same
     marginals is (for nonempty Γ).
-/

namespace B1A02.Critic2
open Cascade.Answer

/-! ## (A1) the four laws as laws of a functional -/

open Classical in
noncomputable def Ψ {A : Type} (S : Set A) : Set A := if S.Finite then S else Set.univ

/-- A field-like functional: the image when it is finite, everything otherwise. -/
noncomputable def Φ {M A : Type} (Γ : Set M) (q : M → A) : Set A := Ψ (q '' Γ)

theorem Ψ_union {A : Type} (S T : Set A) : Ψ (S ∪ T) = Ψ S ∪ Ψ T := by
  unfold Ψ
  by_cases hS : S.Finite <;> by_cases hT : T.Finite <;> simp [hS, hT, Set.finite_union]

theorem Φ_union {M A : Type} (Γ Γ' : Set M) (q : M → A) :
    Φ (Γ ∪ Γ') q = Φ Γ q ∪ Φ Γ' q := by
  unfold Φ; rw [Set.image_union, Ψ_union]

theorem Φ_mono {M A : Type} {Γ Γ' : Set M} (h : Γ ⊆ Γ') (q : M → A) : Φ Γ q ⊆ Φ Γ' q := by
  have := Φ_union Γ Γ' q
  rw [Set.union_eq_self_of_subset_left h] at this
  rw [this]; exact Set.subset_union_left

theorem Φ_trace {M M' A : Type} (Γ' : Set M') (τ : M' → M) (q : M → A) :
    Φ Γ' (q ∘ τ) = Φ (τ '' Γ') q := by
  unfold Φ; rw [Set.image_comp]

theorem Φ_congr {M A : Type} {Γ : Set M} {q q' : M → A} (h : Set.EqOn q q' Γ) :
    Φ Γ q = Φ Γ q' := by
  unfold Φ; rw [Set.image_congr h]

theorem Φ_empty {M A : Type} (q : M → A) : Φ (∅ : Set M) q = ∅ := by simp [Φ, Ψ]

theorem Φ_singleton {M A : Type} (m : M) (q : M → A) : Φ {m} q = {q m} := by simp [Φ, Ψ]

theorem Φ_not_field : ¬ ∀ (Γ : Set ℕ) (q : ℕ → ℕ), Φ Γ q = Field Γ q := by
  intro h
  have h1 := h (Set.Ioi 0) id
  have hinf : ¬ (id '' Set.Ioi (0 : ℕ)).Finite := by
    rw [Set.image_id]; exact Set.Ioi_infinite 0
  have h0 : (0 : ℕ) ∈ Φ (Set.Ioi 0) id := by simp only [Φ, Ψ, hinf, if_false]; trivial
  rw [h1, Field] at h0
  obtain ⟨n, hn, rfl⟩ := h0
  exact absurd hn (by simp)

/-! ## (A2) the empty law is not idle on a finite carrier -/

def Φu (_ : Set Unit) : Set Unit := Set.univ

theorem empty_law_needed :
    (∀ S T, Φu (S ∪ T) = Φu S ∪ Φu T) ∧ (∀ m, ∃ a, Φu {m} = {a}) ∧
      ¬ ∃ q : Unit → Unit, ∀ S, Φu S = Field S q := by
  refine ⟨fun _ _ => by simp [Φu], fun _ => ⟨(), by ext x; simp [Φu]⟩, ?_⟩
  rintro ⟨q, hq⟩
  have := hq ∅
  simp [Φu, Field] at this

/-! ## (B1, B2) the coupling error is not confined to `∅ → {b}` -/

open Cascade.Assembly in
/-- Nonempty coupled join, determined; the factor alone is underdetermined. -/
theorem coupling_false_underdetermined :
    Field (join (Set.univ : Set Bool) ({true} : Set Bool) (· = ·)) Prod.fst = {true} ∧
    Field (Set.univ : Set Bool) id = Set.univ := by
  constructor
  · ext b; simp [Field, join]
  · simp [Field]

open Cascade.Assembly in
/-- Empty coupled join; the factor alone is underdetermined (`∅ → several`). -/
theorem coupling_empty_to_several :
    Field (join (Set.univ : Set Bool) (Set.univ : Set Bool) (fun _ _ => False)) Prod.fst = ∅ ∧
    Field (Set.univ : Set Bool) id = Set.univ := by
  constructor
  · ext b; simp [Field, join]
  · simp [Field]

/-! ## (B3) verdict-level optimality of the hull -/

def hull {X Y : Type} (Γ : Set (X × Y)) : Set (X × Y) := (Prod.fst '' Γ) ×ˢ (Prod.snd '' Γ)

theorem hull_determined_iff {X Y A : Type} (Γ : Set (X × Y)) (hΓ : Γ.Nonempty)
    (q : X × Y → A) (b : A) :
    Field (hull Γ) q = {b} ↔
      ∀ Δ : Set (X × Y), Prod.fst '' Δ = Prod.fst '' Γ → Prod.snd '' Δ = Prod.snd '' Γ →
        Field Δ q = {b} := by
  obtain ⟨p, hp⟩ := hΓ
  have hx : (Prod.fst '' Γ).Nonempty := ⟨p.1, p, hp, rfl⟩
  have hy : (Prod.snd '' Γ).Nonempty := ⟨p.2, p, hp, rfl⟩
  constructor
  · intro h Δ h1 h2
    have hsub : Δ ⊆ hull Γ := fun r hr => ⟨h1 ▸ ⟨r, hr, rfl⟩, h2 ▸ ⟨r, hr, rfl⟩⟩
    have hΔ : Δ.Nonempty := by
      obtain ⟨x, r, hr, _⟩ := h1 ▸ hx
      exact ⟨r, hr⟩
    have hF : Field Δ q ⊆ {b} := h ▸ Set.image_mono hsub
    exact (Set.Nonempty.subset_singleton_iff (hΔ.image q)).1 hF
  · intro h
    exact h (hull Γ) (Set.fst_image_prod _ hy) (Set.snd_image_prod hx _)

end B1A02.Critic2
