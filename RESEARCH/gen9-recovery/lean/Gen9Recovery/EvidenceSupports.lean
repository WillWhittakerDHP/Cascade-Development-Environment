import Cascade.Support
import Cascade.Supply

/-!
Gen 9 recovery, evaluator B — statement-level checks against Version N.

1. `conservative_iff_polar`: Gen 9's "no-information law" (`pullback_statuses_iff_covers`, 1March10) in N's terms,
   with yes/no questions only and WITHOUT the `Extends` premise.
2. `resolves_iff_excludes`: a set of observations resolves a question iff, on the family of answer-separated pairs,
   the premises "the pair agrees on observation i" exclude everything — so N's support theory
   (`Cascade.Support`) is the theory of minimal sufficient observation sets (Gen 9 `Evidence`, 1March06).
3. `support_unique_of_essential_excludes`: if the essential premises already exclude, they are the unique support
   (Gen 9 `necessary_unique_minimal`).
-/

namespace Gen9Recovery.EvalB
open Cascade.Answer Cascade.Supply Cascade.Support

theorem conservative_iff_polar {M M' : Type} {Γ : Set M} {Γ' : Set M'} {π : M' → M} :
    Conservative Γ Γ' π ↔ ∀ q : M → Prop, Field Γ' (q ∘ π) = Field Γ q := by
  constructor
  · intro h q; exact (conservative_iff.1 h) Prop q
  · intro h
    unfold Conservative
    ext m
    constructor
    · rintro ⟨m', hm', rfl⟩
      have h1 : True ∈ Field Γ' ((fun x => x = π m') ∘ π) := ⟨m', hm', by simp⟩
      rw [h] at h1
      obtain ⟨m0, hm0, he⟩ := h1
      have : m0 = π m' := by simpa using he
      exact this ▸ hm0
    · intro hm
      have h1 : True ∈ Field Γ (fun x => x = m) := ⟨m, hm, by simp⟩
      rw [← h] at h1
      obtain ⟨m', hm', he⟩ := h1
      have : π m' = m := by simpa using he
      exact ⟨m', hm', this⟩

section Obs
variable {M ι α A : Type}

/-- The answer-separated pairs of a family. -/
def sepPairs (Γ : Set M) (q : M → A) : Set (M × M) := {p | p.1 ∈ Γ ∧ p.2 ∈ Γ ∧ q p.1 ≠ q p.2}

/-- Premise `i`: the pair agrees on observation `i`. -/
def agreeAt (obs : ι → M → α) (i : ι) (p : M × M) : Prop := obs i p.1 = obs i p.2

theorem resolves_iff_excludes (Γ : Set M) (obs : ι → M → α) (q : M → A) (S : Set ι) :
    (∀ m ∈ Γ, ∀ m' ∈ Γ, (∀ i ∈ S, obs i m = obs i m') → q m = q m') ↔
      Excludes (sepPairs Γ q) (agreeAt obs) (fun _ : M × M => ()) Set.univ S := by
  constructor
  · rintro h ⟨m, m'⟩ ⟨⟨hm, hm', hq⟩, hag⟩ _
    exact hq (h m hm m' hm' hag)
  · intro h m hm m' hm' hag
    by_contra hq
    exact h (m, m') ⟨⟨hm, hm', hq⟩, hag⟩ trivial

/-- Inside any finite resolving set there is an inclusion-minimal resolving set (N's `exists_support`). -/
theorem exists_minimal_resolving [DecidableEq ι] (Γ : Set M) (obs : ι → M → α) (q : M → A) (T : Finset ι)
    (hT : ∀ m ∈ Γ, ∀ m' ∈ Γ, (∀ i ∈ T, obs i m = obs i m') → q m = q m') :
    ∃ S ⊆ T, IsSupport (sepPairs Γ q) (agreeAt obs) (fun _ : M × M => ()) Set.univ (↑T) (↑S) :=
  exists_support T (Set.Subset.refl _) ((resolves_iff_excludes Γ obs q ↑T).1 hT)
end Obs

theorem support_unique_of_essential_excludes {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}
    {X : Set A} [DecidableEq P] (C : Finset P) (hC : Excludes base prem q X ↑C)
    (hE : Excludes base prem q X {p | Essential base prem q X ↑C p})
    {S : Set P} (hS : IsSupport base prem q X ↑C S) : S = {p | Essential base prem q X ↑C p} := by
  have hsub : {p | Essential base prem q X ↑C p} ⊆ S :=
    fun p hp => ((essential_iff_forall_support C hC).1 hp).2 S hS
  by_contra hne
  exact hS.2.2 _ ⟨hsub, fun h => hne (Set.Subset.antisymm h hsub)⟩ hE

end Gen9Recovery.EvalB
