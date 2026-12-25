import Cascade.Observation
import Cascade.Relational

/-!
# Middle exchange inside a family

Middles are restricted to a family `Γ`, and an exchanged middle must lie in `Γ` again.  It suffices that every member
with the value of a middle reached from `a` is matched, in all its outputs, by some member reached from `a`
(`FamilyMatch`, `FamilyMatch.middleExchange`).  Either saturation relative to `Γ` gives this: members of one value
have the same outputs, or they are reached from the same points.  When each member has at most one output the condition
is also necessary (`familyMatch_iff_of_functional`); in general it is not (`familyMatch_not_necessary`), since
different outputs may have different witnesses.
-/

set_option autoImplicit false

namespace Cascade.Relational

variable {α μ ν γ : Type} {Γ : Set μ} {R : α → μ → Prop} {h : μ → ν} {S : μ → γ → Prop}

/-- A member of `Γ` with the value of one that `a` reaches has all its outputs at a single member that `a` reaches. -/
def FamilyMatch (Γ : Set μ) (R : α → μ → Prop) (h : μ → ν) (S : μ → γ → Prop) : Prop :=
  ∀ a, ∀ m ∈ Γ, ∀ m' ∈ Γ, R a m → h m = h m' → ∃ m'' ∈ Γ, R a m'' ∧ ∀ c, S m' c → S m'' c

theorem FamilyMatch.middleExchange (hm : FamilyMatch Γ R h S) :
    MiddleExchange (fun a m => m ∈ Γ ∧ R a m) h (fun m c => m ∈ Γ ∧ S m c) := by
  rintro a c ⟨_, ⟨m, ⟨hΓ, hR⟩, rfl⟩, m', e, hΓ', hS⟩
  obtain ⟨m'', hΓ'', hR', hS'⟩ := hm a m hΓ m' hΓ' hR e.symm
  exact ⟨m'', ⟨hΓ'', hR'⟩, hΓ'', hS' c hS⟩

theorem familyMatch_of_resolves (hs : Observation.Resolves Γ h S) : FamilyMatch Γ R h S :=
  fun _ m hm m' hm' hR e => ⟨m, hm, hR, fun _ hS => hs m hm m' hm' e ▸ hS⟩

theorem familyMatch_of_leftSat (hs : ∀ a, ∀ m ∈ Γ, ∀ m' ∈ Γ, R a m → h m = h m' → R a m') : FamilyMatch Γ R h S :=
  fun a m hm m' hm' hR e => ⟨m', hm', hs a m hm m' hm' hR e, fun _ => id⟩

theorem familyMatch_iff_of_functional (hS : ∀ m ∈ Γ, ∀ c c', S m c → S m c' → c = c') :
    FamilyMatch Γ R h S ↔ MiddleExchange (fun a m => m ∈ Γ ∧ R a m) h (fun m c => m ∈ Γ ∧ S m c) := by
  refine ⟨FamilyMatch.middleExchange, fun hx a m hm m' hm' hR e => ?_⟩
  by_cases hc : ∃ c, S m' c
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨m'', ⟨hΓ, hR'⟩, -, hS'⟩ := hx a c ⟨h m, ⟨m, ⟨hm, hR⟩, rfl⟩, m', e.symm, hm', hc⟩
    exact ⟨m'', hΓ, hR', fun c' hc' => hS m' hm' c c' hc hc' ▸ hS'⟩
  · exact ⟨m, hm, hR, fun c h => (hc ⟨c, h⟩).elim⟩

theorem familyMatch_not_necessary :
    let R : Unit → Fin 3 → Prop := fun _ m => m ≠ 2
    let S : Fin 3 → Bool → Prop := fun m c => m = 2 ∨ (m = 0 ↔ c = true)
    MiddleExchange (fun a m => m ∈ Set.univ ∧ R a m) (fun _ => ()) (fun m c => m ∈ Set.univ ∧ S m c) ∧
      ¬ FamilyMatch Set.univ R (fun _ => ()) S := by
  refine ⟨fun _ c _ => ?_, fun H => ?_⟩
  · cases c
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
  · obtain ⟨m, -, hm, hS⟩ := H () 0 trivial 2 trivial (by decide) rfl
    have := hS true (.inl rfl)
    have := hS false (.inl rfl)
    simp_all

end Cascade.Relational
