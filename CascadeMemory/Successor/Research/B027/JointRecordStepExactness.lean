import Mathlib
import Research.B027.HistoryRecords2

open B027.HistoryRecords (D D' P R adm typeOf StepDet stepDet_finite_iff_monotone)


/-!
# B027 · critic-1: when the joint-satisfiability record survives a physical step

Definitions `D`, `D'`, `typeOf` are those of `Research/B027/HistoryRecords.lean` (namespace
`B027.HistoryRecords`); the step condition is `B027.HistoryRecords.StepDet` of
`Research/B027/HistoryRecords2.lean`, which this file first stated on its own.

* The critic's exact step condition (finite `Ψ`): equal old records give equal new records **iff**
  the set of next readings is monotone in the `Ψ`-type among histories of equal reading.  It is now
  `B027.HistoryRecords.stepDet_univ_iff_finite` (which needs only finite types, so in particular
  finite `Ψ`) with `stepDet_finite_iff_monotone`: type-monotone lumpability is `StepDet` over the
  finite families, and the necessity half (any `Ψ`) is `StepDet.mono`; the critic's proof of
  necessity through the families `{h, h'}` and `{h'}` is the proof of `stepDet_finite_iff_monotone`.
* `mono_of_lumpable`: the candidate's reading-level lumpability (`∃ T, Next z ↔ T (w z)`) is the
  special case in which the type is ignored; its "richness" hypothesis is what forces that.
* `InfEx.mono_not_sufficient`: for infinite `Ψ` monotonicity is not sufficient (compactness); a
  second witness beside `B027.HistoryRecords.ExChain.monotone_not_enough`, with two next readings.
* `MarkovEx`: setup-A exactness depends on the attribution domain: on the family of "full"
  attributions `lawful ∩ before A` the reading is exact for a ground that is *not* constant on a
  predecessor set.
-/

set_option autoImplicit false

namespace B027.JointRecordStep

open Set

section Exact

variable {Hist Y Z Z' Y' : Type*}

/-- The candidate's reading-level lumpability is the type-blind special case. -/
theorem mono_of_lumpable (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist)) (T : Y → Y' → Prop)
    (hT : ∀ z y', (∃ z', σ z z' ∧ v' z' = y') ↔ T (w z) y') :
    StepDet {H | H.Finite} fin σ v' w Ψ := by
  rw [stepDet_finite_iff_monotone]
  intro h h' y' hw _ hy
  exact (hT _ y').mpr (hw ▸ (hT _ y').mp hy)

end Exact

/-! ## Infinite `Ψ`: monotonicity does not suffice -/

namespace InfEx

def ψ (n : ℕ) : Set (Option ℕ) := {h | ∀ m, h = some m → n ≤ m}
def Ψ : Set (Set (Option ℕ)) := Set.range ψ
def w : Option ℕ → Unit := fun _ => ()
def σ : Option ℕ → Bool → Prop := fun z z' => z = none ∨ z' = false

theorem some_mem_ψ (n m : ℕ) : some m ∈ ψ n ↔ n ≤ m := by
  constructor
  · intro h; exact h m rfl
  · intro h m' hm; cases hm; exact h

theorem none_mem_ψ (n : ℕ) : none ∈ ψ n := by
  intro m hm; cases hm

theorem mono : StepDet {H | H.Finite} id σ id w Ψ := by
  rw [stepDet_finite_iff_monotone]
  intro h h' y' _ hsub hy
  cases h' with
  | none => exact ⟨y', Or.inl rfl, rfl⟩
  | some m' =>
    cases h with
    | none =>
      exfalso
      have : ψ (m' + 1) ∈ typeOf Ψ (none : Option ℕ) := ⟨⟨m' + 1, rfl⟩, none_mem_ψ _⟩
      have h2 := (hsub this).2
      rw [some_mem_ψ] at h2
      omega
    | some m =>
      obtain ⟨z', hσ, hz'⟩ := hy
      refine ⟨z', ?_, hz'⟩
      rcases hσ with h | h
      · cases h
      · exact Or.inr h

open scoped Classical in
theorem D_eq : D (w ∘ id) Ψ (Set.range some) = D (w ∘ id) Ψ Set.univ := by
  funext y
  ext F
  constructor
  · rintro ⟨hF, k, -, hv, hs⟩; exact ⟨hF, k, trivial, hv, hs⟩
  · rintro ⟨hF, -, -, -, -⟩
    let f : Set (Option ℕ) → ℕ := fun φ => if hφ : ∃ n, ψ n = φ then hφ.choose else 0
    refine ⟨hF, some (F.sup f), ⟨_, rfl⟩, rfl, ?_⟩
    intro φ hφ
    have hex : ∃ n, ψ n = φ := hF (Finset.mem_coe.mpr hφ)
    have hfφ : f φ = hex.choose := by simp only [f, dif_pos hex]
    have hle : f φ ≤ F.sup f := Finset.le_sup hφ
    rw [← hex.choose_spec, some_mem_ψ]
    rw [hfφ] at hle
    exact hle

theorem D'_ne : D' id σ id Ψ (Set.range some) ≠ D' id σ id Ψ Set.univ := by
  intro h
  have hmem : (∅ : Finset (Set (Option ℕ))) ∈ D' id σ id Ψ Set.univ true :=
    ⟨by simp, none, trivial, true, Or.inl rfl, rfl, by simp⟩
  rw [← h] at hmem
  obtain ⟨-, k, ⟨m, rfl⟩, z', hσ, hz', -⟩ := hmem
  simp only [id] at hz'
  subst hz'
  rcases hσ with h | h
  · cases h
  · cases h

/-- **Finiteness of the types cannot be dropped from the sufficiency half of
`B027.HistoryRecords.stepDet_univ_iff_finite`.** -/
theorem mono_not_sufficient :
    StepDet {H | H.Finite} id σ id w Ψ ∧ ¬ StepDet Set.univ id σ id w Ψ :=
  ⟨mono, fun hdet => D'_ne (hdet _ trivial _ trivial D_eq)⟩

end InfEx

/-! ## Setup A: exactness depends on the attribution domain -/

namespace MarkovEx


def code : Bool → Fin 3 := fun x => cond x 1 0
def τ : Bool → Fin 3 → Prop := fun x z => z = 2 ∨ z = code x
def ψ : Set Bool := {false}

/-- "Full" attributions: every lawful continuation of a past in `A`. -/
def full (A : Set Bool) : Set (Bool × Fin 3) := {p | p.1 ∈ A ∧ τ p.1 p.2}

theorem adm_full (A : Set Bool) : adm ψ (full A) = full (A ∩ ψ) := by
  ext ⟨x, z⟩
  simp only [adm, full, Set.mem_setOf_eq, Set.mem_inter_iff]
  tauto

theorem recover (A : Set Bool) : {x | code x ∈ R id (full A)} = A := by
  ext x
  simp only [Set.mem_setOf_eq, R, full, Set.mem_image, id, Prod.exists]
  constructor
  · rintro ⟨x', z, ⟨hx', hτ⟩, rfl⟩
    cases x <;> cases x' <;> simp_all [τ, code]
  · intro hx
    exact ⟨x, code x, ⟨hx, Or.inr rfl⟩, rfl⟩

/-- On full attributions the reading after admitting `ψ` is a function of the reading before,
although `ψ` is not constant on the predecessor set of `2`. -/
theorem exact_on_full_but_not_constant :
    (∃ f : Set (Fin 3) → Set (Fin 3), ∀ A : Set Bool,
        R id (adm ψ (full A)) = f (R id (full A))) ∧
      ¬ (∀ y, ∀ x₁ ∈ P τ Set.univ id y, ∀ x₂ ∈ P τ Set.univ id y, (x₁ ∈ ψ ↔ x₂ ∈ ψ)) := by
  refine ⟨⟨fun S => R id (full ({x | code x ∈ S} ∩ ψ)), fun A => ?_⟩, ?_⟩
  · simp only [adm_full, recover]
  · intro h
    have h1 : false ∈ P τ Set.univ id (2 : Fin 3) := ⟨trivial, 2, Or.inl rfl, rfl⟩
    have h2 : true ∈ P τ Set.univ id (2 : Fin 3) := ⟨trivial, 2, Or.inl rfl, rfl⟩
    have := (h 2 false h1 true h2).mp rfl
    simp [ψ] at this

end MarkovEx

end B027.JointRecordStep
