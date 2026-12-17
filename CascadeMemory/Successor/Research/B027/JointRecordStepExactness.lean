import Mathlib

/-!
# B027 · critic-1: when the joint-satisfiability record survives a physical step

Definitions `D`, `D'`, `typeOf` are copied verbatim from `Research/B027/HistoryRecords.lean`
(workspace `b027-history-records`, namespace `B027.HistoryRecords`).

* `determines_iff_mono` (finite `Ψ`): equal old records give equal new records **iff** the set of
  next readings is monotone in the `Ψ`-type among histories of equal reading.  The candidate's
  reading-level lumpability (`∃ T, Next z ↔ T (w z)`) is the special case in which the type is
  ignored; its "richness" hypothesis is what forces that.
* `mono_of_determines`: the necessity half holds for every `Ψ`.
* `InfEx.mono_not_sufficient`: for infinite `Ψ` monotonicity is not sufficient (compactness).
* `MarkovEx`: setup-A exactness depends on the attribution domain: on the family of "full"
  attributions `lawful ∩ before A` the reading is exact for a ground that is *not* constant on a
  predecessor set.
-/

set_option autoImplicit false

namespace B027.JointRecordStep

open Set

section Copied

variable {Hist Y : Type*}

def D (v : Hist → Y) (Ψ : Set (Set Hist)) (H : Set Hist) (y : Y) : Set (Finset (Set Hist)) :=
  {F | ↑F ⊆ Ψ ∧ ∃ h ∈ H, v h = y ∧ ∀ ψ ∈ F, h ∈ ψ}

def typeOf (Ψ : Set (Set Hist)) (h : Hist) : Set (Set Hist) := {ψ ∈ Ψ | h ∈ ψ}

variable {Z Z' Y' : Type*}

def D' (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (Ψ : Set (Set Hist)) (H : Set Hist)
    (y' : Y') : Set (Finset (Set Hist)) :=
  {F | ↑F ⊆ Ψ ∧ ∃ h ∈ H, ∃ z', σ (fin h) z' ∧ v' z' = y' ∧ ∀ ψ ∈ F, h ∈ ψ}

end Copied

section Exact

variable {Hist Y Z Z' Y' : Type*}

/-- Type-monotone lumpability: among histories of equal reading, a larger `Ψ`-type has at least
the next readings of a smaller one. -/
def MonoLump (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist)) : Prop :=
  ∀ h h' : Hist, w (fin h) = w (fin h') → typeOf Ψ h ⊆ typeOf Ψ h' →
    ∀ y', (∃ z', σ (fin h) z' ∧ v' z' = y') → ∃ z', σ (fin h') z' ∧ v' z' = y'

/-- Necessity, any `Ψ`. -/
theorem mono_of_determines (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist))
    (hdet : ∀ H H' : Set Hist, D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' →
      D' fin σ v' Ψ H = D' fin σ v' Ψ H') :
    MonoLump fin σ v' w Ψ := by
  intro h h' hw hsub y' hy
  have transfer : ∀ F : Finset (Set Hist), ↑F ⊆ Ψ → (∀ ψ ∈ F, h ∈ ψ) → ∀ ψ ∈ F, h' ∈ ψ := by
    intro F hF hs ψ hψ
    exact (hsub ⟨hF (Finset.mem_coe.mpr hψ), hs ψ hψ⟩).2
  have hD : D (w ∘ fin) Ψ {h, h'} = D (w ∘ fin) Ψ {h'} := by
    funext y
    ext F
    constructor
    · rintro ⟨hF, k, hk, hv, hs⟩
      rcases hk with rfl | hk
      · exact ⟨hF, h', rfl, hw.symm.trans hv, transfer F hF hs⟩
      · rw [Set.mem_singleton_iff] at hk; subst hk
        exact ⟨hF, k, rfl, hv, hs⟩
    · rintro ⟨hF, k, hk, hv, hs⟩
      exact ⟨hF, k, Or.inr hk, hv, hs⟩
  obtain ⟨z', hσ, hv'⟩ := hy
  have hmem : (∅ : Finset (Set Hist)) ∈ D' fin σ v' Ψ {h, h'} y' :=
    ⟨by simp, h, Or.inl rfl, z', hσ, hv', by simp⟩
  rw [hdet _ _ hD] at hmem
  obtain ⟨-, k, hk, z'', hσ', hv'', -⟩ := hmem
  rw [Set.mem_singleton_iff] at hk; subst hk
  exact ⟨z'', hσ', hv''⟩

/-- Sufficiency for finite `Ψ`. -/
theorem determines_of_mono (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist)) (hΨ : Ψ.Finite) (hm : MonoLump fin σ v' w Ψ) :
    ∀ H H' : Set Hist, D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' →
      D' fin σ v' Ψ H = D' fin σ v' Ψ H' := by
  have half : ∀ H H' : Set Hist, D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' →
      ∀ y', D' fin σ v' Ψ H y' ⊆ D' fin σ v' Ψ H' y' := by
    intro H H' hD y' F hFD
    obtain ⟨hF, h, hh, z', hσ, hv', hs⟩ := hFD
    have hfin : (typeOf Ψ h).Finite := hΨ.subset (Set.sep_subset _ _)
    set G := hfin.toFinset with hG
    have hGD : G ∈ D (w ∘ fin) Ψ H (w (fin h)) := by
      refine ⟨?_, h, hh, rfl, ?_⟩
      · intro ψ hψ
        rw [Finset.mem_coe, hG, Set.Finite.mem_toFinset] at hψ
        exact hψ.1
      · intro ψ hψ
        rw [hG, Set.Finite.mem_toFinset] at hψ
        exact hψ.2
    rw [hD] at hGD
    obtain ⟨-, k, hk, hkv, hks⟩ := hGD
    have hsub : typeOf Ψ h ⊆ typeOf Ψ k := by
      intro ψ hψ
      exact ⟨hψ.1, hks ψ (by rw [hG, Set.Finite.mem_toFinset]; exact hψ)⟩
    obtain ⟨z'', hσ', hv''⟩ := hm h k hkv.symm hsub y' ⟨z', hσ, hv'⟩
    exact ⟨hF, k, hk, z'', hσ', hv'', fun ψ hψ =>
      (hsub ⟨hF (Finset.mem_coe.mpr hψ), hs ψ hψ⟩).2⟩
  intro H H' hD
  funext y'
  exact Set.Subset.antisymm (half H H' hD y') (half H' H hD.symm y')

/-- **Exact step condition (finite `Ψ`).** -/
theorem determines_iff_mono (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist)) (hΨ : Ψ.Finite) :
    (∀ H H' : Set Hist, D (w ∘ fin) Ψ H = D (w ∘ fin) Ψ H' →
      D' fin σ v' Ψ H = D' fin σ v' Ψ H') ↔ MonoLump fin σ v' w Ψ :=
  ⟨mono_of_determines fin σ v' w Ψ, determines_of_mono fin σ v' w Ψ hΨ⟩

/-- The candidate's reading-level lumpability is the type-blind special case. -/
theorem mono_of_lumpable (fin : Hist → Z) (σ : Z → Z' → Prop) (v' : Z' → Y') (w : Z → Y)
    (Ψ : Set (Set Hist)) (T : Y → Y' → Prop)
    (hT : ∀ z y', (∃ z', σ z z' ∧ v' z' = y') ↔ T (w z) y') :
    MonoLump fin σ v' w Ψ := by
  intro h h' hw _ y' hy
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

theorem mono : MonoLump id σ id w Ψ := by
  intro h h' _ hsub y' hy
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

/-- **Finiteness of `Ψ` cannot be dropped from `determines_of_mono`.** -/
theorem mono_not_sufficient :
    MonoLump id σ id w Ψ ∧
      ¬ (∀ H H' : Set (Option ℕ), D (w ∘ id) Ψ H = D (w ∘ id) Ψ H' →
        D' id σ id Ψ H = D' id σ id Ψ H') :=
  ⟨mono, fun hdet => D'_ne (hdet _ _ D_eq)⟩

end InfEx

/-! ## Setup A: exactness depends on the attribution domain -/

namespace MarkovEx

/-- Copies of the candidate's setup-A notions. -/
def adm {X Z : Type*} (ψ : Set X) (H : Set (X × Z)) : Set (X × Z) := {p ∈ H | p.1 ∈ ψ}
def R {X Z Y : Type*} (v : Z → Y) (H : Set (X × Z)) : Set Y := (fun p => v p.2) '' H
def P {X Z Y : Type*} (τ : X → Z → Prop) (A₀ : Set X) (v : Z → Y) (y : Y) : Set X :=
  {x ∈ A₀ | ∃ z, τ x z ∧ v z = y}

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
