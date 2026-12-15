import Mathlib

/-!
# CE-22: obligations F1 and F2 of the q5h377qr organization proposal

Self-contained: `E`, `R`, `LocallySettled` and `Diag.r`, `Diag.v` are copied verbatim from
`Research/B026/AnswerPreservation.lean` at exp:88dc060a47c07bea86bf39e3471fbe3f121609bf
(sha256 82ed2577…), in a separate namespace, so nothing here is linked to that file by import.

* F1 `Diag.view_relative`: under the same two windows, the view `x ↦ x 0` is LocallySettled
  and the view `x₀ = x₂` is not (view-relativity of `preserves_all_iff`).
* F2 `R_E_mono`, `R_E_eq_iUnion`, `preserves_all_iff_saturated`, `preserves_all_iff_bool`:
  uniform preservation of a view is recovery of every view-saturated subfamily; for a yes/no
  question, recovery of the two verdict classes.
-/

set_option autoImplicit false

namespace CE22.Proposal

variable {X ι Ω : Type} {L : ι → Type}

def E (r : ∀ i, X → L i) (A : Set X) : ∀ i, Set (L i) := fun i => r i '' A

def R (S : Set X) (r : ∀ i, X → L i) (e : ∀ i, Set (L i)) : Set X :=
  {x | x ∈ S ∧ ∀ i, r i x ∈ e i}

def LocallySettled (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) : Prop :=
  ∀ x ∈ S, ∃ i, ∀ a ∈ S, r i a = r i x → v a = v x

theorem R_E_mono (S : Set X) (r : ∀ i, X → L i) {A B : Set X} (h : A ⊆ B) :
    R S r (E r A) ⊆ R S r (E r B) := by
  rintro x ⟨hxS, hx⟩
  refine ⟨hxS, fun i => ?_⟩
  obtain ⟨a, ha, hax⟩ := hx i
  exact ⟨a, h ha, hax⟩

/-- Reconstruction from the images of `A` is the union of reconstructions from subfamilies
with one witness per description. -/
theorem R_E_eq_iUnion (S : Set X) (r : ∀ i, X → L i) (A : Set X) :
    R S r (E r A) = ⋃ (a : ι → X) (_ : ∀ i, a i ∈ A), R S r (E r (Set.range a)) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨hxS, hx⟩
    choose a haA hax using hx
    exact ⟨a, haA, hxS, fun i => ⟨a i, ⟨i, rfl⟩, hax i⟩⟩
  · rintro ⟨a, haA, hx⟩
    refine R_E_mono S r ?_ hx
    rintro _ ⟨i, rfl⟩
    exact haA i

/-- **Saturated recovery.** A view is preserved under reconstruction for every admitted family
iff every view-saturated admitted subfamily reconstructs inside its own saturation. -/
theorem preserves_all_iff_saturated (S : Set X) (r : ∀ i, X → L i) (v : X → Ω) :
    (∀ A ⊆ S, v '' R S r (E r A) ⊆ v '' A) ↔
      ∀ W : Set Ω, R S r (E r (S ∩ v ⁻¹' W)) ⊆ v ⁻¹' W := by
  constructor
  · intro h W x hx
    obtain ⟨a, ⟨_, haW⟩, hav⟩ := h (S ∩ v ⁻¹' W) Set.inter_subset_left ⟨x, hx, rfl⟩
    show v x ∈ W
    rw [← hav]; exact haW
  · rintro h A hA _ ⟨x, hx, rfl⟩
    have hsub : A ⊆ S ∩ v ⁻¹' (v '' A) := fun a ha => ⟨hA ha, a, ha, rfl⟩
    exact h (v '' A) (R_E_mono S r hsub hx)

/-- For a yes/no question `· ∈ C`: uniform preservation iff both verdict classes are recovered
(reconstruct inside themselves). -/
theorem preserves_all_iff_bool (S : Set X) (r : ∀ i, X → L i) (C : Set X)
    [DecidablePred (· ∈ C)] :
    (∀ A ⊆ S, (fun x => decide (x ∈ C)) '' R S r (E r A) ⊆ (fun x => decide (x ∈ C)) '' A) ↔
      (R S r (E r (S ∩ C)) ⊆ C ∧ R S r (E r (S \ C)) ⊆ Cᶜ) := by
  rw [preserves_all_iff_saturated]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hx' : x ∈ R S r (E r (S ∩ (fun x => decide (x ∈ C)) ⁻¹' {true})) := by
        have : S ∩ (fun x => decide (x ∈ C)) ⁻¹' {true} = S ∩ C := by ext; simp
        rw [this]; exact hx
      simpa using h {true} hx'
    · have hx' : x ∈ R S r (E r (S ∩ (fun x => decide (x ∈ C)) ⁻¹' {false})) := by
        have : S ∩ (fun x => decide (x ∈ C)) ⁻¹' {false} = S \ C := by ext; simp [Set.mem_diff]
        rw [this]; exact hx
      simpa using h {false} hx'
  · rintro ⟨hC, hN⟩ W x hx
    show decide (x ∈ C) ∈ W
    by_cases hxC : x ∈ C
    · -- x has answer true; it must come from a member with answer true
      have hxS : x ∈ S := hx.1
      by_cases hT : true ∈ W
      · simpa [hxC] using hT
      · -- then S ∩ v⁻¹W ⊆ S \ C
        have hsub : S ∩ (fun x => decide (x ∈ C)) ⁻¹' W ⊆ S \ C := by
          rintro a ⟨haS, haW⟩
          refine ⟨haS, fun haC => hT ?_⟩
          simpa [haC] using haW
        exact absurd hxC (hN (R_E_mono S r hsub hx))
    · by_cases hF : false ∈ W
      · simpa [hxC] using hF
      · have hsub : S ∩ (fun x => decide (x ∈ C)) ⁻¹' W ⊆ S ∩ C := by
          rintro a ⟨haS, haW⟩
          refine ⟨haS, by_contra fun haC => hF ?_⟩
          simpa [haC] using haW
        exact absurd (hC (R_E_mono S r hsub hx)) hxC

namespace Diag

abbrev Cfg := Fin 3 → Bool

def r : Bool → Cfg → Bool × Bool
  | false => fun x => (x 0, x 1)
  | true => fun x => (x 1, x 2)

def v : Cfg → Bool := fun x => decide (x 0 = x 2)

/-- **View-relativity (F1).** The same windows settle `x ↦ x 0` everywhere (window `{0,1}`)
but not the question `x₀ = x₂`. -/
theorem view_relative :
    LocallySettled (L := fun _ => Bool × Bool) Set.univ r (fun x : Cfg => x 0) ∧
      ¬ LocallySettled (L := fun _ => Bool × Bool) Set.univ r v := by
  refine ⟨fun x _ => ⟨false, fun a _ h => congrArg Prod.fst h⟩, ?_⟩
  intro h
  obtain ⟨i, hi⟩ := h ![true, false, false] trivial
  cases i
  · have := hi ![true, false, true] trivial rfl
    simp [v] at this
  · have := hi ![false, false, false] trivial rfl
    simp [v] at this

end Diag

end CE22.Proposal
