import CascadeMemory.Inquiry.Schema.OutcomeCells
import CascadeMemory.Settling.Obstructions.Inseparability

/-!
# Sufficient reports, and lifts of the cases

An advance report `f` suffices when each of its fibres is settleable (`ReportSuffices`).

* A sufficient report of an accessible test is worth one reading (`report_test_worth_one_reading`).
* If some response exists, a report that refines a sufficient one suffices (`reportSuffices_of_refines`).  A report that
  suffices for the question "which fibre of `f`?" with no readings refines `f`
  (`refines_of_reportSuffices_fibreQuestion`).
* `Examples.TwoSwitchParity`: one reading does not settle the parity of two bits (`not_one`), and the report of either
  bit lets a reading of the other finish (`reportX_suffices`, `reportY_suffices`).  Without access to the other bit it
  suffices at no allowance (`reportX_fails_without_y`).  With one reading and full access
  there is no coarsest sufficient report (`no_coarsest_sufficient_report`).
* Pulling the demand and every test back along a surjection of the cases changes nothing (`settles_lift_iff`,
  `settleable_lift_iff`).
* `Examples.SharedVersusSeparateTests`: one reading of both bits, each reversed or not, settles their parity if one
  polarity is shared (`shared_settles_one`), and no number of readings does if each bit has its own (`separate_never`).
-/

namespace Cascade.Settling.Remedies

open Cascade.Inquiry.Schema
open Settling
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

theorem settleable_empty [Inhabited Y] (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) :
    Settleable R t A n (∅ : Set X) :=
  ⟨.done default, trivial, fun _ hx => hx.elim⟩

/-! ## Reports -/

/-- An advance report of `f` suffices: each of its fibres is settleable with access `A` and allowance `n`. -/
def ReportSuffices {β : Type} (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ)
    (Γ : Set X) (f : X → β) : Prop :=
  ∀ b, Settleable R t A n (OutcomeCells.cell Γ f b)

theorem report_test_worth_one_reading (R : X → Y → Prop) (t : ι → X → O) {A : Set ι} {n : ℕ}
    {Γ : Set X} {i : ι} (hi : i ∈ A) (h : ReportSuffices R t A n Γ (t i)) :
    Settleable R t A (n + 1) Γ := by
  choose k hk using h
  exact ⟨.ask i k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem reportSuffices_of_refines [Inhabited Y] {β γ : Type} (R : X → Y → Prop)
    (t : ι → X → O) {A : Set ι} {n : ℕ} {Γ : Set X} {f : X → β} {g : X → γ}
    (hfg : ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → f x = f x')
    (h : ReportSuffices R t A n Γ f) : ReportSuffices R t A n Γ g := by
  intro c
  by_cases hc : ∃ x ∈ Γ, g x = c
  · obtain ⟨x₀, hx₀, rfl⟩ := hc
    refine settleable_mono _ _ subset_rfl le_rfl ?_ (h (f x₀))
    rintro x ⟨hx, hgx⟩
    exact ⟨hx, hfg x hx x₀ hx₀ hgx⟩
  · refine settleable_mono _ _ subset_rfl le_rfl ?_ (settleable_empty R t A n)
    rintro x ⟨hx, rfl⟩; exact hc ⟨x, hx, rfl⟩

theorem refines_of_reportSuffices_fibreQuestion {β γ : Type} (t : ι → X → O) {A : Set ι}
    {Γ : Set X} {f : X → β} {g : X → γ}
    (h : ReportSuffices (fun x b => f x = b) t A 0 Γ g) :
    ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → f x = f x' := by
  intro x hx x' hx' hg
  obtain ⟨σ, hw, hs⟩ := h (g x)
  cases σ with
  | done b => exact (hs x ⟨hx, rfl⟩).trans (hs x' ⟨hx', hg.symm⟩).symm
  | ask i k => exact hw.elim

/-! ## The parity of two bits -/

namespace Examples.TwoSwitchParity

/-- Cases: the two bits. Tests: `false` reads `x`, `true` reads `y`. -/
abbrev Case := Bool × Bool
def t (i : Bool) (c : Case) : Bool := if i then c.2 else c.1
def R (c : Case) (p : Bool) : Prop := p = xor c.1 c.2

def readX : Bool := false
def readY : Bool := true

theorem not_one (A : Set Bool) : ¬ Settleable R t A 1 (Set.univ : Set Case) := by
  rintro ⟨σ, hw, hs⟩
  cases σ with
  | done p =>
      have h1 := hs (false, false) trivial; have h2 := hs (false, true) trivial
      simp [R] at h1 h2; simp_all
  | ask i k =>
      obtain ⟨-, hk⟩ := hw
      cases i with
      | false =>
          have hf := hs false
          cases hkf : k false with
          | ask j k' => have := hk false; rw [hkf] at this; exact this
          | done p =>
              rw [hkf] at hf
              have h1 := hf (false, false) ⟨trivial, rfl⟩
              have h2 := hf (false, true) ⟨trivial, rfl⟩
              simp [R] at h1 h2; simp_all
      | true =>
          have hf := hs false
          cases hkf : k false with
          | ask j k' => have := hk false; rw [hkf] at this; exact this
          | done p =>
              rw [hkf] at hf
              have h1 := hf (false, false) ⟨trivial, rfl⟩
              have h2 := hf (true, false) ⟨trivial, rfl⟩
              simp [R] at h1 h2; simp_all

theorem reportX_suffices (A : Set Bool) (hA : readY ∈ A) :
    ReportSuffices R t A 1 (Set.univ : Set Case) (t readX) := by
  intro b
  refine ⟨.ask readY (fun c => .done (xor b c)), ⟨hA, fun _ => trivial⟩, ?_⟩
  intro c
  rintro ⟨x, y⟩ ⟨⟨-, hx⟩, hy⟩
  simp [t, readX, readY] at hx hy
  simp [R, hx, hy]

theorem reportY_suffices (A : Set Bool) (hA : readX ∈ A) :
    ReportSuffices R t A 1 (Set.univ : Set Case) (t readY) := by
  intro b
  refine ⟨.ask readX (fun c => .done (xor c b)), ⟨hA, fun _ => trivial⟩, ?_⟩
  intro c
  rintro ⟨x, y⟩ ⟨⟨-, hy⟩, hx⟩
  simp [t, readX, readY] at hx hy
  simp [R, hx, hy]

theorem reportX_fails_without_y (n : ℕ) :
    ¬ ReportSuffices R t {readX} n (Set.univ : Set Case) (t readX) := fun h => by
  obtain ⟨σ, hw, hs⟩ := h false
  refine not_settles_of_inseparable_within R t (a := (false, false)) (b := (false, true)) (by rintro _ rfl; rfl) ?_ σ n
    (OutcomeCells.cell Set.univ (t readX) false) hw ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ hs
  rintro y ⟨h, h'⟩
  simp [R] at h h'
  simp_all

theorem no_coarsest_sufficient_report :
    ¬ ∃ (β : Type) (L : Case → β), ReportSuffices R t Set.univ 1 Set.univ L ∧
      ∀ (γ : Type) (g : Case → γ), ReportSuffices R t Set.univ 1 Set.univ g →
        ∀ c c', g c = g c' → L c = L c' := by
  rintro ⟨β, L, hL, hleast⟩
  have hx := hleast Bool (t readX) (reportX_suffices _ trivial)
  have hy := hleast Bool (t readY) (reportY_suffices _ trivial)
  have hconst : ∀ c, L c = L (false, false) := by
    rintro ⟨a, b⟩
    cases a <;> cases b
    · rfl
    · exact hx _ _ rfl
    · exact hy _ _ rfl
    · exact (hx (true, true) (true, false) rfl).trans (hy _ _ rfl)
  apply not_one Set.univ
  refine settleable_mono _ _ subset_rfl le_rfl ?_ (hL (L (false, false)))
  intro c _; exact ⟨trivial, hconst c⟩

end Examples.TwoSwitchParity

/-! ## Lifts of the cases -/

theorem settles_lift_iff {X' : Type} (π : X' → X) (hπ : Function.Surjective π)
    (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (σ : Tree ι O Y) (Γ : Set X),
      settles (fun x' y => R (π x') y) (fun i x' => t i (π x')) σ (π ⁻¹' Γ) ↔ settles R t σ Γ
  | .done y, Γ => by
      constructor
      · intro h x hx
        obtain ⟨x', rfl⟩ := hπ x
        exact h x' hx
      · intro h x' hx'; exact h _ hx'
  | .ask i k, Γ => by
      have hc : ∀ o, cell (fun i x' => t i (π x')) (π ⁻¹' Γ) i o = π ⁻¹' (cell t Γ i o) := by
        intro o; rfl
      simp only [settles]
      exact forall_congr' fun o => by rw [hc o]; exact settles_lift_iff π hπ R t (k o) _

theorem settleable_lift_iff {X' : Type} (π : X' → X) (hπ : Function.Surjective π)
    (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) :
    Settleable (fun x' y => R (π x') y) (fun i x' => t i (π x')) A n (π ⁻¹' Γ) ↔
      Settleable R t A n Γ := by
  unfold Settleable
  exact exists_congr fun σ => and_congr_right fun _ => settles_lift_iff π hπ R t σ Γ

/-! ## Shared and separate polarities -/

namespace Examples.SharedVersusSeparateTests

/-- One polarity shared by both channels: cases `(x, y, h)`; one test, reading `(x ⊕ h, y ⊕ h)`. -/
abbrev Case1 := Bool × Bool × Bool
def inst1 (_ : Unit) (c : Case1) : Bool × Bool := (xor c.1 c.2.2, xor c.2.1 c.2.2)
def R1 (c : Case1) (p : Bool) : Prop := p = xor c.1 c.2.1

theorem shared_settles_one :
    Settleable R1 inst1 Set.univ 1 (Set.univ : Set Case1) := by
  refine ⟨.ask () (fun o => .done (xor o.1 o.2)), ⟨trivial, fun _ => trivial⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨x, y, h⟩ ⟨-, hab⟩
  simp only [inst1, Prod.mk.injEq] at hab
  obtain ⟨rfl, rfl⟩ := hab
  simp [R1]; cases x <;> cases y <;> cases h <;> rfl

/-- Each channel with its own polarity: cases `(x, y, h₁, h₂)`; one test, reading `(x ⊕ h₁, y ⊕ h₂)`. -/
abbrev Case2 := Bool × Bool × Bool × Bool
def inst2 (_ : Unit) (c : Case2) : Bool × Bool := (xor c.1 c.2.2.1, xor c.2.1 c.2.2.2)
def R2 (c : Case2) (p : Bool) : Prop := p = xor c.1 c.2.1

theorem separate_never (A : Set Unit) (n : ℕ) :
    ¬ Settleable R2 inst2 A n (Set.univ : Set Case2) := by
  rintro ⟨σ, hw, hs⟩
  refine not_settles_of_inseparable_within R2 inst2 (a := (false, false, false, false))
    (b := (false, true, false, true)) (fun _ _ => rfl) ?_ σ n _ hw trivial trivial hs
  intro p ⟨h1, h2⟩; simp [R2] at h1 h2; simp_all

end Examples.SharedVersusSeparateTests

end Cascade.Settling.Remedies
