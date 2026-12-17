import Research.B032.TestCalculus
import Research.B064.PoolingCertificates

/-!
# Bridge: the certificate criterion is B032's `all_iff_covered` on pattern cells

Carrier: the background cases `Bg B = {x // B x}`. Retained tests: the pattern cells
`cell B x s = {y ∈ B | y agrees with x on s}`, `s.card ≤ d`.

* `same_iff_cells`: for subfamilies of `B`, `Same d F G` is B032's `Same` on the
  pattern cells (F and G hit the same cells).
* `covered_iff_locallyRefutable`: B032's `Covered (cells d B) {y | ¬ C y}` is
  `LocallyRefutable d B C`.
* `invariant_certain_iff_via_B032`: the certificate criterion re-derived from
  `FutureTests.all_iff_covered` (universal tests: "every member lies in U" is decided
  iff `Uᶜ` is covered).
-/

namespace PoolingCertificates.Bridge

open PoolingCertificates

universe u v

variable {I : Type u} {V : Type v}

abbrev Bg (B : Family I V) := {x : Case I V // B x}

def cell (B : Family I V) (x : Case I V) (s : Finset I) : Set (Bg B) :=
  {y | ∀ i ∈ s, x i = y.1 i}

def cells (d : ℕ) (B : Family I V) : Set (Set (Bg B)) :=
  {T | ∃ x : Case I V, ∃ s : Finset I, s.card ≤ d ∧ T = cell B x s}

def toSet (B : Family I V) (F : Family I V) : Set (Bg B) := {y | F y.1}

def ofSet {B : Family I V} (D : Set (Bg B)) : Family I V :=
  fun x => ∃ h : B x, (⟨x, h⟩ : Bg B) ∈ D

theorem ofSet_le {B : Family I V} (D : Set (Bg B)) : ofSet D ≤ B :=
  fun _ h => h.1

theorem toSet_ofSet {B : Family I V} (D : Set (Bg B)) : toSet B (ofSet D) = D := by
  ext ⟨x, hx⟩
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩

theorem same_iff_cells {d : ℕ} {B F G : Family I V} (hF : F ≤ B) (hG : G ≤ B) :
    Same d F G ↔ FutureTests.Same (cells d B) (toSet B F) (toSet B G) := by
  have cov : ∀ {F G : Family I V}, G ≤ B → Covers d F G →
      ∀ T ∈ cells d B, FutureTests.Hit (toSet B F) T → FutureTests.Hit (toSet B G) T := by
    intro F G hG hc T hT hit
    obtain ⟨x, s, hs, rfl⟩ := hT
    obtain ⟨y, hy, hyc⟩ := hit
    obtain ⟨z, hz, ha⟩ := hc y.1 hy s hs
    exact ⟨⟨z, hG z hz⟩, hz, fun i hi => (hyc i hi).trans (ha i hi)⟩
  constructor
  · intro h T hT
    exact ⟨cov hG h.1 T hT, cov hF h.2 T hT⟩
  · intro h
    have back : ∀ {F G : Family I V}, F ≤ B →
        FutureTests.Same (cells d B) (toSet B F) (toSet B G) → Covers d F G := by
      intro F G hF h x hx s hs
      obtain ⟨⟨z, _⟩, hz, ha⟩ := (h (cell B x s) ⟨x, s, hs, rfl⟩).mp
        ⟨⟨x, hF x hx⟩, hx, fun _ _ => rfl⟩
      exact ⟨z, hz, ha⟩
    exact ⟨back hF h, back hG (fun T hT => (h T hT).symm)⟩

theorem covered_iff_locallyRefutable (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    FutureTests.Covered (cells d B) ({y : Bg B | C y.1}ᶜ) ↔ LocallyRefutable d B C := by
  constructor
  · intro hc x hBx hCx
    obtain ⟨T, ⟨z, s, hs, rfl⟩, hxT, sub⟩ := hc ⟨x, hBx⟩ hCx
    refine ⟨s, hs, fun y hBy hCy ha => ?_⟩
    have : (⟨y, hBy⟩ : Bg B) ∈ cell B z s := fun i hi => (hxT i hi).trans (ha i hi)
    exact sub this hCy
  · intro h y hy
    obtain ⟨s, hs, ref⟩ := h y.1 y.2 hy
    refine ⟨cell B y.1 s, ⟨y.1, s, hs, rfl⟩, fun _ _ => rfl, ?_⟩
    intro z hz hCz
    exact ref z.1 z.2 hCz hz

theorem certain_iff_all {B F : Family I V} (hF : F ≤ B) (C : Case I V → Prop) :
    Certain F C ↔ FutureTests.All (toSet B F) {y : Bg B | C y.1} := by
  constructor
  · intro h y hy
    exact h y.1 hy
  · intro h x hx
    exact h (show (⟨x, hF x hx⟩ : Bg B) ∈ toSet B F from hx)

/-- The certificate criterion, derived from `FutureTests.all_iff_covered`. -/
theorem invariant_certain_iff_via_B032 (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    Invariant d B (fun F => Certain F C) ↔ LocallyRefutable d B C := by
  rw [← covered_iff_locallyRefutable, ← FutureTests.all_iff_covered]
  constructor
  · intro h D E hDE
    have hD := ofSet_le D
    have hE := ofSet_le E
    have hs : Same d (ofSet D) (ofSet E) := by
      rw [same_iff_cells hD hE, toSet_ofSet, toSet_ofSet]
      exact hDE
    have : Certain (ofSet D) C ↔ Certain (ofSet E) C := h _ _ hD hE hs
    rw [certain_iff_all hD, certain_iff_all hE, toSet_ofSet, toSet_ofSet] at this
    exact this
  · intro h F G hF hG hs
    simp only
    rw [certain_iff_all hF, certain_iff_all hG]
    exact h _ _ ((same_iff_cells hF hG).mp hs)

end PoolingCertificates.Bridge
