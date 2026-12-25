import CascadeMemory.Inquiry.EvidenceRestriction.StableDescent

/-!
# Threshold form of Ferrers fibres

For finitely many readings, a relation is Ferrers on each interface fibre exactly when within each interface
value it is a pass/fail test on one scale: each inside value has a level, each reading a threshold for each
interface value, and a pair is admitted iff the level exceeds the threshold.

Ferrers relations (Riguet 1951) are also known as biorders (Ducamp & Falmagne 1969, SRC-0207; Doignon, Ducamp &
Falmagne 1984, SRC-0208), perfect scales (Guttman 1944, SRC-0211), and chain graphs (Yannakakis 1981, SRC-0210) or
difference graphs (Hammer, Peled & Sun 1990, SRC-0209).  None of these is read here.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.EvidenceRestriction.StableDescent

theorem fiberFerrers_iff_threshold {X Y V : Type*} [Finite Y] (R : X → Y → Prop) (I : X → V) :
    FiberFerrers R I ↔
      ∃ (level : X → ℕ) (threshold : V → Y → ℕ), ∀ x y, R x y ↔ threshold (I x) y < level x := by
  constructor
  · -- the threshold of `y` counts the readings of the fibre members that do not read `y`
    intro h
    refine ⟨fun x => {y | R x y}.ncard, fun v y => {y' | ∃ x, I x = v ∧ ¬ R x y ∧ R x y'}.ncard,
      fun x y => ⟨fun hxy => ?_, fun hlt => ?_⟩⟩
    · refine Set.ncard_lt_ncard ⟨?_, fun hs => ?_⟩ (Set.toFinite _)
      · rintro y' ⟨x', hI, hn, hx'y'⟩
        exact (h x x' y y' hxy hx'y' hI.symm).resolve_right hn
      · obtain ⟨x', -, hn, hy⟩ := hs hxy
        exact hn hy
    · by_contra hn
      exact hlt.not_ge (Set.ncard_le_ncard (fun y' hy' => ⟨x, rfl, hn, hy'⟩) (Set.toFinite _))
  · rintro ⟨f, g, h⟩ x x' y y' hxy hx'y' hI
    rw [h] at hxy hx'y' ⊢
    rw [h, ← hI]
    rw [← hI] at hx'y'
    omega

end Cascade.Inquiry.EvidenceRestriction.StableDescent
