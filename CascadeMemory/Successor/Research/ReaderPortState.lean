import Mathlib

/-!
# Value preservation versus port-state preservation for an affine writer (B044 critic-1)

Review of card br783kqt item 2. `W`, `Rd`, `St`, `wport`, `rport`, `Cons` are verbatim copies
of `ReaderLoading.*` at exp:2dadc05db098aad2f713a59714c68d5660726e8e
(Research/ReaderLoading.lean).

`ReaderLoading.preserved_iff` is about the assembled *value* `v`: it equals the unloaded value
`E` iff `R g = 0`. If the writer's operating point is read as its port state `(v, i)`, the
unloaded operating point is `(E, 0)` and the assembly preserves it iff `g = 0`
(`portState_preserved_iff`): for an ideal writer `R = 0` with `g = 1`, the value is preserved
and the port state is not (`ideal_writer_value_not_portState`).
-/

namespace ReaderPortState

variable {K : Type} [Field K]

def W (E R : K) : Set (K × K) := {p | p.1 = E - R * p.2}
def Rd (g : K) : Set (K × K) := {p | p.2 = g * p.1}
abbrev St (K : Type) := K × K × K
def wport (m : St K) : K × K := (m.1, m.2.1)
def rport (m : St K) : K × K := (m.1, m.2.2)
def Cons (E R g : K) : Set (St K) :=
  {m | wport m ∈ W E R ∧ rport m ∈ Rd g ∧ m.2.1 = m.2.2}

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- For `R, g ≥ 0` and `E ≠ 0`, every conserving state leaves the writer at its unloaded port
state `(E, 0)` iff `g = 0`. -/
theorem portState_preserved_iff {E R g : K} (hR : 0 ≤ R) (hg : 0 ≤ g) (hE : E ≠ 0) :
    (∀ m ∈ Cons E R g, wport m = (E, 0)) ↔ g = 0 := by
  have hpos : 0 < 1 + R * g := by have := mul_nonneg hR hg; linarith
  have hne : 1 + R * g ≠ 0 := hpos.ne'
  constructor
  · intro h
    set v := E / (1 + R * g) with hv
    have hmem : ((v, g * v, g * v) : St K) ∈ Cons E R g := by
      refine ⟨?_, ?_, rfl⟩
      · show v = E - R * (g * v)
        rw [hv]; field_simp; ring
      · show g * v = g * v
        rfl
    have := h _ hmem
    simp only [wport, Prod.mk.injEq] at this
    have hv0 : v ≠ 0 := by rw [hv]; exact div_ne_zero hE hne
    rcases mul_eq_zero.mp this.2 with h0 | h0
    · exact h0
    · exact absurd h0 hv0
  · rintro rfl m ⟨h1, h2, h3⟩
    obtain ⟨v, i, j⟩ := m
    simp only [wport, rport, W, Rd, Set.mem_ofPred_eq, zero_mul] at h1 h2 h3 ⊢
    subst h2
    subst h3
    simp only [mul_zero, sub_zero] at h1
    rw [h1]

/-- Ideal writer, conducting reader: the value is preserved, the port state is not. -/
theorem ideal_writer_value_not_portState {E : K} (hE : E ≠ 0) :
    (∀ m ∈ Cons E 0 1, m.1 = E) ∧ ¬ ∀ m ∈ Cons E 0 1, wport m = (E, 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, i, j⟩ ⟨h1, -, -⟩
    simpa [wport, W] using h1
  · intro h
    have := (portState_preserved_iff (E := E) le_rfl zero_le_one hE).mp h
    exact one_ne_zero this

end ReaderPortState
