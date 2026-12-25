import Cascade.Assembly
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# But-for contribution and capacity

Fix coordinates `x : ∀ i, X i`, an admitted family `Γ`, and a whole criterion `C`.

* `Pivotal Γ C i x` (**but-for contribution**): `x ∈ Γ`, `C x`, and some admitted `x'` differing from `x` at most at
  `i` fails `C`.
* `Equipped Γ C i`: `i` is pivotal at *some* admitted configuration.
* `CanMatterAt Γ C i x`: `x ∈ Γ ∩ C` and `i` is pivotal at some admitted configuration sharing `x i`; on `Γ ∩ C` it
  depends on `x` only through `x i` (`pivotalUnder_reads_only_value`).  With every
  configuration admitted it is *original* Halpern–Pearl singleton causation in a model with roots only
  (`Causation.HalpernPearl.originalCause_iff_canMatterAt`).  It counts idle disjuncts, which the updated clause AC2(bᵘ)
  rejects (`Causation.HalpernPearl.Examples.IdleRoots`).
* `JointButFor`, `MinimalCause`: a set `S` of members whose joint change, others held at their actual values, defeats
  `C`, minimal under inclusion.  In a model with roots only and every configuration admitted, `JointButFor` is the
  *modified* Halpern–Pearl clause (`Causation.HalpernPearl.modified_flat_iff_jointButFor`).

But-for implies can-matter-at-the-value (`pivotal_imp_canMatter`), which implies equipped (`canMatter_imp_equipped`).

`Examples.OverlappingDisjuncts` is a redundant pair, two members that each interrupt one route.  When both interrupt,
the criterion holds and neither member is a but-for contributor (`neither_pivotal`); both can matter at their actual
value (`both_canMatter`), and the pair is a minimal joint but-for cause (`pair_minimal`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Contribution

variable {ι : Type} {X : ι → Type}

/-- `x'` differs from `x` at most at `i`. -/
def OnlyAt (i : ι) (x x' : ∀ i, X i) : Prop := ∀ j, j ≠ i → x j = x' j

/-- But-for contribution. -/
def Pivotal (Γ C : Set (∀ i, X i)) (i : ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ x' ∈ Γ, OnlyAt i x x' ∧ x' ∉ C

/-- Equipped to matter for `C`. -/
def Equipped (Γ C : Set (∀ i, X i)) (i : ι) : Prop := ∃ x, Pivotal Γ C i x

/-- `i` can matter at its actual value: it is but-for at some admitted configuration with that value.  This is not
but-for contribution at `x`: `x` enters only through `x i` and by being admitted and meeting `C`. -/
def CanMatterAt (Γ C : Set (∀ i, X i)) (i : ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ w, w i = x i ∧ Pivotal Γ C i w

theorem pivotal_imp_canMatter {Γ C : Set (∀ i, X i)} {i : ι} {x : ∀ i, X i} (h : Pivotal Γ C i x) :
    CanMatterAt Γ C i x := ⟨h.1, h.2.1, x, rfl, h⟩

theorem canMatter_imp_equipped {Γ C : Set (∀ i, X i)} {i : ι} {x : ∀ i, X i} (h : CanMatterAt Γ C i x) :
    Equipped Γ C i := let ⟨_, _, w, _, hw⟩ := h; ⟨w, hw⟩

theorem pivotalUnder_reads_only_value {Γ C : Set (∀ i, X i)} {i : ι} {x x' : ∀ i, X i}
    (hx : x ∈ Γ ∩ C) (hx' : x' ∈ Γ ∩ C) (e : x i = x' i) : CanMatterAt Γ C i x ↔ CanMatterAt Γ C i x' := by
  constructor
  · rintro ⟨-, -, w, hw, hp⟩; exact ⟨hx'.1, hx'.2, w, hw.trans e, hp⟩
  · rintro ⟨-, -, w, hw, hp⟩; exact ⟨hx.1, hx.2, w, hw.trans e.symm, hp⟩

/-- `x'` differs from `x` at most on `S`. -/
def OnlyOn (S : Set ι) (x x' : ∀ i, X i) : Prop := ∀ j, j ∉ S → x j = x' j

/-- The members of `S`, changed jointly with the others held at their actual values, defeat `C`. -/
def JointButFor (Γ C : Set (∀ i, X i)) (S : Set ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ x' ∈ Γ, OnlyOn S x x' ∧ x' ∉ C

/-- A minimal joint but-for set. -/
def MinimalCause (Γ C : Set (∀ i, X i)) (S : Set ι) (x : ∀ i, X i) : Prop :=
  JointButFor Γ C S x ∧ ∀ S', S' ⊂ S → ¬ JointButFor Γ C S' x

namespace Examples.OverlappingDisjuncts

/-- Two interrupting members of one route (`false` = interrupts). -/
abbrev Cfg := Fin 2 → Bool

def Γ : Set Cfg := Set.univ

/-- The route is interrupted. -/
def C : Set Cfg := {x | x 0 = false ∨ x 1 = false}

def both : Cfg := fun _ => false

theorem both_holds : both ∈ C := Or.inl rfl

theorem both_canMatter (i : Fin 2) : CanMatterAt Γ C i both := by
  refine ⟨trivial, both_holds, ?_⟩
  fin_cases i
  · refine ⟨![false, true], rfl, trivial, Or.inl rfl, ![true, true], trivial, ?_, by simp [C]⟩
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · rfl
  · refine ⟨![true, false], rfl, trivial, Or.inr rfl, ![true, true], trivial, ?_, by simp [C]⟩
    intro j hj; fin_cases j
    · rfl
    · exact absurd rfl hj

theorem pair_minimal : MinimalCause Γ C {0, 1} both := by
  refine ⟨⟨trivial, both_holds, fun _ => true, trivial, fun j hj => ?_, by simp [C]⟩, ?_⟩
  · exfalso; fin_cases j <;> simp at hj
  · rintro S' hS' ⟨-, -, x', -, hx', hn⟩
    obtain ⟨i, hi, hiS⟩ := Set.exists_of_ssubset hS'
    apply hn
    have hi' : i = 0 ∨ i = 1 := by simpa using hi
    rcases hi' with rfl | rfl
    · exact Or.inl ((hx' 0 hiS).symm)
    · exact Or.inr ((hx' 1 hiS).symm)

theorem neither_pivotal (i : Fin 2) : ¬ Pivotal Γ C i both :=
  pair_minimal.2 {i} (by fin_cases i <;> simp [Set.ssubset_def, Set.subset_def])

end Examples.OverlappingDisjuncts

end Cascade.DutyAssignment.Contribution
