import Cascade.Assembly
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Duty, capacity, availability and contribution are different carriers (B3-A08, on N-r2)

Nothing here is adopted.  Books I–II are imported, not changed.  This is a prerequisite study for
later role, not a role theory.

Fix coordinates `x : ∀ i, X i`, an admitted family `Γ`, and a whole criterion `C`.

* `Pivotal Γ C i x` (**but-for contribution**): `x ∈ Γ`, `C x`, and some admitted `x'` differing from
  `x` only at `i` fails `C`.
* `Equipped Γ C i`: `i` is pivotal at *some* admitted configuration — the arrangement equips `i` to
  matter for `C`.
* `CanMatterAt Γ C i x`: `x ∈ Γ ∩ C` and `i` is pivotal at some admitted configuration sharing `x i`.
  It reads the actual configuration only through the value `x i` — a value-level capacity, *not*
  Halpern–Pearl actual causation.  (The first draft called it `PivotalUnder` "after Halpern and Pearl";
  the independent critic showed it counts idle disjuncts and fails HP's AC2(b) — `CRITIC.md`
  finding 4, `CriticProbe.Redundant.*` — so the attribution was withdrawn.)
* `JointButFor`, `MinimalCause`: a set `S` of members whose joint change, others held at their actual
  values, defeats `C`, minimal under inclusion.  In a flat model (no structural equations) this is
  the shape of the *modified* HP definition (Halpern 2015), which holds non-intervened variables at
  their actual values.
* `Duty`: a supplied designation; nothing in `Γ` or `C` determines it (here by definition).

Results:

* `Over.neither_pivotal`, `Over.both_equipped`, `Over.both_canMatter`, `Over.pair_minimal`: for a
  redundant pair (the A05 trap/valve shape), when both interrupt, the whole criterion holds,
  **neither member is a but-for contributor**, both are equipped, both can matter at their actual
  value, and the *pair* is the minimal joint but-for cause (each member is "part of a cause").  Which
  of these one calls "contribution" is an interpretive choice; even the HP versions disagree on
  overdetermination.
* `pivotal_imp_canMatter`, `canMatter_imp_equipped`: but-for ⇒ can-matter-at-value ⇒ equipped.
* `Over.duty_free`: two different duty designations are compatible with the same family and criterion.

Configuration sets carry no structural equations; on a correlated `Γ`, "change only `i`" can leave the
family.  An account of contribution for later role needs a causal (structural or historical) layer.
-/

set_option autoImplicit false

namespace B3A08.Contribution

variable {ι : Type} {X : ι → Type}

/-- `x'` differs from `x` at most at `i`. -/
def OnlyAt (i : ι) (x x' : ∀ i, X i) : Prop := ∀ j, j ≠ i → x j = x' j

/-- But-for contribution. -/
def Pivotal (Γ C : Set (∀ i, X i)) (i : ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ x' ∈ Γ, OnlyAt i x x' ∧ x' ∉ C

/-- Equipped to matter for `C`. -/
def Equipped (Γ C : Set (∀ i, X i)) (i : ι) : Prop := ∃ x, Pivotal Γ C i x

/-- Contribution under a contingency on the other coordinates. -/
def CanMatterAt (Γ C : Set (∀ i, X i)) (i : ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ w, w i = x i ∧ Pivotal Γ C i w

theorem pivotal_imp_canMatter {Γ C : Set (∀ i, X i)} {i : ι} {x : ∀ i, X i} (h : Pivotal Γ C i x) :
    CanMatterAt Γ C i x := ⟨h.1, h.2.1, x, rfl, h⟩

theorem canMatter_imp_equipped {Γ C : Set (∀ i, X i)} {i : ι} {x : ∀ i, X i} (h : CanMatterAt Γ C i x) :
    Equipped Γ C i := let ⟨_, _, w, _, hw⟩ := h; ⟨w, hw⟩

/-- `x'` differs from `x` at most on `S`. -/
def OnlyOn (S : Set ι) (x x' : ∀ i, X i) : Prop := ∀ j, j ∉ S → x j = x' j

/-- The members of `S`, changed jointly with the others held at their actual values, defeat `C`. -/
def JointButFor (Γ C : Set (∀ i, X i)) (S : Set ι) (x : ∀ i, X i) : Prop :=
  x ∈ Γ ∧ x ∈ C ∧ ∃ x' ∈ Γ, OnlyOn S x x' ∧ x' ∉ C

/-- A minimal joint but-for set. -/
def MinimalCause (Γ C : Set (∀ i, X i)) (S : Set ι) (x : ∀ i, X i) : Prop :=
  JointButFor Γ C S x ∧ ∀ S', S' ⊂ S → ¬ JointButFor Γ C S' x

/-- A supplied duty: which member is designated responsible for `C`. -/
structure Duty (ι : Type) where
  holder : ι

namespace Over

/-- Two interrupting members of one route (`false` = interrupts). -/
abbrev Cfg := Fin 2 → Bool

def Γ : Set Cfg := Set.univ

/-- The route is interrupted. -/
def C : Set Cfg := {x | x 0 = false ∨ x 1 = false}

def both : Cfg := fun _ => false

theorem both_holds : both ∈ C := Or.inl rfl

/-- **Overdetermination: neither interrupting member is a but-for contributor.** -/
theorem neither_pivotal (i : Fin 2) : ¬ Pivotal Γ C i both := by
  rintro ⟨-, -, x', -, hx', hn⟩
  apply hn
  fin_cases i
  · exact Or.inr ((hx' 1 (by decide)).symm)
  · exact Or.inl ((hx' 0 (by decide)).symm)

/-- **Both are equipped to matter.** -/
theorem both_equipped (i : Fin 2) : Equipped Γ C i := by
  fin_cases i
  · refine ⟨![false, true], trivial, Or.inl rfl, ![true, true], trivial, ?_, ?_⟩
    · intro j hj; fin_cases j
      · exact absurd rfl hj
      · rfl
    · simp [C]
  · refine ⟨![true, false], trivial, Or.inr rfl, ![true, true], trivial, ?_, ?_⟩
    · intro j hj; fin_cases j
      · rfl
      · exact absurd rfl hj
    · simp [C]

/-- **Both contribute under a contingency.** -/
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

/-- **The pair is the minimal joint but-for cause.** -/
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

/-- **Duty is supplied**: both designations are consistent with the same family and criterion, and
they differ. -/
theorem duty_free : (⟨0⟩ : Duty (Fin 2)) ≠ ⟨1⟩ ∧ Equipped Γ C (⟨0⟩ : Duty (Fin 2)).holder ∧
    Equipped Γ C (⟨1⟩ : Duty (Fin 2)).holder :=
  ⟨by simp, both_equipped 0, both_equipped 1⟩

end Over

end B3A08.Contribution
