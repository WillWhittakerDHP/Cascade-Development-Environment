import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Rat
import Cascade.Answer.Field
import CascadeMemory.Answer.Polar.Statuses

/-!
# What a comparison of two attributions warrants

`C` is the relation of permitted pairs (specified value, installed or observed value).  `J` is the set of pairs
compatible with the evidence.  A *warranted violation* is `J` nonempty and disjoint from `C`,
`Polar.Statuses.Excluded J (· ∈ C)`; a *warranted conformance* is `J` nonempty and inside `C`,
`Polar.Statuses.Entailed J (· ∈ C)`.  Which pairs may enter `J`, and the relation `C`, are supplied.

* A warranted violation persists on every nonempty part of the evidence (`Polar.Statuses.Excluded.anti`).
  When the forbidden pairs are those of `D` outside `K`, a violation is warranted exactly when `J` is a nonempty part of
  `D \ K`, and conformance when `J` is nonempty and meets `D` only inside `K` (`warranted_of_relieved_iff`).
  `conformance_admission_erases`: admitting only the permitted pairs leaves no warranted violation.
* `crossed_violation`, `crossed_drawing_open`, `crossed_installation_open`: evidence that two outlets differ settles a
  violation while each outlet stays open.
* `midpoint_fixes_valve`: with the inlet pressure known, a reading between filter and valve fixes the valve's share of
  the drop.
* `Licenses.trans`, `agreement_leaves_physical_open`: licences from one reading to the next compose, while agreement of
  declaration and indication leaves the physical value open.
-/

namespace Cascade.DutyAssignment.Services.WarrantedComparison

open Cascade Cascade.Answer
open Polar.Statuses (Entailed Excluded)

section General

variable {S I : Type}

theorem warranted_of_relieved_iff (J D K : Set (S × I)) :
    (Excluded J (· ∈ (D \ K)ᶜ) ↔ J.Nonempty ∧ J ⊆ D \ K) ∧
      (Entailed J (· ∈ (D \ K)ᶜ) ↔ J.Nonempty ∧ J ∩ D ⊆ K) := by
  refine ⟨and_congr Iff.rfl (forall₂_congr fun _ _ => not_not), and_congr Iff.rfl ?_⟩
  exact forall_congr' fun p => by simp only [Set.mem_compl_iff, Set.mem_diff, Set.mem_inter_iff]; tauto

theorem conformance_admission_erases (J C : Set (S × I)) :
    ¬ Excluded (J ∩ C) (· ∈ C) :=
  fun ⟨⟨p, hp⟩, h⟩ => h p hp hp.2

end General

section Crossed

/-- Permitted: installed outlet equals specified outlet under the identity port correspondence. -/
def sameOutlet : Set (Bool × Bool) := {p | p.1 = p.2}

/-- Permitted under the reversed port correspondence. -/
def reversedOutlet : Set (Bool × Bool) := {p | p.1 = !p.2}

/-- Evidence: the installed route crosses the drawn one, nothing more. -/
def crossed : Set (Bool × Bool) := {p | p.1 ≠ p.2}

theorem tf_mem : ((true, false) : Bool × Bool) ∈ crossed := by simp [crossed]
theorem ft_mem : ((false, true) : Bool × Bool) ∈ crossed := by simp [crossed]

theorem crossed_violation : Excluded crossed (· ∈ sameOutlet) :=
  ⟨⟨(true, false), tf_mem⟩, fun _ h => h⟩

theorem crossed_drawing_open : Field.Underdetermined crossed Prod.fst :=
  ⟨(true, false), tf_mem, (false, true), ft_mem, by decide⟩

theorem crossed_installation_open : Field.Underdetermined crossed Prod.snd :=
  ⟨(true, false), tf_mem, (false, true), ft_mem, by decide⟩

end Crossed

section Drops

/-- Pressures along one path on one occasion: supply `s`, drops on the line, at the filter and
at the valve, all nonnegative; the inlet pressure is what remains. -/
structure PathState where
  s : ℚ
  line : ℚ
  filter : ℚ
  valve : ℚ
  line_nn : 0 ≤ line
  filter_nn : 0 ≤ filter
  valve_nn : 0 ≤ valve

def PathState.inlet (x : PathState) : ℚ := x.s - x.line - x.filter - x.valve

/-- Evidence on one occasion: supply 60 at the branch point, inlet 8. -/
def endpoints : Set PathState := {x | x.s = 60 ∧ x.inlet = 8}

def allFilter : PathState := ⟨60, 0, 52, 0, le_refl _, by norm_num, le_refl _⟩
def allValve : PathState := ⟨60, 0, 0, 52, le_refl _, le_refl _, by norm_num⟩

theorem midpoint_fixes_valve (m : ℚ) :
    ∀ x ∈ {x : PathState | x ∈ endpoints ∧ x.s - x.line - x.filter = m}, x.valve = m - 8 := by
  rintro x ⟨⟨_, hin⟩, hm⟩
  simp only [PathState.inlet] at hin
  linarith

end Drops

section FourValues

/-- Four readings of one quantity: what was declared, the setting actually in use, the
physical value, and the indication. -/
structure Readings (X : Type) where
  declared : X
  setting : X
  physical : X
  indication : X

variable {X : Type}

/-- A passage from reading `a` to reading `b` is licensed on a family when `b` equals `a` in
every admitted case. -/
def Licenses (Γ : Set (Readings X)) (a b : Readings X → X) : Prop := ∀ w ∈ Γ, b w = a w

theorem Licenses.trans {Γ : Set (Readings X)} {a b c : Readings X → X}
    (hab : Licenses Γ a b) (hbc : Licenses Γ b c) : Licenses Γ a c :=
  fun w hw => (hbc w hw).trans (hab w hw)

theorem agreement_leaves_physical_open :
    Licenses {w : Readings Bool | w.indication = w.declared} Readings.declared Readings.indication ∧
    Field.Underdetermined {w : Readings Bool | w.indication = w.declared} Readings.physical :=
  ⟨fun _ h => h, ⟨false, false, false, false⟩, rfl, ⟨false, false, true, false⟩, rfl,
    by decide⟩

end FourValues

end Cascade.DutyAssignment.Services.WarrantedComparison
