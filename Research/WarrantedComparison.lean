import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Cascade.Answer.Field
import Cascade.Observation

/-!
# What a comparison of two attributions warrants

`C` is the relation of permitted pairs (specified value, installed/observed value).
`J` is the set of pairs compatible with the evidence under grounded readings.
A *warranted violation* is `J` nonempty and disjoint from `C`.

Results: monotonicity under grounded refinement; conformance-for-admission erases violations;
the crossed family settles a violation while both coordinates stay open; a correspondence
chosen post hoc for label agreement always exists when the partitions agree (so it can detect
nothing); violation without a culprit (two valves); anchoring and coupling; and a pressure-drop
model in which the shortfall is located while its apportionment stays open until an
intermediate reading on the same occasion is supplied.
-/

namespace CascadeResearch.WarrantedComparison

open Cascade Cascade.Answer

section General

variable {S I : Type}

/-- Evidence-admitted pairs are nonempty and none is permitted. -/
def WarrantedViolation (J C : Set (S × I)) : Prop := J.Nonempty ∧ J ∩ C = ∅

/-- Evidence-admitted pairs are nonempty and all are permitted. -/
def WarrantedConformance (J C : Set (S × I)) : Prop := J.Nonempty ∧ J ⊆ C

/-- A grounded refinement of the evidence (a nonempty subfamily) never overturns a warranted
violation. -/
theorem violation_of_refinement {J J' C : Set (S × I)} (h : WarrantedViolation J C)
    (sub : J' ⊆ J) (ne : J'.Nonempty) : WarrantedViolation J' C :=
  ⟨ne, Set.eq_empty_of_subset_empty (h.2 ▸ Set.inter_subset_inter_left C sub)⟩

/-- Admitting only conforming pairs (`J ∩ C`) makes a warranted violation impossible:
either the admitted family is empty or it conforms. -/
theorem conformance_admission_erases (J C : Set (S × I)) :
    ¬ WarrantedViolation (J ∩ C) C := by
  rintro ⟨⟨p, hpJ, hpC⟩, hempty⟩
  have : p ∈ (J ∩ C) ∩ C := ⟨⟨hpJ, hpC⟩, hpC⟩
  rw [hempty] at this
  exact this

/-- In particular, on a family that warrants a violation, conformance-for-admission leaves
the empty family. -/
theorem conformance_admission_empties {J C : Set (S × I)} (h : WarrantedViolation J C) :
    J ∩ C = ∅ := h.2

end General

section Crossed

/-- Permitted: installed outlet equals specified outlet under the identity port correspondence. -/
def sameOutlet : Set (Bool × Bool) := {p | p.1 = p.2}

/-- Permitted under the reversed port correspondence. -/
def reversedOutlet : Set (Bool × Bool) := {p | p.1 = !p.2}

/-- Evidence: the trace shows the installed route crosses the drawn one, nothing more. -/
def crossed : Set (Bool × Bool) := {p | p.1 ≠ p.2}

theorem tf_mem : ((true, false) : Bool × Bool) ∈ crossed := by simp [crossed]
theorem ft_mem : ((false, true) : Bool × Bool) ∈ crossed := by simp [crossed]

theorem crossed_violation : WarrantedViolation crossed sameOutlet := by
  refine ⟨⟨(true, false), tf_mem⟩, ?_⟩
  ext p; simp [crossed, sameOutlet]

/-- The violation is settled while the drawn outlet stays open ... -/
theorem crossed_drawing_open : Field.Underdetermined crossed Prod.fst :=
  ⟨(true, false), tf_mem, (false, true), ft_mem, by decide⟩

/-- ... and the installed outlet stays open. -/
theorem crossed_installation_open : Field.Underdetermined crossed Prod.snd :=
  ⟨(true, false), tf_mem, (false, true), ft_mem, by decide⟩

/-- The same evidence conforms under the reversed correspondence: the verdict is fixed by
which correspondence is warranted, not by the evidence alone. -/
theorem crossed_conforms_reversed : WarrantedConformance crossed reversedOutlet := by
  refine ⟨⟨(true, false), tf_mem⟩, ?_⟩
  rintro ⟨a, b⟩ h
  simp [crossed, reversedOutlet] at *
  cases a <;> cases b <;> simp_all

end Crossed

section Correspondence

variable {M A B : Type}

/-- **Post-hoc correspondences see only partitions.** If two questions induce the same
partition of a family, some relabelling `σ` makes them agree everywhere on it. (Exactly: such a
`σ` exists iff `q` resolves `p`, `Cascade.Observation.resolves_iff_factor`; it is injective on
the field iff the partitions coincide.) So agreement under a correspondence chosen afterwards
tests partition refinement and nothing finer: a pointwise discrepancy, or a false one, is
relative to a correspondence warranted on other grounds. -/
theorem restates_gives_correspondence [Nonempty A] (Γ : Set M) (p : M → A) (q : M → B)
    (h : Cascade.Observation.Restates Γ p q) :
    ∃ σ : B → A, ∀ m ∈ Γ, p m = σ (q m) := by
  classical
  have hr := Cascade.Observation.restates_iff.mp h
  refine ⟨fun b => if hb : ∃ m ∈ Γ, q m = b then p hb.choose else Classical.arbitrary A, ?_⟩
  intro m hm
  have hb : ∃ m' ∈ Γ, q m' = q m := ⟨m, hm, rfl⟩
  simp only [hb, dite_true]
  obtain ⟨hm', hq⟩ := hb.choose_spec
  exact ((hr _ hm' m hm).mpr hq).symm

end Correspondence

section TwoValves

/-- `true` = open. Both valves are required closed. -/
def allClosed : Set (Fin 2 → Bool) := {v | ∀ i, v i = false}

/-- A reliable "open" report whose subject is one of the two valves, unidentified. -/
def someOpen : Set (Fin 2 → Bool) := {v | ∃ i, v i = true}

/-- Located at valve `i`: in every surviving case valve `i` is outside its permission. -/
def LocatedAt (J : Set (Fin 2 → Bool)) (i : Fin 2) : Prop := ∀ v ∈ J, v i = true

theorem someOpen_violates : someOpen.Nonempty ∧ someOpen ∩ allClosed = ∅ := by
  refine ⟨⟨fun _ => true, 0, rfl⟩, ?_⟩
  ext v; simp only [someOpen, allClosed, Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨i, hi⟩ h; simp [h i] at hi

/-- Violation without a culprit: no valve is open in every surviving case. -/
theorem someOpen_not_located : ∀ i, ¬ LocatedAt someOpen i := by
  intro i h
  fin_cases i
  · exact absurd (h ![false, true] ⟨1, rfl⟩) (by decide)
  · exact absurd (h ![true, false] ⟨0, rfl⟩) (by decide)

/-- Anchoring the report to the target settles the target. -/
theorem anchored_target : LocatedAt {v | v 0 = true} 0 := fun _ h => h

/-- Anchoring it to the neighbour leaves the target open in the independent family. -/
theorem anchored_neighbour_open :
    Field.Underdetermined {v : Fin 2 → Bool | v 1 = true} (fun v => v 0) :=
  ⟨![true, true], rfl, ![false, true], rfl, by decide⟩

/-- A coupling law (the valves move together) lets the neighbour's reading settle the target. -/
theorem coupled_neighbour_settles :
    LocatedAt ({v | v 1 = true} ∩ {v | v 0 = v 1}) 0 := by
  rintro v ⟨h1, h01⟩
  simp only [Set.mem_setOf_eq] at h1 h01
  rw [h01, h1]

/-- Location by elimination: a conforming reading of the other valve, together with the
violation, locates the fault at the target. (The completeness of the component list is built
in by the type `Fin 2`.) -/
theorem located_by_elimination : LocatedAt (someOpen ∩ {v | v 1 = false}) 0 := by
  rintro v ⟨⟨i, hi⟩, h1⟩
  simp only [Set.mem_setOf_eq] at h1
  fin_cases i
  · exact hi
  · simp_all

end TwoValves

section Location

variable {ι : Type} {X : ι → Type}

/-- For a componentwise requirement, a violation says every surviving case breaks *some*
component (∀∃); location at a component is the stronger ∃∀. -/
theorem violation_iff_each_case_breaks (J : Set (∀ i, X i)) (P : ∀ i, Set (X i)) :
    J ∩ {v | ∀ i, v i ∈ P i} = ∅ ↔ ∀ v ∈ J, ∃ i, v i ∉ P i := by
  constructor
  · intro h v hv
    by_contra hc
    push Not at hc
    have : v ∈ J ∩ {v | ∀ i, v i ∈ P i} := ⟨hv, hc⟩
    rw [h] at this; exact this
  · intro h
    ext v
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hall
    obtain ⟨i, hi⟩ := h v hv
    exact hi (hall i)

/-- When the evidence fixes the case completely, the two coincide: a violation is located. -/
theorem singleton_violation_located (v : ∀ i, X i) (P : ∀ i, Set (X i))
    (h : {v} ∩ {w | ∀ i, w i ∈ P i} = ∅) : ∃ i, ∀ w ∈ ({v} : Set (∀ i, X i)), w i ∉ P i := by
  obtain ⟨i, hi⟩ := (violation_iff_each_case_breaks _ P).mp h v rfl
  exact ⟨i, fun w hw => by rw [hw]; exact hi⟩

end Location

section Shortfall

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

/-- Evidence on one occasion: supply 60 at the branch point, inlet 8. (The aligned-occasion
reading of the supply is itself a premise.) -/
def endpoints : Set PathState := {x | x.s = 60 ∧ x.inlet = 8}

/-- The inlet reading alone settles the shortfall against a 40–60 requirement. -/
theorem shortfall_settled : ∀ x ∈ endpoints, x.inlet ∉ Set.Icc (40 : ℚ) 60 := by
  rintro x ⟨_, h⟩; rw [h]; norm_num

def allFilter : PathState := ⟨60, 0, 52, 0, le_refl _, by norm_num, le_refl _⟩
def allValve : PathState := ⟨60, 0, 0, 52, le_refl _, le_refl _, by norm_num⟩

/-- The share of the drop attributable to the filter is open on the endpoint evidence. -/
theorem filter_share_open : Field.Underdetermined endpoints PathState.filter :=
  ⟨allFilter, ⟨rfl, by norm_num [PathState.inlet, allFilter]⟩,
   allValve, ⟨rfl, by norm_num [PathState.inlet, allValve]⟩, by norm_num [allFilter, allValve]⟩

/-- A reading `m` between filter and valve on the same occasion discriminates: it fixes the
valve's share. -/
theorem midpoint_fixes_valve (m : ℚ) :
    ∀ x ∈ {x : PathState | x ∈ endpoints ∧ x.s - x.line - x.filter = m}, x.valve = m - 8 := by
  rintro x ⟨⟨_, hin⟩, hm⟩
  simp only [PathState.inlet] at hin
  linarith

end Shortfall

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

/-- Declaration-to-indication by a chain of grounds: configuration (setting = declared),
control (physical = setting), calibration (indication = physical). -/
theorem chain_licenses (Γ : Set (Readings X))
    (config : Licenses Γ Readings.declared Readings.setting)
    (control : Licenses Γ Readings.setting Readings.physical)
    (calib : Licenses Γ Readings.physical Readings.indication) :
    Licenses Γ Readings.declared Readings.indication :=
  (config.trans control).trans calib

/-- Agreement is not a ground: even on a family in which declaration and indication agree in
*every* case, the physical value is left open. -/
theorem agreement_leaves_physical_open :
    Licenses {w : Readings Bool | w.indication = w.declared} Readings.declared Readings.indication ∧
    Field.Underdetermined {w : Readings Bool | w.indication = w.declared} Readings.physical :=
  ⟨fun _ h => h, ⟨false, false, false, false⟩, rfl, ⟨false, false, true, false⟩, rfl,
    by decide⟩

end FourValues

end CascadeResearch.WarrantedComparison
