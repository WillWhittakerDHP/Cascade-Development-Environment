import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Cascade.Answer.Field
import Cascade.Observation

-- Verbatim body of b008-warranted-comparison:Research/WarrantedComparison.lean, imports narrowed
-- (import Mathlib fails in this environment: permission denied replaying Mathlib oleans).

namespace CascadeResearch.WarrantedComparison

open Cascade Cascade.Answer

section General

variable {S I : Type}

def WarrantedViolation (J C : Set (S × I)) : Prop := J.Nonempty ∧ J ∩ C = ∅

def WarrantedConformance (J C : Set (S × I)) : Prop := J.Nonempty ∧ J ⊆ C

theorem violation_of_refinement {J J' C : Set (S × I)} (h : WarrantedViolation J C)
    (sub : J' ⊆ J) (ne : J'.Nonempty) : WarrantedViolation J' C :=
  ⟨ne, Set.eq_empty_of_subset_empty (h.2 ▸ Set.inter_subset_inter_left C sub)⟩

theorem conformance_admission_erases (J C : Set (S × I)) :
    ¬ WarrantedViolation (J ∩ C) C := by
  rintro ⟨⟨p, hpJ, hpC⟩, hempty⟩
  have : p ∈ (J ∩ C) ∩ C := ⟨⟨hpJ, hpC⟩, hpC⟩
  rw [hempty] at this
  exact this

theorem conformance_admission_empties {J C : Set (S × I)} (h : WarrantedViolation J C) :
    J ∩ C = ∅ := h.2

end General

section Crossed

def sameOutlet : Set (Bool × Bool) := {p | p.1 = p.2}
def reversedOutlet : Set (Bool × Bool) := {p | p.1 = !p.2}
def crossed : Set (Bool × Bool) := {p | p.1 ≠ p.2}

theorem tf_mem : ((true, false) : Bool × Bool) ∈ crossed := by simp [crossed]
theorem ft_mem : ((false, true) : Bool × Bool) ∈ crossed := by simp [crossed]

theorem crossed_violation : WarrantedViolation crossed sameOutlet := by
  refine ⟨⟨(true, false), tf_mem⟩, ?_⟩
  ext p; simp [crossed, sameOutlet]

theorem crossed_drawing_open : Field.Underdetermined crossed Prod.fst :=
  ⟨(true, false), tf_mem, (false, true), ft_mem, by decide⟩

theorem crossed_installation_open : Field.Underdetermined crossed Prod.snd :=
  ⟨(true, false), tf_mem, (false, true), ft_mem, by decide⟩

theorem crossed_conforms_reversed : WarrantedConformance crossed reversedOutlet := by
  refine ⟨⟨(true, false), tf_mem⟩, ?_⟩
  rintro ⟨a, b⟩ h
  simp [crossed, reversedOutlet] at *
  cases a <;> cases b <;> simp_all

end Crossed

section Correspondence

variable {M A B : Type}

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

def allClosed : Set (Fin 2 → Bool) := {v | ∀ i, v i = false}
def someOpen : Set (Fin 2 → Bool) := {v | ∃ i, v i = true}
def LocatedAt (J : Set (Fin 2 → Bool)) (i : Fin 2) : Prop := ∀ v ∈ J, v i = true

theorem someOpen_violates : someOpen.Nonempty ∧ someOpen ∩ allClosed = ∅ := by
  refine ⟨⟨fun _ => true, 0, rfl⟩, ?_⟩
  ext v; simp only [someOpen, allClosed, Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨i, hi⟩ h; simp [h i] at hi

theorem someOpen_not_located : ∀ i, ¬ LocatedAt someOpen i := by
  intro i h
  fin_cases i
  · exact absurd (h ![false, true] ⟨1, rfl⟩) (by decide)
  · exact absurd (h ![true, false] ⟨0, rfl⟩) (by decide)

theorem anchored_target : LocatedAt {v | v 0 = true} 0 := fun _ h => h

theorem anchored_neighbour_open :
    Field.Underdetermined {v : Fin 2 → Bool | v 1 = true} (fun v => v 0) :=
  ⟨![true, true], rfl, ![false, true], rfl, by decide⟩

theorem coupled_neighbour_settles :
    LocatedAt ({v | v 1 = true} ∩ {v | v 0 = v 1}) 0 := by
  rintro v ⟨h1, h01⟩
  simp only [Set.mem_setOf_eq] at h1 h01
  rw [h01, h1]

end TwoValves

section Location

variable {ι : Type} {X : ι → Type}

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

theorem singleton_violation_located (v : ∀ i, X i) (P : ∀ i, Set (X i))
    (h : {v} ∩ {w | ∀ i, w i ∈ P i} = ∅) : ∃ i, ∀ w ∈ ({v} : Set (∀ i, X i)), w i ∉ P i := by
  obtain ⟨i, hi⟩ := (violation_iff_each_case_breaks _ P).mp h v rfl
  exact ⟨i, fun w hw => by rw [hw]; exact hi⟩

end Location

section Shortfall

structure PathState where
  s : ℚ
  line : ℚ
  filter : ℚ
  valve : ℚ
  line_nn : 0 ≤ line
  filter_nn : 0 ≤ filter
  valve_nn : 0 ≤ valve

def PathState.inlet (x : PathState) : ℚ := x.s - x.line - x.filter - x.valve

def endpoints : Set PathState := {x | x.s = 60 ∧ x.inlet = 8}

theorem shortfall_settled : ∀ x ∈ endpoints, x.inlet ∉ Set.Icc (40 : ℚ) 60 := by
  rintro x ⟨_, h⟩; rw [h]; norm_num

def allFilter : PathState := ⟨60, 0, 52, 0, le_refl _, by norm_num, le_refl _⟩
def allValve : PathState := ⟨60, 0, 0, 52, le_refl _, le_refl _, by norm_num⟩

theorem filter_share_open : Field.Underdetermined endpoints PathState.filter :=
  ⟨allFilter, ⟨rfl, by norm_num [PathState.inlet, allFilter]⟩,
   allValve, ⟨rfl, by norm_num [PathState.inlet, allValve]⟩, by norm_num [allFilter, allValve]⟩

theorem midpoint_fixes_valve (m : ℚ) :
    ∀ x ∈ {x : PathState | x ∈ endpoints ∧ x.s - x.line - x.filter = m}, x.valve = m - 8 := by
  rintro x ⟨⟨_, hin⟩, hm⟩
  simp only [PathState.inlet] at hin
  linarith

end Shortfall

end CascadeResearch.WarrantedComparison
