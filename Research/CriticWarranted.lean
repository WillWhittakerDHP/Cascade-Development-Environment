import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Function
import Cascade.Answer.Field
import Cascade.Observation

/-!
# Critic probes for `CascadeResearch.WarrantedComparison` (B008, critic-1)

Self-contained (definitions restated verbatim where needed) so it checks without the
investigator's workspace.
-/

namespace CascadeResearch.CriticWarranted

open Cascade Cascade.Answer Cascade.Observation

/-! ## Claim 3: the correspondence theorem -/

section Correspondence
variable {M A B : Type}

/-- Rival: only the direction `Resolves Γ q p` is used, and the release already has it as
`resolves_iff_factor`. -/
theorem correspondence_of_resolves [Nonempty A] (Γ : Set M) (p : M → A) (q : M → B)
    (h : Resolves Γ q p) : ∃ σ : B → A, ∀ m ∈ Γ, p m = σ (q m) :=
  resolves_iff_factor.mp h

/-- And it is exact: a post-hoc correspondence exists iff `q` resolves `p` (one-directional),
not iff the partitions agree. -/
theorem correspondence_iff_resolves [Nonempty A] (Γ : Set M) (p : M → A) (q : M → B) :
    (∃ σ : B → A, ∀ m ∈ Γ, p m = σ (q m)) ↔ Resolves Γ q p :=
  resolves_iff_factor.symm

/-- Converse limit: a correspondence exists while the partitions differ (σ not a relabelling). -/
theorem correspondence_without_restates :
    (∃ σ : Bool → Unit, ∀ m ∈ (Set.univ : Set Bool), (fun _ => ()) m = σ (id m)) ∧
    ¬ Restates (Set.univ : Set Bool) (fun _ : Bool => ()) (id : Bool → Bool) := by
  refine ⟨⟨fun _ => (), fun _ _ => rfl⟩, ?_⟩
  intro h
  have := h.1 true trivial false trivial rfl
  exact Bool.noConfusion this

/-- Exact content of "same partition ⇒ relabelling": `Restates` iff some σ, injective on the
realized labels `q '' Γ`, carries `q` to `p` on Γ. -/
theorem restates_iff_injective_correspondence [Nonempty A] (Γ : Set M) (p : M → A) (q : M → B) :
    Restates Γ p q ↔ ∃ σ : B → A, Set.InjOn σ (q '' Γ) ∧ ∀ m ∈ Γ, p m = σ (q m) := by
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := resolves_iff_factor.mp h.2
    refine ⟨σ, ?_, hσ⟩
    rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ he
    exact h.1 m hm m' hm' (by rw [hσ m hm, hσ m' hm', he])
  · rintro ⟨σ, hinj, hσ⟩
    refine ⟨fun m hm m' hm' he => hinj ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩ ?_,
      fun m hm m' hm' he => by rw [hσ m hm, hσ m' hm', he]⟩
    rw [← hσ m hm, ← hσ m' hm', he]

end Correspondence

/-! ## Claim 2: the crossed evidence *is* the reversed permission set -/

def sameOutlet : Set (Bool × Bool) := {p | p.1 = p.2}
def reversedOutlet : Set (Bool × Bool) := {p | p.1 = !p.2}
def crossed : Set (Bool × Bool) := {p | p.1 ≠ p.2}

theorem crossed_eq_reversed : crossed = reversedOutlet := by
  ext ⟨a, b⟩; cases a <;> cases b <;> simp [crossed, reversedOutlet]

theorem crossed_eq_compl_same : crossed = sameOutletᶜ := by
  ext ⟨a, b⟩; simp [crossed, sameOutlet]

/-! ## Claim 4: location to a set of components -/

section Location
variable {ι : Type} {X : ι → Type}

/-- Requirement restricted to the components in `K`. -/
def ReqOn (P : ∀ i, Set (X i)) (K : Set ι) : Set (∀ i, X i) := {v | ∀ i ∈ K, v i ∈ P i}

/-- Located to the set `K`: every surviving case breaks some component of `K`. -/
def LocatedTo (J : Set (∀ i, X i)) (P : ∀ i, Set (X i)) (K : Set ι) : Prop :=
  ∀ v ∈ J, ∃ i ∈ K, v i ∉ P i

/-- Location to `K` is exactly violation of the requirement restricted to `K`. -/
theorem locatedTo_iff (J : Set (∀ i, X i)) (P : ∀ i, Set (X i)) (K : Set ι) :
    LocatedTo J P K ↔ J ∩ ReqOn P K = ∅ := by
  constructor
  · intro h; ext v
    simp only [Set.mem_inter_iff, ReqOn, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hv hall
    obtain ⟨i, hi, hn⟩ := h v hv
    exact hn (hall i hi)
  · intro h v hv
    by_contra hc
    have : v ∈ J ∩ ReqOn P K :=
      ⟨hv, fun i hi => Classical.byContradiction fun hn => hc ⟨i, hi, hn⟩⟩
    rw [h] at this; exact this

/-- Violation = location to all components; ∃∀ location = location to a singleton. -/
theorem locatedTo_univ_iff (J : Set (∀ i, X i)) (P : ∀ i, Set (X i)) :
    LocatedTo J P Set.univ ↔ ∀ v ∈ J, ∃ i, v i ∉ P i := by
  simp [LocatedTo]

theorem locatedTo_singleton_iff (J : Set (∀ i, X i)) (P : ∀ i, Set (X i)) (i : ι) :
    LocatedTo J P {i} ↔ ∀ v ∈ J, v i ∉ P i := by
  simp [LocatedTo]

/-- Locating sets are upward closed. -/
theorem locatedTo_mono {J : Set (∀ i, X i)} {P : ∀ i, Set (X i)} {K K' : Set ι}
    (h : LocatedTo J P K) (hk : K ⊆ K') : LocatedTo J P K' := fun v hv =>
  let ⟨i, hi, hn⟩ := h v hv; ⟨i, hk hi, hn⟩

end Location

/-- Three valves, report "valve 0 or valve 1 open": located to {0,1}, to no singleton,
and valve 2 is cleared. A located-to-a-set verdict the ∀∃/∃∀ dichotomy has no name for. -/
def report01 : Set (Fin 3 → Bool) := {v | (v 0 = true ∨ v 1 = true) ∧ v 2 = false}

theorem report01_located_pair :
    LocatedTo (X := fun _ => Bool) report01 (fun _ => {false}) {0, 1} := by
  rintro v ⟨h | h, _⟩
  · exact ⟨0, by simp, by simp [h]⟩
  · exact ⟨1, by simp, by simp [h]⟩

theorem report01_no_singleton (i : Fin 3) :
    ¬ LocatedTo (X := fun _ => Bool) report01 (fun _ => {false}) {i} := by
  rw [locatedTo_singleton_iff]
  intro h
  by_cases hi : i = 0
  · subst hi
    exact h (fun j => decide (j = 1)) (by simp [report01]) (by simp)
  · exact h (fun j => decide (j = 0)) (by simp [report01]) (by simp [hi])

/-! ## Claim 5: the midpoint fixes the valve share but not the filter share; and occasion -/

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

def withMid (m : ℚ) : Set PathState := {x | x ∈ endpoints ∧ x.s - x.line - x.filter = m}

def a20 : PathState := ⟨60, 0, 40, 12, le_refl _, by norm_num, by norm_num⟩
def b20 : PathState := ⟨60, 40, 0, 12, by norm_num, le_refl _, by norm_num⟩

/-- After the intermediate reading (here 20) the filter's share is still open: the line can
take it. The apportionment is fixed only as valve vs. (line + filter). -/
theorem filter_share_open_after_mid : Field.Underdetermined (withMid 20) PathState.filter :=
  ⟨a20, ⟨⟨rfl, by norm_num [PathState.inlet, a20]⟩, by norm_num [a20]⟩,
   b20, ⟨⟨rfl, by norm_num [PathState.inlet, b20]⟩, by norm_num [b20]⟩, by norm_num [a20, b20]⟩

/-- The shortfall verdict does not use the supply reading at all. -/
theorem shortfall_without_supply :
    ∀ x : PathState, x.inlet = 8 → x.inlet ∉ Set.Icc (40 : ℚ) 60 := by
  intro x h; rw [h]; norm_num

/-- Two occasions: the endpoints are read on `x`, the intermediate reading on `y`.
Without an occasion-linking premise the valve share on `x` stays open. -/
def twoOcc (m : ℚ) : Set (PathState × PathState) :=
  {p | p.1 ∈ endpoints ∧ p.2.s - p.2.line - p.2.filter = m}

def y20 : PathState := ⟨60, 0, 40, 0, le_refl _, by norm_num, le_refl _⟩
def allFilter : PathState := ⟨60, 0, 52, 0, le_refl _, by norm_num, le_refl _⟩
def allValve : PathState := ⟨60, 0, 0, 52, le_refl _, le_refl _, by norm_num⟩

theorem valve_open_across_occasions :
    Field.Underdetermined (twoOcc 20) (fun p => p.1.valve) :=
  ⟨(allFilter, y20), ⟨⟨rfl, by norm_num [PathState.inlet, allFilter]⟩, by norm_num [y20]⟩,
   (allValve, y20), ⟨⟨rfl, by norm_num [PathState.inlet, allValve]⟩, by norm_num [y20]⟩,
   by norm_num [allFilter, allValve]⟩

end CascadeResearch.CriticWarranted



