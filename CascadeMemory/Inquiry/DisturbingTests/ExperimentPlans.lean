import Cascade.Observation
import Cascade.Agreement
import Cascade.Abstraction
import Mathlib.Tactic
import CascadeMemory.Histories.Edits.MissingInformation

open Cascade.Histories.Edits.Examples.MissingB1 (coordObs)
open Cascade.Histories.Edits.Examples.MissingB2 (tests)
open Cascade.Inquiry.DisturbingTests.DestructiveSettling (Test w)
open Cascade.Inquiry.DisturbingTests.AdaptivePlans (Tree preset)

/-!
# Experiments, inputs, adaptivity and model alternatives

What experiments resolve, with `Observation.Resolves` as the common criterion. Readings are exact.

**1. Repeatable experiments.** If every experiment can be run on the same unit without changing it, a single chosen
experiment can be strictly weaker than the joint record `Cascade.Agreement.view obs` (`single_strictly_weaker`), and no
adaptive strategy exceeds the joint record (`adaptive_le_joint_of_repeatable`). One record settles every question that
another settles iff it resolves that record (`more_informative_iff`); for Blackwell's comparison of finite experiments
see `Cascade.Observation.Calibration.garbles_iff_forall_loss`.

**2. Experiments that change the unit.** On a three-test unit a two-stage adaptive plan settles the question and no
fixed sequence of tests, of any length, does (`destructive_adaptive_resolves`, `destructive_no_fixed_plan`). The joint
record, every test read on the original unit, settles it (`destructive_joint_resolves`), and no strategy attains that
record (`destructive_joint_unattainable`). `DestructiveSettling` treats the unit with cells of (original, current)
pairs in place of transcripts, which is equivalent for every question (`AdaptivePlans.Triple.adSettle_iff`,
`AdaptivePlans.Triple.fixSettle_iff`).

**3. Known inputs.** If the output is a function of the initial condition plus a function of a known input, an input
distinguishes two initial conditions iff every input does (`additive_input_independent`); linear systems are an
instance (`linear_output_split`, `linear_input_independent`). In a bilinear system the zero input hides a coordinate
that a constant unit input reveals (`bilinear_zero_input_hides`, `bilinear_unit_input_resolves`). For both facts see
Hermann and Krener 1977, §III. Reading the state exactly does not identify an unknown gain under the zero input
(`unexcited_not_identified`), and a unit pulse identifies it (`pulse_identifies`).

**4. Unknown organization.** For two valves in series or in parallel, the passive flow identifies neither the
organization nor the valve positions (`valves_passive_blind`). Forcing one valve open and the other shut identifies the
organization (`valves_force_identifies_org`), and no forced reading depends on the present positions
(`valves_force_hides_state`). All experiments together leave the positions open (`valves_joint_not_state`).

In 3 and 4 each experiment has its own record, of a fresh run from the same initial condition.
-/

namespace Cascade.Inquiry.DisturbingTests

open Cascade.Observation
open Cascade.Agreement (view)

variable {M E O A : Type}

/-! ## 1. Repeatable experiments -/

/-! The joint record of every experiment run on the same unit is the joint observation view
`Cascade.Agreement.view obs`. -/

/-- Settling by one chosen experiment. -/
def SettlesBySome (Γ : Set M) (obs : E → M → O) (q : M → A) : Prop := ∃ e, Resolves Γ (obs e) q

theorem joint_resolves_iff (Γ : Set M) (obs : E → M → O) (q : M → A) :
    Resolves Γ (view obs) q ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, (∀ e, obs e m = obs e m') → q m = q m' :=
  ⟨fun h m hm m' hm' he => h m hm m' hm' (funext he),
    fun h m hm m' hm' he => h m hm m' hm' (fun e => congrFun he e)⟩

theorem settlesBySome_joint {Γ : Set M} {obs : E → M → O} {q : M → A}
    (h : SettlesBySome Γ obs q) : Resolves Γ (view obs) q := by
  obtain ⟨e, he⟩ := h
  exact fun m hm m' hm' hj => he m hm m' hm' (congrFun hj e)

theorem more_informative_iff {O₁ O₂ : Type} (Γ : Set M) (o₁ : M → O₁) (o₂ : M → O₂) :
    (∀ (B : Type) (q : M → B), Resolves Γ o₂ q → Resolves Γ o₁ q) ↔ Resolves Γ o₁ o₂ :=
  ⟨fun h => h O₂ o₂ (resolves_self o₂), fun h _ _ hq => h.trans hq⟩

theorem single_strictly_weaker :
    Resolves Set.univ (view coordObs) id ∧ ¬ SettlesBySome Set.univ coordObs id := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 := congrFun h true
    have h2 := congrFun h false
    simp [view, coordObs] at h1 h2
    simp [h1, h2]
  · rintro ⟨e, he⟩
    cases e
    · have := he (true, false) trivial (false, false) trivial (by simp [coordObs])
      simp at this
    · have := he (false, true) trivial (false, false) trivial (by simp [coordObs])
      simp at this

theorem transcript_factors_joint (obs : E → M → O) (σ : Tree E O) :
    ∀ m m' : M, view obs m = view obs m' →
      (AdaptivePlans.Model.mk obs fun _ m => m).run σ m = (AdaptivePlans.Model.mk obs fun _ m => m).run σ m' := by
  induction σ with
  | done => intro m m' _; rfl
  | ask e k ih =>
    intro m m' h
    have he : obs e m = obs e m' := congrFun h e
    simp only [AdaptivePlans.Model.run, he]
    rw [ih (obs e m') m m' h]

theorem adaptive_le_joint_of_repeatable {Γ : Set M} {obs : E → M → O} {q : M → A}
    (σ : Tree E O) (h : Resolves Γ ((AdaptivePlans.Model.mk obs fun _ m => m).run σ) q) :
    Resolves Γ (view obs) q :=
  fun m hm m' hm' hj => h m hm m' hm' (transcript_factors_joint obs σ m m' hj)

/-! ## 2. Experiments that change the unit

The tests `A`, `B` and `C` of `DestructiveSettling` on states `(a, b, c)`, with the target `w`: `b` if `a`, else `c`. -/

/-- The adaptive plan: read `a`, then read whichever of `b`, `c` matters. -/
def dPlan : Tree Test Bool :=
  .ask .A fun a => if a then .ask .B fun _ => .done () else .ask .C fun _ => .done ()

theorem destructive_adaptive_resolves : Resolves Set.univ ((tests Test.eff).run dPlan) w := by
  rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ - h
  cases a <;> cases a' <;> simp_all [AdaptivePlans.Model.run, dPlan, Test.read, Test.eff, w]

theorem fixed_blind (es : List Test) :
    (∀ a b c c', (tests Test.eff).run (preset es) (a, b, c) = (tests Test.eff).run (preset es) (a, b, c')) ∨
      (∀ a b b' c, (tests Test.eff).run (preset es) (a, b, c) = (tests Test.eff).run (preset es) (a, b', c)) := by
  induction es with
  | nil => exact Or.inl fun _ _ _ _ => rfl
  | cons e es ih =>
    match e with
    | .A =>
      rcases ih with h | h
      · exact Or.inl fun a b c c' => by simp [AdaptivePlans.Model.run, preset, Test.read, Test.eff, h a b c c']
      · exact Or.inr fun a b b' c => by simp [AdaptivePlans.Model.run, preset, Test.read, Test.eff, h a b b' c]
    | .B => exact Or.inl fun a b c c' => by simp [AdaptivePlans.Model.run, preset, Test.read, Test.eff]
    | .C => exact Or.inr fun a b b' c => by simp [AdaptivePlans.Model.run, preset, Test.read, Test.eff]

theorem destructive_no_fixed_plan (es : List Test) :
    ¬ Resolves Set.univ ((tests Test.eff).run (preset es)) w := by
  intro h
  rcases fixed_blind es with hc | hb
  · have := h (false, false, true) trivial (false, false, false) trivial (hc false false true false)
    simp [w] at this
  · have := h (true, true, false) trivial (true, false, false) trivial (hb true true false false)
    simp [w] at this

theorem destructive_joint_resolves : Resolves Set.univ (view Test.read) w := by
  rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ - h
  have h0 := congrFun h .A
  have h1 := congrFun h .B
  have h2 := congrFun h .C
  simp [view, Test.read] at h0 h1 h2
  simp [h0, h1, h2]

theorem destructive_joint_unattainable (t : Tree Test Bool) :
    ¬ Resolves Set.univ ((tests Test.eff).run t) (view Test.read) := by
  obtain ⟨p, q, hne, he⟩ : ∃ p q : Bool × Bool, p ≠ q ∧
      (tests Test.eff).run t (true, p) = (tests Test.eff).run t (true, q) := by
    induction t with
    | done => exact ⟨(true, true), (false, false), by simp, rfl⟩
    | ask e k ih =>
      match e with
      | .A =>
        obtain ⟨p, q, hne, he⟩ := ih true
        exact ⟨p, q, hne, by simpa [AdaptivePlans.Model.run, Test.read, Test.eff] using he⟩
      | .B => exact ⟨(true, true), (true, false), by simp, by simp [AdaptivePlans.Model.run, Test.read, Test.eff]⟩
      | .C => exact ⟨(true, true), (false, true), by simp, by simp [AdaptivePlans.Model.run, Test.read, Test.eff]⟩
  intro h
  have hj := h _ trivial _ trivial he
  exact hne (Prod.ext (congrFun hj .B) (congrFun hj .C))

/-! ## 3. Known inputs -/

theorem additive_input_independent {U : Type} [AddCommGroup O] (g : M → O) (k : U → O)
    (u u' : U) (m m' : M) : g m + k u = g m' + k u ↔ g m + k u' = g m' + k u' := by
  constructor <;> intro h
  · have := add_right_cancel h; rw [this]
  · have := add_right_cancel h; rw [this]

section Linear

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {U : Type} [AddCommGroup U] [Module K U]

/-- State trajectory of `x_{k+1} = A x_k + B u_k`. -/
def traj (A : Module.End K V) (B : U →ₗ[K] V) (u : ℕ → U) (x : V) : ℕ → V
  | 0 => x
  | n + 1 => A (traj A B u x n) + B (u n)

theorem traj_split (A : Module.End K V) (B : U →ₗ[K] V) (u : ℕ → U) (x : V) (n : ℕ) :
    traj A B u x n = (A ^ n) x + traj A B u 0 n := by
  induction n with
  | zero => simp [traj]
  | succ n ih =>
    simp only [traj, ih, map_add, pow_succ', Module.End.mul_apply]
    abel

theorem linear_output_split (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (u : ℕ → U)
    (x : V) (n : ℕ) : C (traj A B u x n) = C ((A ^ n) x) + C (traj A B u 0 n) := by
  rw [traj_split, map_add]

theorem linear_input_independent {Z : Type} (A : Module.End K V) (B : U →ₗ[K] V)
    (C : V →ₗ[K] W) (u u' : ℕ → U) (N : ℕ) (Γ : Set V) (F : V → Z) :
    Resolves Γ (fun x (k : Fin N) => C (traj A B u x k)) F ↔
      Resolves Γ (fun x (k : Fin N) => C (traj A B u' x k)) F := by
  have key : ∀ (u u' : ℕ → U) x x',
      (fun k : Fin N => C (traj A B u x k)) = (fun k : Fin N => C (traj A B u x' k)) →
      (fun k : Fin N => C (traj A B u' x k)) = (fun k : Fin N => C (traj A B u' x' k)) := by
    intro u u' x x' h
    funext k
    have := congrFun h k
    rw [linear_output_split, linear_output_split A B C u x'] at this
    rw [linear_output_split, linear_output_split A B C u' x', add_right_cancel this]
  exact ⟨fun h m hm m' hm' he => h m hm m' hm' (key u' u m m' he),
    fun h m hm m' hm' he => h m hm m' hm' (key u u' m m' he)⟩

end Linear

/-! ### A bilinear system
`x_{k+1} = (u_k · x₂, x₂)`, `y_k = x₁`. -/

/-- Bilinear state update. -/
def bstep (u : ℚ) (x : ℚ × ℚ) : ℚ × ℚ := (u * x.2, x.2)

/-- Trajectory under an input sequence. -/
def btraj (u : ℕ → ℚ) (x : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => x
  | n + 1 => bstep (u n) (btraj u x n)

/-- Output record of length `N`. -/
def bout (u : ℕ → ℚ) (N : ℕ) (x : ℚ × ℚ) : Fin N → ℚ := fun k => (btraj u x k).1

theorem btraj_snd (u : ℕ → ℚ) (x : ℚ × ℚ) (n : ℕ) : (btraj u x n).2 = x.2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [btraj, bstep, ih]

theorem btraj_fst_succ (u : ℕ → ℚ) (x : ℚ × ℚ) (n : ℕ) : (btraj u x (n + 1)).1 = u n * x.2 := by
  simp [btraj, bstep, btraj_snd]

theorem bilinear_zero_input_hides (N : ℕ) :
    ¬ Resolves Set.univ (bout (fun _ => 0) N) id := by
  intro h
  have := h (0, 0) trivial (0, 1) trivial (by
    funext k
    rcases k with ⟨_ | k, hk⟩
    · rfl
    · simp only [bout]; rw [btraj_fst_succ, btraj_fst_succ]; simp)
  simp at this

theorem bilinear_unit_input_resolves : Resolves Set.univ (bout (fun _ => 1) 2) id := by
  rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
  have h0 := congrFun h ⟨0, by norm_num⟩
  have h1 := congrFun h ⟨1, by norm_num⟩
  simp only [bout] at h0 h1
  rw [btraj_fst_succ, btraj_fst_succ] at h1
  simp only [btraj] at h0
  simp only [one_mul] at h1
  simp [h0, h1]

/-! ### An unknown gain
`x_{k+1} = θ x_k + u_k`, `y_k = x_k`, initial state `0` known, gain `θ` unknown.  The state is read
directly, yet with zero input the record is identically zero for every `θ`.  A single unit pulse
makes `θ` the third reading. -/

/-- Trajectory with unknown gain `θ`. -/
def ptraj (u : ℕ → ℚ) (θ : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => θ * ptraj u θ n + u n

/-- The record of the first `N` states. -/
def precord (u : ℕ → ℚ) (N : ℕ) (θ : ℚ) : Fin N → ℚ := fun k => ptraj u θ k

theorem ptraj_zero_input (θ : ℚ) (n : ℕ) : ptraj (fun _ => 0) θ n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ptraj, ih]

theorem unexcited_not_identified (N : ℕ) : ¬ Resolves Set.univ (precord (fun _ => 0) N) id := by
  intro h
  have := h 0 trivial 1 trivial (by funext k; simp [precord, ptraj_zero_input])
  simp at this

theorem pulse_identifies :
    Resolves Set.univ (precord (fun n => if n = 0 then 1 else 0) 3) id := by
  intro θ _ θ' _ h
  have := congrFun h ⟨2, by norm_num⟩
  simpa [precord, ptraj] using this

/-! ## 4. Unknown organization
Two valves `a`, `b` either in series (`org = true`) or in parallel (`org = false`).  A passive
observation reads flow with the valves as they are; an intervention forces each valve to a chosen
position and reads flow. -/

/-- The experiments: passive reading, or forcing both valves. -/
inductive VExp where
  | passive : VExp
  | force : Bool → Bool → VExp
  deriving DecidableEq

/-- Flow through the arrangement. -/
def flow (org : Bool) (a b : Bool) : Bool := if org then a && b else a || b

/-- The reading of an experiment on organization `org` with valve condition `st`. -/
def vObs : VExp → Bool × (Bool × Bool) → Bool
  | .passive, (org, st) => flow org st.1 st.2
  | .force a b, (org, _) => flow org a b

theorem valves_passive_blind :
    ¬ Resolves Set.univ (vObs .passive) Prod.fst ∧ ¬ Resolves Set.univ (vObs .passive) Prod.snd := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h (true, (true, true)) trivial (false, (true, true)) trivial rfl
    simp at this
  · have := h (true, (true, false)) trivial (true, (false, false)) trivial rfl
    simp at this

theorem valves_force_identifies_org : Resolves Set.univ (vObs (.force true false)) Prod.fst := by
  rintro ⟨o, st⟩ - ⟨o', st'⟩ - h
  cases o <;> cases o' <;> simp_all [vObs, flow]

theorem valves_force_hides_state (a b : Bool) (org : Bool) (st st' : Bool × Bool) :
    vObs (.force a b) (org, st) = vObs (.force a b) (org, st') := rfl

theorem valves_joint_not_state :
    ¬ Resolves Set.univ (view vObs) Prod.snd := by
  intro h
  refine absurd (h (false, (true, false)) trivial (false, (false, true)) trivial ?_) (by simp)
  funext e
  cases e <;> rfl

end Cascade.Inquiry.DisturbingTests
