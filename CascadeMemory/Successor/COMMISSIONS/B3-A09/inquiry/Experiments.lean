import Cascade.Observation
import Cascade.Abstraction
import Mathlib.Tactic

/-!
# Experiments, inputs, adaptivity and model alternatives (B3-A09, Phase A, on locked N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.

Observability theory is usually stated for a *fixed* observation.  Inquiry chooses what to observe,
what input to apply and in what order — and some acts of inquiry change the condition they inquire
about.  This module develops that difference with N-r2's `Resolves` as the common yardstick.

**1. Repeatable experiments.**  If every experiment can be run on the same unit without changing it,
the strongest possible evidence is the joint record `joint obs`; a single chosen experiment can be
strictly weaker (`single_strictly_weaker`), and *no* adaptive strategy can exceed the joint record
(`adaptive_le_joint_of_repeatable`).  For exact, deterministic readings adaptivity then buys
economy, never identifiability.  With noisy readings the exact claim survives, but adaptive design
changes how much each run informs (the subject of sequential and optimal design), which is not
modelled here.

Experiments are compared for *every* question at once by resolution of one record by the other
(`more_informative_iff`), the deterministic shadow of Blackwell's comparison of experiments.

**2. Experiments that change the unit.**  When an experiment alters what later experiments can
read (a pressure test that empties a trap, a destructive assay), adaptivity changes what can be
learned at all.  `destructive_adaptive_resolves` and `destructive_no_fixed_plan` give a three-test
unit where a two-stage adaptive plan settles the question and **no** fixed sequence of tests, of
any length, does.

**3. Known inputs (Hermann–Krener).**  For a system whose output is a function of the initial
condition *plus* a function of a *known* input, an input distinguishes two initial conditions iff
every input does
(`additive_input_independent`); linear systems with known inputs are the standard instance
(`linear_output_split`, `linear_input_independent`).  A bilinear system breaks this: the zero input
hides a coordinate that a constant unit input reveals (`bilinear_zero_input_hides`,
`bilinear_unit_input_resolves`).  Hermann–Krener (1977, §III) state both facts in prose; the
proofs here are ours.

**Excitation.**  Reading the state exactly does not identify an unknown gain unless the input
excites it (`unexcited_not_identified`, `pulse_identifies`): state observability and parameter
identifiability are different capabilities, and the second depends on the experiment.

**4. Model alternatives and interventions.**  When the *organization* is itself unknown, it can be
added to the carrier and asked about like any other target.  For two valves in series or in
parallel, passive flow observation identifies neither the organization nor the valve states; an
intervention that forces the valves identifies the organization on every condition while
overriding — and therefore not revealing — the present valve states (`valves_*`).
-/

namespace B3A09.Experiments

open Cascade.Observation

variable {M E O A : Type}

/-! ## 1. Repeatable experiments -/

/-- The joint record of every experiment run on the same unit. -/
def joint (obs : E → M → O) (m : M) : E → O := fun e => obs e m

/-- Settling by one chosen experiment. -/
def SettlesBySome (Γ : Set M) (obs : E → M → O) (q : M → A) : Prop := ∃ e, Resolves Γ (obs e) q

theorem joint_resolves_iff (Γ : Set M) (obs : E → M → O) (q : M → A) :
    Resolves Γ (joint obs) q ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, (∀ e, obs e m = obs e m') → q m = q m' :=
  ⟨fun h m hm m' hm' he => h m hm m' hm' (funext he),
    fun h m hm m' hm' he => h m hm m' hm' (fun e => congrFun he e)⟩

theorem settlesBySome_joint {Γ : Set M} {obs : E → M → O} {q : M → A}
    (h : SettlesBySome Γ obs q) : Resolves Γ (joint obs) q := by
  obtain ⟨e, he⟩ := h
  exact fun m hm m' hm' hj => he m hm m' hm' (congrFun hj e)


/-- **Comparing experiments (deterministic Blackwell order).**  One record settles every question
the other settles iff it resolves the other record itself.  Blackwell's probabilistic comparison
replaces "resolves" by "garbles through a Markov kernel"; that version is not formalized here. -/
theorem more_informative_iff {O₁ O₂ : Type} (Γ : Set M) (o₁ : M → O₁) (o₂ : M → O₂) :
    (∀ (B : Type) (q : M → B), Resolves Γ o₂ q → Resolves Γ o₁ q) ↔ Resolves Γ o₁ o₂ :=
  ⟨fun h => h O₂ o₂ (resolves_self o₂), fun h _ _ hq => h.trans hq⟩

/-- Two experiments each read one coordinate. -/
def coordObs (e : Bool) (m : Bool × Bool) : Bool := if e then m.1 else m.2

/-- **A single experiment can be strictly weaker than the joint record.** -/
theorem single_strictly_weaker :
    Resolves Set.univ (joint coordObs) id ∧ ¬ SettlesBySome Set.univ coordObs id := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 := congrFun h true
    have h2 := congrFun h false
    simp [joint, coordObs] at h1 h2
    simp [h1, h2]
  · rintro ⟨e, he⟩
    cases e
    · have := he (true, false) trivial (false, false) trivial (by simp [coordObs])
      simp at this
    · have := he (false, true) trivial (false, false) trivial (by simp [coordObs])
      simp at this

/-- An adaptive strategy: run an experiment and continue according to its outcome. -/
inductive Strategy (E O : Type) where
  | stop : Strategy E O
  | run : E → (O → Strategy E O) → Strategy E O

/-- The transcript of a strategy on a unit whose state may be changed by each experiment. -/
def transcript (step : E → M → M) (obs : E → M → O) : Strategy E O → M → List O
  | .stop, _ => []
  | .run e k, m => obs e m :: transcript step obs (k (obs e m)) (step e m)

/-- With repeatable experiments every adaptive transcript is a function of the joint record. -/
theorem transcript_factors_joint (obs : E → M → O) (σ : Strategy E O) :
    ∀ m m' : M, joint obs m = joint obs m' →
      transcript (fun _ m => m) obs σ m = transcript (fun _ m => m) obs σ m' := by
  induction σ with
  | stop => intro m m' _; rfl
  | run e k ih =>
    intro m m' h
    have he : obs e m = obs e m' := congrFun h e
    simp only [transcript, he]
    rw [ih (obs e m') m m' h]

/-- **Adaptivity cannot exceed the joint record when experiments are repeatable.** -/
theorem adaptive_le_joint_of_repeatable {Γ : Set M} {obs : E → M → O} {q : M → A}
    (σ : Strategy E O) (h : Resolves Γ (transcript (fun _ m => m) obs σ) q) :
    Resolves Γ (joint obs) q :=
  fun m hm m' hm' hj => h m hm m' hm' (transcript_factors_joint obs σ m m' hj)

/-! ## 2. Experiments that change the unit

State `(a, b, c)`.  Test `0` reads `a` harmlessly.  Test `1` reads `b` and destroys `c`;
test `2` reads `c` and destroys `b`.  The question: "if `a` then `b` else `c`". -/

/-- The three tests' readings. -/
def dObs : Fin 3 → Bool × Bool × Bool → Bool
  | 0, m => m.1
  | 1, m => m.2.1
  | 2, m => m.2.2

/-- The three tests' effects on the unit. -/
def dStep : Fin 3 → Bool × Bool × Bool → Bool × Bool × Bool
  | 0, m => m
  | 1, m => (m.1, m.2.1, false)
  | 2, m => (m.1, false, m.2.2)

/-- The question. -/
def dQ (m : Bool × Bool × Bool) : Bool := if m.1 then m.2.1 else m.2.2

/-- The adaptive plan: read `a`, then read whichever of `b`, `c` matters. -/
def dPlan : Strategy (Fin 3) Bool :=
  .run 0 fun a => if a then .run 1 fun _ => .stop else .run 2 fun _ => .stop

theorem destructive_adaptive_resolves : Resolves Set.univ (transcript dStep dObs dPlan) dQ := by
  rintro ⟨a, b, c⟩ - ⟨a', b', c'⟩ - h
  cases a <;> cases a' <;> simp_all [transcript, dPlan, dObs, dStep, dQ]

/-- A fixed (non-adaptive) plan: a list of tests run in order. -/
def fixedTranscript : List (Fin 3) → Bool × Bool × Bool → List Bool
  | [], _ => []
  | e :: es, m => dObs e m :: fixedTranscript es (dStep e m)

/-- Invariant: every fixed plan is blind either to `c` or to `b`. -/
theorem fixed_blind (es : List (Fin 3)) :
    (∀ a b c c', fixedTranscript es (a, b, c) = fixedTranscript es (a, b, c')) ∨
      (∀ a b b' c, fixedTranscript es (a, b, c) = fixedTranscript es (a, b', c)) := by
  induction es with
  | nil => exact Or.inl fun _ _ _ _ => rfl
  | cons e es ih =>
    match e with
    | 0 =>
      rcases ih with h | h
      · exact Or.inl fun a b c c' => by simp [fixedTranscript, dObs, dStep, h a b c c']
      · exact Or.inr fun a b b' c => by simp [fixedTranscript, dObs, dStep, h a b b' c]
    | 1 => exact Or.inl fun a b c c' => by simp [fixedTranscript, dObs, dStep]
    | 2 => exact Or.inr fun a b b' c => by simp [fixedTranscript, dObs, dStep]

/-- **No fixed sequence of tests, of any length, settles the question.** -/
theorem destructive_no_fixed_plan (es : List (Fin 3)) :
    ¬ Resolves Set.univ (fixedTranscript es) dQ := by
  intro h
  rcases fixed_blind es with hc | hb
  · have := h (false, false, true) trivial (false, false, false) trivial (hc false false true false)
    simp [dQ] at this
  · have := h (true, true, false) trivial (true, false, false) trivial (hb true true false false)
    simp [dQ] at this

/-! ## 3. Inputs: when the choice of input matters -/

/-- **Hermann–Krener's linear remark, abstracted.**  If the output under input `u` is
`g m + k u`, then one input distinguishes two conditions iff every input does. -/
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

/-- **Superposition.**  The output under a known input is the free response plus a forced term
that does not depend on the initial condition. -/
theorem linear_output_split (A : Module.End K V) (B : U →ₗ[K] V) (C : V →ₗ[K] W) (u : ℕ → U)
    (x : V) (n : ℕ) : C (traj A B u x n) = C ((A ^ n) x) + C (traj A B u 0 n) := by
  rw [traj_split, map_add]

/-- **For linear systems a known input is irrelevant to what can be resolved.**  The input is
supplied, not inferred; with unknown inputs placed in the carrier this fails (the critic's
`unknown_input_hides`). -/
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

/-! ### A bilinear system where the input decides what is observable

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

/-- **Under the zero input the second coordinate is never seen, at any record length.** -/
theorem bilinear_zero_input_hides (N : ℕ) :
    ¬ Resolves Set.univ (bout (fun _ => 0) N) id := by
  intro h
  have := h (0, 0) trivial (0, 1) trivial (by
    funext k
    rcases k with ⟨_ | k, hk⟩
    · rfl
    · simp only [bout]; rw [btraj_fst_succ, btraj_fst_succ]; simp)
  simp at this

/-- **Under the constant unit input two readings resolve the whole state.** -/
theorem bilinear_unit_input_resolves : Resolves Set.univ (bout (fun _ => 1) 2) id := by
  rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
  have h0 := congrFun h ⟨0, by norm_num⟩
  have h1 := congrFun h ⟨1, by norm_num⟩
  simp only [bout] at h0 h1
  rw [btraj_fst_succ, btraj_fst_succ] at h1
  simp only [btraj] at h0
  simp only [one_mul] at h1
  simp [h0, h1]


/-! ### Excitation: a fully observed state does not identify a parameter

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

/-- **Without excitation the gain is never identified, though the state is read exactly.** -/
theorem unexcited_not_identified (N : ℕ) : ¬ Resolves Set.univ (precord (fun _ => 0) N) id := by
  intro h
  have := h 0 trivial 1 trivial (by funext k; simp [precord, ptraj_zero_input])
  simp at this

/-- **A unit pulse identifies the gain from three readings.** -/
theorem pulse_identifies :
    Resolves Set.univ (precord (fun n => if n = 0 then 1 else 0) 3) id := by
  intro θ _ θ' _ h
  have := congrFun h ⟨2, by norm_num⟩
  simpa [precord, ptraj] using this

/-! ## 4. Model alternatives: organization identified by intervention

Two valves `a`, `b` either in series (`org = true`) or in parallel (`org = false`).  A passive
observation reads flow with the valves as they are; an intervention forces each valve to a chosen
position and reads flow. -/

/-- The experiments: passive reading, or forcing both valves. -/
inductive VExp where
  | passive : VExp
  | force : Bool → Bool → VExp

/-- Flow through the arrangement. -/
def flow (org : Bool) (a b : Bool) : Bool := if org then a && b else a || b

/-- The reading of an experiment on organization `org` with valve condition `st`. -/
def vObs : VExp → Bool × (Bool × Bool) → Bool
  | .passive, (org, st) => flow org st.1 st.2
  | .force a b, (org, _) => flow org a b

/-- **Passive flow identifies neither the organization nor the valve condition.** -/
theorem valves_passive_blind :
    ¬ Resolves Set.univ (vObs .passive) Prod.fst ∧ ¬ Resolves Set.univ (vObs .passive) Prod.snd := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h (true, (true, true)) trivial (false, (true, true)) trivial rfl
    simp at this
  · have := h (true, (true, false)) trivial (true, (false, false)) trivial rfl
    simp at this

/-- **One intervention identifies the organization on every valve condition.** -/
theorem valves_force_identifies_org : Resolves Set.univ (vObs (.force true false)) Prod.fst := by
  rintro ⟨o, st⟩ - ⟨o', st'⟩ - h
  cases o <;> cases o' <;> simp_all [vObs, flow]

/-- **…while revealing nothing about the condition it overrides.** -/
theorem valves_force_hides_state (a b : Bool) (org : Bool) (st st' : Bool × Bool) :
    vObs (.force a b) (org, st) = vObs (.force a b) (org, st') := rfl

/-- Even every intervention together leaves the present valve condition entirely open. -/
theorem valves_interventions_leave_state_open :
    ¬ Resolves Set.univ (fun m (ab : Bool × Bool) => vObs (.force ab.1 ab.2) m) Prod.snd := by
  intro h
  have := h (true, (true, true)) trivial (true, (false, false)) trivial rfl
  simp at this

/-- Joining the passive reading with every intervention identifies the organization (by
`valves_force_identifies_org`), yet in the parallel arrangement two different valve conditions
still agree on everything: the passive reading only reports whether *some* path is open. -/
theorem valves_joint_not_state :
    ¬ Resolves Set.univ (joint vObs) Prod.snd := by
  intro h
  refine absurd (h (false, (true, false)) trivial (false, (false, true)) trivial ?_) (by simp)
  funext e
  cases e <;> rfl

end B3A09.Experiments
