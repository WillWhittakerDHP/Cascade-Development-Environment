/-
B3-A01 · When do the available observations distinguish two proposed states of one organized bearer?

Downstream research on the locked N-r2 (archive 4af9ec4a…5ec4, manifest 3d348586…39a8, build key 0100a243…9dea).
Not native.  Elaborate with `lake env lean <absolute path>` in the verified r2 project.

Two accounts of a proposed state, given the same bearer, the same observation and the same question:

* **Readout (supervenience).**  A state is a value `σ m` of a readout of the Books I–II situation `m` of the bearer
  (prepared opening §2.1, "read off" coordinates; the record-profile account of `preparation/Accounts.lean` (C) is a
  readout by the record language).
* **Expansion (an added degree of freedom).**  A state is a new coordinate adjoined to each situation, "a new variable
  fact, which is not dependent on anything in book one or book two" (Owner, G9R-D-07 N, P; G9R-D-08): the family is a
  set `Γ' ⊆ M × S`, `Cascade.Family.expand Γ I` with any supplied coupling laws.

The question is the same for both: given an observation `f` of the Books I–II situation, are two proposed states
`s₁`, `s₂` *distinguished*, i.e. is no reading compatible with both?

Results.
* `distinguishes_iff_no_confounder`: distinguished exactly when no confounding pair exists.
* `rect_not_distinguishes`: if the state is independent of the situation (`Cascade.Assembly.Rect`), no observation of
  the situation distinguishes two inhabited states — not even complete observation.  Only a law coupling the state to
  the situation, or a channel reading the state, can.
* `readout_complete`: under the readout account, complete observation distinguishes every two distinct states.
* `accounts_agree_iff_resolves` (the bridge): the two accounts give the same verdict for every observation and every
  pair of states exactly when complete observation of the situation resolves the state on the family
  (`Cascade.Observation.Resolves Γ' Prod.fst Prod.snd`), i.e. when the state supervenes on the situation over the
  admissible family.  `graph_of_resolves` constructs the readout; `resolves_old_iff` says which partial observations
  then suffice.
* `gerrymander`: whenever a reading confounds the two states, some law that leaves the question open on its own decides
  it jointly with that reading.  "Leaves the question open by itself" is therefore no test of non-circularity: the
  independence of a deciding premise has to be supplied with its definition.
* `Hysteresis`: a thermostat with a dead band.  The present reading resolves the state outside the band and not inside
  it: no present readout represents the bearer (the accounts part), and the parting is decided by history.
* `History`: the same bearer over three stages with an unknown beginning.  The stage-2 state is determined by the
  temperature record exactly when some reading lies outside the band; on an all-band record it is the unknown
  beginning, and any premise deciding it decides the state at every stage.
-/
import Cascade.Observation
import Cascade.Supply
import Cascade.Assembly
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace BookIII.Research.StateObservation

open Cascade Cascade.Answer Cascade.Family Cascade.Observation

variable {M S O : Type}

/-! ## The question both accounts answer -/

/-- **Expansion account.**  The observation `f` of the Books I–II situation distinguishes the proposed states `s₁`, `s₂`
on the expanded family `Γ'`: no reading is compatible with both. -/
def Distinguishes (Γ' : Set (M × S)) (f : M → O) (s₁ s₂ : S) : Prop :=
  ∀ p ∈ Γ', ∀ p' ∈ Γ', p.2 = s₁ → p'.2 = s₂ → f p.1 ≠ f p'.1

/-- **Readout account.**  The same question when a state is the value of the readout `σ` on the situation. -/
def DistinguishesR (Γ : Set M) (σ : M → S) (f : M → O) (s₁ s₂ : S) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, σ m = s₁ → σ m' = s₂ → f m ≠ f m'

/-- The expanded family a readout determines: each situation with its read state. -/
def graph (Γ : Set M) (σ : M → S) : Set (M × S) := {p | p.1 ∈ Γ ∧ p.2 = σ p.1}

/-- **Distinguished exactly when no confounding pair exists**: two admitted cases, one in each proposed state, with
the same reading. -/
theorem distinguishes_iff_no_confounder {Γ' : Set (M × S)} {f : M → O} {s₁ s₂ : S} :
    Distinguishes Γ' f s₁ s₂ ↔ ¬ ∃ m₁ m₂, (m₁, s₁) ∈ Γ' ∧ (m₂, s₂) ∈ Γ' ∧ f m₁ = f m₂ := by
  constructor
  · rintro h ⟨m₁, m₂, h₁, h₂, he⟩
    exact h _ h₁ _ h₂ rfl rfl he
  · rintro h ⟨m₁, t₁⟩ hp ⟨m₂, t₂⟩ hp' rfl rfl he
    exact h ⟨m₁, m₂, hp, hp', he⟩

/-- The readout account is the expansion account on the graph of the readout. -/
theorem distinguishes_graph {Γ : Set M} {σ : M → S} {f : M → O} {s₁ s₂ : S} :
    Distinguishes (graph Γ σ) f s₁ s₂ ↔ DistinguishesR Γ σ f s₁ s₂ := by
  constructor
  · intro h m hm m' hm' h₁ h₂
    exact h (m, σ m) ⟨hm, rfl⟩ (m', σ m') ⟨hm', rfl⟩ h₁ h₂
  · rintro h ⟨m, t⟩ ⟨hm, ht⟩ ⟨m', t'⟩ ⟨hm', ht'⟩ h₁ h₂
    simp only at ht ht' h₁ h₂
    exact h m hm m' hm' (ht ▸ h₁) (ht' ▸ h₂)

/-! ## Where the accounts part -/

/-- **An independent state is invisible to every observation of the situation.**  If the state coordinate is
independent of the Books I–II situation on the family (`Cascade.Assembly.Rect`) and both proposed states are admitted,
no observation of the situation distinguishes them — not even complete observation (`f = id`). -/
theorem rect_not_distinguishes {Γ' : Set (M × S)} (hR : Assembly.Rect Γ') {s₁ s₂ : S}
    (h₁ : ∃ p ∈ Γ', p.2 = s₁) (h₂ : ∃ p ∈ Γ', p.2 = s₂) (f : M → O) : ¬ Distinguishes Γ' f s₁ s₂ := by
  obtain ⟨p, hp, rfl⟩ := h₁
  obtain ⟨p', hp', rfl⟩ := h₂
  intro hd
  exact hd p hp (p.1, p'.2) (hR p hp p' hp') rfl rfl rfl

/-- **Supply that keeps the state independent never helps.**  Restricting the family by any law under which the state
stays independent of the situation leaves two inhabited states indistinguishable by every observation of the
situation. -/
theorem law_must_couple {Γ' : Set (M × S)} (L : M × S → Prop) (hR : Assembly.Rect (restrict Γ' L)) {s₁ s₂ : S}
    (h₁ : ∃ p ∈ restrict Γ' L, p.2 = s₁) (h₂ : ∃ p ∈ restrict Γ' L, p.2 = s₂) (f : M → O) :
    ¬ Distinguishes (restrict Γ' L) f s₁ s₂ :=
  rect_not_distinguishes hR h₁ h₂ f

/-- **Under the readout account, complete observation distinguishes every two distinct states.**  Any failure to
distinguish is a failure of the observation policy, never of the bearer. -/
theorem readout_complete (Γ : Set M) (σ : M → S) {s₁ s₂ : S} (h : s₁ ≠ s₂) : DistinguishesR Γ σ id s₁ s₂ := by
  intro m _ m' _ h₁ h₂ he
  exact h (h₁ ▸ h₂ ▸ congrArg σ he)

/-! ## When they agree: the bridge -/

/-- Complete observation of a readout's graph resolves the state. -/
theorem resolves_graph (Γ : Set M) (σ : M → S) : Resolves (graph Γ σ) Prod.fst Prod.snd := by
  rintro ⟨m, t⟩ ⟨_, ht⟩ ⟨m', t'⟩ ⟨_, ht'⟩ (he : m = m')
  simp only at ht ht' ⊢
  rw [ht, ht', he]

/-- **Supervenience gives a readout.**  If complete observation of the situation resolves the state on `Γ'`, then `Γ'`
is the graph of a readout over its situations. -/
theorem graph_of_resolves [Nonempty S] {Γ' : Set (M × S)} (h : Resolves Γ' Prod.fst Prod.snd) :
    ∃ σ : M → S, Γ' = graph (Prod.fst '' Γ') σ := by
  classical
  refine ⟨fun m => if hm : ∃ s, (m, s) ∈ Γ' then hm.choose else Classical.arbitrary S, ?_⟩
  ext ⟨m, t⟩
  constructor
  · intro hp
    have hm : ∃ s, (m, s) ∈ Γ' := ⟨t, hp⟩
    refine ⟨⟨(m, t), hp, rfl⟩, ?_⟩
    simp only [hm, ↓reduceDIte]
    exact h (m, t) hp (m, hm.choose) hm.choose_spec rfl
  · rintro ⟨⟨⟨m₀, t₀⟩, hp₀, hm₀⟩, ht⟩
    simp only at hm₀ ht
    subst hm₀
    have hm : ∃ s, (m₀, s) ∈ Γ' := ⟨t₀, hp₀⟩
    simp only [hm, ↓reduceDIte] at ht
    rw [ht]
    exact hm.choose_spec

/-- **The bridge.**  The expansion account agrees with some readout on every observation and every pair of proposed
states exactly when complete observation of the situation resolves the state on the admissible family. -/
theorem accounts_agree_iff_resolves [Nonempty S] (Γ' : Set (M × S)) :
    (∃ σ : M → S, ∀ (f : M → M) (s₁ s₂ : S),
        Distinguishes Γ' f s₁ s₂ ↔ DistinguishesR (Prod.fst '' Γ') σ f s₁ s₂) ↔
      Resolves Γ' Prod.fst Prod.snd := by
  constructor
  · rintro ⟨σ, hσ⟩ ⟨m, t⟩ hp ⟨m', t'⟩ hp' (he : m = m')
    subst he
    by_contra hne
    have hR := readout_complete (Prod.fst '' Γ') σ hne
    have hE := (hσ id t t').2 hR
    exact hE (m, t) hp (m, t') hp' rfl rfl rfl
  · intro h
    obtain ⟨σ, hσ⟩ := graph_of_resolves h
    refine ⟨σ, fun f s₁ s₂ => ?_⟩
    conv_lhs => rw [hσ]
    exact distinguishes_graph

/-- **Which partial observations then suffice.**  On the graph of a readout, an observation of the situation resolves
the state exactly when it resolves the readout on the situations. -/
theorem resolves_old_iff (Γ : Set M) (σ : M → S) (f : M → O) :
    Resolves (graph Γ σ) (f ∘ Prod.fst) Prod.snd ↔ Resolves Γ f σ := by
  constructor
  · intro h m hm m' hm' he
    exact h (m, σ m) ⟨hm, rfl⟩ (m', σ m') ⟨hm', rfl⟩ he
  · rintro h ⟨m, t⟩ ⟨hm, ht⟩ ⟨m', t'⟩ ⟨hm', ht'⟩ he
    simp only [Function.comp] at ht ht' he ⊢
    rw [ht, ht']
    exact h m hm m' hm' he

/-- An observation of the situation that resolves the state forces supervenience. -/
theorem resolves_of_old {Γ' : Set (M × S)} {f : M → O} (h : Resolves Γ' (f ∘ Prod.fst) Prod.snd) :
    Resolves Γ' Prod.fst Prod.snd := by
  intro p hp p' hp' he
  exact h p hp p' hp' (by simp only [Function.comp, he])

/-! ## Non-circularity is not an extensional property of a law -/

/-- **A deciding law can always be made to look non-circular.**  Let reading `y` confound `s₁` and `s₂` on `Γ'`, and
let `s₂` also occur under another reading.  Remove exactly the `s₂`-cases with reading `y`.  The resulting law leaves
the question "s₁ or s₂?" open on its own (both states remain admitted), and together with the reading `y` it decides
`s₁`.  Since this law is built from the conclusion, "the premise alone does not settle the question" cannot certify
that a premise does not already state the proposed condition. -/
theorem gerrymander {Γ' : Set (M × S)} {f : M → O} {y : O} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (h₁ : ∃ m, (m, s₁) ∈ Γ' ∧ f m = y) (h₂ : ∃ m, (m, s₂) ∈ Γ' ∧ f m ≠ y) :
    let L : M × S → Prop := fun p => ¬ (f p.1 = y ∧ p.2 = s₂)
    (∃ p ∈ restrict Γ' L, p.2 = s₁) ∧ (∃ p ∈ restrict Γ' L, p.2 = s₂) ∧
      ∀ p ∈ restrict Γ' L, f p.1 = y → p.2 = s₁ ∨ p.2 ≠ s₂ := by
  intro L
  obtain ⟨m₁, hm₁, hy⟩ := h₁
  obtain ⟨m₂, hm₂, hy₂⟩ := h₂
  refine ⟨⟨(m₁, s₁), ⟨hm₁, fun h => hne h.2⟩, rfl⟩, ⟨(m₂, s₂), ⟨hm₂, fun h => hy₂ h.1⟩, rfl⟩, ?_⟩
  rintro ⟨m, t⟩ ⟨_, hL⟩ hfy
  by_cases ht : t = s₂
  · exact absurd ⟨hfy, ht⟩ hL
  · exact Or.inr ht

/-! ## Witness: a thermostat with a dead band -/

namespace Hysteresis

/-- The sensor's present reading of the controlled space. -/
inductive Temp where
  | low | mid | high
  deriving DecidableEq

/-- The proposed states of the thermostat as a whole. -/
inductive Heat where
  | on | off
  deriving DecidableEq

instance : Nonempty Heat := ⟨Heat.on⟩

open Temp Heat

/-- The design law (dead band): below the band the heater is on, above it off, inside it either. -/
def admits : Temp → Heat → Bool
  | low, on => true
  | low, off => false
  | mid, _ => true
  | high, on => false
  | high, off => true

/-- The expanded family at the present: situation (the reading) and state. -/
def Γ' : Set (Temp × Heat) := {p | admits p.1 p.2 = true}

/-- The state is not independent of the reading: the design law couples them. -/
theorem not_rect : ¬ Assembly.Rect Γ' := by
  intro h
  have : admits low off = true := h (low, on) rfl (high, off) rfl
  exact absurd this (by decide)

/-- **Complete present observation does not resolve the state**: inside the band both states are admitted. -/
theorem present_not_resolves : ¬ Resolves Γ' Prod.fst Prod.snd := by
  intro h
  exact absurd (h (mid, on) rfl (mid, off) rfl rfl) (by decide)

/-- **So no readout of the present reading represents the thermostat**: the accounts part here. -/
theorem no_present_readout : ¬ ∃ σ : Temp → Heat, ∀ (f : Temp → Temp) (s₁ s₂ : Heat),
    Distinguishes Γ' f s₁ s₂ ↔ DistinguishesR (Prod.fst '' Γ') σ f s₁ s₂ :=
  fun h => present_not_resolves ((accounts_agree_iff_resolves Γ').1 h)

/-- Even complete present observation leaves "on" and "off" undistinguished. -/
theorem on_off_not_distinguished : ¬ Distinguishes Γ' id on off :=
  distinguishes_iff_no_confounder.not_left.2 ⟨mid, mid, rfl, rfl, rfl⟩

/-- **Per reading**: outside the band a reading warrants the state; inside it the state is underdetermined. -/
theorem low_warrants_on : Field.Determined (restrict Γ' (fun p => p.1 = low)) Prod.snd on := by
  refine ⟨⟨(low, on), rfl, rfl⟩, ?_⟩
  rintro ⟨t, h⟩ ⟨hp, rfl⟩
  cases h
  · rfl
  · exact absurd (show admits low off = true from hp) (by decide)

/-- The candidate states at each reading, as an N expansion of the reading family (G9R-D-07's reading). -/
def I : Temp → Set Heat := fun x => {h | admits x h = true}

theorem Γ'_eq_expand : Γ' = expand Set.univ I := by
  ext ⟨x, h⟩
  exact ⟨fun hp => ⟨trivial, hp⟩, fun hp => hp.2⟩

/-- **Adding the state layer is conservative** (`Cascade.Supply.expand_conservative_iff`): every reading admits a
state, so every question about the reading keeps its field.  The new layer changes nothing old, and the old layer
cannot see inside the band. -/
theorem conservative : Cascade.Supply.Conservative Set.univ Γ' Prod.fst := by
  rw [Γ'_eq_expand, Cascade.Supply.expand_conservative_iff]
  intro x _
  cases x
  · exact ⟨on, rfl⟩
  · exact ⟨on, rfl⟩
  · exact ⟨off, rfl⟩

theorem mid_underdetermined : Field.Underdetermined (restrict Γ' (fun p => p.1 = mid)) Prod.snd :=
  ⟨(mid, on), ⟨rfl, rfl⟩, (mid, off), ⟨rfl, rfl⟩, by decide⟩

end Hysteresis

/-! ## The same bearer over three stages, with an unknown beginning -/

namespace History

open Hysteresis Temp Heat

/-- The design law as a transition: below the band switch on, above it switch off, inside it keep the state. -/
def step (s : Heat) : Temp → Heat
  | low => on
  | mid => s
  | high => off

/-- The state after the reading at stage `i`, from the record `t` and the state `h₀` before stage 0. -/
def stateAt (t : Fin 3 → Temp) (h₀ : Heat) : Fin 3 → Heat
  | 0 => step h₀ (t 0)
  | 1 => step (step h₀ (t 0)) (t 1)
  | 2 => step (step (step h₀ (t 0)) (t 1)) (t 2)

/-- A case: the temperature record and the state at the (unrecorded) beginning. -/
abbrev Case := (Fin 3 → Temp) × Heat

/-- Every record and every beginning is admitted: the beginning is unknown. -/
def ΓH : Set Case := Set.univ

/-- The record and the beginning are independent: the beginning is a free coordinate. -/
theorem beginning_free : Assembly.Rect ΓH := fun _ _ _ _ => trivial

/-- A record that touches the band's edges somewhere. -/
def Edged (t : Fin 3 → Temp) : Prop := ∃ i, t i ≠ mid

instance (t : Fin 3 → Temp) : Decidable (Edged t) := by unfold Edged; infer_instance

/-- An edge reading erases the beginning. -/
theorem edged_forgets (t : Fin 3 → Temp) (h h' : Heat) (hE : Edged t) : stateAt t h 2 = stateAt t h' 2 := by
  obtain ⟨i, hi⟩ := hE
  simp only [stateAt]
  fin_cases i <;> simp only at hi <;>
    cases e0 : t 0 <;> cases e1 : t 1 <;> cases e2 : t 2 <;> simp_all [step]

/-- On an all-band record the state at every stage is the beginning. -/
theorem allMid_is_beginning (t : Fin 3 → Temp) (h : Heat) (i : Fin 3) (hE : ¬ Edged t) : stateAt t h i = h := by
  have hm : ∀ j, t j = mid := fun j => by by_contra hj; exact hE ⟨j, hj⟩
  fin_cases i <;> simp [stateAt, step, hm]

/-- The cases with record `t`. -/
def withRecord (t : Fin 3 → Temp) : Set Case := restrict ΓH (fun c => c.1 = t)

/-- **The record warrants the stage-2 state exactly when it touches an edge.** -/
theorem determined_iff_edged (t : Fin 3 → Temp) :
    (∃ a, Field.Determined (withRecord t) (fun c => stateAt c.1 c.2 2) a) ↔ Edged t := by
  constructor
  · rintro ⟨a, -, hall⟩
    by_contra hE
    have h₁ := hall (t, on) ⟨trivial, rfl⟩
    have h₂ := hall (t, off) ⟨trivial, rfl⟩
    simp only [allMid_is_beginning t _ 2 hE] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) (by decide)
  · intro hE
    refine ⟨stateAt t on 2, ⟨(t, on), trivial, rfl⟩, ?_⟩
    rintro ⟨t', h⟩ ⟨-, he⟩
    have he' : t' = t := he
    show stateAt t' h 2 = stateAt t on 2
    rw [he']
    exact edged_forgets t h on hE

/-- **On an all-band record, any premise that decides the stage-2 state decides the state at every stage**:
`stateAt t h i = stateAt t h' i` for all `i` follows from agreement at stage 2.  So no premise decides it without
fixing the heater's state at some occasion — the beginning included. -/
theorem allMid_decider_fixes_every_stage (t : Fin 3 → Temp) (hE : ¬ Edged t) (h h' : Heat)
    (h2 : stateAt t h 2 = stateAt t h' 2) (i : Fin 3) : stateAt t h i = stateAt t h' i := by
  rw [allMid_is_beginning t h i hE, allMid_is_beginning t h' i hE]
  rwa [allMid_is_beginning t h 2 hE, allMid_is_beginning t h' 2 hE] at h2

/-- Executable guards: an all-band record leaves the beginning in place; one edge reading erases it. -/
def allMid : Fin 3 → Temp := fun _ => mid
def oneEdge : Fin 3 → Temp := fun i => if i = 1 then low else mid
#guard stateAt allMid on 2 == on && stateAt allMid off 2 == off
#guard stateAt oneEdge on 2 == stateAt oneEdge off 2
#guard stateAt oneEdge off 2 == on

/-- **The record does not resolve the stage-2 state on the family** (the all-band record confounds) … -/
theorem record_not_resolves : ¬ Resolves ΓH Prod.fst (fun c => stateAt c.1 c.2 2) := by
  intro h
  exact absurd (h ((fun _ => mid), on) trivial ((fun _ => mid), off) trivial rfl) (by decide)

/-- … **and a known beginning makes the state supervene on the history**: given the record and the beginning, the
state is a readout, so the two accounts agree at the history grain. -/
theorem history_resolves : Resolves ΓH id (fun c => stateAt c.1 c.2 2) :=
  fun c _ c' _ h => by rw [show c = c' from h]

end History

end BookIII.Research.StateObservation

#print axioms BookIII.Research.StateObservation.accounts_agree_iff_resolves
#print axioms BookIII.Research.StateObservation.rect_not_distinguishes
#print axioms BookIII.Research.StateObservation.gerrymander
#print axioms BookIII.Research.StateObservation.History.determined_iff_edged
#print axioms BookIII.Research.StateObservation.History.allMid_decider_fixes_every_stage
