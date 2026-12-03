/-
B3-A01 · When do the available observations distinguish two proposed states of one organized bearer?

Downstream research on the locked N-r2 (archive 4af9ec4a…5ec4, manifest 3d348586…39a8, build key 0100a243…9dea).
Not native.  Elaborate with `lake env lean <absolute path>` in the verified r2 project.
Revision 2, after an independent critic's review of revision 1 (see `RETURN.md` § Critic).

**Setting.**  A *declared cut*: the Books I–II situations `M` of the bearer that an organization supplies
(constituents, attributes, routes), and a proposed state coordinate `S`.  The admissible family is `Γ' ⊆ M × S`, with
any supplied coupling laws (an N expansion `Cascade.Family.expand Γ I` restricted by laws).  An *available observation*
is a channel `f : M → O` reading the situation.

**Two accounts of state.**
* *Readout* (supervenience): a state is a function of the situation, `σ m`.
* *Expansion* (an added degree of freedom): a state is a coordinate adjoined to the situation, "a new variable fact,
  which is not dependent on anything in book one or book two" (Owner, G9R-D-07 N, P; G9R-D-08).  This file renders the
  recovery author's reading of it as an expansion; "not dependent" is read in two ways, kept apart below.

**Findings.**
1. *On one admissible family, what an available channel distinguishes does not depend on the account*
   (`expansion_is_readout`, for every channel, by definition: both verdicts are computed on the same `Γ'`).  A readout
   of the projected situations alone can give a different verdict; that gap is exactly non-supervenience on the cut.
2. *Supervenience is pairwise distinguishability under complete observation* (`resolves_iff_complete_distinguishes`,
   which is N's `Resolves` unfolded), and a supervening family is the graph of a readout (`graph_of_resolves`).
3. *A channel of the cut resolves the state exactly when the state supervenes on the cut and the channel resolves that
   readout* (`resolves_of_channel`, `resolves_channel_iff`).  Without supervenience no channel of the cut resolves the
   state on the whole family (a single reading may still warrant it, `low_warrants_on`); to resolve it, a channel
   beyond the cut, a history, or a coupling law is needed.
4. *Two readings of "not dependent".*  Independence (`Cascade.Assembly.Rect`) makes every inhabited state compatible
   with every admitted situation (`rect_every_situation_every_state`): when at least two states are inhabited, no
   reading of the cut excludes either of them.  Non-supervenience (`¬ Resolves`) is weaker: some readings warrant, others confound (the thermostat).
5. *Non-circularity.*  "The premise alone leaves the question open" certifies nothing: a premise built from the
   conclusion passes it (`gerrymander`, `gerrymander_decides_of_two`).  A premise that does not read the state
   coordinate — one that factors through the cut — cannot split a situation that admits two states
   (`stateBlind_cannot_decide`).  This criterion is relative to the declared cut.
6. *Witness, one bearer at two grains.*  A thermostat with a dead band.  With the sensor as the cut, the state does not
   supervene (`present_not_resolves`), the expansion is conservative (`conservative`), a reading outside the band warrants
   the state and one inside does not.  With the relay's contact counted in the cut, the state is a readout
   (`relay_grain_resolves`).  The sensor channel distinguishes the same states at both grains, by definition
   (`sensor_channel_same_at_both_grains`).  *For this bearer*, which account holds is a choice of organization, not an
   observational fact.  This does not test the Owner's sharpened hypothesis (G9R-D-08): a whole-level condition that is
   not a function of constituent attributes under *any* admissible organization.  That remains the next question.
7. *Witness over time, unknown beginning.*  The stage-2 state is determined by the temperature record exactly when the
   record touches an edge (`determined_iff_edged`).  On an all-band record any premise that determines it must
   separate the two beginnings (`decider_reads_beginning`): it reads the heater's state before the record, which the
   sensor channel never observes.
-/
import Cascade.Observation
import Cascade.Supply
import Cascade.Assembly
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace BookIII.Research.StateObservation

open Cascade Cascade.Answer Cascade.Family Cascade.Observation

variable {M S O : Type}

/-! ## The question, in its two senses -/

/-- **Worst case.**  The channel `f` distinguishes the proposed states `s₁`, `s₂` on `Γ'`: no reading is compatible
with both (their supports are disjoint, prepared opening §4.3).  Vacuously true if either state is uninhabited. -/
def Distinguishes (Γ' : Set (M × S)) (f : M → O) (s₁ s₂ : S) : Prop :=
  ∀ p ∈ Γ', ∀ p' ∈ Γ', p.2 = s₁ → p'.2 = s₂ → f p.1 ≠ f p'.1

/-- **Per reading.**  The cases compatible with reading `y`. -/
def withReading (Γ' : Set (M × S)) (f : M → O) (y : O) : Set (M × S) := restrict Γ' (fun p => f p.1 = y)

/-- The readout account's version of the worst-case question. -/
def DistinguishesR (Γ : Set M) (σ : M → S) (f : M → O) (s₁ s₂ : S) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, σ m = s₁ → σ m' = s₂ → f m ≠ f m'

/-- The expanded family a readout determines. -/
def graph (Γ : Set M) (σ : M → S) : Set (M × S) := {p | p.1 ∈ Γ ∧ p.2 = σ p.1}

theorem distinguishes_iff_no_confounder {Γ' : Set (M × S)} {f : M → O} {s₁ s₂ : S} :
    Distinguishes Γ' f s₁ s₂ ↔ ¬ ∃ m₁ m₂, (m₁, s₁) ∈ Γ' ∧ (m₂, s₂) ∈ Γ' ∧ f m₁ = f m₂ := by
  constructor
  · rintro h ⟨m₁, m₂, h₁, h₂, he⟩
    exact h _ h₁ _ h₂ rfl rfl he
  · rintro h ⟨m₁, t₁⟩ hp ⟨m₂, t₂⟩ hp' rfl rfl he
    exact h ⟨m₁, m₂, hp, hp', he⟩

/-! ## 1. The account does not change what a channel distinguishes -/

/-- **Every expansion is a readout of the expanded description** (critic's observation, by definition): for every
channel of the cut, the expansion verdict is the readout verdict with `σ = Prod.snd` on `Γ'` itself.  The accounts can
only differ in *which* description counts as the bearer's Books I–II situation. -/
theorem expansion_is_readout (Γ' : Set (M × S)) (f : M → O) (s₁ s₂ : S) :
    Distinguishes Γ' f s₁ s₂ ↔ DistinguishesR Γ' Prod.snd (f ∘ Prod.fst) s₁ s₂ := Iff.rfl

/-- On the graph of a readout the two formulations coincide. -/
theorem distinguishes_graph {Γ : Set M} {σ : M → S} {f : M → O} {s₁ s₂ : S} :
    Distinguishes (graph Γ σ) f s₁ s₂ ↔ DistinguishesR Γ σ f s₁ s₂ := by
  constructor
  · intro h m hm m' hm' h₁ h₂
    exact h (m, σ m) ⟨hm, rfl⟩ (m', σ m') ⟨hm', rfl⟩ h₁ h₂
  · rintro h ⟨m, t⟩ ⟨hm, ht⟩ ⟨m', t'⟩ ⟨hm', ht'⟩ h₁ h₂
    simp only at ht ht' h₁ h₂
    exact h m hm m' hm' (ht ▸ h₁) (ht' ▸ h₂)

/-! ## 2. Supervenience -/

/-- **Supervenience on the cut is pairwise distinguishability under complete observation of the cut** (N's `Resolves`
unfolded; critic's formulation). -/
theorem resolves_iff_complete_distinguishes (Γ' : Set (M × S)) :
    Resolves Γ' Prod.fst Prod.snd ↔ ∀ s₁ s₂, s₁ ≠ s₂ → Distinguishes Γ' id s₁ s₂ := by
  constructor
  · intro h s₁ s₂ hne p hp p' hp' h1 h2 he
    exact hne (h1 ▸ h2 ▸ h p hp p' hp' he)
  · intro h p hp p' hp' he
    by_contra hne
    exact h _ _ hne p hp p' hp' rfl rfl he

/-- **A supervening family is the graph of a readout** over its situations. -/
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

/-! ## 3. What an available channel of the cut can establish -/

/-- **A channel of the cut that resolves the state forces supervenience on the cut.** -/
theorem resolves_of_channel {Γ' : Set (M × S)} {f : M → O} (h : Resolves Γ' (f ∘ Prod.fst) Prod.snd) :
    Resolves Γ' Prod.fst Prod.snd := by
  intro p hp p' hp' he
  exact h p hp p' hp' (by simp only [Function.comp, he])

/-- **Given supervenience, a channel resolves the state exactly when it resolves the readout.** -/
theorem resolves_channel_iff (Γ : Set M) (σ : M → S) (f : M → O) :
    Resolves (graph Γ σ) (f ∘ Prod.fst) Prod.snd ↔ Resolves Γ f σ := by
  constructor
  · intro h m hm m' hm' he
    exact h (m, σ m) ⟨hm, rfl⟩ (m', σ m') ⟨hm', rfl⟩ he
  · rintro h ⟨m, t⟩ ⟨hm, ht⟩ ⟨m', t'⟩ ⟨hm', ht'⟩ he
    simp only [Function.comp] at ht ht' he ⊢
    rw [ht, ht']
    exact h m hm m' hm' he

/-! ## 4. Two readings of "not dependent on anything in books one or two" -/

/-- **Independence (`Rect`): every inhabited state is compatible with every admitted situation**, so no reading of the
cut — at any grain of observation — warrants anything about the state. -/
theorem rect_every_situation_every_state {Γ' : Set (M × S)} (hR : Assembly.Rect Γ') {m : M} {s : S}
    (hm : ∃ t, (m, t) ∈ Γ') (hs : ∃ m', (m', s) ∈ Γ') : (m, s) ∈ Γ' := by
  obtain ⟨t, ht⟩ := hm
  obtain ⟨m', hm'⟩ := hs
  exact hR (m, t) ht (m', s) hm'

/-- Hence, under independence, two inhabited states are never distinguished by any channel of the cut. -/
theorem rect_not_distinguishes {Γ' : Set (M × S)} (hR : Assembly.Rect Γ') {s₁ s₂ : S}
    (h₁ : ∃ p ∈ Γ', p.2 = s₁) (h₂ : ∃ p ∈ Γ', p.2 = s₂) (f : M → O) : ¬ Distinguishes Γ' f s₁ s₂ := by
  obtain ⟨p, hp, rfl⟩ := h₁
  obtain ⟨p', hp', rfl⟩ := h₂
  intro hd
  exact hd p hp (p.1, p'.2) (hR p hp p' hp') rfl rfl rfl

/-! ## 5. Non-circularity -/

/-- **The openness test certifies nothing.**  Let reading `y` confound `s₁` and `s₂`, and let `s₂` also occur under
another reading.  The law "not (reading `y` and state `s₂`)" leaves both states admitted on its own, and every case it
keeps with reading `y` is not in `s₂`.  The law is built from the conclusion.  (The hypothesis that some `s₁`-case has
reading `y` — that `y` confounds — is what makes the law a gerrymander; it is used in `gerrymander_decides_of_two`.) -/
theorem gerrymander {Γ' : Set (M × S)} {f : M → O} {y : O} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (h₁ : ∃ m, (m, s₁) ∈ Γ' ∧ f m = y) (h₂ : ∃ m, (m, s₂) ∈ Γ' ∧ f m ≠ y) :
    let L : M × S → Prop := fun p => ¬ (f p.1 = y ∧ p.2 = s₂)
    (∃ p ∈ restrict Γ' L, p.2 = s₁) ∧ (∃ p ∈ restrict Γ' L, p.2 = s₂) ∧
      ∀ p ∈ restrict Γ' L, f p.1 = y → p.2 ≠ s₂ := by
  intro L
  obtain ⟨m₁, hm₁, -⟩ := h₁
  obtain ⟨m₂, hm₂, hy₂⟩ := h₂
  refine ⟨⟨(m₁, s₁), ⟨hm₁, fun h => hne h.2⟩, rfl⟩, ⟨(m₂, s₂), ⟨hm₂, fun h => hy₂ h.1⟩, rfl⟩, ?_⟩
  rintro ⟨m, t⟩ ⟨_, hL⟩ hfy ht
  exact hL ⟨hfy, ht⟩

/-- With exactly two proposed states, the gerrymandered law together with the confounding reading **decides** `s₁`. -/
theorem gerrymander_decides_of_two {Γ' : Set (M × S)} {f : M → O} {y : O} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (hS : ∀ s : S, s = s₁ ∨ s = s₂) (h₁ : ∃ m, (m, s₁) ∈ Γ' ∧ f m = y) :
    Field.Determined (withReading (restrict Γ' (fun p => ¬ (f p.1 = y ∧ p.2 = s₂))) f y) Prod.snd s₁ := by
  obtain ⟨m₁, hm₁, hy⟩ := h₁
  refine ⟨⟨(m₁, s₁), ⟨hm₁, fun h => hne h.2⟩, hy⟩, ?_⟩
  rintro ⟨m, t⟩ ⟨⟨_, hL⟩, hfy⟩
  rcases hS t with h | h
  · exact h
  · exact absurd ⟨hfy, h⟩ hL

/-- **A state-blind premise cannot split a situation that admits two states.**  If the situation `m` admits `s₁` and
`s₂`, then for any law `L` on the cut (not reading the state) and any channel `f`, the state is not determined on the
cases with `m`'s reading that `L` keeps. -/
theorem stateBlind_cannot_decide {Γ' : Set (M × S)} (L : M → Prop) (f : M → O) {m : M} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (h₁ : (m, s₁) ∈ Γ') (h₂ : (m, s₂) ∈ Γ') (hL : L m) :
    ¬ ∃ a, Field.Determined (withReading (restrict Γ' (fun p => L p.1)) f (f m)) Prod.snd a := by
  rintro ⟨a, -, hall⟩
  have e₁ := hall (m, s₁) ⟨⟨h₁, hL⟩, rfl⟩
  have e₂ := hall (m, s₂) ⟨⟨h₂, hL⟩, rfl⟩
  exact hne (e₁.trans e₂.symm)

/-! ## 6. Witness: one thermostat at two grains -/

namespace Hysteresis

/-- The sensor's present reading of the controlled space. -/
inductive Temp where
  | low | mid | high
  deriving DecidableEq

/-- The proposed states of the thermostat: heating or not. -/
inductive Heat where
  | on | off
  deriving DecidableEq

instance : Nonempty Heat := ⟨Heat.on⟩

open Temp Heat

/-- The design law (dead band): below the band on, above it off, inside it either. -/
def admits : Temp → Heat → Bool
  | low, on => true
  | low, off => false
  | mid, _ => true
  | high, on => false
  | high, off => true

/-- **Sensor grain.**  The cut is the sensor reading; the heater state is the proposed coordinate. -/
def Γ' : Set (Temp × Heat) := {p | admits p.1 p.2 = true}

/-- The candidate states at each reading, as an N expansion of the reading family. -/
def I : Temp → Set Heat := fun x => {h | admits x h = true}

theorem Γ'_eq_expand : Γ' = expand Set.univ I := by
  ext ⟨x, h⟩
  exact ⟨fun hp => ⟨trivial, hp⟩, fun hp => hp.2⟩

/-- **The state layer is conservative** over the readings (`Cascade.Supply.expand_conservative_iff`). -/
theorem conservative : Cascade.Supply.Conservative Set.univ Γ' Prod.fst := by
  rw [Γ'_eq_expand, Cascade.Supply.expand_conservative_iff]
  intro x _
  cases x
  · exact ⟨on, rfl⟩
  · exact ⟨on, rfl⟩
  · exact ⟨off, rfl⟩

/-- The state is coupled to the reading, not independent of it. -/
theorem not_rect : ¬ Assembly.Rect Γ' := by
  intro h
  have : admits low off = true := h (low, on) rfl (high, off) rfl
  exact absurd this (by decide)

/-- **At the sensor grain the state does not supervene**: inside the band both states are admitted. -/
theorem present_not_resolves : ¬ Resolves Γ' Prod.fst Prod.snd := by
  intro h
  exact absurd (h (mid, on) rfl (mid, off) rfl rfl) (by decide)

/-- A reading below the band warrants "on" … -/
theorem low_warrants_on : Field.Determined (withReading Γ' id low) Prod.snd on := by
  refine ⟨⟨(low, on), rfl, rfl⟩, ?_⟩
  rintro ⟨t, h⟩ ⟨hp, rfl⟩
  cases h
  · rfl
  · exact absurd (show admits low off = true from hp) (by decide)

/-- … a reading inside it leaves the state underdetermined. -/
theorem mid_underdetermined : Field.Underdetermined (withReading Γ' id mid) Prod.snd :=
  ⟨(mid, on), ⟨rfl, rfl⟩, (mid, off), ⟨rfl, rfl⟩, by decide⟩

/-- **No premise that does not read the heater decides it inside the band**, whatever channel of the sensor is used. -/
theorem sensorBlind_never_decides_mid (L : Temp → Prop) (hL : L mid) (f : Temp → Temp) :
    ¬ ∃ a, Field.Determined (withReading (restrict Γ' (fun p => L p.1)) f (f mid)) Prod.snd a :=
  stateBlind_cannot_decide (s₁ := on) (s₂ := off) L f (by decide) rfl rfl hL

/-- **Relay grain.**  Count the relay's contact (the heater state) as an attribute of a constituent: the cut is the
pair, and the state is its readout `Prod.snd`.  Complete observation of this cut resolves the state. -/
theorem relay_grain_resolves : Resolves Γ' id Prod.snd := fun p _ p' _ h => by rw [show p = p' from h]

/-- **The available sensor channel distinguishes the same states at both grains** — by definition (an instance of
`expansion_is_readout`): at the relay grain the sensor is the partial channel `Prod.fst` of the finer cut, and its
verdict is computed on the same family. -/
theorem sensor_channel_same_at_both_grains (s₁ s₂ : Heat) :
    Distinguishes Γ' id s₁ s₂ ↔ DistinguishesR Γ' Prod.snd Prod.fst s₁ s₂ :=
  expansion_is_readout Γ' id s₁ s₂

/-- And the sensor does not distinguish "on" from "off" at either grain. -/
theorem sensor_not_distinguishes : ¬ Distinguishes Γ' id on off :=
  distinguishes_iff_no_confounder.not_left.2 ⟨mid, mid, rfl, rfl, rfl⟩

end Hysteresis

/-! ## 7. Witness over time, with an unknown beginning -/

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

/-- A case: the sensor record and the heater state at the (unrecorded) beginning.  Every pair is admitted: the
beginning is unknown and independent of the record. -/
abbrev Case := (Fin 3 → Temp) × Heat

def ΓH : Set Case := Set.univ

theorem beginning_independent : Assembly.Rect ΓH := fun _ _ _ _ => trivial

/-- A record that touches an edge of the band somewhere. -/
def Edged (t : Fin 3 → Temp) : Prop := ∃ i, t i ≠ mid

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

/-- **The record warrants the stage-2 state exactly when it touches an edge.** -/
theorem determined_iff_edged (t : Fin 3 → Temp) :
    (∃ a, Field.Determined (restrict ΓH (fun c => c.1 = t)) (fun c => stateAt c.1 c.2 2) a) ↔ Edged t := by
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

/-- **On an all-band record, any premise that determines the stage-2 state separates the two beginnings** (critic's
formulation): it reads the heater's state before the record — a fact the sensor channel never observes. -/
theorem decider_reads_beginning (t : Fin 3 → Temp) (hE : ¬ Edged t) (L : Case → Prop)
    (hd : ∃ a, Field.Determined (restrict (restrict ΓH (fun c => c.1 = t)) L) (fun c => stateAt c.1 c.2 2) a) :
    ¬ (L (t, on) ↔ L (t, off)) := by
  rintro hiff
  obtain ⟨a, ⟨⟨t', h⟩, ⟨⟨_, hc⟩, hL⟩⟩, hall⟩ := hd
  have hc' : t' = t := hc
  subst hc'
  have hon : L (t', on) := by cases h <;> simp_all
  have h₁ := hall (t', on) ⟨⟨trivial, rfl⟩, hon⟩
  have h₂ := hall (t', off) ⟨⟨trivial, rfl⟩, hiff.1 hon⟩
  simp only [allMid_is_beginning t' _ 2 hE] at h₁ h₂
  exact absurd (h₁.trans h₂.symm) (by decide)

/-- Executable guards. -/
def allMid : Fin 3 → Temp := fun _ => mid
def oneEdge : Fin 3 → Temp := fun i => if i = 1 then low else mid
#guard stateAt allMid on 2 == stateAt allMid off 2  -- INVERTED CONTROL: must fail
#guard stateAt oneEdge on 2 == stateAt oneEdge off 2
#guard stateAt oneEdge off 2 == on

end History

end BookIII.Research.StateObservation

#print axioms BookIII.Research.StateObservation.resolves_iff_complete_distinguishes
#print axioms BookIII.Research.StateObservation.rect_every_situation_every_state
#print axioms BookIII.Research.StateObservation.stateBlind_cannot_decide
#print axioms BookIII.Research.StateObservation.gerrymander_decides_of_two
#print axioms BookIII.Research.StateObservation.Hysteresis.sensor_channel_same_at_both_grains
#print axioms BookIII.Research.StateObservation.History.determined_iff_edged
#print axioms BookIII.Research.StateObservation.History.decider_reads_beginning
