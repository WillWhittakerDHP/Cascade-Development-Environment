import Cascade.Observation
import Cascade.Supply
import Cascade.Assembly
import CascadeMemory.State.Observation.ResetWords
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# When observations distinguish two states of one bearer

`M` is a type of situations (the *cut*), `S` a type of proposed states, and `Γ' ⊆ M × S` the admissible family.  An
*available observation* is a channel `f : M → O` that reads the situation.  A *readout* is a state given as a function
`σ m` of the situation.

1. A channel distinguishes two states of a readout `σ` exactly when it does so on the family that `σ` determines, its
   `graph` (`distinguishes_graph`).
2. The state supervenes on the situation, `Resolves Γ' Prod.fst Prod.snd`, iff complete observation distinguishes every
   two distinct states (`resolves_iff_complete_distinguishes`).  A family on which it supervenes is the graph of a
   readout, for nonempty `S` (`graph_of_resolves`).
3. If a channel of the cut resolves the state, the state supervenes on the cut (`resolves_of_channel`); on the graph of
   `σ` a channel resolves the state iff it resolves `σ` (`resolves_channel_iff`).  Without supervenience a single
   reading can still determine the state (`Hysteresis.low_warrants_on`).
4. Under independence (`Cascade.Assembly.Rect`) every inhabited state is compatible with every admitted situation
   (`rect_every_situation_every_state`), and no channel of the cut distinguishes two inhabited states
   (`rect_not_distinguishes`).  Failure of supervenience does not give independence (`Hysteresis.not_rect`,
   `Hysteresis.present_not_resolves`).
5. Let `s₁` occur at the reading `y`, and `s₂ ≠ s₁` at another reading.  The law "not (reading `y` and state `s₂`)"
   leaves both states admitted, and excludes `s₂` at `y` (`gerrymander`).  If `s₁` and `s₂` are the only states it
   determines `s₁` at `y` (`gerrymander_decides_of_two`); with a third state it need not
   (`Counterexamples.gerrymander_not_deciding`).  A law on the cut alone cannot decide between two states admitted in
   one situation that it keeps (`stateBlind_cannot_decide`).
6. A thermostat with a dead band.  With the sensor as the cut the state does not supervene
   (`Hysteresis.present_not_resolves`) and the expansion is conservative (`Hysteresis.conservative`); inside the band
   the state is underdetermined (`Hysteresis.mid_underdetermined`), also under any law on the sensor reading that keeps
   the band (`Hysteresis.sensorBlind_never_decides_mid`).
7. The thermostat over three stages with an unknown beginning.  The stage-2 state is determined by the temperature
   record iff the record leaves the band somewhere (`History.determined_iff_edged`), since below and above the band the
   transition is a reset (`ResetWords.determined_iff_reset`, with `History.stateAt_two`).  On an all-band record a
   premise that determines it separates the two beginnings (`History.decider_reads_beginning`).
-/

set_option autoImplicit false

namespace Cascade.State.Observation

open Cascade Cascade.Answer Cascade.Family Cascade.Observation

variable {M S O : Type}

/-! ## Distinguishing two states -/

/-- The channel `f` distinguishes the proposed states `s₁`, `s₂` on `Γ'`: no reading is compatible
with both.  Vacuously true if either state is uninhabited.  The state is the readout `Prod.snd` on `Γ'`, and this is
`DistinguishesR Γ' Prod.snd (f ∘ Prod.fst) s₁ s₂` unfolded. -/
def Distinguishes (Γ' : Set (M × S)) (f : M → O) (s₁ s₂ : S) : Prop :=
  ∀ p ∈ Γ', ∀ p' ∈ Γ', p.2 = s₁ → p'.2 = s₂ → f p.1 ≠ f p'.1

/-- The cases with reading `y`. -/
def withReading (Γ' : Set (M × S)) (f : M → O) (y : O) : Set (M × S) := restrict Γ' (fun p => f p.1 = y)

/-- The channel `f` distinguishes the states `s₁`, `s₂` of the readout `σ` on the situations `Γ`. -/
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

/-! ## 1. The family of a readout -/

theorem distinguishes_graph {Γ : Set M} {σ : M → S} {f : M → O} {s₁ s₂ : S} :
    Distinguishes (graph Γ σ) f s₁ s₂ ↔ DistinguishesR Γ σ f s₁ s₂ := by
  constructor
  · intro h m hm m' hm' h₁ h₂
    exact h (m, σ m) ⟨hm, rfl⟩ (m', σ m') ⟨hm', rfl⟩ h₁ h₂
  · rintro h ⟨m, t⟩ ⟨hm, ht⟩ ⟨m', t'⟩ ⟨hm', ht'⟩ h₁ h₂
    simp only at ht ht' h₁ h₂
    exact h m hm m' hm' (ht ▸ h₁) (ht' ▸ h₂)

/-! ## 2. Supervenience -/

theorem resolves_iff_complete_distinguishes (Γ' : Set (M × S)) :
    Resolves Γ' Prod.fst Prod.snd ↔ ∀ s₁ s₂, s₁ ≠ s₂ → Distinguishes Γ' id s₁ s₂ := by
  constructor
  · intro h s₁ s₂ hne p hp p' hp' h1 h2 he
    exact hne (h1 ▸ h2 ▸ h p hp p' hp' he)
  · intro h p hp p' hp' he
    by_contra hne
    exact h _ _ hne p hp p' hp' rfl rfl he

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

/-! ## 3. Channels of the cut -/

theorem resolves_of_channel {Γ' : Set (M × S)} {f : M → O} (h : Resolves Γ' (f ∘ Prod.fst) Prod.snd) :
    Resolves Γ' Prod.fst Prod.snd := by
  intro p hp p' hp' he
  exact h p hp p' hp' (by simp only [Function.comp, he])

theorem resolves_channel_iff (Γ : Set M) (σ : M → S) (f : M → O) :
    Resolves (graph Γ σ) (f ∘ Prod.fst) Prod.snd ↔ Resolves Γ f σ := by
  constructor
  · intro h m hm m' hm' he
    exact h (m, σ m) ⟨hm, rfl⟩ (m', σ m') ⟨hm', rfl⟩ he
  · rintro h ⟨m, t⟩ ⟨hm, ht⟩ ⟨m', t'⟩ ⟨hm', ht'⟩ he
    simp only [Function.comp] at ht ht' he ⊢
    rw [ht, ht']
    exact h m hm m' hm' he

/-! ## 4. Independence -/

theorem rect_every_situation_every_state {Γ' : Set (M × S)} (hR : Assembly.Rect Γ') {m : M} {s : S}
    (hm : ∃ t, (m, t) ∈ Γ') (hs : ∃ m', (m', s) ∈ Γ') : (m, s) ∈ Γ' := by
  obtain ⟨t, ht⟩ := hm
  obtain ⟨m', hm'⟩ := hs
  exact hR (m, t) ht (m', s) hm'

theorem rect_not_distinguishes {Γ' : Set (M × S)} (hR : Assembly.Rect Γ') {s₁ s₂ : S}
    (h₁ : ∃ p ∈ Γ', p.2 = s₁) (h₂ : ∃ p ∈ Γ', p.2 = s₂) (f : M → O) : ¬ Distinguishes Γ' f s₁ s₂ := by
  obtain ⟨p, hp, rfl⟩ := h₁
  obtain ⟨p', hp', rfl⟩ := h₂
  intro hd
  exact hd p hp (p.1, p'.2) (hR p hp p' hp') rfl rfl rfl

/-! ## 5. Laws that read the state, and laws on the cut alone -/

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

theorem gerrymander_decides_of_two {Γ' : Set (M × S)} {f : M → O} {y : O} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (hS : ∀ s : S, s = s₁ ∨ s = s₂) (h₁ : ∃ m, (m, s₁) ∈ Γ' ∧ f m = y) :
    Field.Determined (withReading (restrict Γ' (fun p => ¬ (f p.1 = y ∧ p.2 = s₂))) f y) Prod.snd s₁ := by
  obtain ⟨m₁, hm₁, hy⟩ := h₁
  refine ⟨⟨(m₁, s₁), ⟨hm₁, fun h => hne h.2⟩, hy⟩, ?_⟩
  rintro ⟨m, t⟩ ⟨⟨_, hL⟩, hfy⟩
  rcases hS t with h | h
  · exact h
  · exact absurd ⟨hfy, h⟩ hL

theorem stateBlind_cannot_decide {Γ' : Set (M × S)} (L : M → Prop) (f : M → O) {m : M} {s₁ s₂ : S} (hne : s₁ ≠ s₂)
    (h₁ : (m, s₁) ∈ Γ') (h₂ : (m, s₂) ∈ Γ') (hL : L m) :
    ¬ ∃ a, Field.Determined (withReading (restrict Γ' (fun p => L p.1)) f (f m)) Prod.snd a := by
  rintro ⟨a, -, hall⟩
  have e₁ := hall (m, s₁) ⟨⟨h₁, hL⟩, rfl⟩
  have e₂ := hall (m, s₂) ⟨⟨h₂, hL⟩, rfl⟩
  exact hne (e₁.trans e₂.symm)

/-! ## 6. A thermostat with a dead band -/

namespace Hysteresis

/-- The sensor's reading: below, inside or above the band. -/
inductive Temp where
  | low | mid | high
  deriving DecidableEq

/-- The proposed states of the thermostat: heating or not. -/
inductive Heat where
  | on | off
  deriving DecidableEq

instance : Nonempty Heat := ⟨Heat.on⟩

open Temp Heat

/-- The dead band: below the band on, above it off, inside it either. -/
def admits : Temp → Heat → Bool
  | low, on => true
  | low, off => false
  | mid, _ => true
  | high, on => false
  | high, off => true

/-- The admissible family with the sensor reading as the cut and the heater state as the proposed coordinate. -/
def Γ' : Set (Temp × Heat) := {p | admits p.1 p.2 = true}

/-- The candidate states at each reading, as an expansion of the reading family. -/
def I : Temp → Set Heat := fun x => {h | admits x h = true}

theorem Γ'_eq_expand : Γ' = expand Set.univ I := by
  ext ⟨x, h⟩
  exact ⟨fun hp => ⟨trivial, hp⟩, fun hp => hp.2⟩

theorem conservative : Cascade.Supply.Conservative Set.univ Γ' Prod.fst := by
  rw [Γ'_eq_expand, Cascade.Supply.expand_conservative_iff]
  intro x _
  cases x
  · exact ⟨on, rfl⟩
  · exact ⟨on, rfl⟩
  · exact ⟨off, rfl⟩

theorem not_rect : ¬ Assembly.Rect Γ' := by
  intro h
  have : admits low off = true := h (low, on) rfl (high, off) rfl
  exact absurd this (by decide)

theorem present_not_resolves : ¬ Resolves Γ' Prod.fst Prod.snd := by
  intro h
  exact absurd (h (mid, on) rfl (mid, off) rfl rfl) (by decide)

theorem low_warrants_on : Field.Determined (withReading Γ' id low) Prod.snd on := by
  refine ⟨⟨(low, on), rfl, rfl⟩, ?_⟩
  rintro ⟨t, h⟩ ⟨hp, rfl⟩
  cases h
  · rfl
  · exact absurd (show admits low off = true from hp) (by decide)

theorem mid_underdetermined : Field.Underdetermined (withReading Γ' id mid) Prod.snd :=
  ⟨(mid, on), ⟨rfl, rfl⟩, (mid, off), ⟨rfl, rfl⟩, by decide⟩

theorem sensorBlind_never_decides_mid (L : Temp → Prop) (hL : L mid) (f : Temp → Temp) :
    ¬ ∃ a, Field.Determined (withReading (restrict Γ' (fun p => L p.1)) f (f mid)) Prod.snd a :=
  stateBlind_cannot_decide (s₁ := on) (s₂ := off) L f (by decide) rfl rfl hL

theorem sensor_not_distinguishes : ¬ Distinguishes Γ' id on off :=
  distinguishes_iff_no_confounder.not_left.2 ⟨mid, mid, rfl, rfl, rfl⟩

end Hysteresis

/-! ## 7. The thermostat over three stages, with an unknown beginning -/

namespace History

open Hysteresis Temp Heat

/-- The dead band as a transition: below the band switch on, above it switch off, inside it keep the state. -/
def step (s : Heat) : Temp → Heat
  | low => Heat.on
  | mid => s
  | high => Heat.off

/-- The state after the reading at stage `i`, from the record `t` and the state `h₀` before stage 0. -/
def stateAt (t : Fin 3 → Temp) (h₀ : Heat) : Fin 3 → Heat
  | 0 => step h₀ (t 0)
  | 1 => step (step h₀ (t 0)) (t 1)
  | 2 => step (step (step h₀ (t 0)) (t 1)) (t 2)

/-- A case: the sensor record and the heater state at the (unrecorded) beginning.  Every pair is admitted: the
beginning is unknown and independent of the record. -/
abbrev Case := (Fin 3 → Temp) × Heat

def ΓH : Set Case := Set.univ

/-- A record that touches an edge of the band somewhere. -/
def Edged (t : Fin 3 → Temp) : Prop := ∃ i, t i ≠ Temp.mid

theorem allMid_is_beginning (t : Fin 3 → Temp) (h : Heat) (i : Fin 3) (hE : ¬ Edged t) : stateAt t h i = h := by
  have hm : ∀ j, t j = Temp.mid := fun j => by by_contra hj; exact hE ⟨j, hj⟩
  fin_cases i <;> simp [stateAt, step, hm]

/-- The value to which a reading resets the state, if it leaves the band. -/
def reset : Temp → Option Heat
  | low => some Heat.on
  | mid => none
  | high => some Heat.off

theorem stateAt_two (t : Fin 3 → Temp) (h : Heat) : stateAt t h 2 = ResetWords.run reset (List.ofFn t) h := by
  have step_eq (s : Heat) (a : Temp) : step s a = (reset a).getD s := by cases a <;> rfl
  simp [stateAt, step_eq, ResetWords.run, List.ofFn_succ]

theorem determined_iff_edged (t : Fin 3 → Temp) :
    (∃ a, Field.Determined (restrict ΓH (fun c => c.1 = t)) (fun c => stateAt c.1 c.2 2) a) ↔ Edged t := by
  have h := ResetWords.determined_iff_reset reset (List.ofFn t) (I := Set.univ)
    ⟨Heat.on, trivial, Heat.off, trivial, by decide⟩
  simp only [← stateAt_two, List.mem_ofFn, exists_exists_eq_and] at h
  refine Iff.trans ⟨fun ⟨a, _, ha⟩ => ⟨a, fun s _ => ha (t, s) ⟨trivial, rfl⟩⟩, fun ⟨a, ha⟩ =>
    ⟨a, ⟨(t, Heat.on), trivial, rfl⟩, by rintro ⟨_, s⟩ ⟨-, rfl⟩; exact ha s trivial⟩⟩ (h.trans ?_)
  exact exists_congr fun i => by cases t i <;> simp [reset]

theorem decider_reads_beginning (t : Fin 3 → Temp) (hE : ¬ Edged t) (L : Case → Prop)
    (hd : ∃ a, Field.Determined (restrict (restrict ΓH (fun c => c.1 = t)) L) (fun c => stateAt c.1 c.2 2) a) :
    ¬ (L (t, Heat.on) ↔ L (t, Heat.off)) := by
  rintro hiff
  obtain ⟨a, ⟨⟨t', h⟩, ⟨⟨_, hc⟩, hL⟩⟩, hall⟩ := hd
  have hc' : t' = t := hc
  subst hc'
  have hon : L (t', Heat.on) := by cases h <;> simp_all
  have h₁ := hall (t', Heat.on) ⟨⟨trivial, rfl⟩, hon⟩
  have h₂ := hall (t', Heat.off) ⟨⟨trivial, rfl⟩, hiff.1 hon⟩
  simp only [allMid_is_beginning t' _ 2 hE] at h₁ h₂
  exact absurd (h₁.trans h₂.symm) (by decide)


end History

end Cascade.State.Observation

#print axioms Cascade.State.Observation.resolves_iff_complete_distinguishes
#print axioms Cascade.State.Observation.rect_every_situation_every_state
#print axioms Cascade.State.Observation.stateBlind_cannot_decide
#print axioms Cascade.State.Observation.gerrymander_decides_of_two
#print axioms Cascade.State.Observation.History.determined_iff_edged
#print axioms Cascade.State.Observation.History.decider_reads_beginning
