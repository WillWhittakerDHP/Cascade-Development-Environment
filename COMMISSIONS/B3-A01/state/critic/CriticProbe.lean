import Cascade.Observation
import Cascade.Supply
import Cascade.Assembly
import Mathlib.Tactic.FinCases

set_option autoImplicit false
namespace Critic
open Cascade Cascade.Answer Cascade.Family Cascade.Observation
variable {M S O : Type}

-- copied verbatim from the file under review
def Distinguishes (Γ' : Set (M × S)) (f : M → O) (s₁ s₂ : S) : Prop :=
  ∀ p ∈ Γ', ∀ p' ∈ Γ', p.2 = s₁ → p'.2 = s₂ → f p.1 ≠ f p'.1
def DistinguishesR (Γ : Set M) (σ : M → S) (f : M → O) (s₁ s₂ : S) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, σ m = s₁ → σ m' = s₂ → f m ≠ f m'

/-! (1) The bridge's right-hand side is a one-line unfolding: no readout, no σ, no quantification over observations. -/
theorem resolves_iff_id_distinguishes (Γ' : Set (M × S)) :
    Resolves Γ' Prod.fst Prod.snd ↔ ∀ s₁ s₂, s₁ ≠ s₂ → Distinguishes Γ' id s₁ s₂ := by
  constructor
  · intro h s₁ s₂ hne p hp p' hp' h1 h2 he
    exact hne (h1 ▸ h2 ▸ h p hp p' hp' he)
  · intro h p hp p' hp' he
    by_contra hne
    exact h _ _ hne p hp p' hp' rfl rfl he

/-! (2) Every expansion is a readout of the expanded situation (σ = Prod.snd, family Γ' itself),
for every observation of the old situation.  The account difference is a choice of what counts as `M`. -/
theorem expansion_is_readout (Γ' : Set (M × S)) (f : M → O) (s₁ s₂ : S) :
    Distinguishes Γ' f s₁ s₂ ↔ DistinguishesR Γ' Prod.snd (f ∘ Prod.fst) s₁ s₂ := Iff.rfl

/-! (3) Thermostat at a finer Books I–II grain: the relay contact is an attribute of a part. -/
inductive Temp | low | mid | high deriving DecidableEq
inductive Heat | on | off deriving DecidableEq
open Temp Heat
def admits : Temp → Heat → Bool
  | low, on => true | low, off => false | mid, _ => true | high, on => false | high, off => true
def Γ' : Set (Temp × Heat) := {p | admits p.1 p.2 = true}
/-- With the relay's attribute counted in the Books I–II situation (M := Temp × Relay), the state is a readout and
complete observation resolves it: the accounts agree on the very same family. -/
theorem fine_grain_resolves : Resolves Γ' id Prod.snd := fun p _ p' _ h => by rw [show p = p' from h]

/-- State-blind premises (laws that do not read the state coordinate) never decide the state at `mid`:
an extensional non-circularity criterion that the gerrymander does not defeat. -/
theorem stateBlind_never_decides_mid (L : Temp → Prop) :
    ¬ ∃ a, Field.Determined (restrict Γ' (fun p => p.1 = mid ∧ L p.1)) Prod.snd a := by
  rintro ⟨a, ⟨⟨x, h⟩, ⟨_, rfl, hL⟩⟩, hall⟩
  have h1 := hall (mid, on) ⟨rfl, rfl, hL⟩
  have h2 := hall (mid, off) ⟨rfl, rfl, hL⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-! (4) `gerrymander`'s conclusion is `p.2 ≠ s₂`, not "decides s₁": with a third state it leaves s₁ open. -/
inductive Three | a | b | c deriving DecidableEq
def Γ3 : Set (Bool × Three) := Set.univ
theorem gerrymander_not_deciding :
    let L : Bool × Three → Prop := fun p => ¬ (id p.1 = true ∧ p.2 = Three.b)
    ¬ ∀ p ∈ restrict Γ3 L, id p.1 = true → p.2 = Three.a := by
  intro L h
  exact absurd (h (true, Three.c) ⟨trivial, by simp [L]⟩ rfl) (by decide)

/-! (5) History: the theorem the docstring wants.  On an all-band record any premise on cases that decides
the stage-2 state must separate the two beginnings (it reads the beginning). -/
def step (s : Heat) : Temp → Heat | low => on | mid => s | high => off
def stateAt (t : Fin 3 → Temp) (h₀ : Heat) : Fin 3 → Heat
  | 0 => step h₀ (t 0) | 1 => step (step h₀ (t 0)) (t 1) | 2 => step (step (step h₀ (t 0)) (t 1)) (t 2)
def allMid : Fin 3 → Temp := fun _ => mid
theorem decider_reads_beginning (L : (Fin 3 → Temp) × Heat → Prop)
    (hd : ∃ a, Field.Determined (restrict (restrict Set.univ (fun c => c.1 = allMid)) L)
      (fun c => stateAt c.1 c.2 2) a) :
    ¬ (L (allMid, on) ↔ L (allMid, off)) := by
  rintro hiff
  obtain ⟨a, ⟨⟨c, ⟨⟨_, hc⟩, hL⟩⟩, hall⟩⟩ := hd
  obtain ⟨t, h⟩ := c
  simp only at hc; subst hc
  have hon : L (allMid, on) := by cases h <;> simp_all
  have h1 := hall (allMid, on) ⟨⟨trivial, rfl⟩, hon⟩
  have h2 := hall (allMid, off) ⟨⟨trivial, rfl⟩, hiff.1 hon⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- The file's `allMid_decider_fixes_every_stage` is satisfied by the stage-2 decider itself: deciding the stage-2
state *is* fixing the heater at an occasion (stage 2).  Its gloss adds nothing unless the occasion is another one. -/
example (t : Fin 3 → Temp) (h h' : Heat) (h2 : stateAt t h 2 = stateAt t h' 2) :
    ∃ i : Fin 3, stateAt t h i = stateAt t h' i := ⟨2, h2⟩

end Critic
