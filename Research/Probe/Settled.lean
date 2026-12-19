import Cascade.Observation

/-! A file as an investigator might begin one: a notion written afresh that the foundation already has,
a statement about it, and something new. -/

namespace Probe.Settled

variable {M O A : Type}

/-- Situations the reading does not tell apart get the same answer. -/
def Settles (Γ : Set M) (reading : M → O) (ask : M → A) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, reading m = reading m' → ask m = ask m'

/-- New here: the reading settles two questions at once. -/
def SettlesBoth (Γ : Set M) (reading : M → O) (ask ask' : M → A) : Prop :=
  Settles Γ reading ask ∧ Settles Γ reading ask'

theorem settles_of_both (Γ : Set M) (reading : M → O) (ask ask' : M → A)
    (h : SettlesBoth Γ reading ask ask') : Settles Γ reading ask := h.1

end Probe.Settled
