import Organization.Rival
import Mathlib.Tactic

/-!
# What the translation of the sixteen premise selections keeps

The four premises of the integrated landing give sixteen families `ΓT T`.  Each premise can fail while the other three
hold (`missing_witness`), and the families themselves determine which premises are selected (`family_order`).  Their
translations do not: no readout of the translated presentation says whether the family entails its observed output
(`no_observation_readout`).  Every translated presentation passes the structural check `Form.Pres.struct`
(`τ_struct`).
-/
namespace Cascade.Organization.Rival.PremiseFamilies
open _root_.Organization.Rival Organization.Integrated

def requirement (k : Fin 4) (s : Sit) : Prop :=
  if k = 0 then OutEv s else if k = 1 then Persp s else if k = 2 then Interior s else CrossLaw s

def without (k : Fin 4) : Prem :=
  ⟨decide (k ≠ 0), decide (k ≠ 1), decide (k ≠ 2), decide (k ≠ 3)⟩

theorem membership (T : Prem) (s : Sit) :
    s ∈ ΓT T ↔ Lic s ∧ CompatS s ∧ ∀ k, flag T k = true → requirement k s := by
  constructor
  · rintro ⟨hl,hc,ho,hp,hi,hx⟩
    refine ⟨hl,hc,?_⟩
    intro k; fin_cases k <;> simp [flag, requirement] <;> assumption
  · rintro ⟨hl,hc,h⟩
    exact ⟨hl,hc, by simpa [flag,requirement] using h 0,
      by simpa [flag,requirement] using h 1, by simpa [flag,requirement] using h 2,
      by simpa [flag,requirement] using h 3⟩

theorem missing_witness (k : Fin 4) :
    ∃ s ∈ ΓT (without k), ¬ requirement k s := by
  have miss : without k ≠ full := by revert k; decide
  obtain ⟨s,hs,hn⟩ := (gamma_open_iff _).2 miss
  refine ⟨s,hs,?_⟩
  intro h
  have hm := (membership _ _).1 hs
  have hf : s ∈ ΓT full := (membership _ _).2 ⟨hm.1,hm.2.1,by
    intro j _
    by_cases ej : j = k
    · simpa [ej] using h
    · apply hm.2.2
      have active : ∀ j k : Fin 4, j ≠ k → flag (without k) j = true := by decide
      exact active j k ej⟩
  exact ((gamma_open_iff full).1 ⟨s,hf,hn⟩) rfl

theorem premise_readout (T : Prem) (k : Fin 4) :
    (∀ s ∈ ΓT T, requirement k s) ↔ flag T k = true := by
  constructor
  · intro all
    by_contra hn
    obtain ⟨s,hs,hno⟩ := missing_witness k
    have hm := (membership _ _).1 hs
    apply hno (all s ((membership _ _).2 ⟨hm.1,hm.2.1,?_⟩))
    intro j hj
    apply hm.2.2
    have delete : ∀ j k : Fin 4, j ≠ k → flag (without k) j = true := by decide
    exact delete j k (by rintro rfl; exact hn hj)
  · intro hk s hs
    exact ((membership _ _).1 hs).2.2 k hk

theorem family_order (T U : Prem) :
    ΓT T ⊆ ΓT U ↔ ∀ k, flag U k = true → flag T k = true := by
  constructor
  · intro h k hu
    exact (premise_readout T k).1 (fun s hs => (premise_readout U k).2 hu s (h hs))
  · intro h s hs
    obtain ⟨hl,hc,hp⟩ := (membership _ _).1 hs
    exact (membership _ _).2 ⟨hl,hc,fun k hu => hp k (h k hu)⟩

theorem τ_struct (T : Prem) : (τ T).struct = true := by
  have h : ∀ b c, (PBv b c).struct = true := by decide
  exact h _ _

def bare : Prem := ⟨false,false,false,false⟩
def observationOnly : Prem := ⟨true,false,false,false⟩

theorem no_observation_readout :
    ¬ ∃ read : Form.Pres → Prop, ∀ T, read (τ T) ↔ ∀ s ∈ ΓT T, OutEv s := by
  rintro ⟨read,h⟩
  have yes := (h observationOnly).2 ((premise_readout observationOnly 0).2 rfl)
  have eq : τ bare = τ observationOnly := rfl
  rw [← eq] at yes
  have no := (premise_readout bare 0).1 ((h bare).1 yes)
  exact Bool.noConfusion no

end Cascade.Organization.Rival.PremiseFamilies
