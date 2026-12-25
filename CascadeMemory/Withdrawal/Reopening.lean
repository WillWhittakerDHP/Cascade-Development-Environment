import Cascade.Support

/-!
# Answers after a withdrawal of premises

Over premise catalogues (`Cascade.Support.fam`: the situations of a base family that satisfy every premise of a set)
withdrawing premises only enlarges every answer field (`Cascade.Support.field_anti`).

* `no_reversal_of_withdraw`: if an answer is determined over a family and an answer is determined over a larger one, the
  two are equal.
* `stands_or_reopens`: after a withdrawal a determined question is determined with the same answer or underdetermined.
* `reopened_iff_essential`: an excluded answer `x` comes back when the premise `p` of the catalogue is withdrawn exactly
  when `p` is essential to the exclusion of `{x}` (`Cascade.Support.Essential`).
* `reopened_set_iff`: after withdrawing a set `W`, `x` is possible iff the remaining premises do not exclude it.
* `Examples.SameFamily.withdrawal_differs`: two catalogues with the same family, hence the same answers to every
  question, can differ after withdrawing the same named premise (see also `Cascade.Supply.no_withdraw_on_families`).
-/

namespace Cascade.Withdrawal.Reopening
open Cascade.Answer Cascade.Support

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}

theorem no_reversal_of_withdraw {Γ Rest : Set M} {a b : A} (h : Field.Determined Γ q a) (hsub : Γ ⊆ Rest)
    (hb : Field.Determined Rest q b) : b = a := by
  obtain ⟨m, hm⟩ := h.1
  exact (hb.2 m (hsub hm)).symm.trans (h.2 m hm)

theorem stands_or_reopens {C W : Set P} {a : A} (h : Field.Determined (fam base prem C) q a) :
    Field.Determined (fam base prem (C \ W)) q a ∨ Field.Underdetermined (fam base prem (C \ W)) q := by
  classical
  obtain ⟨m, hm⟩ := h.1
  have hm' : m ∈ fam base prem (C \ W) := fam_anti Set.sdiff_subset hm
  by_cases hall : ∀ m' ∈ fam base prem (C \ W), q m' = a
  · exact Or.inl ⟨⟨m, hm'⟩, hall⟩
  · right
    have : ∃ m', m' ∈ fam base prem (C \ W) ∧ q m' ≠ a := by
      by_contra hne
      exact hall fun m' hm'' => by_contra fun hq => hne ⟨m', hm'', hq⟩
    obtain ⟨m', hm'', hq⟩ := this
    exact ⟨m', hm'', m, hm', fun he => hq (he.trans (h.2 m hm))⟩

theorem reopened_iff_essential {C : Set P} {p : P} {x : A} (hp : p ∈ C) (hC : Excludes base prem q {x} C) :
    x ∈ Field (fam base prem (C \ {p})) q ↔ Essential base prem q {x} C p := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨hp, hC, fun hex => hex m hm rfl⟩
  · rintro ⟨-, -, hne⟩
    by_contra hx
    exact hne fun m hm hq => hx ⟨m, hm, hq⟩

theorem reopened_set_iff {C W : Set P} {x : A} :
    x ∈ Field (fam base prem (C \ W)) q ↔ ¬ Excludes base prem q {x} (C \ W) := by
  constructor
  · rintro ⟨m, hm, rfl⟩ hex
    exact hex m hm rfl
  · intro hne
    by_contra hx
    exact hne fun m hm hq => hx ⟨m, hm, hq⟩

/-! ## Equal answers before, different answers after -/

namespace Examples.SameFamily

/-- In `prem₁` the premises `0` and `1` both exclude situation `2`; in `prem₂` premise `0` does and premise `1` excludes
nothing. -/
def prem₁ : Fin 2 → Fin 3 → Prop := fun _ m => m ≠ 2
def prem₂ : Fin 2 → Fin 3 → Prop := fun p m => p = 0 → m ≠ 2

theorem same_family : fam Set.univ prem₁ Set.univ = fam Set.univ prem₂ Set.univ := by
  ext m
  constructor
  · exact fun h => ⟨trivial, fun p _ _ => h.2 p trivial⟩
  · exact fun h => ⟨trivial, fun _ _ => h.2 0 trivial rfl⟩

theorem withdrawal_differs :
    (2 : Fin 3) ∉ fam Set.univ prem₁ (Set.univ \ {0}) ∧ (2 : Fin 3) ∈ fam Set.univ prem₂ (Set.univ \ {0}) := by
  constructor
  · intro h
    exact h.2 1 ⟨trivial, by decide⟩ rfl
  · exact ⟨trivial, fun p hp h0 => absurd h0 hp.2⟩

end Examples.SameFamily

end Cascade.Withdrawal.Reopening
