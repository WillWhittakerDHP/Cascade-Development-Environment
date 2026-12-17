import Cascade.Support

/-!
# Gen9Coverage.Withdrawal — what withdrawing a ground can and cannot do

Recovered from the consumer-capability baseline (CCR Module VI, §3.7 "When a ground becomes invalid"; handoff
items D3–D5), a requirement the baseline traces to the Owner's finding that when a ground fails "the rival
branches the ground had closed reopen": each conclusion that rested on the ground *"may still stand on other
grounds, become unsupported, or reverse.  Which one applies must be determined, not assumed."*

Over Version N's catalogues (`Cascade.Support.fam`: the situations of a base family that satisfy every premise
of a set) the three outcomes are not on a par:

* `withdraw_field_sup` — withdrawing premises only enlarges every answer field.
* `no_reversal_of_withdraw` — **a determined answer cannot be reversed by withdrawal alone**: after any
  withdrawal the old answer is still possible.  A reversal needs a second act (a further ground accepted), or
  the old family was empty.
* `stands_or_reopens` — after withdrawal a previously determined question is either still determined with the
  same answer or underdetermined; nothing else.
* `reopened_iff_essential` — a single excluded answer `x` comes back when premise `p` is withdrawn exactly when
  `p` is essential to the exclusion of `{x}` (N's `Cascade.Support.Essential`).
* `reopened_set_iff` — for a set `W` of withdrawn premises: `x` comes back iff the remaining premises no longer
  exclude it.
* `SameFamily.withdrawal_differs` — two catalogues with the same family, hence the same answers to every
  question, that differ after withdrawing the same named premise: which outcome applies is not a function of
  the answers held before (N: `Cascade.Supply.no_withdraw_on_families`).

Reach across earlier communications and across consumers (CCR D5, J2) is outside N and outside this module.
-/

namespace Gen9Coverage.Withdrawal
open Cascade.Answer Cascade.Support

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}

/-- Withdrawing premises enlarges every field. -/
theorem withdraw_field_sup (C W : Set P) :
    Field (fam base prem C) q ⊆ Field (fam base prem (C \ W)) q := field_anti Set.sdiff_subset

/-- **No reversal by withdrawal alone.** -/
theorem no_reversal_of_withdraw {Γ Rest : Set M} {a b : A} (h : Field.Determined Γ q a) (hsub : Γ ⊆ Rest)
    (hb : Field.Determined Rest q b) : b = a := by
  obtain ⟨m, hm⟩ := h.1
  exact (hb.2 m (hsub hm)).symm.trans (h.2 m hm)

/-- After a withdrawal, a determined question still stands or is reopened. -/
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

/-- **An excluded answer reopens under withdrawal of `p` iff `p` is essential to its exclusion.** -/
theorem reopened_iff_essential {C : Set P} {p : P} {x : A} (hp : p ∈ C) (hC : Excludes base prem q {x} C) :
    x ∈ Field (fam base prem (C \ {p})) q ↔ Essential base prem q {x} C p := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨hp, hC, fun hex => hex m hm rfl⟩
  · rintro ⟨-, -, hne⟩
    by_contra hx
    exact hne fun m hm hq => hx ⟨m, hm, hq⟩

/-- For a set of withdrawn premises: the answer reopens iff the rest no longer exclude it. -/
theorem reopened_set_iff {C W : Set P} {x : A} :
    x ∈ Field (fam base prem (C \ W)) q ↔ ¬ Excludes base prem q {x} (C \ W) := by
  constructor
  · rintro ⟨m, hm, rfl⟩ hex
    exact hex m hm rfl
  · intro hne
    by_contra hx
    exact hne fun m hm hq => hx ⟨m, hm, hq⟩

/-! ## Equal answers before, different answers after -/

namespace SameFamily

/-- Three situations.  Catalogue one: premises `0` and `1` both say "not situation 2".  Catalogue two: premise
`0` says "not situation 2", premise `1` says nothing. -/
def prem₁ : Fin 2 → Fin 3 → Prop := fun _ m => m ≠ 2
def prem₂ : Fin 2 → Fin 3 → Prop := fun p m => p = 0 → m ≠ 2

theorem same_family : fam Set.univ prem₁ Set.univ = fam Set.univ prem₂ Set.univ := by
  ext m
  constructor
  · exact fun h => ⟨trivial, fun p _ _ => h.2 p trivial⟩
  · exact fun h => ⟨trivial, fun _ _ => h.2 0 trivial rfl⟩

/-- **Withdrawing the same named premise gives different families**: in the first catalogue the other premise
still excludes situation 2; in the second nothing does. -/
theorem withdrawal_differs :
    (2 : Fin 3) ∉ fam Set.univ prem₁ (Set.univ \ {0}) ∧ (2 : Fin 3) ∈ fam Set.univ prem₂ (Set.univ \ {0}) := by
  constructor
  · intro h
    exact h.2 1 ⟨trivial, by decide⟩ rfl
  · exact ⟨trivial, fun p hp h0 => absurd h0 hp.2⟩

end SameFamily

end Gen9Coverage.Withdrawal
