import Mathlib

/-!
# Minimal failures of a disjunction-over-hypotheses fit

Rounds `ι`, hypotheses `P`, parameter space `X`, constraints
`C : P → ι → Set X`. A sub-record `S : Finset ι` *fits* when some hypothesis `p`
has a parameter `x` lying in `C p i` for every round `i ∈ S`. A *minimal failure*
is a sub-record that does not fit while every one-round deletion does.

For finitely many hypotheses, a minimal failure has at most as many rounds as the sum, over the
hypotheses, of the numbers of rounds critical for each hypothesis (`card_le_sum_crit`); a Helly-type
witness size `h p` for hypothesis `p` bounds its critical rounds by `h p` (`crit_card_le_of_helly`).  If a bound `κ p`
holds only for failures of at least `N` rounds and outside `e` of them, a minimal failure has at most
`max (N - 1) (∑ p, κ p + e)` rounds (`card_le_max`).
-/

namespace Cascade.MinimalFailure

open Finset

variable {ι P X : Type*}

/-- Hypothesis `p` fits the sub-record `S`: one parameter satisfies every round of `S`. -/
def PFits (C : P → ι → Set X) (p : P) (S : Finset ι) : Prop :=
  ∃ x, ∀ i ∈ S, x ∈ C p i

/-- The sub-record `S` fits: some hypothesis fits it. -/
def Fits (C : P → ι → Set X) (S : Finset ι) : Prop :=
  ∃ p, PFits C p S

/-- `S` is a minimal failure: it does not fit, and deleting any one round makes it fit. -/
def MinFail [DecidableEq ι] (C : P → ι → Set X) (S : Finset ι) : Prop :=
  ¬ Fits C S ∧ ∀ r ∈ S, Fits C (S.erase r)

open Classical in
/-- Rounds of `S` critical for `p`: `p` fails on `S` but fits on `S.erase r`. -/
noncomputable def crit [DecidableEq ι] (C : P → ι → Set X) (p : P) (S : Finset ι) :
    Finset ι :=
  S.filter (fun r => ¬ PFits C p S ∧ PFits C p (S.erase r))

/-- `p` has Helly-type witness size `h`: every failing sub-record has a failing
sub-record of at most `h` rounds. -/
def HellyWitness (C : P → ι → Set X) (p : P) (h : ℕ) : Prop :=
  ∀ S : Finset ι, ¬ PFits C p S → ∃ T ⊆ S, T.card ≤ h ∧ ¬ PFits C p T

variable {C : P → ι → Set X}

theorem PFits.mono {p : P} {S T : Finset ι} (hTS : T ⊆ S) (h : PFits C p S) :
    PFits C p T := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun i hi => hx i (hTS hi)⟩

variable [DecidableEq ι]

theorem mem_crit {p : P} {S : Finset ι} {r : ι} :
    r ∈ crit C p S ↔ r ∈ S ∧ ¬ PFits C p S ∧ PFits C p (S.erase r) := by
  unfold crit
  simp [Finset.mem_filter]

theorem crit_eq_empty_of_fits {p : P} {S : Finset ι} (h : PFits C p S) :
    crit C p S = ∅ := by
  ext r
  simp only [mem_crit, Finset.notMem_empty, iff_false, not_and]
  intro _ hn
  exact absurd h hn

theorem subset_biUnion_crit [Fintype P] {S : Finset ι} (h : MinFail C S) :
    S ⊆ Finset.univ.biUnion (fun p => crit C p S) := by
  intro r hr
  obtain ⟨p, hp⟩ := h.2 r hr
  rw [Finset.mem_biUnion]
  exact ⟨p, Finset.mem_univ _, mem_crit.2 ⟨hr, fun hS => h.1 ⟨p, hS⟩, hp⟩⟩

theorem card_le_sum_crit [Fintype P] {S : Finset ι} (h : MinFail C S) :
    S.card ≤ ∑ p, (crit C p S).card :=
  (Finset.card_le_card (subset_biUnion_crit h)).trans Finset.card_biUnion_le

theorem card_le_sum_of_crit_le [Fintype P] (κ : P → ℕ)
    (hκ : ∀ p (S : Finset ι), ¬ PFits C p S → (crit C p S).card ≤ κ p)
    {S : Finset ι} (h : MinFail C S) : S.card ≤ ∑ p, κ p :=
  (card_le_sum_crit h).trans
    (Finset.sum_le_sum fun p _ => hκ p S (fun hS => h.1 ⟨p, hS⟩))

theorem card_le_max [Fintype P] (N e : ℕ) (κ : P → ℕ) {S : Finset ι} (h : MinFail C S)
    (big : N ≤ S.card → ∃ Z : Finset ι, Z.card ≤ e ∧ ∀ p, (crit C p S \ Z).card ≤ κ p) :
    S.card ≤ max (N - 1) (∑ p, κ p + e) := by
  by_cases hS : N ≤ S.card
  · obtain ⟨Z, hZ, hc⟩ := big hS
    refine le_max_of_le_right ?_
    have sub : S \ Z ⊆ univ.biUnion fun p => crit C p S \ Z := fun r hr => by
      obtain ⟨hr, hz⟩ := mem_sdiff.1 hr
      obtain ⟨p, hp, hc⟩ := mem_biUnion.1 (subset_biUnion_crit h hr)
      exact mem_biUnion.2 ⟨p, hp, mem_sdiff.2 ⟨hc, hz⟩⟩
    have := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun p _ => hc p))
    have := le_card_sdiff Z S
    omega
  · exact le_max_of_le_left (by omega)

theorem crit_subset_of_fail {p : P} {S T : Finset ι} (hTS : T ⊆ S)
    (hT : ¬ PFits C p T) : crit C p S ⊆ T := by
  intro r hr
  rw [mem_crit] at hr
  by_contra hrT
  refine hT (hr.2.2.mono fun i hi => Finset.mem_erase.2 ⟨?_, hTS hi⟩)
  rintro rfl
  exact hrT hi

theorem crit_card_le_of_helly {p : P} {h : ℕ} (hH : HellyWitness C p h)
    (S : Finset ι) : (crit C p S).card ≤ h := by
  by_cases hS : PFits C p S
  · simp [crit_eq_empty_of_fits hS]
  · obtain ⟨T, hTS, hTc, hT⟩ := hH S hS
    exact (Finset.card_le_card (crit_subset_of_fail hTS hT)).trans hTc

theorem card_le_sum_helly [Fintype P] (hw : P → ℕ) (hH : ∀ p, HellyWitness C p (hw p))
    {S : Finset ι} (h : MinFail C S) : S.card ≤ ∑ p, hw p :=
  card_le_sum_of_crit_le hw (fun p S _ => crit_card_le_of_helly (hH p) S) h

theorem card_le_card_mul_helly [Fintype P] (hw : ℕ) (hH : ∀ p, HellyWitness C p hw)
    {S : Finset ι} (h : MinFail C S) : S.card ≤ Fintype.card P * hw := by
  have := card_le_sum_helly (fun _ => hw) hH h
  simpa [Finset.sum_const, smul_eq_mul] using this

end Cascade.MinimalFailure
