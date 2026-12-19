import Research.B006.CriticGrounds

open Corpus.Withdrawal (LabelLoss.R rBase rPrem rR)
open Corpus.Withdrawal.LabelLoss (R Resp)


/-!
# B007 critic-1: independent review probes of B006 grounds (abdb7f2b, 250bc168)

Research Lean, not adopted. Build 1.0.1+lean4.36.0.

* `truncate_D` : `D` on a subcatalogue is the truncation of `D` on the catalogue.
* `withdraw_resolves_iff_of_minComplete`, `withdraw_resolves_iff_finite` : resolution of the
  mention-some demand survives withdrawing `Y` iff some minimal resolving ground avoids `Y`
  (the D-level withdrawal criterion the hypothesis record states; B006 proved only the per-answer one).
* `withdraw_resolves_fails_infinite` : that criterion fails on an infinite catalogue (Uinf model,
  `Y = ∅`): resolution kept, no minimal resolving ground exists.
* `minDset_eq_needs_minComplete` : `up_eq_of_minDset_eq` needs per-answer MinComplete (critic-2's
  argued point, now proved; one side MinComplete is not enough).
* `flat_not_relabelling` : `Rflat` is not `LabelLoss.R` up to any injective relabelling of answers.
-/

namespace B007.CriticGroundsReview

open Organization.Incidence Cascade.Support B005.MeetFutures B006.Grounds B006.CriticGrounds
open Corpus.Withdrawal (Grounds MinComplete minComplete_of_finite infSets not_isGround_infSets grounds_infSets)

section Withdraw
variable {M A P' : Type} {R : M → A → Prop} {base : Set M} {prem : P' → M → Prop}

theorem truncate_D {C C' : Set P'} (hC : C' ⊆ C) (S : Set P') :
    S ∈ D R base prem C' ↔ S ⊆ C' ∧ S ∈ D R base prem C := by
  rw [mem_D_iff_nonempty, mem_D_iff_nonempty]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h1.trans hC, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩

/-- Resolution survives withdrawal of `Y` iff some minimal resolving ground (within `C`) avoids
`Y`, under `MinComplete D C`. -/
theorem withdraw_resolves_iff_of_minComplete {C : Set P'} (Y : Set P')
    (hc : MinComplete (D R base prem C) C) :
    C \ Y ∈ D R base prem (C \ Y) ↔ ∃ S ∈ Grounds (D R base prem C) C, Disjoint S Y := by
  rw [truncate_D Set.sdiff_subset]
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨S, hS, hmin⟩ := hc (C \ Y) Set.sdiff_subset h
    exact ⟨S, ⟨hS.trans Set.sdiff_subset, hmin⟩,
      Set.disjoint_left.2 fun x hx hy => (hS hx).2 hy⟩
  · rintro ⟨S, ⟨hSC, hSD, -⟩, hdis⟩
    refine ⟨subset_rfl, D_upward (fun x hx => ⟨hSC hx, Set.disjoint_left.1 hdis hx⟩)
      Set.sdiff_subset hSD⟩

theorem withdraw_resolves_iff_finite {C : Set P'} (hC : C.Finite) (Y : Set P') :
    C \ Y ∈ D R base prem (C \ Y) ↔ ∃ S ∈ Grounds (D R base prem C) C, Disjoint S Y :=
  withdraw_resolves_iff_of_minComplete Y (minComplete_of_finite _ hC)

end Withdraw

/-- On the infinite catalogue `ℕ` (Uinf model) the criterion fails: withdrawing nothing keeps
resolution, but there is no minimal resolving ground at all. -/
theorem withdraw_resolves_fails_infinite :
    (Set.univ \ ∅ : Set ℕ) ∈ D rR (rBase Uinf) rPrem (Set.univ \ ∅) ∧
      ¬ ∃ S ∈ Grounds (D rR (rBase Uinf) rPrem Set.univ) Set.univ, Disjoint S (∅ : Set ℕ) := by
  obtain ⟨-, hmin, -, hU, -, -⟩ := recovery_fails_infinite
  refine ⟨by simpa using hU, ?_⟩
  rintro ⟨S, hS, -⟩
  rw [hmin] at hS; exact hS

/-! ### `up_eq_of_minDset_eq` needs MinComplete -/

/-- Situations are sets of premises; a situation satisfies the premises it contains. -/
def premN : ℕ → Set ℕ → Prop := fun p x => p ∈ x
/-- One answer, acceptable at the infinite situations. -/
def Rinf : Set ℕ → Unit → Prop := fun x _ => x.Infinite
/-- One answer, acceptable nowhere. -/
def Rnil : Set ℕ → Unit → Prop := fun _ _ => False

theorem self_mem_fam (S : Set ℕ) : S ∈ fam Set.univ premN S := ⟨trivial, fun _ hp => hp⟩

theorem up_Rinf (S : Set ℕ) : () ∈ up Rinf (fam Set.univ premN S) ↔ S.Infinite := by
  constructor
  · intro h; exact h (self_mem_fam S)
  · intro h x hx
    exact h.mono (fun p hp => hx.2 p hp)

theorem Dset_Rnil (a : Unit) : Dset Rnil Set.univ premN Set.univ a = ∅ := by
  ext S
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, h⟩
  exact h (self_mem_fam S)

theorem Dset_Rinf (a : Unit) : Dset Rinf Set.univ premN Set.univ a = infSets := by
  ext S
  cases a
  exact ⟨fun h => (up_Rinf S).1 h.2, fun h => ⟨Set.subset_univ _, (up_Rinf S).2 h⟩⟩

/-- **MinComplete cannot be dropped in `up_eq_of_minDset_eq`.** Same base, same premises, same
catalogue: equal labelled minimal families (both empty), `Rnil` per-answer MinComplete, yet
`up` differs at `S = univ`. -/
theorem minDset_eq_needs_minComplete :
    (∀ a, Grounds (Dset Rinf Set.univ premN Set.univ a) Set.univ =
        Grounds (Dset Rnil Set.univ premN Set.univ a) Set.univ) ∧
      (∀ a, MinComplete (Dset Rnil Set.univ premN Set.univ a) Set.univ) ∧
      ¬ (∀ a, MinComplete (Dset Rinf Set.univ premN Set.univ a) Set.univ) ∧
      up Rinf (fam Set.univ premN Set.univ) ≠ up Rnil (fam Set.univ premN Set.univ) := by
  refine ⟨fun a => ?_, fun a T _ hT => ?_, fun hc => ?_, fun h => ?_⟩
  · rw [Dset_Rinf, Dset_Rnil, grounds_infSets]
    ext S; exact ⟨fun h => h.elim, fun h => h.2.1⟩
  · rw [Dset_Rnil] at hT; exact hT.elim
  · obtain ⟨N, -, hN⟩ := hc () Set.univ subset_rfl (by rw [Dset_Rinf]; exact Set.infinite_univ)
    rw [Dset_Rinf] at hN
    exact not_isGround_infSets N hN
  · have h1 : () ∈ up Rinf (fam Set.univ premN Set.univ) := (up_Rinf _).2 Set.infinite_univ
    rw [h] at h1
    exact h1 (self_mem_fam _)

/-! ### `flat_keeps_both` is not a relabelling -/

open LabelLoss in
theorem flat_not_relabelling :
    ¬ ∃ σ : Resp → Resp, Function.Injective σ ∧ ∀ m x, Rflat m x → LabelLoss.R m (σ x) := by
  rintro ⟨σ, hσ, h⟩
  have ha := h (true, false) .a rfl
  have hb := h (true, false) .b rfl
  have hne : σ .a ≠ σ .b := fun e => by cases hσ e
  generalize σ .a = x at ha hne
  generalize σ .b = y at hb hne
  cases x <;> cases y <;> simp_all [LabelLoss.R]

end B007.CriticGroundsReview
