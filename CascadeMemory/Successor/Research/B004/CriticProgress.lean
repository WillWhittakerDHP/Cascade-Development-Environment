import Research.B004.Progress

open Choice.Beyond (KWitnessed)


/-!
# B004 critic-2: checks on Progress (claims 1-4)

Research Lean (not adopted), commission B004, participant critic-2.
-/

namespace B004.CriticProgress

open Inquiry.Resolution Organization.Incidence B004.OverlapResolution B003.Refinement
  B004.ResidualCorrespondence B004.Progress

/-! ## Claim 1: `Nonempty A ∨ Nonempty O` is sufficient but not exact: with `A = O = B = Empty`
the correspondence still holds (both sides false), because the `∅`-obstruction then lies in no
`s`-cell. -/

theorem breaksSomeIn_partIssue_iff_allEmpty (Γ : Set Empty) (s : Empty → Empty)
    (o : Empty → Empty) :
    BreaksSomeIn (partIssue (fun e : Empty => e)) Γ s o ↔
      ∃ x y, Confused Γ s (fun e : Empty => e) x y ∧ o x ≠ o y := by
  constructor
  · rintro ⟨S, -, -, ⟨b, -⟩, -⟩; exact b.elim
  · rintro ⟨x, -⟩; exact x.elim

/-! ## Claim 2: `kWitnessed_iff` needs `Finite W` (finite subsets of ℕ: no obstruction, yet not
k-witnessed for any k). -/

theorem kWitnessed_iff_needs_finite (k : ℕ) :
    (∀ S, IsObstruction {s : Set ℕ | s.Finite} S → S.ncard ≤ k) ∧
      ¬ KWitnessed k {s : Set ℕ | s.Finite} := by
  refine ⟨fun S hS => (finiteSets_no_obstruction.2.2 ⟨S, hS⟩).elim, fun h => ?_⟩
  exact Set.infinite_univ (h Set.univ fun T _ hT => Set.finite_of_encard_le_coe hT)

/-- On a fixed finite type every issue is `card`-witnessed: strictness needs growing `W`. -/
theorem kWitnessed_card {W : Type} [Fintype W] (I : Issue W) : KWitnessed (Fintype.card W) I := by
  rw [kWitnessed_iff]
  intro S _
  calc S.ncard ≤ (Set.univ : Set W).ncard := Set.ncard_le_ncard (Set.subset_univ S)
    _ = Fintype.card W := by simp [Set.ncard_univ]

/-! ## Claim 3: witnesses are genuine issues. -/

example : IsIssue (mentionSome Idg) ∧ IsIssue (mentionSome Tri) ∧ IsIssue (mentionSome Rftt) ∧
    IsIssue (mentionSome Rftf) ∧ IsIssue (mentionSome Rtriv) := by
  refine ⟨(isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩, isIssue_Tri,
    (isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩, (isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩,
    (isIssue_mentionSome_iff _).2 ⟨⟨0⟩, by decide⟩⟩

/-- (a) ⇒ (b) needs no `Γ' ⊆ Γ`: acquisition makes `up` go from `∅` to nonempty. -/
theorem acq_upGrows_any {M A : Type} {R : M → A → Prop} {Γ Γ' : Set M}
    (ha : Acq R Γ Γ') : UpGrows R Γ Γ' := by
  obtain ⟨a, ha'⟩ := ha.2
  have hup : up R Γ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun b hb =>
    ha.1 ⟨b, fun m hm => hb hm⟩
  rw [UpGrows, hup]
  exact Set.empty_ssubset.2 ⟨a, fun m hm => ha' m hm⟩

end B004.CriticProgress
