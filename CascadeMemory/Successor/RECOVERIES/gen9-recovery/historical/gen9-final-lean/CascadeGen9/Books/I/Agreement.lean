import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Attribution
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Summaries

/-!
# Book I · Question-relative sufficiency of candidate-set agreement (1March05 working candidate)

STATUS: 1March05 working stabilization, proposed, not seated. Additive chapter. Imports
`CascadeGen9.Books.I.Attribution` and `CascadeGen9.Books.I.Summaries`; neither is modified by it.

## Question (I08 agreement, I09 joint attribution, I17 adequacy)

Two opened attribution questions can agree on the candidate set of an occurrence,
`Cands F o = Cands G o`. For which queries does that agreement settle the answer, and for which does
it not?

## Account

The certification criterion is the existing `Summaries.Adequate`: on an admitted class `𝒜` of
families, equal summaries give equal answers. Here the summary is the candidate set
`fun F => Cands F o` (or the pair of two marginals, or the joint candidate pairs). No new summary or
certification criterion is defined; one admitted class is named (`CoveredInhabited₂`) and the others
are written out in place.

* **What adequacy is** (`Summaries.adequate_iff_factors`, added in `Summaries`). A summary is
  certified for a query on `𝒜` exactly when the query is, on `𝒜`, a function of the summary. The
  forward direction chooses a decision function on the realized summaries. This is the general
  boundary statement; it makes plain that certification is always relative to a query and a
  declared admitted class.
* **Extensional properties: sufficient everywhere, by definition**
  (`cands_adequate_of_extensional`, `cands_adequate_possible`). Any query that is a property of
  the candidate set itself, including membership `Possible F o b`, is certified on every class.
  This is definitional (it is `adequate_of_factors`), and it is stated so that it is not mistaken
  for a discovery.
* **Attribution: sufficient only at a declared scope.** Under coverage, attribution to `b` is exactly
  `Cands F o = {b}` (`attributedOn_iff_covered_cands_eq`; inhabitedness then follows). So on the
  class of families covering `o`, agreement of candidate sets settles whether `o` is attributed to
  `b`, for every `b` (`cands_adequate_attributedOn`); on inhabited families it settles exclusion of
  `b` (`cands_adequate_excluded`); on inhabited covered families it also settles mixed answers
  (`cands_adequate_mixed`), so all four statuses of "the subject of `o` is `b`" are settled there. On all
  families it settles neither: equal singleton sets arise with and without coverage, even among
  inhabited families (`cands_not_adequate_attributedOn`, from
  `Attribution.equal_singleton_cands_differ`), and equal
  empty sets arise from an inconsistent family and from an inhabited family with no subject
  (`cands_not_adequate_excluded`, from `Attribution.equal_empty_cands_differ`). The positive theorem
  consumes coverage (or inhabitedness) as a premise of the class; it does not supply them.
* **Joint queries: not sufficient even with coverage.** On inhabited families covering both
  occurrences, agreement of both marginals does not settle whether the two occurrences have the
  same bearer (`marginals_not_adequate_sameBearer`, from `Attribution.diagonal_crossed_full`): the
  diagonal and crossed families are both in that class. The joint candidate pairs are certified for
  the same query on the same class (`jointCands_adequate_sameBearer`). So information about which
  assignments coexist in one account suffices where more coverage does not.
* **Set size is a further coarsening.** `Attribution.equal_pair_cands_open` already shows equal
  two-element sets with no attribution; cardinality agreement is weaker than set agreement and is
  not used here.

## What this chapter does not claim

It does not say that a particular record warrants the admitted class (inhabitedness, coverage) in a
case; those are premises to be warranted where the class is used. It introduces no organization,
positions, matching, adjacency or roles.

No axiom, `sorry` or placeholder is used.
-/

namespace CascadeGen9.BookI.Agreement

open Cascade.QuestionStatus
open CascadeGen9.BookI.Attribution
open CascadeGen9.BookI.Summaries

variable {S : AttributionSetting}

/-! ## §1 Admitted classes, written out -/

/-- Inhabited families that cover both occurrences. -/
abbrev CoveredInhabited₂ (o₁ o₂ : S.Occ) : Set (Family S) :=
  {F | (∃ ω, F ω) ∧ Covered F o₁ ∧ Covered F o₂}

/-! ## §2 Extensional properties (definitional) -/

/-- **Any property of the candidate set is certified by candidate-set agreement**, on every class.
Definitional: an instance of `adequate_of_factors`. -/
theorem cands_adequate_of_extensional (𝒜 : Set (Family S)) (o : S.Occ) (g : Set S.Cand → Prop) :
    Adequate 𝒜 (fun F => Cands F o) (fun F => g (Cands F o)) :=
  adequate_of_factors 𝒜 _ _ g (fun _ => Iff.rfl)

/-- **Membership** ("`b` is a possible subject of `o`") is certified on every class. -/
theorem cands_adequate_possible (𝒜 : Set (Family S)) (o : S.Occ) (b : S.Cand) :
    Adequate 𝒜 (fun F => Cands F o) (fun F => Possible F o b) :=
  cands_adequate_of_extensional 𝒜 o (fun T => b ∈ T)

/-! ## §3 Attribution at a declared scope (positive) -/

/-- **Under coverage, attribution to `b` is exactly `Cands F o = {b}`.** No inhabitedness premise is
needed: a covered family with candidate set `{b}` has a member. (Form taken from the 1March05
reviewer's stage-1 answer P1, recorded before exposure; the Steward's first draft also assumed
inhabitedness.) -/
theorem attributedOn_iff_covered_cands_eq {F : Family S} {o : S.Occ} {b : S.Cand} :
    AttributedOn F o b ↔ Covered F o ∧ Cands F o = {b} := by
  rw [attributedOn_iff_cands]
  constructor
  · rintro ⟨⟨ω, hω⟩, hcov, hsub⟩
    refine ⟨hcov, Set.Subset.antisymm hsub ?_⟩
    rintro c rfl
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hcov ω hω)
    have : d = c := hsub ⟨ω, hω, hd⟩
    exact this ▸ ⟨ω, hω, hd⟩
  · rintro ⟨hcov, h⟩
    have hb : b ∈ Cands F o := h ▸ rfl
    obtain ⟨ω, hω, -⟩ := hb
    exact ⟨⟨ω, hω⟩, hcov, h.le⟩

/-- **Candidate-set agreement settles attribution on covered families.** For every candidate `b`,
two families covering `o` with the same candidate set for `o` agree on whether `o` is attributed to
`b`. Coverage is a premise of the admitted class; this theorem does not supply it. -/
theorem cands_adequate_attributedOn (o : S.Occ) (b : S.Cand) :
    Adequate {F : Family S | Covered F o} (fun F => Cands F o) (fun F => AttributedOn F o b) := by
  intro F hF G hG he
  dsimp only at he ⊢
  rw [attributedOn_iff_covered_cands_eq, attributedOn_iff_covered_cands_eq]
  rw [he]
  exact ⟨fun h => ⟨hG, h.2⟩, fun h => ⟨hF, h.2⟩⟩

/-- On an inhabited family, exclusion of `b` as subject of `o` is exactly `b ∉ Cands F o`. -/
theorem excluded_iff_not_mem_cands {F : Family S} {o : S.Occ} {b : S.Cand} (hne : ∃ ω, F ω) :
    Excluded F (fun ω => ω.subject o = some b) ↔ b ∉ Cands F o :=
  ⟨fun ⟨_, h⟩ ⟨ω, hω, hb⟩ => h ω hω hb, fun h => ⟨hne, fun ω hω hb => h ⟨ω, hω, hb⟩⟩⟩

/-- **Candidate-set agreement settles exclusion on inhabited families** (coverage not needed for
this query). -/
theorem cands_adequate_excluded (o : S.Occ) (b : S.Cand) :
    Adequate {F : Family S | ∃ ω, F ω} (fun F => Cands F o)
      (fun F => Excluded F (fun ω => ω.subject o = some b)) := by
  intro F hF G hG he
  dsimp only at he ⊢
  rw [excluded_iff_not_mem_cands hF, excluded_iff_not_mem_cands hG]
  rw [he]

/-- On a family covering `o`, mixed answers on "the subject of `o` is `b`" is exactly
`b ∈ Cands F o` together with some other candidate in `Cands F o`. -/
theorem mixed_iff_cands_of_covered {F : Family S} {o : S.Occ} {b : S.Cand} (hcov : Covered F o) :
    MixedAnswers F (fun ω => ω.subject o = some b) ↔ b ∈ Cands F o ∧ ∃ c ∈ Cands F o, c ≠ b := by
  constructor
  · rintro ⟨⟨ω, hω, hb⟩, ⟨ω', hω', hne⟩⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hcov ω' hω')
    exact ⟨⟨ω, hω, hb⟩, c, ⟨ω', hω', hc⟩, fun h => hne (h ▸ hc)⟩
  · rintro ⟨⟨ω, hω, hb⟩, c, ⟨ω', hω', hc⟩, hcb⟩
    exact ⟨⟨ω, hω, hb⟩, ⟨ω', hω', fun h => hcb (Option.some.inj (hc.symm.trans h))⟩⟩

/-- **Candidate-set agreement settles mixed answers on covered families** (r6; 1March05 review
3j). Together with `cands_adequate_attributedOn` and `cands_adequate_excluded`, all four statuses
of "the subject of `o` is `b`" are settled by `Cands` on inhabited families covering `o`. -/
theorem cands_adequate_mixed (o : S.Occ) (b : S.Cand) :
    Adequate {F : Family S | Covered F o} (fun F => Cands F o)
      (fun F => MixedAnswers F (fun ω => ω.subject o = some b)) := by
  intro F hF G hG he
  dsimp only at he ⊢
  rw [mixed_iff_cands_of_covered hF, mixed_iff_cands_of_covered hG, he]

/-! ## §4 Boundaries (negative, from the preserved counterexamples) -/

/-- **Without coverage, candidate-set agreement does not settle attribution, even on inhabited
families** (`equal_singleton_cands_differ`). The missing premise is coverage specifically. -/
theorem cands_not_adequate_attributedOn :
    ¬ Adequate {F : Family S0 | ∃ ω, F ω} (fun F => Cands F false)
      (fun F => AttributedOn F false .ca) := by
  intro hA
  obtain ⟨he, h1, h2⟩ := equal_singleton_cands_differ
  exact h2 ((hA (fun ω => ω = pos false (fun _ => some .ca)) ⟨_, rfl⟩
    (fun ω => ω = pos false (fun _ => some .ca) ∨ ω = pos true (fun _ => none)) ⟨_, Or.inl rfl⟩
    he).mp h1)

/-- **Without inhabitedness, candidate-set agreement does not settle exclusion**
(`equal_empty_cands_differ`): the inconsistent family and an inhabited family with no subject both
have the empty candidate set; only the second excludes `ca`. -/
theorem cands_not_adequate_excluded :
    ¬ Adequate (Set.univ : Set (Family S0)) (fun F => Cands F false)
      (fun F => Excluded F (fun ω => ω.subject false = some .ca)) := by
  intro hA
  obtain ⟨he, hinc, hent⟩ := equal_empty_cands_differ
  have hex : Excluded (fun ω : Possibility S0 => ω = pos false (fun _ => none))
      (fun ω => ω.subject false = some .ca) :=
    ⟨hent.1, fun ω hω h => by dsimp only at h; rw [hent.2 ω hω] at h; cases h⟩
  exact hinc ((hA _ trivial _ trivial he).mpr hex).1

/-- `Diag` and `Cross` are inhabited and cover both occurrences. -/
theorem diag_mem : Diag ∈ CoveredInhabited₂ (S := S0) false true :=
  ⟨⟨_, Or.inl rfl⟩, by rintro ω (rfl | rfl) <;> rfl, by rintro ω (rfl | rfl) <;> rfl⟩

theorem cross_mem : Cross ∈ CoveredInhabited₂ (S := S0) false true :=
  ⟨⟨_, Or.inl rfl⟩, by rintro ω (rfl | rfl) <;> rfl, by rintro ω (rfl | rfl) <;> rfl⟩

/-- **Agreement of both marginals does not settle sameness of bearer, even on inhabited families
covering both occurrences** (`diagonal_crossed_full`). -/
theorem marginals_not_adequate_sameBearer :
    ¬ Adequate (CoveredInhabited₂ (S := S0) false true)
      (fun F => (Cands F false, Cands F true))
      (fun F => Entailed F (SameBearer false true)) := by
  intro hA
  obtain ⟨⟨d1, d2⟩, ⟨c1, c2⟩, -, hD, hC, -⟩ := diagonal_crossed_full
  have he : (Cands Diag false, Cands Diag true) = (Cands Cross false, Cands Cross true) := by
    rw [d1, d2, c1, c2]
  obtain ⟨⟨ω, hω⟩, hex⟩ := hC
  exact hex ω hω (((hA _ diag_mem _ cross_mem he).mp hD).2 ω hω)

/-! ## §5 The joint summary on the same class (positive repair) -/

/-- On an inhabited family covering both occurrences, sameness of bearer is entailed exactly when
every joint candidate pair is diagonal. -/
theorem entailed_sameBearer_iff_jointCands {F : Family S} {o₁ o₂ : S.Occ}
    (hne : ∃ ω, F ω) (h₁ : Covered F o₁) (h₂ : Covered F o₂) :
    Entailed F (SameBearer o₁ o₂) ↔ ∀ p ∈ JointCands F o₁ o₂, p.1 = p.2 := by
  constructor
  · rintro ⟨-, hall⟩ ⟨x, y⟩ ⟨ω, hω, hx, hy⟩
    obtain ⟨b, hb1, hb2⟩ := hall ω hω
    rw [hx] at hb1; rw [hy] at hb2
    exact (Option.some.inj hb1).trans (Option.some.inj hb2).symm
  · intro h
    refine ⟨hne, fun ω hω => ?_⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h₁ ω hω)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h₂ ω hω)
    have hxy : x = y := h (x, y) ⟨ω, hω, hx, hy⟩
    exact ⟨x, hx, hxy ▸ hy⟩

/-- **The joint candidate pairs settle sameness of bearer on the class where the marginals do
not.** -/
theorem jointCands_adequate_sameBearer (o₁ o₂ : S.Occ) :
    Adequate (CoveredInhabited₂ o₁ o₂) (fun F => JointCands F o₁ o₂)
      (fun F => Entailed F (SameBearer o₁ o₂)) := by
  intro F hF G hG he
  dsimp only at he ⊢
  rw [entailed_sameBearer_iff_jointCands hF.1 hF.2.1 hF.2.2,
    entailed_sameBearer_iff_jointCands hG.1 hG.2.1 hG.2.2]
  rw [he]

end CascadeGen9.BookI.Agreement
