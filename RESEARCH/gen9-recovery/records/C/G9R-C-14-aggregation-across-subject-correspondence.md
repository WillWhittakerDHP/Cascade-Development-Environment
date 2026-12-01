---
id: G9R-C-14
title: Whole-to-part question transport needs an aggregation law — "some part", "every part", and the unbuilt rest (additive quantities)
kind: open-question
status: partially-resolved
classification: needs-new-construction
books: placement-open
origin: reviewer
origin_date: 2026-11-19
gen9_sources: ["work/2March05/lean_candidate/CascadeGen9/Books/I/Correspondence.lean:354-363,398-414,573-574", "work/2March05/review/STAGE2_REVIEW.md", "work/2March05/deliverables/CROSSWALK_2M05.md:17-19", "work/2March09/STEWARD_ACCOUNT.md:205-228"]
recovery_records: [C-25, C-35]
n_evidence: [Organization.Grain.ExT, Organization.Grain.Inh, Organization.Grain.Homog, Organization.Grain.ex_exact, Organization.Grain.co_not_lift, Organization.Grain.seam_no_homog, Organization.Grain.fine_cowitness_not_coarse, Organization.Correspondence.coarsen_allT_gc]
recovery_lean: []
depends_on: [G9R-C-13]
importance: medium
---
## Historical observation (Gen 9)
With a correspondence of subjects `Sub a b s t` between two accounts:
`SubjAgree := ∀ s t, Sub a b s t → (hold a s ↔ hold' b t)` forces every corresponding part to agree;
`SubjAgreeSome := ∀ s, hold a s ↔ ∃ t, Sub a b s t ∧ hold' b t` is the "some part" law. `distinction_variation`: with a
bijective account relation and one coarse subject corresponding to two fine subjects, a fine question has no coarse
reading under `SubjAgree` and has one under `SubjAgreeSome`. `same_name_not_same_subject`. (The first version of the
control contained no question at all — reviewer finding A-B1, blocking.)

**Unbuilt.** Aggregations other than "some part" — the reviewer proposed `SubjAgreeBy (agg : (T → Prop) → Prop)` — and
a warrant layer (a span of distinct warrants) for the account relation.

**From the 2March09 draw.** (1) Presence in real cases is time-indexed and established by limited-scope observation.
(2) A whole-to-member inference by *additivity of a conserved quantity* (not reach) "has no current home". (3)
"Applicable and named but unknown" is expressible but needs a translation from an unmeasured item to a mixed family.

## Present assessment against Version N (2026-12-01)
N has the two Boolean aggregations as separately supplied laws on an element correspondence, with their exact
polarity: `Organization.Grain.ExT` (a coarse portion has `P` iff some participating fine portion has it — Gen 9's
`SubjAgreeSome`), `Inh` (downward inheritance), `Homog` (both directions along every pair — Gen 9's `SubjAgree`).
`ex_exact`, `co_not_lift`, `fine_cowitness_not_coarse` and `seam_no_homog` say what each transports and what it loses;
`Organization.Correspondence.coarsen_allT_gc` is the adjunction between the existential and universal transports. On
this part N is ahead of Gen 9: it handles seams and overlap, which Gen 9's bijective-account control did not.

N has no general aggregation and, by declared scope, no quantities (Book I §16.3: no "quantities, units, tolerances").
So the additive case — the whole's value is the sum of the parts' values, and knowing the whole and all but one part
determines the last — has no home in N either. It is the same gap, now with a stated boundary.

Item (3) has an N answer: an interval of suppliers reads an unlisted entry as possibly holding (Book II §3.3, Book I
§12.2), which is the "mixed family" translation. Item (1) is outside Books I–II in both projects.

## Residual question and next discriminator
(1) Which aggregations admit a transport theorem of the `ExT` kind? For a monotone `agg : (T → Prop) → Prop` the natural
conjecture is that transport is exact under coverage iff `agg` commutes with the relevant unions — true for "some",
false for "all" without `Inh`, and false for "exactly one" or "at least two" (cf. `fine_cowitness_not_coarse`). A
Lean statement over `Organization.Grain` with `agg` as a parameter would settle the Boolean case.
(2) The additive case is not Boolean. The minimal honest formulation is a family of situations with a value per part
and a constraint "sum over the parts of `w` equals the value at `w`"; whether a question about one part is determined
is then N's ordinary field question, and the only new thing is the constraint. Whether that constraint belongs in a
later book with quantities, or is admissible now as a supplied relation symbol with integer arguments, is a placement
decision that has not been made.
(3) The warrant span for an account relation is unbuilt in both projects (see G9R-C-13, residual 4).
