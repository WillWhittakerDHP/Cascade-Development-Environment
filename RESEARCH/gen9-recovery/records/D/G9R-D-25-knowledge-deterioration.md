---
id: G9R-D-25
title: 'Deterioration in knowledge of a condition; Shannon entropy of a current condition given a dated record'
kind: conjecture
status: partially-resolved
classification: needs-new-construction
books: placement-open
origin: unclear
origin_date: 2026-11-18
gen9_sources: ["CURRENT.md:268-283", "CURRENT.md:287", "CURRENT.md:309", "CURRENT.md:321-322"]
recovery_records: [D-46, E-67]
n_evidence: [Cascade.Answer.Field.Determined, Cascade.Family.Fitting.future_field, Cascade.Observation.Resolves]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/KnowledgeDeterioration.lean"]
depends_on: [G9R-D-09, G9R-D-24]
importance: high
---
## Historical observation (Gen 9)
Queue item 25. Origin: "research leads" in the Governor-maintained note; no Owner quotation in the folder.
Hypothesis: "Use Shannon entropy to describe deterioration in our information about a specified condition." An
observation grounds an answer at its date; intervening events let the thing change unobserved; where laws and
evidence allow materially different current states the old record loses its ability to settle the question.
Set-up: a condition question and grain; a family of candidate histories; transitions the laws allow, events the
records establish, changes unseen; possible current conditions read from surviving histories. "A set of possible
conditions gives an account of which answers remain open. The Shannon calculation also needs probabilities for those
answers." Control: start intact; each unobserved event independently causes an irreversible breach with probability
1/2. After one event P = 1/2, H = 1 bit; after two P = 3/4, H ≈ 0.811 bits: "The modeled chance of a breach rises
while uncertainty falls". Value of an observation: its results distinguish histories the record leaves together.
Objective: "Find when physical laws and the record together justify checking again, and what observation would be
worth making."

## Present assessment against Version N (2026-12-01)
N excludes probability by declaration (Book I §16.3). The set-level half is N: possible current conditions are a
field over a family of histories, and the record "settles" the condition while that field is a singleton
(`Field.Determined`). The lead's file states this half over N (`determined_zero`, `underdetermined_iff`) and the
entropy half over ℝ (`breach_strictMono`, `entropy_rises_below_half`, `entropy_falls_above_half`,
`half_entropy_second`): breach chance is strictly increasing, entropy rises until the chance passes 1/2 and falls
after. So under the hypothesis as stated, entropy is not monotone in elapsed events, and the field-level notion
(determined at zero events, underdetermined ever after) is the monotone one.

## Residual question and next discriminator
(1) Which quantity is "deterioration of knowledge"? Entropy is non-monotone in the absorbing model; the field is
monotone but two-valued. A candidate between them: the expected reduction from a fixed reinspection, which the
sources already name. (2) A probability layer as a conservative extension: a measure on a family, pushed forward to
the field; show every N verdict is recovered from the support of the pushforward. (3) "Justify checking again"
needs a consequential verdict that could change, which is `Resolves` of the verdict by the candidate observation on
the surviving histories; state the two-neighbouring-items comparison in those terms.
