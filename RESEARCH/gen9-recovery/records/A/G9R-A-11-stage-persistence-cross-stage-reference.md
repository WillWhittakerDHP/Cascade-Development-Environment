---
id: G9R-A-11
title: Stage, persistence and cross-stage reference: what Books I–II hand to a book on time
kind: later-book-intention
status: deferred
classification: later-book
books: [III]
origin: Steward
origin_date: 2026-11-16
gen9_sources: ["commissions/MathTest05/reissue/basis/books/BOOK_I_Records.md:58,64,272", "series/MathTest/MathTest07/MathTest07.lean:201-300", "series/MathTest/MathTest07/WORKED_ACCOUNT.md:148-204,368-412", "series/MathTest/MathTest09/lean/MT09_Repair.lean:747-824", "series/MathTest/MathTest01/lean/MathTest01.lean:6-24", "series/MathTest/MathTest02/lean/MathTest02.lean:19-83", "series/MathTest/MathTest02/evidence/INDEPENDENT_REVIEW.md:5-31", "commissions/MathTest03/decisions/MathTest01-02_ACCEPTANCE.md:5-6"]
recovery_records: [A02, A03, A13, B01, B02, B03, G04, G05, G07, G09, I06, J03]
n_evidence: [Cascade.Family.Fitting.future_field, Cascade.Family.Fitting.future_needs_contract, Cascade.Family.expand_cover_iff, Cascade.Family.hull_not_complete, Cascade.Excursion.Correlated.union_not_exact, Cascade.location_report_follows_place, Cascade.anchored_report_stays, Cascade.Abstraction.one_shot_not_update_stable]
recovery_lean: ["RESEARCH/gen9-recovery/lean/Gen9Recovery/RepeatedChanges.lean"]
depends_on: [G9R-A-07]
importance: high
---
## Historical observation (Gen 9)
Second-draft Book I: a description that identifies within each case can fail across cases (colour red/blue swapped between two cases); the record must keep enough of the case. With stage carriers `X_t`, sameness across stages is extra structure, a correspondence `X_t ↔ X_t′`, and "whether it is a function, a partial function or a relation is a law of the history"; any use of a case map as a successor law belongs to the dynamics book.
MathTest07: a two-stage history in which each dated link is true at its own stage, the stage-erased union composes a route and no single stage has it. Finite result: persistence of the link of interest, or of it and one more component, leaves the later answer mixed; only persistence of *every component the question reads* restores it. A latest-only store invents a subject for an older record; a stage-union store loses it and invents a current answer; an older record's reading and reference are fixed at its own date. Verdict: "a history is a case; persistence is a family restriction"; no successor relation was needed; a split or merge would force a partial correspondence between stage carriers.
MathTest09: all dated tokens true with traces at different stages gives no route; persistence of the *arrival* subject restores it; persistence of the departure subject alone does not (the Steward's own brief was wrong here); "arrival persists plus a dated departure for the same subject" is a supplied registration across stages, not persistence.
MathTest01–02 (accepted by the Owner "at the assessed scope" as working evidence; the test design itself was rejected): a readout at an event instant with the side forgotten does not determine the threshold query (pre and post readings disagree exactly for `1 < x/V ≤ 2`); the side-tagged record does. Endpoint levels conflate "ever reaches θ"; the record of all segment-boundary cuts determines it for monotone segments; with a ceiling, cuts no longer determine crossing times; "reaches θ" and "positive time above θ" differ; a rate bound ρ gives peak ≤ `(h_a + h_b + ρL)/2`. The bridge from interval-law runs to determination ("monotone-segment cut key") was named and never built. Relaxation law algebra: `q > 1/2` and `q > 2/3` thresholds for post- and pre-injection peaks.

## Present assessment against Version N (2026-12-01)
N claims no theory of state, change or identity over time (Book I §16.3; Book II "Scope and limits") and hands forward one exact fact: pairing present members with successors under a supplied transition contract is an expansion, conservative exactly under coverage, and two contracts give two futures (`Cascade.Family.expand_cover_iff`, `Cascade.Family.Fitting.future_field`, `future_needs_contract`). §16.4 tells a later book to define its own situations, inherit the family algebra, and prove conservativity of its added vocabulary.
Several Gen 9 time findings are already instances of N's timeless theorems, which raises their value as test cases for Book III rather than retiring them. The stage splice is the hull failure: the union of edge sets has a path no member has (`Cascade.Family.hull_not_complete`) and summaries of a family do not combine (`Excursion.Correlated.union_not_exact`). Latest-only and stage-union stores are views that are not sufficient for the dated question (cf. `Abstraction.one_shot_not_update_stable`). The reading of an older record by place or by bearer is `location_report_follows_place` versus `anchored_report_stays`, stated by N as a relation between two inputs.
Nothing in N addresses: stage carriers and their correspondence, persistence premises, side-tagged event readings, or the cut/threshold results.

## Residual question and next discriminator
For a Book III built on N (each is a Gen 9 result restated as a requirement):
1. A history as a situation of a family (Gen 9: "a history is a case"); persistence as restriction. Theorem to aim for: a later-stage question is determined from an earlier-stage determination iff the persistence premise covers every coordinate the question reads; Gen 9 has this as a finite result only. Counterexample to keep: persistence of the departure subject alone.
2. Stage carriers with a correspondence that may be partial or many-valued (split, merge). N's `Organization.Correspondence` (existential/universal transport, co-participation) is the available mathematics; whether it suffices is untested.
3. Event-instant readouts are two-valued unless side-tagged; "reaches" versus "positive duration"; cuts determine reach for monotone segments and not timing under a clamp. These need quantities, which N excludes (§16.3: no quantities).
4. The lead's `RepeatedChanges.lean` covers sufficiency along command sequences; it does not cover items 1–3.
