# Organizing q5h377qr: extraction and reconstruction from local descriptions (proposal)

**Proposal only.** Nothing here has been written to the research memory. Each change can be executed as written; the machine-readable list is `ce22/proposal.json`. Its schema is described in its first field: each change has `id`, `action`, `targets`, a relation `{type, source, target, note}` or an edit `{card, section, find, replace}`, `evidence`, `rationale`, `dependents_exposed`, `priority`, and a `status` for formal obligations. Execution order: C1, C2, C3, C6, C7, C8, C4, C5, C9, C10.

**Card and revision.** At memory commit `36dbaafd`, q5h377qr was at revision `68839c33fff8addc`, the B030 DIGEST revision that added §4. One later revision exists, `81f901d4fe0a039f` (B057). It is wording-only: it removed attributions and changed none of the mathematics. The edits below are written against `81f901d4`. After `36dbaafd`, seven relations into the card were added (from v6cb2wge, g5xq3kc4, my26f44x, pe33fbfv, m38ammfp, q8p99ch6 and g2kz3455), and one out of it (to je8trn4m). Source: `research_changes(q5h377qr, since=36dbaafd)`, memory head `3c0705ed`.

**How it was produced.** The `cascade-archivist` agent (archivist-6) did a focused DIGEST analysis in proposal mode. Its toolset could not write files, so I wrote these files. Before adopting its proposal I re-checked the load-bearing claims: the relation history of rp29fas9; the texts of a49zgm4a and w6fbw4yk; and the AnswerPreservation source. I also proved two of its four formal obligations in Lean (see "Lean" below).

## What the card is, for a teacher

Take a set S of admitted cases and local descriptions rᵢ : X → Lᵢ.
- **Extraction** E(A)ᵢ = rᵢ[A] records what each description sees of a family A.
- **Reconstruction** R(e) = {x ∈ S | ∀i, rᵢ x ∈ eᵢ} is the largest admitted family consistent with the supplied local reports e.

E and R form a Galois connection (§1). Every "exactness" question about local descriptions asks where this connection fails to be an equivalence:
- **realization**: E(R e) = e;
- **recovery**: R(E D) = D;
- **separation**: recovery of every D;
- **point separation**;
- **question-relative preservation**: v[R(E D)] = v[D].

§2 shows that B002's exact-cut theorem is `recon_eq_iff`. §3 characterizes question-relative preservation. §4 maps each demand to the card that characterizes it.

## The three main findings

1. **A live relation contradicts the reviewed card (C1, C2, C3).** The relation rp29fas9→q5h377qr was added at 2026-12-11T12:37:42Z (commit `4d3173fe`). Its note says both of rp29fas9's failures are §3's gap. Seventeen minutes later, critic-1's narrowing revised §3 (revision at 12:54:41Z, review `001-B026-critic-1`) to say this is an argued analogy covering only one shape. The relation was never updated. In addition:
   - rp29fas9's own finding (direct-support fields survive, a route field changes) is the *view-relativity* of `preserves_all_iff`, not the joint-versus-each gap.
   - The joint-versus-each gap belongs to w6fbw4yk (`Joint.Atomic.single_not_joint`), and w6fbw4yk is not linked to q5h377qr.

   Fix: remove the stale relation, re-note the reverse relation, and add q5h377qr→w6fbw4yk.

2. **Question-relative preservation is recovery of saturated families. This is now proved, on copies (C4 §4, C8, C9, F2).** A view v is preserved for every D ⊆ S iff R(E(S ∩ v⁻¹W)) ⊆ v⁻¹W for every W ⊆ Ω. For a yes/no question, it holds iff both verdict classes are recovered. R(E D) is the union of R(E(range a)) over choices of one witness per description.
   - Together these make §3 an instance of the "common theorem" that m38ammfp's Open asks for: preservation under an enlargement, here D ↦ R(E D).
   - They also join §3 to the recovery demand of §4.
   - The distinction that must survive: recovering every *fibre* is not enough. In `Rect`, every singleton is recovered, yet the joint profile is lost. Question-relative preservation needs recovery of every *union* of fibres.

3. **Stale evidence in a49zgm4a (C5).** Its Known section still says B002's theorem was compared "by reading, not import". Since revision `da57c1f6`, q5h377qr §2 has cited `Research.B002Check.image_eq_join_iff` (exp:d037dbde), which states B002's T1 verbatim and proves it from `image_eq_join_iff'`.

## Changes

| id | action | what | priority |
|---|---|---|---|
| C1 | remove relation | rp29fas9 → q5h377qr (stale, pre-narrowing note) | high |
| C2 | re-note | q5h377qr → rp29fas9: an argued analogy; the route change is view-relativity; the joint/each analogue belongs to w6fbw4yk | high |
| C3 | add relation | q5h377qr → w6fbw4yk (`relates`): the same joint-versus-each gap under a different operation | high |
| C4 | revise q5h377qr | §3 rp29fas9 paragraph; §4 add the g5xq3kc4 realization pointer and the saturated-recovery form of question-relative preservation; Open: replace item 1 (now done) with "link by import" (F3) | high |
| C5 | revise a49zgm4a | Known: replace "by reading, not import" with the ReconBridges citation | high |
| C6 | re-note | q5h377qr → a49zgm4a (currently has no note): what §2 gives part (a) and what it does not | medium |
| C7 | re-note | g5xq3kc4 → q5h377qr: what it contributes to realization | low |
| C8 | re-note | m38ammfp → q5h377qr: reconstruction as an enlargement instance | medium |
| C9 | revise m38ammfp | Open: record the instance (this narrows the question; it settles nothing) | medium |
| C10 | maintain | index the 1.0.1 compile receipts for `recon_eq_iff` and `preserves_all_iff` | medium |
| C11 | no change | v6cb2wge/g5xq3kc4: the retired card's relation is history, not a duplicate | — |
| C12 | no change | do not split the formal §1–3 from the argued §4 | — |
| C13 | no change | the other 14 relations are accurate | — |
| F1 | obligation | view-relativity instance: discharged on copies | medium |
| F2 | obligation | saturated recovery: discharged on copies | high |
| F3 | obligation | rebase AnswerPreservation onto Recon (identical E, R) | low |
| F4 | obligation | link wgv9jfe5's finite-closure criterion to recovery (unchanged from Open item 2) | low |

The exact find/replace text, the notes and the evidence lists are in `proposal.json`. Use them verbatim.

**Why no split (C12).** §4 lists the exactness demands of §1's connection, and §3 is one of those demands; C4 makes the link explicit. Each section already labels its warrant as formal or argued. The one `depends_on` inbound relation, from bvcst567, depends on §1 only, so section-level dependence already works. A separate §3 card would repeat the setting and split inbound links that touch both parts. Revisit this if §3 gains independent content, such as a decision procedure for LocallySettled.

**Dependents exposed.** None. The only `depends_on` into q5h377qr is bvcst567, on part §1, and no change touches §1. The other changed cards (a49zgm4a and m38ammfp, both questions) have no `depends_on` inbound relations in what was read.

## Lean

File: `ce22-38bc08:ce22/Obligations.lean`, sha256 `196f87f6…`.

**lean_check passes** on `1.0.1+lean4.36.0-1657eb89fad5eb75` (check `4afd30e1…`): 16 declarations, axioms `propext`, `Classical.choice`, `Quot.sound`, no errors. There are two lint warnings, both on line 82: a deprecated name (`Set.mem_diff`) and an unused simp argument.

The file is self-contained. It copies `E`, `R`, `LocallySettled`, `Diag.r` and `Diag.v` verbatim from `Research/B026/AnswerPreservation.lean` at exp:88dc060a, into namespace `CE22.Proposal`. It is **not linked by import** to that file; the remaining parts of F1 and F2 are to make that link.
- `R_E_mono`: R∘E is monotone.
- `R_E_eq_iUnion`: R(E A) = ⋃ over a : ι → X with every aᵢ ∈ A, of R(E(range a)).
- `preserves_all_iff_saturated`: (∀ A ⊆ S, v[R(E A)] ⊆ v[A]) ↔ ∀ W, R(E(S ∩ v⁻¹W)) ⊆ v⁻¹W.
- `preserves_all_iff_bool`: for a yes/no question, uniform preservation iff R(E(S∩C)) ⊆ C and R(E(S∖C)) ⊆ Cᶜ.
- `Diag.view_relative`: under the same two windows, x ↦ x₀ is LocallySettled and x₀ = x₂ is not.

## For an investigator applying this

To test whether reconstruction from your local reports keeps a question's answers for every family, you do not need to check every family.
- **Pointwise test:** check that each case has one description that pins the answer among admitted cases (`preserves_all_iff`).
- **Equivalent test:** check that each union of answer classes reconstructs inside itself (`preserves_all_iff_saturated`).

For several questions at once, preserving each question separately is strictly weaker than preserving them jointly (`Rect`).

## What I could not establish

- The fresh compile of `Research.B002Check.image_eq_join_iff` (exp:d037dbde) under 1.0.1 did not finish during archivist-6's work.
- The signatures of `B038.ReadingVerdicts.enlargement_preserves_iff` (needed for F2's optional bridge) and of wgv9jfe5's `finite_closure_criterion` (F4).
- I did not myself re-read:
  - the C9 find-string in m38ammfp's Open (the executing archivist must confirm it matches verbatim);
  - g5xq3kc4's Lean names;
  - the archivist's reading that AnswerPreservation.E/R and Recon.E/R are textually identical (F3).
- No case-bank draws and no independent review: every claim here is provisional.
