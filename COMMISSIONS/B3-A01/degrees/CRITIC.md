# Independent challenge

A fresh reviewer read the first draft (commit `935a024`) against N-r2's declarations, compiled its own probe ([`CriticProbe.lean`](CriticProbe.lean)) and re-elaborated the candidate files. Its verdict: the Lean holds and there was no fatal error, but the headline of §§3–4 did not follow.

## Strongest objection (adopted)

`readings_agree_iff` is true by unfolding the definitions of `lawNext` and `evidenceNext`. The critic proved `post step Γ ∩ L = post (fun x => step x ∩ L) Γ`: a law is present evidence under restricted transitions. `law_vs_evidence` therefore compares two dynamics, not two kinds of one constraint. Book I has no transitions at all, so "extending the horizon" is undefined with or without kinds. The draft's claim that "the missing datum is the kind" was not shown. What is shown is that succession structure is missing; a kind is one way to supply it.

**Repair.** Result 3, §3, §4 and the next question were re-scoped. The critic's lemma is now `law_is_evidence_under_restricted_step` in `StateOperations.lean`. The next question compares a dynamics account with a typed-attribution account rather than presupposing the latter.

## Other objections

| Objection | Severity | Response |
|---|---|---|
| Inventory claimed organization cannot vary within one admissible family. Over `Reference.Varying` the family is pairs `(A, W)`, and constraints can couple atoms to attributes (`org_open`, `coupled`). | scope | Table and text corrected. The surviving difference is that atoms have no source-attributed reports (result 6). |
| "One reachability value per pair" holds equally of `val`. Treating index coding as conventional for organization but acceptable for attributes was asymmetric. | wording | Removed. Coding is described as equally conventional for both. |
| Co-reference was open only at the level of worlds, without an input. | wording | Adopted the critic's input: `twin_admitted` and `coref_open` prove the verdict underdetermined. |
| `exists_` invariance is trivial: `merge` keeps `ex`. | wording | Stated in the scope paragraph. |
| §4's reduction notion was applied in the wrong direction, its fourth clause was imprecise, and the one-occasion coding claim was unproved. | wording | Notion restated for any encoding. Clause withdrawn. Unproved claim replaced by the statement that the codings coincide at one occasion. |
| The first conjunct of `law_vs_evidence` would hold on an empty family. | wording | Adopted `law_nonempty`. |
| `requirement_restricts_nothing`, `collapse_forces_merge` and `qualify_is_join` are stipulations or one-line rewrites. `mirror_family_order_exact` is automatic for full families. | wording | Labelled as such in the table and results. |

## Where the critic found the work sound

- `merge_invariant` is a genuine induction over N-r2's actual `fsemA`.
- `mirror_case_not_factor`, `oneActive_not_rect`, `post_prod` and `compatibility_not_preserved` are correct, non-vacuous witnesses.
- The claims that reports cover only attributes and that wholes are names match the declarations.

## Recheck after repair

The revised files elaborate on r2 with no errors or `sorry`, and the axiom audit is unchanged in kind. The three adverse controls still fail at their intended lines. `check.py` reproduces its counts.
