+++
id = "R-20261202-n-obl-provenance"
kind = "obligation"
status = "open"
targets = ["Book I"]
sources = ["N return DETACHED/OBLIGATIONS.md (sha256 b62cc075…1433; N return d9b142fa…2be1; supplied by the Owner, CL04_Register_Sources.zip, 2026-12-02), entry PROVENANCE"]
aliases = ["N:OBLIGATIONS:PROVENANCE"]
+++
# What supply a determined answer rests on (N obligation PROVENANCE)

**Original row:** N `OBLIGATIONS.md` `PROVENANCE` · What supply a determined answer rests on (F met at scope by Version N; X beyond it).

*Source:* a case draw [restricted] and a case draw [restricted] (comparison §8.4). *Contract shape (as inherited).*  "A reply names the supply it rests on — a support set — proved against the
semantics: removing a member of the support set changes the verdict; removing anything else does not."
*Version M.*  **The inherited contract was overstrong and is narrowed.**  Supports of an exclusion within a premise
catalogue are defined and characterized (`Cascade.Support.IsSupport`, `Cascade.Support.isSupport_iff_single`,
`Cascade.Support.exists_support`): removing a member of a support from *the support* loses the exclusion
(`Cascade.Support.IsSupport.remove_member`), but removing it from *the catalogue* need not
(`Cascade.Support.Alternatives.member_removal_keeps`); removing premises outside a support never loses it
(`Cascade.Support.Excludes.mono`).  "Essential" (single-premise ablation) is exactly "in every support" for finite
catalogues (`Cascade.Support.essential_iff_forall_support`) and fails for infinite ones
(`Cascade.Support.Infinite.none_essential`). A support explains a determination only with a member
(`Cascade.Support.determined_of_support`). Recorded vs added supply: `Cascade.Support.recorded_iff_support`. Executable for listed relational questions: `Cascade.Language.Listed.explain` returns a conflict, a support with a
witness, or a witness per possible answer with a support of the other answers' exclusion
(`Cascade.Language.Listed.explain_sound`; `Cascade.Language.Examples.Correlation.explained`). *Residual (F for any claim that a reply carries provenance).*  No route returns an explanation; `explain` is a separate
function for one route's class, and the draw's routes (reference, supplied, interval) have none. *Next:* the
implication route — forced tuples are reachability paths from known facts, which should give a support with no extra
search (LIVE P1); a wrapper for routes certified on every premise subset that propagates refusals honestly. *Version N.*  **A scope contract for public replies, proved and executable for the polar, relational and supplied
settings.**  Premises carry a supplied status — recorded, independently justified, modelling convention, hypothesis,
or unknown when none was supplied (`Cascade.Answer.Status`); the status is information supplied to Cascade, not a
proof that the record is true, the model exhaustive or the premise list correct.  `Cascade.Answer.Setting.askScoped`
returns the setting's reply unchanged (`Cascade.Answer.Setting.askScoped_reply`) and beside it a scope: every premise
warranted (`Cascade.Answer.Setting.scope_onlyWarranted`); the warranted premises alone give the same answer
(`Cascade.Answer.Setting.scope_warranted`); with the added premises removed the answer is a different one
(`Cascade.Answer.Setting.scope_restsOnAdded`, and not the reply's, for functional settings:
`Cascade.Answer.Setting.scope_restsOnAdded_not`); the difference turns on unclassified premises
(`Cascade.Answer.Setting.scope_dependsOnUnclassified`); a comparison run was refused and nothing is claimed
(`Cascade.Answer.Setting.scope_notAnalysed`). Single removals of every premise that is not warranted — added or untagged (widened after the regression on M's
draw showed a load-bearing untagged premise hidden behind `restsOnAdded`) — are `needed`, `dispensable` or `notRun`
(`Cascade.Answer.Setting.ablation_needed`, `Cascade.Answer.Setting.ablation_dispensable`,
`Cascade.Answer.Setting.ablations_cover`). The catalogues prove that the question with only the kept premises admits
exactly the family those premises admit (`Cascade.Answer.admissible_keepPremises_iff`,
`Cascade.Answer.mem_keepConstraints_denote`, `Cascade.Answer.admissibleA_keepPremises_iff`); public entry
`Cascade.askScoped` (`Cascade.askScoped_reply`). Answers are full fields (an underdetermined verdict lists every possible
answer), so "a different answer" is a different field, not a different witness. Tests: duplicated and alternative
hypotheses (both dispensable singly, the joint removal changes the answer), synergy, an emptied family, untagged
premises, a refused comparison run (`LEAN/tests/ReplyScope.lean`); planted false claims rejected
(`LEAN/controls/FalseScopeWarranted.lean`, `FalseScopeEssential.lean`, `FalseEmptyDetermined.lean`). *Residual (X for any claim beyond this).*  No support set is returned and no theorem connects a `needed` removal to
`Cascade.Support` at these settings; the implication route's forced tuples as a support without a second search are
not implemented (a path for one tuple does not certify a verdict); the presentation, interval and bounds settings have
no catalogue. [restricted: case-draw detail kept in the protected store] *Status.*  **Met at the stated scope; not a blocker at that scope.**  The report never changes a reply, claims nothing
after a refused run, and is proved against each setting's correctness contract; its limits (tags are supply; policies
and candidate lists are model, not premises; no support set; three settings) are stated. *Separating examples to keep.*  `Cascade.Support.Alternatives.alternatives`, `Cascade.Support.Synergy.synergy`,
`Cascade.Support.Infinite.no_support`, `Cascade.Language.Examples.Correlation.explained` (two witnesses do not explain
an underdetermined verdict).

Standing: carried from N's detached working register (not native mathematics); every status is that of the Version N candidate. Older originals named here (FO, LBO, FR, OQ, BB, ADD) were not supplied with N.
