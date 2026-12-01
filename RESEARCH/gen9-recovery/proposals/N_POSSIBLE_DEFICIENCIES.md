# Possible deficiencies in Version N surfaced by the Gen 9 recovery — proposals for Owner adjudication

Version N is locked. Nothing here changes it. Each item is a proposal with its evidence, raised by an evaluator of the recovery (letter in brackets); none was confirmed through N's public entry unless it says so. Per the adoption decision, material defects go to the Owner for explicit adjudication; no Version O is opened. The lead verified item C-2 against the book text (Book II §4.1 says "an injective assignment"; `Organization.Lift.Matching` is a bijection of U onto V; `matching_iff_hall` is about an injective total map on a carrier).

## From evaluation A


These are proposals. None is a claimed error in an N theorem.

1. **No declaration between *point* and *open* in `Form.Pres`.** A holder known to be one communicating body with an
   unknown number of ports must be declared a point (fixing an identity and leaf count the evidence leaves open) or open
   (losing the through-route). Evidence: `Organization.Redescription.Joint.Atomic.single_not_joint` exhibits only the two
   extremes; MathTest09's `Ch_route_entailed` / `Ch_id_mixed` / `Ch_fibre_not_point` is a third case. N's Book II
   "Scope and limits" does leave "whether a joint is a bearer or a blob" to supplied meanings, so this may be judged a
   stated limit rather than a deficiency. (G9R-A-20)
2. **Junction declarations are outside the scope report.** `Cascade.askScoped` analyses polar, relational and supplied
   questions and returns `notOffered` otherwise; candidate lists, organization and laws are "the model, not premises"
   (Book II §9.5). The declarations MathTest09 identified as the decisive premises of a join (point, closed boundary)
   are therefore never reported as what an answer rests on. I did not test this on an N input. (G9R-A-06)
3. **Glue by shared numbering.** `Form.Pres.glue` takes identity of interface referents as given by one numbering
   (stated as a convention). The Owner's MathTest09 direction asked specifically that an entry point which "hands the old
   theorem a ready-made shared bearer" be treated as not doing the work. N is honest about the convention; it offers no
   construct for an interface whose identification is itself open. (G9R-A-06, G9R-A-19)
4. **Status monotone in the question is unnamed.** The trace law covers `κ ∘ q` only; implication between two yes/no
   questions has no lemma. Trivial, but MathTest05 found the same gap in the Gen 9 Book I and it is used constantly.
   (G9R-A-08)


## From evaluation B


I found no N theorem or stated claim that the Gen 9 material shows to be wrong. Three items are omissions or declared limits that conflict with, or fall short of, an Owner directive, and one is a sharpening:
1. **Unlisted bearers.** Book I §3.1 excludes by convention a description that denotes something outside the modelled domain; `reserved.md` and technical/09 §9.4 item 12 list the consequences as open. The Owner's directive of 2026-11-18, part 3, asks precisely for "a possible bearer outside the register" as a state distinct from listed and absent. Proposal for adjudication: either adopt a conservative `other` candidate (G9R-B-05) or record that the directive's part 3 is declined for N.
2. **Scott comparison and positive finite support.** The same directive asks for comparison with Scott's information systems and for the properties that avoid the "every finite stage mixed" failure. `PRIOR_ART.md` has no Scott entry; Book I §9.4 gives only the finite case and the adverse case. Not an error; an unmet directive item (G9R-B-04).
3. **Sets of observations.** Book I §6.3 treats one observation at a time and says worth is supply; it has no notion of a minimal sufficient *set*, although §9.4 has the machinery. A gap in exposition and corollaries, cheaply closed (G9R-B-03).
4. **`Cascade.Supply.conservative_iff` / Book I §4.5** ("the identity question sees everything"): true, but the necessity half holds already for yes/no questions (`conservative_iff_polar`). A sharpening, not a defect.
Limits of this evaluation: I did not read Book II chapters 1–3, 5, 7–9 or `CASES.md` in full, so "not found in N" for the success-test chain (G9R-B-09) and for composition of partial correspondences (G9R-B-14) is a search result, not a proof of absence.

## From evaluation C


Both are proposals. Neither was confirmed by running N's public entry.

1. **Formula-level totalisation of non-denoting names (G9R-C-17; moderate confidence).**
   `Cascade.Language.not_sat_rel_of_none` makes an atom about a non-denoting term false, so its negation is true. By
   Gen 9's `totNo_faithful_iff`, verdicts so obtained agree with the presuppositional (three-valued) verdicts only when
   denotation holds throughout the family. N guards this at the question layer (presuppositions) and, for
   classifications, with the `CellScope` marker; Book II §3.3 says other inputs receive "the plain reply". The exposure
   may be confined to hand-written bodies in the general language of Book I Chapter 11. The discriminating input is
   described in the record and was not run.
2. **Book II §4.1, matching: prose, definition and Hall theorem name three different things (G9R-C-03; high confidence
   that the mismatch exists, low stakes).** The prose says a matching is "an injective assignment of related partners"
   and that Hall is "the exact criterion for an injective matching of a finite carrier". `Organization.Lift.Matching`
   is a *bijection of `U` onto `V`*. `Organization.Lift.matching_iff_hall` characterises an injective total map on a
   whole carrier. No N theorem connects the criterion to the declared lift.

A third observation is a limit, not a deficiency: `Organization.Lift.tc_of_tc_lift` requires every region to be
internally connected in both directions (`Organization.Lift.Connected`), which a directed acyclic relation cannot
satisfy on a region with two points. N presents it as sufficient and claims no exactness, so nothing is wrong; G9R-C-08
records the weaker premise.

## From evaluation D


These are proposals. None is a repair and none shows an N theorem false.

1. **Family-relative saturation.** `Cascade.Relational.RightSat`, `LeftSat`, `Back` quantify over all elements of the
   carrier. The sufficient conditions for middle exchange therefore cannot be applied to a family that is a proper
   subset, although `MiddleExchange` for the family-restricted relations is what `amalg_iff_exchange` uses. N records
   the gap as a remark. `resolves_outs_iff` shows the family-relative form is the one that characterises resolving.
   Proposal: add relativised saturations and re-derive `me_of_rightSat`.
2. **No running correspondence to Cascade 3.0.0.** The Owner's Cascade 4.0.0 direction (CUR:311–315) asks for a
   correspondence recording where the newer account "preserves them, changes the premises, or changes what can be
   inferred". I found none in N's `BOOK/` or `README.md` (search for "3.0.0" and "inherited"); I did not search
   `LEAN/` comments or `tools/`. If none exists, this is an unmet Owner direction rather than a mathematical defect,
   and Will may regard it as superseded by N's adoption.
3. **The transition remark is one step only.** Book I §4.4 and §16.3 say "families can be paired with successors".
   Read literally that is what `Cascade.Family.Fitting` proves. A reader could take it to cover histories; it does
   not. No change is needed if the wording is read strictly. Noted because the later-book account will lean on it.
4. **Prior art.** N's `PRIOR_ART.md` has no entry for assumption-based truth maintenance beside §9.4 supports
   (searched for "ATMS", "de Kleer": no hit). Given `isLabel_iff` this is an omission of attribution, not of
   mathematics.

## From evaluation E


These are proposals, not repairs; each may be a deliberate N choice.

1. **Exhaustiveness premise surfaced unevenly** (G9R-E-13). A negative answer says whether it speaks of the listing only for organizations generated from a classification (`Organization.CellGen.Spec.cellScope`). For candidate lists and hand-built organizations, Book I §16.3 states the closure is "part of the model", not a premise a scope report can remove. Gen 9's reviewer finding B2-R21(i) therefore still applies to those replies.
2. **No bearer correspondence across organizations** (G9R-E-13). `Cascade.ConstituencyCorrespondence` maps blobs and keeps bearer tokens identical, while Book I §3.1 says nothing identifies bearers across interpretations. Redescription with a partial bearer map (Gen 9 `SubjAgree`, `memW … = none`) has no N statement.
3. **Presence without attribution is inexpressible** (G9R-E-04). An N condition is an attribute of the (single) referent of a description; "the condition is real and its bearer is none of the candidates" and "jointly borne by two bearers" cannot be admissible situations. N acknowledges the neighbouring gaps (`GENERATED/reserved.md`; technical §9.4 items 1, 12). Whether the Owner's "real physical condition" requires this is his decision.
4. **Shared warrant cannot be stated** (G9R-E-17). Statuses are per premise and retraction is per source; nothing records that two premises have one origin, so "rests on added supply" can under-report dependence on a single assumption that enters twice.
5. **Placement** (G9R-E-15; minor). `Organization.Grain` is organization-free relational mathematics in the Book II layer and is cited by no chapter; `push_comp_eq_of_back_via_graph` re-proves a Book I theorem. Under Gen 9's "earliest book that can state it" rule this is the X-16 debt recurring.
6. **Reading of pushed self-steps** (G9R-E-09; note only). `Cascade.Relational.push f R` has a coarse self-step whenever `R` steps inside a fibre; the theorems are correct, but no text warns that `TransGen (push f R) x x` is not a fine cycle.


