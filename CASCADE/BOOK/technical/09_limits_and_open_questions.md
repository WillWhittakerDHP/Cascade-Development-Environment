# Reference 9 — Costs, measured behaviour, limits and open questions

This chapter collects what is *not* established, the cost statements that are, the measured behaviour
of the public entry, and the open mathematical questions.  A cost statement covers only what it says;
a measurement is an observation on stated inputs and a stated machine, not a bound.

## 9.1 What the cost theorems cover

* The frontier solver's operation counter is bounded (`Cascade.Frontier.Problem.run_ops_le`), and so
  is the counter of a polar reference run that returns a verdict (`Cascade.Reference.runPolar_ops_le`).
  These bound the solver phase only — not parsing, validation, grounding or ordering, and not machine
  time.
* The table-based organization check used by request and stand-in validation, `Combined.Public.wfC`
  (proved equal to `Cascade.Input.checkWF`, `Combined.Public.wfC_val`), has a counted-work bound in the
  primitive-operation model of `Combined.CostAudit`: `Combined.Public.wfC_work_le`, polynomial in the
  number of blobs, the sizes of the subblob and placement lists and the input lengths (§9.2 states it with
  its parameters), relative to the annotated cost of reading the organization's tables.  No bound is stated
  for `Cascade.Input.checkWF` itself.
  *Representation assumption.*  The input-reading charges (`Ops.tabC`, `Combined.Public.compTabC`) charge
  each blob the lengths of its children, bearer and component-label lists plus a constant: they assume an
  organization that yields each blob's lists at a cost proportional to their length, as an array indexed by
  blob does.  Where computing the lists costs more, the excess is not counted: an organization built by
  `Cascade.FinHigraph.mk'` finds a blob's children by walking a list to its position (`List.getD`), about `n²/2`
  steps over the `n` blobs.
* The counted-work allowance is checked against the counters of the direct request route
  (`Combined.Public.publicT_work_le`), of the two searches of the relevance closure together
  (`Inquiry.closureRunW_done_ops`) and of the reference search (`Cascade.Frontier.Problem.runW_done_ops`).
  `Combined.CostAudit` states which stages of the public route the model-P counter covers.
* A coupled chain's backward pass performs at most `Σ |fᵢ|·|fᵢ₊₁|` constraint evaluations
  (`Cascade.Decomposition.headsCost_le`) — a bound on the cost formula `headsCost`, which, like the hub procedure's
  count `Cascade.Abstraction.hubCost`, is stated beside the procedure and related by no theorem to a counter of it.
  The chain seen from a position is the tree `Cascade.Decomposition.sepTree`, whose counted pass computes the same
  list as `proj` within the same sum (`Cascade.Decomposition.proj_count`); `proj` as written is not counted.
* Three procedures of Book I carry counted twins, each bounding the part it counts and not the route that uses it:
  the tree pass, at most `Σ |D_u|·|D_v|` compatibility evaluations over the edges
  (`Cascade.TreeFamily.Tree.feasibleAtCount_snd_le`; the route `tree/local-field` runs the uncounted
  `Cascade.TreeFamily.Tree.fieldAt`); the reachability part of the implication route, at most `5k(k+1) + 2k` link
  examinations and guard checks for `k` implications (`Cascade.Language.IntervalSpec.implicationWork_le`; the
  construction of the upper tables and the three evaluations, which read every open tuple, are not counted); and
  the pieces of a split, in licence evaluations (`Form.Pres.Open.Split.sealTC_snd_le`,
  `Form.Pres.Open.Split.topInC_snd_le`, `Form.Pres.Open.Split.topOutC_snd_le`; the bottom's pieces, the summary
  searches and the guard are not counted).
* The enumerations of joint inquiry have stated, worst-case exponential sizes
  (`Form.Joint.JInput.refChoices_length`, `Form.Pres.assignments_length`,
  `Form.Pres.shapeCombos_length`); the adequacy procedure `Form.Joint.JInput.slotAdequacy` expands the
  slot instances read under each reference assignment and has no allowance and no bound on total work.

No theorem bounds the cost of any route of `Cascade.ask`, of the entry, or of the reference evaluator as
a function of the input.  A state allowance bounds the frontier states one search holds after one
variable step; it is not a time bound.

## 9.2 Measured behaviour of the public entry

The measurements below were taken with the harness and the raw data in `BENCH/` (beside `LEAN/`), on a machine with 2
cores, one process per row under a 5 GB address-space cap and a 120 s timeout; times are the harness's own medians or
means over its repetitions. They are single observations on the stated families. An earlier run of the same timed
programs on the same machine (`BENCH/results/measurements_earlier.jsonl`, without the later `bench wide 4 50`–`400`
rows) differed, on the time each row shows in `BENCH/results/MEASUREMENTS.md`, by more than a factor of 1.5 on 16 of
the 88 rows both runs share, and by a factor of up to 14 on one.

* **Flat organizations.** Asking about a whole with 10 000 atomic parts takes about 8 ms (about 5 ms in the earlier
  run), validation included (`bench2 wideask 4 10000`). The organization checks use one-pass forms proved equal to
  their definitions and substituted by the compiler (`Cascade.FinHigraph.acyclicCheck_eq_fast`,
  `Cascade.Org.wellFormed_eq_fast`); the disjointness check's fast form skips every blob whose subblobs carry one
  component label (`Cascade.FinHigraph.disjointSource_eq_fast`), which is why a flat organization is cheap for the
  core's validation and a partitioned one is not.
* **Partitioned organizations remain the costly case.**  With many orthogonal components, Harel's
  disjointness clause dominates validation: about 65 ms at 800 blobs and 1.5 s at 3 200 (`bench4 part`),
  growing roughly quadratically, against about 1.4 ms for 3 200 blobs whose subblobs share one label
  (`bench4 partsame`).
* **The table-based organization check.**  `Combined.Public.wfC` (equal to `Cascade.Input.checkWF` on every input,
  malformed and cyclic included: `Combined.Public.wfC_val`) has a counted bound by stages
  (`Combined.Public.wfC_work_le_height`).  Acyclicity is decided by index order (`Combined.Public.orderedC`) or by height
  rounds that stop at the first fixpoint, at most the height plus one (`Combined.Public.heightsUntilC_work_le`);
  descendant bitmaps and owner tables are built only when some blob has children with two labels; atomic disjointness is
  decided by sorting (`Combined.Public.atomSort_eq`).  In index order with one label per blob the count is linear in
  blobs and containment pairs plus `T log T` in placed members (`Combined.Public.wfC_work_le_ordered`).  The closed
  certificate `Combined.Public.wfC_work_le` is `Combined.Public.wfE` at `n` blobs, `s` containment pairs (the
  total length of the children lists) and `M` the longest bearer list: `12n² + 18n·s + 3(n·M)²`, plus terms linear
  in `n`, `s` and `n·M`, plus the formula-scope terms.  It is `Θ(n·s)` in the containment — cubic in `n` when `s`
  grows like `n²` — and quadratic in `n` only when `s = O(n)` and `M = O(1)`; its `(n·M)²` term bounds the sort's
  `T log T` for `T ≤ n·M` member pairs by `T²`, a loose bound beside the sharp count of
  `Combined.Public.wfC_work_le_height`.  *Measured* (one 2-core machine,
  `BENCH/results/VALIDATION.md`): 0.16 ms at 400 flat parts and 0.43 ms at 800, against 12.4 s for the earlier
  fixed-round check at 400.  *Limit.*  Out of index order the rounds are quadratic (a renumbered chain of 1 600 blobs:
  about 0.5 s), and so are cyclic inputs (n + 1 rounds); a partitioned blob makes the bitmaps cost n per pair with a
  non-atomic child (a comb of 800 blobs: about 35 ms).
* **Shared containment.**  The descendant list `Cascade.FinHigraph.desc` is computed by recursion along σ
  without sharing (`Cascade.FinHigraph.descF`), so on an organization whose blobs are reached along many
  paths — a stack of diamonds — the disjointness check, and the core's validation `Cascade.Input.checkWF`
  with it, can take time exponential in the depth (39 s at eighteen stacked diamonds).  The table-based check is
  polynomial there (`Combined.Public.wfC_work_le`; 15 ms at a hundred diamonds), and the request and stand-in validation
  use it.
* **Repeated questions on one input.**  Checking an input once (`Cascade.CheckedInput`) and asking many
  questions against it gives the same replies as `Cascade.ask` (`Cascade.CheckedInput.askPolar_eq`)
  and saves the entry's check, not the routes' own class tests.  The table-based check reads exactly the organization,
  the number of descriptions, the candidate count, the reports' descriptions, the constraints and the laws
  (`Combined.Public.wfC_congr`): an organization checked once serves every input over it
  (`Combined.Public.wfC_of_orgOK`); new constraints under the same laws re-check only the constraint scopes
  (`Combined.Public.declOKC_constraints`), new laws re-check the constraints too (`Combined.Public.laws_reread`).
* **Coupled families.** Questions whose relevance closure is small are answered in a few milliseconds on inputs with
  hundreds of descriptions (`bench chain 800 3`, `bench coupled 64 64`) and with 256 coupled descriptions in about
  0.17 s under the strict policy and 1.3 s under the default one in this run (0.17 s and 0.23 s in the earlier run;
  `bench coupled 256 256`). Where genuine coupling connects the whole input — a clique of nine descriptions over eight
  bearers with "adjacent ones differ", or twelve attributes all read by the question — the closure is the whole
  problem and the frontier search grows exponentially (about 2 s for `bench clique 9 8` and 1.6 s for
  `bench attr 12 12`); beyond the default allowance the entry refuses, by design, with the stage and allowance named.
* **Joint adequacy.** `Form.Joint.JInput.slotAdequacy` expands the slot instances read per reference assignment. On
  the worked inputs of `Form.JointPotentialDemo` (one or two slot instances) a whole process asking one joint question
  twenty times takes 0.08–0.1 s in this run, except one input at 0.95 s, and 0.05–0.07 s for every input in the
  earlier run (`bench6`); the cost grows exponentially with the number of slot instances read under one assignment.
* All rows, with every timed path and result: `BENCH/results/MEASUREMENTS.md`.

## 9.3 Not established

* **The truth of any supplied interpretation.**  No theorem says that an organization, a link meaning,
  type content, a report policy, a slot meaning, a contract or an observation formula is correct for a
  building.
* **Completeness of the bounded procedures.**  Settlement, the unate check and the typed procedure
  `Form.Pres.viabNoGiven` are sound and incomplete (`Reduce.Settlement.gEval3_taut_unsettled`,
  `Reduce.Settlement.unate_rejects_constant`, `Form.Pres.jointLeaf_y_certain`); refinement by evidence
  has no progress theorem and the alternatives procedure for open presentations no fuel-sufficiency
  theorem; reuse contracts are sufficient, not necessary.
* **Type membership of real equipment**, and the reliability of classification evidence.
* **One universal representation.**  The settings are connected only by proved bridges
  (`Form.Joint.form_overlap`, `Form.Joint.core_bridge`, `Cascade.Standin.HandoffExec.handoffAsk_exact`,
  `Form.Pres.askPublic_verdict`); neither overlap embeds the core's organization, constraints or laws
  in the joint family.
* **Determined answers on demand.**  Whether observations arrive that would determine an answer is
  outside the mathematics.
* **Empirical adequacy.**  The examples are synthetic.  Whether these representations are the right
  ones for real inspection cases is an empirical question, to be tested on cases chosen before the
  procedures' answers are seen.
* **The complexity of the underlying problems.**  The encoding of graph 3-colouring
  (`Cascade.Examples.Listed.orgRef_colouring`) shows the shape of hardness; the hardness argument itself
  is not formalized and is not used.

## 9.4 Open questions

1. **Are candidate bearers blobs?**  Encoding descriptions as atomic blobs that hold what they denote
   would, by atomic disjointness, forbid two descriptions to co-refer
   (`Cascade.Examples.Organization.alias_encoding_violates_disjointness`), while the reference layer
   allows it (`Cascade.Examples.Organization.coref_legal`); so reference is kept out of the organization.
   Whether candidate bearers themselves could be blobs of a finer organization, coherently with
   co-reference, is not decided.
2. **Readings of the unordered product.**  For coinciding entries Harel's source does not fix a reading;
   the set-of-entries reading is formalized and Cascade's meaning refines it exactly; other readings, a
   multiset reading for example, are not formalized.
3. **What an edge says about elements.**  No element-level meaning of `E` is assigned.  Whether some
   uniform element-level reading is adequate is open.
4. **Presentations as higraphs.**  A translation of open presentations into Harel's higraphs with a
   proved route correspondence is not provided.
5. **A directional refinement of organizations.**  `Cascade.ConstituencyCorrespondence` has no direction.
   A notion of refinement — detail added beneath old places, never removed — with its own preservation
   theorem for membership and component questions is not defined.
6. **Necessary reuse conditions.**  The reuse and invalidation contracts are sufficient; sharp conditions
   are open.
7. **Complete settlement.**  Deciding whether a gate is settled by a context is deciding propositional
   validity; a complete exponential checker is not provided.
8. **Progress for inquiry.**  Conditions under which the investigation loop, or the alternatives procedure
   with more fuel, is guaranteed to determine an answer are not stated.
9. **Cyclic coupling.**  A procedure exploiting a cycle's structure — an elimination order of bounded
   width, message passing — with a proved bound is not provided; on native input every coupling is
   answered by the relevance closure's frontier search.
10. **The cost of coupled families.**  Bounds on the closure's search in terms of the structure of the
    coupling, a minimal certificate of apparent coupling, and reuse of the separated guard across
    questions on one input are open.
11. **Nested and correlated quantifiers.**  A question whose compiled formula mentions every description
    has a relevance closure containing every description that can satisfy it; an exact procedure that
    exploits the quantifier's structure, as the description-count interval does for top-level unary and
    qualified quantifiers, is not provided.
12. **Distinct bearers.**  Counting distinct bearers needs a quotient of descriptions by co-reference, an
    account of presence and existence, and of unreferred bearers.
13. **Needs that come from no slot.**  The supply a joint question needs is semantic for domain slots and
    judged as written for type content, role bindings and typing entries
    (`Form.Joint.JInput.nonSlotNeeds`).  An idle conjunct that names an undeclared description or an
    uninterpreted membership is refused (`Form.JointPotentialDemo.malformed_written_form`,
    `Form.JointPotentialDemo.membership_written_form`).  Whether an analogous semantic standard for these
    needs is coherent — they are defects of the declarations, not readings a contract bounds — is open.
14. **Contract-relative essentiality.**  An instance is essential when changing its reading alone changes a
    member's contribution, the other instances' readings ranging over all valuations.  So an instance can be
    needed — and its fidelity required — although no reading respecting the other contracts lets it matter
    (`Form.JointPotentialDemo.needed_not_contract_relative`, `Form.JointPotentialDemo.conservative_unfaithful`).
    A notion of essentiality relative to the other contracts would answer such inputs; whether it can be
    made non-circular (fidelity is itself defined at the essential instances) and kept representation
    independent is open.
15. **The cost of joint adequacy.**  An exact adequacy procedure that avoids expanding the slot instances
    read under each reference assignment, or a proof that none can in general, is not provided.
16. **The size of a gated world question.**  The world part of a gated stand-in search is the unfolding of
    the gated walks within the bound; parallel gated edges multiply it.  A formula with shared
    subformulas, or a search that does not compile the walks into one formula, is not provided.
17. **Admission cost on shared containment.**  A polynomial exact form of `Cascade.Input.checkWF` for the
    polar, `which` and organization settings — as `Combined.Public.wfC` is for requests and stand-ins — is
    not provided.
18. **Per-report retraction.**  Retraction is by source; undoing one report of a source with several
    reports needs an operation that is not provided.
