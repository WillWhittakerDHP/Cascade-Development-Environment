# CE-22 architect-13: Combined.Public `T` declarations against the `Ops` direct route (COMPARE, then CRITIQUE)

## 1. Provenance
- Release 1.0.1, build `1.0.1+lean4.36.0-1657eb89fad5eb75`; source archive sha256 `aef6620e96a7dbc78199450a1b856832f9192e8dc6952d851bb476fb7e968bf2`, native manifest `385de38018e0bcf059cffccc200704bda87460ff3b932054d06386cabc6188e6`.
- Reference index CASCADE-REF-INDEX-1, generated 2026-12-07T20:33:22Z (served; every `trace_dependencies` call below returned `complete: true, truncated: false`).
- File digests (source_read): Combined/Public.lean `533f3a56…` (3548 l.), Combined/PublicClass.lean `4f02b617…` (54 l.), Combined/Request.lean `9660499b…` (134 l.), Combined/Reach.lean `885ab834…` (236 l.), Combined/CostAudit.lean `c373425c…` (58 l.), Ops/Direct.lean `3e4d1c32…` (779 l.), Ops/Certified.lean `cabaef08…` (1924 l.).
- Research memory: not consulted (no memory head pinned). Date 2026-12-15.
- `inspect_definition` timed out (60 s) on every attempt (Ops.ClassOK, Ops.possible_iff, Ops.prepC, Combined.Public.runT), so line numbers come from `source_read` windows, counted by hand. `~` marks a line counted from the far end of a window (±3).

## 2. Declarations (full names, module, lines, role)
| T side | lines | Ops side | lines | relation (§6) |
|---|---|---|---|---|
| Combined.es2T (Combined.Request) | 33 | Ops.es2 | 269 | different view: `tcone` replaces `cone` |
| Combined.Public.gdsT / UT / cgT / cesT / occT | 45/49/52/54/69 | Ops.gds / Uof / cgOf / ces / occ | 272/283/285/288/312 | copy, σ |
| Combined.Public.routeT := routeGCap … (es2T) (cgT) | 57 | Ops.route (reach/bMeetC on ces, ℓ rounds) | 297 | different computation (min ℓ n rounds) on a different view |
| Combined.Public.routeOptT / ansAtT | 59/65 | Ops.routeOpt / ansAt | 299/308 | copy, σ |
| Combined.Public.ClassT | 77–83 | Ops.ClassOK | 319–325 | different class (fixed, iso on es2T/gdsT); ClassOK ⊆ ClassT proved |
| Combined.Public.rAnswer_eq_ansAtT | ~151–173 | Ops.rAnswer_eq_ansAt | ~514–536 | copy, σ + one bridge lemma swapped |
| Combined.Public.possible_iffT | 176–191 | Ops.possible_iff | 539–554 | copy, σ |
| Combined.Public.yesTestT/noTestT/evalPossT/DPlan.OKT | 200/204/209/217 | Ops.yesTest/noTest/evalPoss/DPlan.OK | 576/~580/~585/~682 | copy, σ |
| Combined.Public.occT_lt, routeT_mono, routeOptT_mono, extremesT_yes/no | 226–267 | Ops.occ_lt, route_mono, routeOpt_mono, extremes_yes/no | ~645–680 | copy, σ (routeT_mono unfolds routeGCap) |
| Combined.Public.evalPossT_correct | 274–~361 | Ops.evalPoss_correct | ~690–777 | copy, σ |
| Combined.Public.prepT (+ isoBH) | 428–480 | Ops.prepC (+ isoB) | 351–~401 | copy with 3 named substitutions (cone stage, iso binding, feas charge) |
| Combined.Public.rdTOf, rdT_K, rdT_es1, rdT_regs, rdT_Sx_get, … | 486–516 | Ops.rdOf, rd_K, rd_es1, rd_regs, rd_Sx_get, … | ~417–476 | copy, σ' (prepC↦prepT) |
| Combined.Public.rdT_es2 | 524 | Ops.rd_es2 | ~478 | first non-transferring step of rd_* |
| Combined.Public.classBT_sound | ~640 | Ops.classB_sound | (Certified) | copy; reuses Ops.classB directly |
| Combined.Public.selectT | 2242–2253 | Ops.selectC | 903–914 | copy, cost-accounting substitutions |
| Combined.Public.TOut | 2295–2300 | Ops.RunResult | 960–968 | different outcome contract (+ `blocked`) |
| Combined.Public.runCore + runT | 2315–2336, 2341–2353 | Ops.runC | 1068–1093 | different pipeline (admission stage, shapeT/paramsT, guarded certificates, capped solve) |
| Combined.Public.PubOut / pubOf / publicT | 3124–3137 / 3144–3149 / 3152–3154 | none | – | genuinely new (allowance normalisation, outsideDirect shape/cls, resourceRefused classDecided) |
| Combined.linkSem_iff_routeG (Request) | 54–~97 | Ops.linkSem_iff_route | 377–~418 | copy; one inference differs (l.69 vs l.393) |
| Combined.Public.classT_of_classOK (PublicClass) | ~44–51 | – | – | bridge ClassOK ⇒ ClassT |

Ops declarations used unchanged by the T route (read in the proof and body texts of Public.lean; not separately computed): Ops.solveC (applied to `shR n sh`, l.~661), Ops.classB, Ops.Ready, Ops.Selection, Ops.DPlan, Ops.choices, Ops.mem_choices, Ops.presupOK, Ops.presupOK_iff, Ops.anyNat, Ops.anyNat_iff, Ops.compile_correct, Ops.compile_occ_lt, Ops.cg_mono, Ops.maskW/maskW_bit/maskW_lt, Ops.nub/mem_nub, Ops.gateVars, Ops.es1, Ops.regList, Ops.Reg, Ops.shapeOf_spec, Ops.traceC, Ops.union_regs_get, Ops.cbT_eq, Ops.regEntry_val, Ops.gateVarsT_eq, Ops.allowedT_eq, Ops.settledT_eq, Ops.fbT_fun, Ops.isoB (in the proof of rdT_isoOK), Ops.solveBound, Ops.routeW, Ops.cap, mkWorld_* lemmas.

## 3. Edges

```json
{
  "extracted": [
    {"id":"x1","from":"Combined.Public.possible_iffT","to":"Ops.possible_iff","kind":"statement","call":"compare_unfolded(a=Ops.possible_iff,b=Combined.Public.possible_iffT,depth=0): same_structure true, renamed [ClassOK→ClassT, Uof→UT, ansAt→ansAtT], definitionally_equal false"},
    {"id":"x2","from":"Combined.Public.evalPossT_correct","to":"Ops.evalPoss_correct","kind":"statement","call":"compare_unfolded(depth=0): same_structure true, renamed [ClassOK→ClassT, DPlan.OK→DPlan.OKT, evalPoss→evalPossT], definitionally_equal false"},
    {"id":"x3","from":"Combined.Public.ClassT","to":"Ops.ClassOK","kind":"statement","call":"compare_unfolded(depth=2): signatures definitionally equal (bodies not compared)"},
    {"id":"x4","from":"Combined.Public.routeT","to":"Combined.routeGCap","kind":"body","call":"source_read Combined/Public.lean l.57"},
    {"id":"x5","from":"Combined.Public.rAnswer_eq_ansAtT","to":"Combined.linkSem_iff_routeG_cap","kind":"proof","call":"trace_dependencies(Combined.linkSem_iff_routeG_cap, used_by): rAnswer_eq_ansAtT in_value"},
    {"id":"x6","from":"Ops.rAnswer_eq_ansAt","to":"Ops.linkSem_iff_route","kind":"proof","call":"source_read Ops/Direct.lean l.~527"},
    {"id":"x7","from":"Combined.linkSem_iff_routeG","to":"Combined.gwalk_tcone_iff","kind":"proof","call":"source_read Combined/Request.lean l.69"},
    {"id":"x8","from":"Ops.linkSem_iff_route","to":"Reduce.gwalk_cone_iff","kind":"proof","call":"source_read Ops/Direct.lean l.393"},
    {"id":"x9","from":"Combined.Public.prepT","to":"tconeP / clampL / isoBH","kind":"body","call":"source_read Combined/Public.lean l.428–480"},
    {"id":"x10","from":"Ops.prepC","to":"coneBMC / isoB","kind":"body","call":"source_read Ops/Certified.lean l.351–401"},
    {"id":"x11","from":"Combined.Public.runCore","to":"Ops.solveC","kind":"body","call":"source_read Combined/Public.lean l.2334"},
    {"id":"x12","from":"Combined.Public.runCore","to":"Ops.classB","kind":"body","call":"source_read Combined/Public.lean l.2325"},
    {"id":"x13","from":"Combined.Public.runCore","to":"Combined.Public.selectT","kind":"body","call":"source_read l.2329"},
    {"id":"x14","from":"Combined.Public.classT_of_classOK","to":"Ops.ClassOK","kind":"statement","call":"trace_dependencies(Ops.ClassOK, used_by): in_type true"},
    {"id":"x15","from":"Ops.evalPoss_correct","to":"Ops.possible_iff","kind":"proof","call":"trace_dependencies(Ops.possible_iff, used_by, transitive): 3 users, all in Ops.Direct/Ops.Certified"},
    {"id":"x16","from":"Ops.runC_answered","to":"Ops.runC","kind":"statement","call":"trace_dependencies(Ops.runC, used_by, transitive): count 3 (runC_answered, runC_answered_wordRange, runC_work_le)"},
    {"id":"x17","from":"Ops.runC","to":"Ops.prepC","kind":"body","call":"trace_dependencies(Ops.prepC, used_by): 10 users, all Ops.Certified"},
    {"id":"x18","from":"Ops.runC","to":"Ops.selectC","kind":"body","call":"trace_dependencies(Ops.selectC, used_by): 8 users, all Ops.Certified"},
    {"id":"x19","from":"Cascade.Answer.requestDirect_agree","to":"Combined.Public.publicT_answered","kind":"proof","call":"trace_dependencies(Combined.Public.possible_iffT, used_by, transitive): distance 5, count 104"},
    {"id":"x20","from":"Cascade.Standin.HandoffExec.sideAsk_spec","to":"Combined.Public.publicT_answered","kind":"proof","call":"same call, distance 5"},
    {"id":"x21","from":"Form.sideAskW_work_le","to":"Combined.Public.publicT_work_le","kind":"proof","call":"same call, distance 6"},
    {"id":"x22","from":"Cascade.Answer.requestDirectExec","to":"Combined.Public.publicT","kind":"body","call":"trace_dependencies(Combined.Public.publicT, used_by): 19 users"},
    {"id":"x23","from":"Cascade.Standin.HandoffExec.sideAsk","to":"Combined.Public.publicT","kind":"body","call":"same call"},
    {"id":"x24","from":"Form.sideAskW","to":"Combined.Public.publicT","kind":"body","call":"same call"},
    {"id":"x25","from":"Combined.Public.runT","to":"(users)","kind":"body","call":"trace_dependencies(Combined.Public.runT, used_by): 25 users, all Combined.Public"},
    {"id":"x26","from":"Combined.Public.prepT","to":"(users)","kind":"body","call":"trace_dependencies(Combined.Public.prepT, used_by): 17 users, all Combined.Public"},
    {"id":"x27","from":"Combined.Public.classT_of_classOK","to":"(users)","kind":"proof","call":"trace_dependencies(classT_of_classOK, used_by): count 0"},
    {"id":"x28","from":"Combined.route_eq_routeG","to":"Ops.route","kind":"statement","call":"source_read Combined/Request.lean l.43 (proof rfl)"}
  ],
  "interpreted": [
    {"id":"i1","from":"Combined.Public.possible_iffT","to":"Ops.possible_iff","relation":"shares-argument","evidence":"argued","argument":"§5 P1","rests_on":["x1","x5","x6"]},
    {"id":"i2","from":"Combined.Public.evalPossT_correct","to":"Ops.evalPoss_correct","relation":"shares-argument","evidence":"argued","argument":"§5 P1","rests_on":["x2"]},
    {"id":"i3","from":"Combined.linkSem_iff_routeG","to":"Ops.linkSem_iff_route","relation":"separated-by","evidence":"argued","argument":"§5 P2 (cone lemma gwalk_tcone_iff vs gwalk_cone_iff; the rest is shared)","rests_on":["x7","x8"]},
    {"id":"i4","from":"Combined.Public.ClassT","to":"Ops.ClassOK","relation":"common-generalization","evidence":"proved","argument":"§5 P3 (classT_of_classOK in the release); strictness argued only","rests_on":["x3","x14"]},
    {"id":"i5","from":"Combined.Public.prepT","to":"Ops.prepC","relation":"shares-argument","evidence":"argued","argument":"§5 P4","rests_on":["x9","x10"]},
    {"id":"i6","from":"Combined.Public.selectT","to":"Ops.selectC","relation":"shares-argument","evidence":"argued","argument":"§5 P5","rests_on":["x13"]},
    {"id":"i7","from":"Combined.Public.runT","to":"Ops.runC","relation":"separated-by","evidence":"argued","argument":"§5 P6 (admission stage, outcome contract)","rests_on":["x11","x12","x13"]},
    {"id":"i8","from":"Combined.Public.routeT","to":"Ops.route","relation":"separated-by","evidence":"argued","argument":"§5 P7 (view and round count; cap invariance itself is shared, Combined.route_cap)","rests_on":["x4","x28"]},
    {"id":"i9","from":"Combined.routeG","to":"Combined.Public.routeT","relation":"common-generalization","evidence":"argued","argument":"§6 C1 (existing abstraction not used by routeT)","rests_on":["x4","x28"]},
    {"id":"i10","from":"Ops.runC","to":"(release consumers)","relation":"does-not-need","evidence":"computed","argument":"§5 P8","rests_on":["x15","x16","x17","x18"]}
  ]
}
```

## 4. Reproduce
- `source_read(path=…, start_line, end_line)` windows of ≤500 lines on the seven files of §1 (Public.lean 1–760, 2100–2420, 3100–3420; Direct.lean 1–779; Certified.lean 345–505, 860–1110; Request.lean 1–134; Reach.lean 1–60; PublicClass.lean 1–54; CostAudit.lean 1–45).
- `compare_unfolded` on (Ops.possible_iff, Combined.Public.possible_iffT, depth 0), (Ops.evalPoss_correct, Combined.Public.evalPossT_correct, depth 0), (Ops.ClassOK, Combined.Public.ClassT, depth 2).
- `trace_dependencies(method="index")`: used_by of Combined.Public.prepT; Combined.Public.possible_iffT (transitive, limit 400); Ops.possible_iff (transitive); Ops.runC (transitive); Ops.selectC; Ops.prepC; Combined.Public.publicT; Combined.Public.runT; Ops.ClassOK; Combined.Public.classT_of_classOK; Combined.linkSem_iff_routeG_cap.
- `search_theorems(query="es2T")`, `("routeG")`, `("gwalk_tcone_iff")`.

## 5. Interpretation
**P1 (argued; statements computed).** The answer-field cluster is a copy under the substitution σ = {Ops.es2↦Combined.es2T, gds↦gdsT, Uof↦UT, cgOf↦cgT, ces↦cesT, occ↦occT, route↦routeT, routeOpt↦routeOptT, ansAt↦ansAtT, ClassOK↦ClassT, yesTest/noTest/evalPoss/DPlan.OK ↦ …T}. `compare_unfolded` reports the statements of possible_iff / possible_iffT and evalPoss_correct / evalPossT_correct as the same term up to exactly the renamings listed (x1, x2). Reading the proofs: mem_UT, UT_fbs, agree_worldT, agree_mkT, possible_iffT, occT_lt, extremesT_*, evalPossT_correct are the Ops proofs with σ applied, line for line. The one step that does not carry over is in rAnswer_eq_ansAtT (`hbody`, l.~164): `rw [linkSem_iff_routeG_cap …]; unfold routeOptT routeT` in place of Ops' `rw [linkSem_iff_route …]; unfold routeOpt` (Direct l.~527). routeT_mono differs only by `unfold routeT routeGCap`, a change of packaging with the same argument.

**P2 (argued).** One level down, Combined.linkSem_iff_routeG (Request l.54) is Ops.linkSem_iff_route (Direct l.377) with the compilation made a parameter `cg` and one inference replaced: `gwalk_tcone_iff haS hzT hk2` (Request l.69, and the converse at ~l.92) for `gwalk_cone_iff haS hzT hk2` (Direct l.393, ~l.414). The two lemmas are used with the same arguments (the endpoint memberships in the two candidate regions and the length bound). So the **first inference that does not transfer** in the whole semantic cluster is the cone-transport step: `GWalk W n es1 k a z ↔ GWalk W n (view) k a z` for endpoints in the regions. The cap step (routeG_cap, Reach) comes after it and holds for Ops.route as well (Combined.route_cap, named in Reach's header).

**P3 (proved in the release; strictness argued).** ClassT differs from ClassOK only in `fixed` and `iso`, which range over es2T/gdsT rather than es2/gds (Public l.77–83 vs Direct l.319–325). The signatures are definitionally equal (x3), which says nothing about the bodies. `Combined.Public.classT_of_classOK` (PublicClass) proves ClassOK ⇒ ClassT, using es2T ⊆ es2 (`es2T_sub_es2`) and the antitonicity of `Isolated`. Strictness is not a theorem: `Combined.classFixed_view_dependence` shows only that the gate descriptions inspected differ on `diamond99`, not that some input lies in ClassT and outside ClassOK. This is a real semantic difference: the class depends on the view.

**P4 (argued).** prepT (Public l.428–480) is prepC (Certified l.351–401) with three substitutions, which its own docstring names (§3 header) and which I confirmed against the body: (a) `coneBMC n e1 Sx Ty sh.ℓ` ↦ `tconeP n e1 Sx Ty (clampL n sh.ℓ)`, plus a clamp charge `lc0 = ⟨clampL n sh.ℓ, 1⟩`; (b) `isoB` ↦ `isoBH`, the same value with a different cost under call-by-value; (c) the feasibility charge gains `+ (I.nDesc + 1)`. All other lets and charges are identical. In the rd_* cluster everything carries over under prepC↦prepT, rdOf↦rdTOf except **rd_es2 → rdT_es2** (l.524). Ops closes it with `coneBMC_eq … ; rfl`; T needs `tconeP_val`, `tconeC_eq` and `es2T_clamp`. Every later rdT_* lemma (gds, U, ces, occ, fbs, fixOK, isoOK) depends on rdT_es2, so this is the first step that does not transfer. Two of the substitutions, (b) and (c), are corrections to charges, not changes of view. The prepT docstring says the `isoW` charge of Ops "would not cover" the unbound inner list (by inspection). The CostAudit table lists the remaining annotation charges.

**P5 (argued).** selectT (l.2242–2253) is selectC (l.903–914) with: `routeW n sh.ℓ` (unbounded Nat) ↦ the expression `routeWE n R` with R = min(clampL ℓ) n; `.satC` ↦ `gsat` over `solveE'`; and an added list-length charge `lw`. The plan logic `ext := small && rd.unate && decide (ce ≤ cv)` is identical, and selectT_ok and selectT_masks have verbatim proofs. The first step that does not transfer is **selectC_cert** (`split <;> rfl`) → selectT_cert (it needs gsat_val, solveE'_eval and routeWE_eval). The difference is in cost accounting only.

**P6 (argued).** runT/runCore against runC is not a copy with substitutions. runT adds an admission stage (`admT`: Prep.prepare's need list, giving `TOut.blocked`) and uses `shapeT` and `paramsT`. Its preflight is `gsat (preTE … R1)`, not `(preE … (prepBound p)).satC`, and `gAdd` replaces `satAdd`. The solve runs on `shR n sh`, which caps the reach rounds. The order of stages (preflight → prep → class → select → solve) is the same as runC's and is reused deliberately (docstring l.2302–2314). TOut = RunResult + `blocked`. PubOut (l.3124) adds a different outcome contract: an allowance normalised to `cap-1`, `outsideDirect shape|cls`, and `resourceRefused … classDecided`. The answered theorem also changes. runC_answered bounds work by C ≤ B. publicT_answered gives work ≤ C ≤ B for the answered case, and publicT_work_le gives work ≤ max B prefixBound for every call.

**P7 (argued).** routeT = routeGCap I sh (es2T I sh) (cgT I sh) is a different computation from Ops.route: a different edge list, and min ℓ n reach rounds. Its value agrees with the uncapped route by routeG_cap. Combined.routeG, the existing abstraction "body of Ops.route with its two inputs made explicit" (Request l.37, with route_eq_routeG := rfl at l.43), is *not* what routeT is built from. routeT is built on routeGCap.

**P8 (computed).** Downstream: the Ops warrant chain is closed inside Ops. Its users are possible_iff → evalPoss_correct → runC_answered → runC_work_le (3 transitive users). runC has 3 users, prepC 10 and selectC 8, all in Ops.Certified. The only edge leaving Ops is Ops.ClassOK → Combined.Public.classT_of_classOK, which itself has 0 users. The T chain is live: possible_iffT has 104 transitive users. They leave Combined.Public only through publicT_answered (to Cascade.Answer.requestDirect_agree and Cascade.Standin.HandoffExec.sideAsk_spec, distance 5) and publicT_work_le (to Form.sideAskW_work_le, distance 6). From there they reach Cascade.Answer.requestDirectRoute, Cascade.AskSetting.request, Cascade.askWith and Cascade.ask (distance 9–10), Cascade.Ask's soundness theorems, Cascade.Examples.SuppliedLanding, Cascade.AskScoped and Audit (distance 10–12). The computation leaves through publicT only, used by Cascade.Answer.requestDirectExec, Cascade.Standin.HandoffExec.sideAsk and Form.sideAskW. runT has 25 users and prepT 17, all in Combined.Public. The chokepoints are publicT, publicT_answered and publicT_work_le.

## 6. Findings (CRITIQUE)
**C1. A view-generic answer field (recommended).** State Ops.Direct's transport-and-answer development once, over a view given by an edge list `es`, a compilation `cg`, a variable list `U` and a bridge hypothesis. Then Ops.possible_iff/evalPoss_correct and possible_iffT/evalPossT_correct become instances. The existing abstraction Combined.routeG goes halfway (it abstracts `cg`). Combined.linkSem_iff_routeG still fixes the view to es2T, and so it is itself a copy (P2). Cost: about 15 theorems re-proved once in generic form, with the eight Ops/T copies reduced to one-line instances. Exposure is small (P8): Ops' copies have 3 users; the T theorems' statements would stay as they are (instances), so the 104 downstream users need no change. The distinction that must survive is that **the class depends on the view** (P3). The generic class must take `es`, and ClassOK and ClassT must remain distinct instances, not be merged.
**C2. A view-parametric preparation (conditional).** prepC and prepT could share one body, parameterised by the cone stage and the iso implementation; the rd_* value lemmas could then be shared up to the es2 lemma. The cost is that the charges must stay per instance, because the CostAudit standing of each charge differs (P4, CostAudit §2). A shared skeleton with separate work theorems is acceptable. A shared work bound is not. If Ops.prepC is kept, back-port the two charge corrections, (b) isoBH and (c) the `List.range` cells, or record that Ops.prepC_work_le is relative to charges known to under-count. As things stand, the corrections exist only in the copy.
**C3. Keep runT/TOut/PubOut separate.** Their difference is an outcome contract and an admission stage, not a substitution (P6). Organising them around a shared run skeleton would couple the two contracts for no gain.
**C4. The Ops certified pipeline has no consumers** (P8). Either restate Ops.runC as the cone-`C` instance of the C1/C2 skeleton, or mark it as a reference implementation. Retiring it would expose nothing in compiled references; research-memory citations were not checked.

## 7. Coverage
- `inspect_definition` timed out throughout, so there are no `type_refs`/`value_refs` split listings. The proof-edge claims in P1–P5 come from reading the source, not from an instrument, except where a trace call is cited.
- The `compare_unfolded` results are statement-level only. It was not run for prepC/prepT or selectC/selectT: definitions are compared by signature only, which settles nothing about bodies.
- Research memory, experimental Lean and workspaces were not consulted. Combined/Op.lean was located only through search_theorems (gwalk_tcone_iff); I did not read it.
- Lines marked `~` are counted by hand (±3).

## 8. Directions
- **Formalizer (C1).** Define, in a new module above Ops.Direct and Combined.Request, `routeV (es) (cg) (ℓ) b c m` (= Combined.routeG with ℓ explicit). Then prove
  `theorem possible_iff_view {es : List GEdge} {cg : Gate → CGate} {U : List (Nat×Nat)} (hcone : ∀ W k a z, a ∈ regList I sh sh.x → z ∈ regList I sh sh.y → k ≤ sh.ℓ → (GWalk W I.org.n (es1 I sh) k a z ↔ GWalk W I.org.n es k a z)) (hU : ∀ e ∈ es, … gateVars ⊆ U) (hfix : ∀ e ∈ es, ∀ d ∈ e.gate.descs, (fb I d).isSome) (hiso : Isolated I (known I) (es.flatMap (·.gate.descs))) … : RPossible σ I r a ↔ …`.
  Done means Ops.possible_iff and Combined.Public.possible_iffT are each one-line instances (hcone := gwalk_cone_iff / gwalk_tcone_iff), with standard axioms only.
- **Formalizer (P3).** State strictness as a theorem: an explicit `(S, I, r, sh, h)` with `ClassT` and `¬ ClassOK`, built from `diamond99`.
- **Archivist.** Relate possible_iffT and evalPossT_correct to their Ops counterparts as "same argument, the view substituted". Do not merge them: the classes differ (P3). Record the rd_es2 / selectC_cert steps as the points where the copies diverge.
- **Critic.** Attack the claim: "apart from the cone-transport lemma (gwalk_cone_iff ↦ gwalk_tcone_iff) and the cap step, every inference of Ops.possible_iff and Ops.evalPoss_correct transfers to the T view under σ."
- **Teacher.** Start at publicT (the live entry) and draw two spines. The computation spine is publicT → runT → runCore → prepT/selectT/Ops.solveC. The warrant spine is publicT_answered → runT_answered → runCore_answered → evalPossT_correct → possible_iffT → rAnswer_eq_ansAtT → linkSem_iff_routeG_cap. Then draw Ops.* as the "same argument on a larger view" shadow, joined at the single swapped lemma. The source edges are extracted; the σ-copy relations are interpreted.
