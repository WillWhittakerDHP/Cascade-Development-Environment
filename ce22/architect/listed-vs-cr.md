# listedSpace vs crSpace; listedAdequacy vs slotAdequacy (COMPARE + brief CRITIQUE), CE-22 architect-12

## 1. Provenance
- release 1.0.1, build 1.0.1+lean4.36.0 (index build_id 1.0.1+lean4.36.0-1657eb89fad5eb75)
- source archive sha256 aef6620e96a7dbc78199450a1b856832f9192e8dc6952d851bb476fb7e968bf2; native manifest 385de38018e0bcf059cffccc200704bda87460ff3b932054d06386cabc6188e6
- reference index generated 2026-12-07T20:33:22Z
- files: LEAN/Form/JointSlots.lean sha256 8a307d54...495b; LEAN/Form/JointPotential.lean 9f9db672...fa3b; LEAN/Cascade/Answer/Readings.lean 5663cd9e...9801
- Lean check: ce22/architect/StratumCheck.lean (sha256 17275f81...a15), ok, axioms propext, Classical.choice, Quot.sound
- date 2026-12-15. Memory: card x8bjd7rp rev 7b15536bc7036e2d.

## 2. Declarations (all namespace Form.Joint.JInput unless stated)
- listedSpace (JointSlots): base J.Base; within WithinAll (contracts at every readInsts); cons slotCons under σ; ans jAnsS.
- crSpace (JointPotential): base Potential (∃σ, AdmUnder); within WithinEss (contracts at Essential instances); cons ConsUnder (all constraints); ans jAnsS.
- Cascade.Answer.Readings.Space, .AgreeOn, invariant_iff, invariant_of_verdicts, verdict_of_invariant, verdict_noAdmissible_iff, verdict_determined_iff, contested (Readings.lean): generic theory.
- listedAdequacy / slotAdequacy: decision procedures; SlotAdqOut shared output type (JointSlots).

## 3. Edges
```json
{
 "extracted": [
  {"id":"e1","from":"Form.Joint.JInput.progress_suppliedRelative","to":"Form.Joint.JInput.suppliedRelative_of_listed","kind":"proof","call":"source_read LEAN/Form/JointPotential.lean (1.0.1)"},
  {"id":"e2","from":"Form.Joint.JInput.progress_suppliedRelative","to":"Form.Joint.JInput.progress_listedSupplied","kind":"proof","call":"trace_dependencies(Form.Joint.JInput.listedSpace, used_by, transitive=true)"},
  {"id":"e3","from":"Form.Joint.JInput.progress_crAdequate","to":"Form.Joint.JInput.crAdequate_iff_listed","kind":"proof","call":"source_read LEAN/Form/JointPotential.lean (1.0.1)"},
  {"id":"e4","from":"Form.Joint.JInput.progress_crAdequate","to":"Form.Joint.JInput.progress_listedAdequate","kind":"proof","call":"source_read LEAN/Form/JointPotential.lean (1.0.1)"},
  {"id":"e5","from":"Form.Joint.JInput.slotAdequacy_of_progress","to":"Form.Joint.JInput.progress_suppliedRelative","kind":"proof","call":"trace_dependencies(Form.Joint.JInput.listedSpace, used_by, transitive=true)"},
  {"id":"e6","from":"Form.Joint.JInput.slotAdequacy_of_progress","to":"Form.Joint.JInput.supplied_of_entry","kind":"proof","call":"source_read LEAN/Form/JointPotential.lean (1.0.1)"},
  {"id":"e7","from":"Cascade.Answer.jointInquiry_agree","to":"Form.Joint.JInput.progress_crAdequate","kind":"proof","call":"trace_dependencies(Cascade.Answer.jointInquiry_agree, uses)"},
  {"id":"e8","from":"Cascade.Answer.jointInquiry_agree","to":"Form.Joint.JInput.progress_suppliedRelative","kind":"proof","call":"trace_dependencies(Cascade.Answer.jointInquiry_agree, uses)"},
  {"id":"e9","from":"Cascade.Answer.jointExec_slotAdequacy","to":"Form.Joint.JInput.slotAdequacy_of_progress","kind":"proof","call":"trace_dependencies(Cascade.Answer.jointExec_slotAdequacy, uses)"},
  {"id":"e10","from":"Cascade.Answer.jointExec_slotAdequacy","to":"Form.Joint.JInput.SlotAdqOut","kind":"statement","call":"trace_dependencies(Cascade.Answer.jointExec_slotAdequacy, uses)"},
  {"id":"e11","from":"Cascade.Answer.jointInquiryRoute","to":"Cascade.Answer.jointInquiry_agree","kind":"body","call":"trace_dependencies(Form.Joint.JInput.listedSpace, used_by, transitive=true)"},
  {"id":"e12","from":"Form.Joint.JInput.listedAdequacy","to":"(used_by: only JointSlots theorems, JointPotentialDemo, JointSlotsDemo.packaging_listed)","kind":"body","call":"trace_dependencies(Form.Joint.JInput.listedAdequacy, used_by, transitive=true) count 18"},
  {"id":"e13","from":"Form.Joint.JInput.relative_of_listed","to":"Form.Joint.JInput.essential_mem","kind":"proof","call":"source_read LEAN/Form/JointPotential.lean (1.0.1)"},
  {"id":"e14","from":"Form.Joint.JInput.crAdequate_iff_listed","to":"Form.Joint.JInput.field_repair","kind":"proof","call":"source_read LEAN/Form/JointPotential.lean (1.0.1)"}
 ],
 "interpreted": [
  {"id":"i1","from":"crSpace.base","to":"listedSpace.base","relation":"separated-by","evidence":"proved","argument":"I1","rests_on":["potential_base","potential_iff","StratumCheck.arch_base_immaterial"]},
  {"id":"i2","from":"crSpace.within","to":"listedSpace.within","relation":"separated-by","evidence":"proved","argument":"I2","rests_on":["e13","relative_of_listed","StratumCheck.arch_essential_least"]},
  {"id":"i3","from":"crSpace.cons","to":"listedSpace.cons","relation":"common-generalization","evidence":"proved","argument":"I3","rests_on":["consUnder_iff_slotCons","StratumCheck.arch_listed_agreeOn"]},
  {"id":"i4","from":"exists_adequate_iff","to":"exists_listedAdequate_iff","relation":"instance-of","evidence":"proved","argument":"F2","rests_on":["StratumCheck.arch_exists_adequate_iff"]},
  {"id":"i5","from":"Cascade.Answer.jointInquiry_agree","to":"Form.Joint.JInput.listedSpace","relation":"warrant","evidence":"computed","argument":"F4","rests_on":["e1","e2","e3","e4","e7","e8"]},
  {"id":"i6","from":"progress_crAdequate","to":"listedSpace","relation":"does-not-need","evidence":"argued","argument":"I5","rests_on":["e3","e4","e14"]},
  {"id":"i7","from":"x8bjd7rp (stratum parameter)","to":"crSpace/listedSpace","relation":"separated-by","evidence":"proved","argument":"F5","rests_on":["i1","i2","StratumCheck.arch_base_immaterial"]}
 ]
}
```

## 4. Reproduce
source_read(LEAN/Form/JointSlots.lean), source_read(LEAN/Form/JointPotential.lean), source_read(LEAN/Cascade/Answer/Readings.lean);
trace_dependencies(Form.Joint.JInput.listedSpace, used_by, transitive=true) [137, complete];
trace_dependencies(Form.Joint.JInput.listedAdequacy, used_by, transitive=true) [18, complete];
trace_dependencies(Form.Joint.JInput.slotAdequacy, used_by) [63, complete];
trace_dependencies(Cascade.Answer.jointInquiry_agree, uses); trace_dependencies(Cascade.Answer.jointExec_slotAdequacy, uses);
lean_check(ce22-0e918e, ce22/architect/StratumCheck.lean).

## 5. Interpretation
I1 (base; proved). Potential ⊆ Base (potential_base); Potential s ↔ Base s ∧ ∃σ ConsUnder s σ (potential_iff). They differ at Base members no reading admits (e.g. a slot constraint `c ∧ ¬c` keeps the whole conjunct out of freeCons; argued). But Base lies between Potential and Frame, so by stratum_insensitive, crSpace with base := Base has the same Relative readings and fields (StratumCheck.arch_base_immaterial, proved). The base difference is therefore immaterial for the cr standard.
I2 (within; proved one direction, separation argued/cited). WithinAll ⇒ WithinEss because Essential ⊆ readInsts (essential_mem; used in relative_of_listed). Not conversely: WithinEss is silent at read-but-inessential instances and vacuous at Base∖Potential (the `hne` step of stratum_insensitive). Essential is the least "sufficient" site set (arch_essential_least, proved); readInsts is a sufficient set (sameOut_of_read). Separating instances: Form.JointSlotsDemo.packaging_listed and the conservative-gap demos (cited by docstring; not inspected).
I3 (cons; proved). ConsUnder (all constraints) vs slotCons-only: coincide on Base (consUnder_iff_slotCons), hence on the stratum of both; listedSpace AgreeOn (Base, WithinAll, crSpace.cons, crSpace.ans) (arch_listed_agreeOn).
I4 (ans; definitional). Both `fun s σ => J.jAnsS s q σ`: identical.
I5 (necessity of listed route; argued). progress_crAdequate passes through crAdequate_iff_listed + progress_listedAdequate because Book I's Entry.invariant quantifies over readings within at all read instances (Within), while crSpace readings are only WithinEss. The bridge is repair: replace M off essential instances by slotSem (repairBy), which is faithful there by he.faithful. This needs only "supplied faithful at every read instance of an admissible member", not the listed space as an object; a direct proof would repeat field_repair's argument inside crSpace.

## 6. Findings
F1 field table: base differs (proved immaterial for cr), within differs (the real difference), cons coincide on stratum, ans identical.
F2 parallel pairs (same argument at the two spaces): jVerdict_eq_listed/jVerdict_eq; jVerdict_of_listedAdequate/jVerdict_of_adequate; exists_listedAdequate_iff/exists_adequate_iff; listedPossibleP_has/possibleP_has; listedPossibleP_eq/possibleP_eq; mem_listedContested/mem_contested; listedContested_nil_iff/contested_nil_iff; listedAdequacy_supplied/slotAdequacy_supplied; *_sound; *_unfaithful; *_unresolved (cr adds latitude); *_complete; *_answers_iff; *_decides; listedAdequacy_noAdmissible/adequate_noAdmissible; listedAdequacy_determined/adequate_determined; listed_rule_verdict/rule_verdict; listedUnfaithfulInsts_nil_iff/unfaithfulInsts_nil_iff; mem_listedUnfaithfulInsts/mem_unfaithfulInsts; listedWhere/essWhere (+mem_); base_supply/potential_supply; listed_field_congr_open/field_congr_open; listedAdequacy_of_progress/slotAdequacy_of_progress (different proofs).
Already generic Space consequences: exists_* (arch_exists_adequate_iff, proved), jVerdict_of_* , *_noAdmissible/*_determined (verdict_*_iff), *contested_nil_iff given mem (invariant_iff), contested part of *_unresolved (Space.contested), *_rule_verdict. Not generic: *B_iff (expansion), procedures' gates.
F3 first non-transferring inference (JointPotential file order): potential_iff_family (stratum = union of families) — for listedSpace only "family ⊆ Base" holds. First consequential: crSpace_congr/crSpace_repackage (space a function of constraint meaning) — false for listedSpace (packaging_listed); JointSlots only gets family/field invariance (listed_repackage_family/field). In the procedure: withinLf_iff (WithinAll is a finite conjunction over readInsts) has no WithinEss analogue; slotAdequacy substitutes WithinK + Coherent via fillEss (possible_at, forced_at) and decides Essential by essLf (essential_iff_sel, essLf_iff, which needs hb : Base). Vice versa: listed_pointwise_of_entry does not transfer (I5).
F4 downstream: Cascade.Answer.Joint and Cascade.Ask use slotAdequacy, SlotAdqOut, CRAdequate, SuppliedRelative; listedAdequacy is used by no Cascade.Answer/Ask declaration (only demos). But jointInquiry_agree (→ jointInquiryRoute → jointRoutes → Cascade.Ask) and jointExec_slotAdequacy (via slotAdequacy_of_progress) are proved through the listed standard: progress_suppliedRelative = suppliedRelative_of_listed ∘ progress_listedSupplied; progress_crAdequate = crAdequate_iff_listed ∘ progress_listedAdequate. listedSpace transitive used_by: 137 decls, reaching Cascade.ask and Audit.
F5 x8bjd7rp: a stratum parameter alone does not suffice. With crSpace's within, the stratum is immaterial anywhere in [Potential, Frame] (proved), and Base is in that interval; so (Base vs Potential) cannot be what separates the standards. They differ in the within-site set (readInsts vs Essential). A common theory needs parameters (B, I) with I(s) a sufficient site set (agreement on I ⇒ SameOut); Essential is the least such (proved). Also the card's "AgreeOn declared in Form.JointPotential" is imprecise: AgreeOn is in Cascade.Answer.Readings; only AgreeOn.possible_iff/forced_iff are declared in JointPotential.

CRITIQUE (brief)
C1 missing generic lemma: Space.exists_adequate_iff (done here as arch_exists_adequate_iff) and a generic "decider" lemma: three Boolean tests exact for Possible/Forced/¬Relative ⇒ sound/complete/answers_iff/decides. Would collapse ~10 pairs in F2.
C2 dependency direction: Book I's route warrant for slotAdequacy goes through the restricted listed standard. A direct progress_crAdequate (repair inside crSpace) would let the release drop JointSlots' listed machinery from the closure of Cascade.Ask; only SlotAdqOut, Base/freeCons, readInsts, expansion helpers would remain needed. Distinction to keep: listed standard is restricted/presentation-sensitive.
C3 do not merge on "stratum": the proposed refactor must carry the site set, else it erases the presentation-sensitivity that packaging_listed exhibits.

## 7. Coverage
Demo separations (packaging_listed, conservative_unfaithful, idle_rival_refuses) cited from docstrings, not inspected. No compare_unfolded run. No experimental Lean. Transitive closure of listed-free alternative not measured.

## 8. Directions
Formalizer: (a) `theorem Cascade.Answer.Readings.Space.exists_adequate_iff (S : Space X Sig Ans) (M0) : (∃ v, S.Relative M0 ∧ ∀ M, S.Relative M → S.verdict M = v) ↔ S.Relative M0 ∧ S.Invariant` (done in workspace). (b) direct `progress_crAdequate` not referencing listedSpace (done = trace shows no listedSpace). (c) parametric site-set space `siteSpace (B) (I : JSit → String × List Nat → Prop)` with listedSpace/crSpace as AgreeOn-instances and a conservativity theorem for I ⊆ I' sufficient.
Archivist: annotate x8bjd7rp: stratum parameter insufficient (F5), with StratumCheck evidence; do not consolidate on stratum alone.
Critic: attack "Base vs Potential is immaterial for crSpace's within, so the standards differ only in the within site set".
Teacher: draw the four Space fields as a table; spine: Space (generic) → two instances; edge carrying the idea = within (readInsts vs Essential); the base difference is packaging for cr.
