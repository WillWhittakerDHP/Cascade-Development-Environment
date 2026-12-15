"""Writes ce22/structure.json (CE-22, investigator-23). The data are transcribed from the instrument
outputs named in each edge's `call` and in `reproduce`; this script only assembles them."""
import json
C='CE-22'; P='investigator-23'
def ins(n): return f'inspect_definition(name="{n}")'
def src(p): return f'source_read(path="{p}")'
R1='lean_check(files=["ce22/MeasureAsk.lean"])'
R3='lean_check(files=["ce22/MeasureLib.lean"])'
R6='lean_snippet(R6 scan of Inquiry.Locality/Apparent/Closure)'
W='LEAN/Cascade/Answer/Which.lean'; IW='LEAN/Inquiry/Which.lean'; AK='LEAN/Cascade/Ask.lean'; CK='LEAN/Cascade/Checked.lean'
X=[]
def x(f,t,k,call): X.append({"id":f"X{len(X)+1}","from":f,"to":t,"kind":k,"call":call})
A='Cascade.Answer.'
for t in ['Inquiry.whichOK','Cascade.Input.checkWF',A+'whichExec',A+'WhichCorrect']: x(A+'whichStatus_agree',t,'statement',ins(A+'whichStatus_agree'))
for t in [A+'closureStatus_verdict',A+'statusExec_correct','And.left']: x(A+'whichStatus_agree',t,'proof',ins(A+'whichStatus_agree'))
for t in ['Cascade.FinHigraph.acyclicCheck','Cascade.semanticAnswer','Inquiry.closureRun']: x('Inquiry.closureRun_sound',t,'statement',ins('Inquiry.closureRun_sound'))
x('Inquiry.closureRun_sound','Inquiry.closureCore_sound','proof',ins('Inquiry.closureRun_sound'))
for t in ['Inquiry.closureRun_sound','Inquiry.closureCore_none_verdict']: x('Inquiry.closureRun_complete',t,'proof',ins('Inquiry.closureRun_complete'))
x('Cascade.ask_sound_which','Cascade.ask','statement',ins('Cascade.ask_sound_which'))
x('Cascade.ask_sound_which','Cascade.askWith_sound_which','proof',ins('Cascade.ask_sound_which'))
TD='trace_dependencies(name="Cascade.CheckedInput.askWhich", direction="uses")'
for t in [A+'Setting.which',A+'dispatch','Cascade.AskPolicy.toSearchPolicy','Cascade.Reply.which','Cascade.CheckedInput.validateWhich']: x('Cascade.CheckedInput.askWhich',t,'body',TD)
for t in ['Cascade.AskPolicy','Cascade.Reply']: x('Cascade.CheckedInput.askWhich',t,'statement',TD)
UB='trace_dependencies(name="Cascade.Answer.WhichCorrect", direction="used_by")'
x('Cascade.CheckedInput.askWhich_eq',A+'WhichCorrect','proof',UB)
x('Cascade.ask_sound_which',A+'WhichCorrect','statement',UB)
x(A+'closureStatus','Inquiry.closureRun','body',src(W))
x(A+'closureStatus','Inquiry.withWhich','body',src(W))
x(A+'whichExec',A+'statusExec','body',src(W))
x(A+'whichExec',A+'statusList','body',src(W))
x(A+'closureStatus_verdict','Inquiry.closureRun_sound','proof',src(W))
x(A+'closureStatus_verdict','Inquiry.possible_whichQ_iff','proof',src(W))
x(A+'whichReference_agree',A+'status_verdict_eq','proof',src(W))
x(A+'status_verdict_eq','Inquiry.checkWF_withWhich','proof',src(W))
x('Inquiry.possible_whichQ_iff','Inquiry.admissible_withWhich_iff','proof',src(IW))
x('Inquiry.whichFamily_correct','Inquiry.checkWF_withWhich','proof',src(IW))
x('Cascade.ask','Cascade.askWith','body',src(AK))
x('Cascade.Checked','Cascade.Ask','import',src(CK))
for t in ['Cascade.Answer.Search','Cascade.Answer.Unary','Inquiry.Which','Inquiry.Closure']: x('Cascade.Answer.Which',t,'import',src(W))
x('Inquiry.Which','Inquiry.Schema','import',R3)
x('Inquiry.Basic','Cascade.Core','import',R3)
x('Inquiry.Locality','Inquiry.Which','import',R3)
x('Cascade.FinHigraph','Mathlib (19 modules)','import',R3)
x('Inquiry.local_eq_semanticAnswer','Inquiry.run_eq_runPolar','proof',R6)
x('CE22.whichDirect','Cascade.Answer.closureStatus','body','file ce22/WhichDirect.lean (lean_check R5)')
x('CE22.whichDirect_correct','Inquiry.closureRun_complete','proof','file ce22/WhichDirect.lean (via CE22.closureStatus_none; lean_check R5)')
x('CE22.whichDirect_correct',A+'closureStatus_verdict','proof','file ce22/WhichDirect.lean (lean_check R5)')
x('CE22.possibleAnswers_cover',A+'statusSem','proof','file ce22/Joint.lean (lean_check R5)')
ids={(e['from'],e['to']):e['id'] for e in X}
def i(f,t): return ids[(f,t)]
I=[]
def y(f,t,rel,ev,arg,rest): I.append({"id":f"N{len(I)+1}","from":f,"to":t,"relation":rel,"evidence":ev,"argument":arg,"rests_on":rest})
y('CE22.whichDirect','Inquiry.closureRun','computation','proved','I1',[i('CE22.whichDirect',A+'closureStatus'),i(A+'closureStatus','Inquiry.closureRun')])
y(A+'whichExec','Inquiry.closureRun','computation','argued','I1',[i(A+'whichExec',A+'statusList'),i(A+'closureStatus','Inquiry.closureRun')])
y(A+'whichReferenceExec','Cascade.Reference.runPolar','computation','argued','I1',['source_read LEAN/Cascade/Answer/Which.lean'])
y('CE22.whichDirect_correct','Inquiry.closureRun_complete','warrant','proved','I2',[i('CE22.whichDirect_correct','Inquiry.closureRun_complete')])
y(A+'closureStatus_verdict','Inquiry.possible_whichQ_iff','warrant','proved','I2',[i(A+'closureStatus_verdict','Inquiry.possible_whichQ_iff')])
y(A+'closureStatus_verdict','Inquiry.closureRun_sound','warrant','proved','I2',[i(A+'closureStatus_verdict','Inquiry.closureRun_sound')])
y('Inquiry.closureRun','Inquiry.possible_whichQ_iff','shares-argument','argued','I3',[i('Inquiry.closureRun_sound','Cascade.semanticAnswer')])
y('Cascade.Input.checkWF','CE22.whichDirect_correct','precondition','proved','I4',['CE22.whichDirect_correct'])
y('Cascade.checkWF_acyclic','Inquiry.closureRun_sound','discharges','proved','I4',['CE22.closureStatus_none'])
y('CE22.possibleAnswers_cover','Inquiry.whichFamily_correct','discharges','proved','F6',['CE22.whichFamily_direct_correct'])
y(A+'whichStatus_agree','Inquiry.whichOK','does-not-need','proved','I5/F1',[i(A+'whichStatus_agree','And.left'),'CE22.whichStatus_agree_wf'])
y(A+'whichReference_agree','Inquiry.whichOK','precondition','argued','I5',[i(A+'whichReference_agree',A+'status_verdict_eq'),i(A+'status_verdict_eq','Inquiry.checkWF_withWhich')])
y('CE22.whichDirect_correct','Cascade.Input.checkWF','needs','argued','I6',['Inquiry.admissible_withWhich_iff','Inquiry.closureRun_sound'])
y('CE22.askIn_which_sound','Cascade.askIn_sound','specializes','proved','F3',['CE22.askIn_which_sound'])
y('Cascade.ask_sound_which',A+'WhichCorrect','common-generalization','proved','I7/F3',[i('Cascade.ask_sound_which','Cascade.ask'),'CE22.askWith_which_eq_direct'])
y('Cascade.CheckedInput.askWhich','CE22.whichDirect','specializes','proved','C2',['CE22.askWith_which_eq_direct','Cascade.CheckedInput.askWhich_eq'])
y(A+'whichStatusRoute',A+'whichReferenceRoute','shares-argument','argued','C1',[i(A+'whichExec',A+'statusExec'),i(A+'whichReference_agree',A+'status_verdict_eq')])
y(A+'whichStatusRoute',A+'whichReferenceRoute','separated-by','argued','C1',['Inquiry.closureRun_sound','Cascade.Reference.run_sound','Inquiry.run_eq_runPolar'])
y('Cascade.Answer.WhichStatus','Inquiry.whichFamily','separated-by','proved','C3',['Inquiry.Examples.which_marginals_lose_joint'])
y('Inquiry.Locality','Inquiry.Which','reverse-to','argued','I9/F5',[i('Inquiry.Locality','Inquiry.Which'),i('Inquiry.local_eq_semanticAnswer','Inquiry.run_eq_runPolar'),'R6'])
y('Inquiry.Basic','Cascade.Core','does-not-need','computed','I8/F4',[i('Inquiry.Basic','Cascade.Core'),'R2','R3'])
y('Cascade.Checked','Cascade.Ask','does-not-need','argued','F2',[i('Cascade.Checked','Cascade.Ask')]+[i('Cascade.CheckedInput.askWhich',t) for t in ['Cascade.AskPolicy','Cascade.Reply']])
y('CE22.Min.WhichCorrectMin',A+'WhichCorrect','instance-of','proved','§2 (Bridge)',['CE22.whichCorrectMin_iff','CE22.statusSemMin_eq'])
y('Inquiry.Examples.which_marginals_lose_joint',A+'WhichCorrect','separated-by','proved','C3',['Inquiry.Examples.which_marginals_lose_joint'])
def decl(n,k,m,l,r,o='release'): return {"id":n,"name":n,"kind":k,"module":m,"lines":l,"role":r,"origin":o}
D=[
decl('Inquiry.WhichHolds','def','Inquiry.Which',None,'meaning of which'),
decl('Inquiry.withWhich','def','Inquiry.Which',None,'append law λx.κ x∧p x'),
decl('Inquiry.whichQ','def','Inquiry.Which',None,'status question of x'),
decl('Inquiry.whichOK','def','Inquiry.Which',None,'scope check (per question)'),
decl('Inquiry.admissible_withWhich_iff','theorem','Inquiry.Which',None,'law append conservative on admissibility'),
decl('Inquiry.possible_whichQ_iff','theorem','Inquiry.Which',None,'bridge: polar status ↔ which meaning'),
decl('Inquiry.checkWF_withWhich','theorem','Inquiry.Which',None,'extended input well formed (needs whichOK)'),
decl('Inquiry.whichStatus','def','Inquiry.Which',None,'reference status list'),
decl('Inquiry.whichStatus_sound','theorem','Inquiry.Which',None,'reference statuses sound'),
decl('Inquiry.whichFamily','def','Inquiry.Which',None,'joint family enumerator (capped)'),
decl('Inquiry.whichFamily_correct','theorem','Inquiry.Which',None,'joint family sound/complete given hC, hall'),
decl('Inquiry.closureRun','def','Inquiry.Closure',None,'relevance closure (procedure)'),
decl('Inquiry.closureRun_sound','theorem','Inquiry.Closure','787-797','closure verdicts are semanticAnswer'),
decl('Inquiry.closureRun_complete','theorem','Inquiry.Closure','835-844','no allowance ⇒ verdict'),
decl('Cascade.checkWF_acyclic','theorem','Cascade.Pipeline',None,'checkWF ⇒ acyclic'),
decl('Cascade.Answer.statusSem','def','Cascade.Answer.Which',None,'declarative status'),
decl('Cascade.Answer.WhichCorrect','def','Cascade.Answer.Which',None,'the contract'),
decl('Cascade.Answer.whichCorrect_functional','theorem','Cascade.Answer.Which',None,'one answer per question'),
decl('Cascade.Answer.closureStatus','def','Cascade.Answer.Which',None,'closure per description'),
decl('Cascade.Answer.whichExec','def','Cascade.Answer.Which',None,'which/status computation'),
decl('Cascade.Answer.statusExec','def','Cascade.Answer.Which',None,'reads outcomes'),
decl('Cascade.Answer.closureStatus_verdict','theorem','Cascade.Answer.Which',None,'closure verdict = statusSem (checkWF only)'),
decl('Cascade.Answer.statusExec_correct','theorem','Cascade.Answer.Which',None,'assembly'),
decl('Cascade.Answer.whichStatus_agree','theorem','Cascade.Answer.Which','208-211','route warrant (hp: checkWF ∧ whichOK; uses hp.1)'),
decl('Cascade.Answer.whichReferenceExec','def','Cascade.Answer.Which',None,'reference fallback computation'),
decl('Cascade.Answer.whichReference_agree','theorem','Cascade.Answer.Which',None,'fallback warrant (uses whichOK)'),
decl('Cascade.Answer.status_verdict_eq','theorem','Cascade.Answer.Which',None,'reference verdict = statusSem'),
decl('Cascade.Answer.validateWhich','def','Cascade.Answer.Which',None,'validation'),
decl('Cascade.Answer.whichStatusRoute','def','Cascade.Answer.Which',None,'route value'),
decl('Cascade.Answer.whichReferenceRoute','def','Cascade.Answer.Which',None,'fallback route value'),
decl('Cascade.Answer.Setting.which','def','Cascade.Answer.Which',None,'setting value'),
decl('Cascade.askIn','def','Cascade.Answer.Setting',None,'generic entry'),
decl('Cascade.askIn_sound','theorem','Cascade.Answer.Setting',None,'generic soundness'),
decl('Cascade.ask','def','Cascade.Ask',None,'public entry, 13 settings'),
decl('Cascade.ask_sound_which','theorem','Cascade.Ask','359-360','public which soundness'),
decl('Cascade.CheckedInput.askWhich','def','Cascade.Checked',None,'checked-input entry'),
decl('Cascade.CheckedInput.askWhich_eq','theorem','Cascade.Checked',None,'= askWith'),
decl('Inquiry.Examples.which_marginals_lose_joint','theorem','Inquiry.Countermodels','434-501','statuses ≠ joint family'),
decl('Cascade.Reference.run_which_reason','theorem','Cascade.Reference',None,'polar evaluator declines which'),
]
WS=[('CE22.whichStatus_agree_wf','theorem','ce22/WhichDirect.lean','route warrant without whichOK'),
 ('CE22.whichDirect','def','ce22/WhichDirect.lean','direct total entry'),
 ('CE22.closureStatus_none','theorem','ce22/WhichDirect.lean','no allowance ⇒ verdict per description'),
 ('CE22.whichDirect_correct','theorem','ce22/WhichDirect.lean','direct entry exact'),
 ('CE22.WfInput','structure','ce22/WhichDirect.lean','checked input without Cascade.Ask'),
 ('CE22.WfInput.which_correct','theorem','ce22/WhichDirect.lean','its correctness'),
 ('CE22.askIn_which_sound','theorem','ce22/WhichDirect.lean','generic soundness at Setting.which'),
 ('CE22.Min.statusSemMin','def','ce22/WhichMin.lean','status (= statusSem by rfl)'),
 ('CE22.Min.WhichCorrectMin','def','ce22/WhichMin.lean','contract (= WhichCorrect by Iff.rfl)'),
 ('CE22.Min.whichMin','def','ce22/WhichMin.lean','direct entry, minimal imports'),
 ('CE22.Min.whichMin_correct','theorem','ce22/WhichMin.lean','its correctness'),
 ('CE22.statusSemMin_eq','theorem','ce22/Bridge.lean','bridge'),
 ('CE22.whichCorrectMin_iff','theorem','ce22/Bridge.lean','bridge'),
 ('CE22.whichMin_eq_whichDirect','theorem','ce22/Bridge.lean','bridge'),
 ('CE22.askWith_which_eq_direct','theorem','ce22/Bridge.lean','public answers = direct answers'),
 ('CE22.checkedWhich','def','ce22/Bridge.lean','direct entry over release CheckedInput (imports Cascade.Checked)'),
 ('CE22.checkedWhich_correct','theorem','ce22/Bridge.lean','its correctness'),
 ('CE22.possibleAnswers','def','ce22/Joint.lean','yes-possible descriptions'),
 ('CE22.possibleAnswers_cover','theorem','ce22/Joint.lean','discharges hC'),
 ('CE22.whichFamily_direct_correct','theorem','ce22/Joint.lean','joint family from direct statuses')]
for n,k,f,r in WS: D.append(decl(n,k,f,None,r,'workspace'))
def row(**kw): return kw
S={
"schema":"ce22-structure-1",
"description":"See ce22/account.md §0 for the schema. extracted and interpreted edges are separate lists and must not be merged.",
"provenance":{"commission":C,"participant":P,"release":"1.0.1","build_id":"1.0.1+lean4.36.0-1657eb89fad5eb75","lean":"4.36.0 (611c117bfaf7)",
 "source_archive_sha256":"aef6620e96a7dbc78199450a1b856832f9192e8dc6952d851bb476fb7e968bf2","native_manifest_sha256":"385de38018e0bcf059cffccc200704bda87460ff3b932054d06386cabc6188e6",
 "reference_index":{"schema":"CASCADE-REF-INDEX-1","generated_at":"2026-12-07T20:33:22Z"},"memory_head":"c0a5e03eee64b77e12c8a4312f15c1939ec2c9f1",
 "workspace":"ce22-7a420f","workspace_base":"1c73a65035d132b44d447e8ca9606be6563f3771","date":"2026-12-15","published":False},
"declarations":D,
"modules":[
 {"name":"Cascade.FinHigraph","imports_own":[],"imports_mathlib_direct":19},
 {"name":"Inquiry.Basic","imports_own":["Cascade.Core"],"imports_mathlib_direct":0},
 {"name":"Cascade.Core","imports_own":["Cascade.Verdict","Cascade.Syntax","Cascade.Semantics","Cascade.Org","Cascade.Ground","Cascade.Frontier","Cascade.Chain","Cascade.Pipeline","Cascade.Cost","Cascade.EndToEndCost","Cascade.Extension","Cascade.Relations","Cascade.Invariance","Cascade.Exact","Cascade.Json"],"imports_mathlib_direct":0},
 {"name":"Inquiry.Schema","imports_own":["Inquiry.Basic","Cascade.Answer.Field"],"imports_mathlib_direct":0},
 {"name":"Inquiry.Which","imports_own":["Inquiry.Schema"],"imports_mathlib_direct":0},
 {"name":"Inquiry.Locality","imports_own":["Inquiry.Which"],"imports_mathlib_direct":0},
 {"name":"Inquiry.Apparent","imports_own":["Inquiry.Locality"],"imports_mathlib_direct":0},
 {"name":"Inquiry.Closure","imports_own":["Inquiry.Apparent"],"imports_mathlib_direct":0},
 {"name":"Cascade.Answer.Which","imports_own":["Cascade.Answer.Search","Cascade.Answer.Unary","Inquiry.Which","Inquiry.Closure"],"imports_mathlib_direct":None},
 {"name":"Cascade.Checked","imports_own":["Cascade.Ask"],"imports_mathlib_direct":0},
 {"name":"Cascade.Answer.Field","imports_own":["Cascade.Listed"],"imports_mathlib_direct":3},
 {"name":"note","imports_own":"the full own-module import graph of the direct entry's scope is the output of R3 (ce22/MeasureLib.lean)","imports_mathlib_direct":None}],
"edges":{"extracted":X,"interpreted":I},
"measures":{
 "import_closure":{"method":"Lean environment header of a module importing only the entry (and ce22.Closure, subtracted); R2","rows":[
  row(**{"import":"Cascade.Answer.Setting","own_modules":2,"mathlib_modules":0,"own_decls_in_scope":509}),
  row(**{"import":"Inquiry.Which","own_modules":28,"mathlib_modules":745,"own_decls_in_scope":3011}),
  row(**{"import":"Inquiry.Closure","own_modules":31,"mathlib_modules":745,"own_decls_in_scope":3287}),
  row(**{"import":"Cascade.Answer.Which","own_modules":39,"mathlib_modules":745,"own_decls_in_scope":4373}),
  row(**{"import":"Cascade.Ask","own_modules":153,"mathlib_modules":746,"own_decls_in_scope":23354}),
  row(**{"import":"Cascade.Checked","own_modules":154,"mathlib_modules":746,"own_decls_in_scope":23430}),
  row(**{"import":"Cascade.Public","own_modules":226,"mathlib_modules":749,"own_decls_in_scope":29397})],
  "unused_by_direct_entry":["Cascade.Cost","Cascade.EndToEndCost","Cascade.Extension","Cascade.Reference.Consequences","Cascade.Relations","Cascade.Invariance","Cascade.Listed","Cascade.Exact","Cascade.Json","Cascade.Core","Inquiry.Basic","Cascade.Answer.Field","Inquiry.Schema"]},
 "declaration_closure":{"method":"ce22/Closure.lean ownClosure; modes computation (1) and everything (0); module counts exclude workspace modules; R1, R2","rows":[
  {"root":r,"mode":m,"own_decls":d,"own_modules":mo,"mathlib_touched":ml} for (r,m,d,mo,ml) in [
  ("Inquiry.closureRun","computation",337,14,1),
  ("Inquiry.closureRun_sound","everything",964,17,29),
  ("Inquiry.closureRun_complete","everything",971,17,29),
  ("Inquiry.possible_whichQ_iff","everything",199,10,13),
  ("Cascade.Answer.WhichCorrect","everything",140,9,2),
  ("CE22.Min.whichMin","computation",351,15,1),
  ("CE22.Min.whichMin_correct","everything",1024,18,32),
  ("CE22.whichDirect","computation",352,16,1),
  ("CE22.whichDirect_correct","everything",1032,19,32),
  ("CE22.whichStatus_agree_wf","everything",1057,21,32),
  ("Cascade.Answer.whichExec","computation",380,18,1),
  ("Cascade.Answer.whichStatus_agree","everything",1058,21,32),
  ("Inquiry.whichStatus","computation",303,12,3),
  ("Inquiry.whichStatus_sound","everything",932,16,32),
  ("Cascade.Answer.whichReferenceExec","computation",341,15,3),
  ("Cascade.Answer.whichReference_agree","everything",974,19,32),
  ("Cascade.Answer.validateWhich","computation",83,8,0),
  ("Cascade.Answer.whichRoutes","computation",467,22,4),
  ("Cascade.Answer.Setting.which","everything",1145,24,32),
  ("Cascade.askIn+Cascade.Answer.Setting.which","computation",513,23,4),
  ("CE22.askIn_which_sound","everything",1192,24,32),
  ("Cascade.CheckedInput.askWhich","computation",528,25,4),
  ("Cascade.CheckedInput.askWhich_eq","everything",8265,107,95),
  ("Cascade.ask","computation",3466,98,8),
  ("Cascade.ask","everything",8258,106,95),
  ("Cascade.ask_sound_which","everything",8303,106,95),
  ("Inquiry.whichFamily","computation",306,12,3),
  ("Inquiry.whichFamily_correct","everything",956,17,33)]],
  "mathlib_touched_by_direct_computation":["Mathlib.Data.List.Defs"]},
 "work_per_question":{"evidence":"argued from definitions","Cascade.ask":"validate (checkWF, whichOK) + status class test (checkWF, whichOK) + nDesc closure searches with allowance; on decline: fallback class test + nDesc reference searches","Cascade.CheckedInput.askWhich":"whichOK + status class test (checkWF, whichOK) + nDesc closure searches; same fallback","CE22.whichDirect":"nDesc closure searches, no allowance; checkWF once per input by the caller","Inquiry.whichFamily":"one reference run per subset of the candidate list (2^|C|), capped"},
 "observed_time":{"environment":"CascadeLab server, #eval inside lean_check, build 1.0.1+lean4.36.0-1657eb89fad5eb75","input":"Inquiry.Examples.IB, κw, pw (2 descriptions), 200 repetitions on rebuilt copies","CE22.whichDirect_total_us":336103,"Cascade.ask_total_us":309109,"checkWF_total_us":735,"call":"lean_check(files=[\"ce22/Run.lean\"])","claim":"one tiny input only; no generalization"}},
"obligations":[
 {"hypothesis":"I.checkWF = true","of":["closureStatus_verdict","whichDirect_correct","whichStatus_agree","whichReference_agree","whichFamily_correct"],"discharged_by":{"Cascade.ask":"validation + class tests, every question","Cascade.CheckedInput.askWhich":"Input.checked once; class tests re-evaluate per question","CE22.whichDirect":"caller, once per input value (proof)","constants":"decide / rfl (checked on IA, IB)"},"evidence":"proved (use); checked on finite cases (decide)"},
 {"hypothesis":"Inquiry.whichOK I κ p = true","of":["whichReference_agree (present proof)","whichFamily_correct","validateWhich","route class tests"],"not_of":["whichStatus_agree (unused, proved)","CE22.whichDirect_correct"],"discharged_by":"validation, per question","evidence":"proved for non-use by the status route"},
 {"hypothesis":"acyclicCheck","of":["closureRun_sound","closureRun_complete"],"discharged_by":"checkWF via Cascade.checkWF_acyclic","evidence":"proved"},
 {"hypothesis":"hC: every possible answer in C","of":["Inquiry.whichFamily_correct"],"discharged_by":"CE22.possibleAnswers_cover from any WhichCorrect status list","evidence":"proved"},
 {"hypothesis":"hall: every enumerated run returned a verdict","of":["Inquiry.whichFamily_correct"],"discharged_by":"runtime Boolean test by the caller","evidence":"supplied"},
 {"hypothesis":"state allowance n","of":[],"note":"resource only; no warrant uses it; dropping it gives totality (CE22.closureStatus_none) and no work bound","evidence":"proved"}],
"entry_points":[
 {"name":"Cascade.ask","serves":True,"import_modules":153,"computation_decls":3466,"warrant_decls":8303,"obligations":"none by hand","verdict":"serves; largest carriage"},
 {"name":"Cascade.CheckedInput.askWhich","serves":True,"import_modules":154,"computation_decls":528,"warrant_decls":8265,"obligations":"Input.checked once","verdict":"serves; packaging-heavy (F2)"},
 {"name":"Cascade.askIn Setting.which","serves":True,"import_modules":39,"computation_decls":513,"warrant_decls":1192,"obligations":"none by hand","verdict":"recommended when declines/bounds are wanted"},
 {"name":"Cascade.Answer.whichExec","serves":True,"import_modules":39,"computation_decls":380,"warrant_decls":1057,"obligations":"checkWF","verdict":"serves"},
 {"name":"CE22.whichDirect / CE22.WfInput.which","serves":True,"import_modules":39,"computation_decls":352,"warrant_decls":1032,"obligations":"checkWF once per input","verdict":"smallest found among listed; total; no work bound"},
 {"name":"CE22.checkedWhich","serves":True,"import_modules":154,"computation_decls":352,"warrant_decls":1032,"obligations":"release CheckedInput","verdict":"serves; lives in ce22/Bridge.lean which imports Cascade.Checked"},
 {"name":"CE22.Min.whichMin","serves":True,"import_modules":31,"computation_decls":351,"warrant_decls":1024,"obligations":"checkWF","verdict":"smallest import found"},
 {"name":"Inquiry.whichStatus","serves":"statuses, per-description warrant","import_modules":28,"computation_decls":303,"warrant_decls":932,"obligations":"checkWF, whichOK","verdict":"serves with assembly"},
 {"name":"Inquiry.whichFamily","serves":"joint family only","import_modules":28,"computation_decls":306,"warrant_decls":956,"obligations":"checkWF, whichOK, hC (now by lemma), hall, cap","verdict":"only entry for joint answers"},
 {"name":"Cascade.Reference.run","serves":False,"verdict":"declines every which (run_which_reason)"},
 {"name":"Cascade.Public","serves":True,"import_modules":226,"verdict":"nothing beyond Cascade.Ask for this application"}],
"coverage_gaps":["workspace declarations are in no reference index; their edges come from ce22/Closure.lean","computation mode over-approximates (proof fields in definition bodies)","Mathlib internals not traced","Inquiry/Closure.lean read only lines 1-60 plus two theorems; Reference.run_sound and tests/CaseBank.lean not read","used_by of Cascade.CheckedInput not traced","timings: one input, interpreter only","kernel reducibility of whichDirect not tested"],
"reproduce":{"R1":R1,"R2":"lean_check(files=[\"ce22/imp/Baseline.lean\",\"ce22/imp/InquiryWhich.lean\",\"ce22/imp/InquiryClosure.lean\",\"ce22/imp/AnswerSetting.lean\",\"ce22/imp/AnswerWhich.lean\",\"ce22/imp/Ask.lean\",\"ce22/imp/Checked.lean\",\"ce22/imp/Public.lean\",\"ce22/MeasureEntries.lean\"])","R3":R3,"R4":"lean_check(files=[\"ce22/Run.lean\"])","R5":"lean_check(files=[\"ce22/WhichDirect.lean\",\"ce22/WhichMin.lean\",\"ce22/Bridge.lean\",\"ce22/Joint.lean\",\"ce22/MeasureLib.lean\"]) check_id 894c1944f318498e83716c1d02ffd906",
 "R6":"lean_snippet: import Inquiry.Closure; scan env.constants whose module is Inquiry.Locality, Inquiry.Apparent or Inquiry.Closure; report getUsedConstantsAsSet members whose module is Inquiry.Which, Inquiry.Schema, Inquiry.Basic, Cascade.Answer.Field, Cascade.Core, Cascade.Cost, Cascade.EndToEndCost, Cascade.Extension, Cascade.Relations, Cascade.Invariance, Cascade.Exact, Cascade.Json, Cascade.Listed or Cascade.Reference.Consequences. Result: 276 scanned, 1 hit (Inquiry.local_eq_semanticAnswer -> Inquiry.run_eq_runPolar).",
 "R7":"lean_snippet: import Inquiry.Countermodels; example : IA.checkWF = true := by decide; example : IB.checkWF = true := by rfl; example : Inquiry.whichOK IA κw pw = true := by decide",
 "regenerate_this_file":"python_script(script=\"ce22/gen_structure.py\")"},
"directions":{"formalizer":["whichStatus_agree' (checkWF only) — done in workspace","whichDirect + whichDirect_correct — done in workspace","possibleAnswers_cover — done in workspace","OPEN: whichReference_agree' without whichOK, or counterexample","OPEN: whichDirect_correct from acyclic ∧ constraints lawsBelow","OPEN: shared grounding variant, proved equal to whichDirect"],
 "archivist":["relate z3rkd9pw to F1/F6; askIn_sound at Setting.which as smaller warrant","opportunity: whichOK unused by status route (keep soundness vs well-posedness distinct)","opportunity: reverse Inquiry.Locality ← Inquiry.Which import; packaging F2/F3","never merge status list with joint family"],
 "critic":["whichOK unnecessary for which/status soundness","whichDirect exact for every checkWF input and all κ,p","closure modules independent of Inquiry.Which","13 of 31 imported modules unused by direct entry"],
 "lexicographer":["'validation' (input vs question scope)","'answer' of which (statuses vs issue vs joint family)"],
 "investigator":["WfInput.which (import Cascade.Answer.Which) or askIn Setting.which","whichFamily + whichFamily_direct_correct for joint answers","745 Mathlib modules at build time regardless"],
 "teacher":["start at WhichHolds/WhichCorrect","two spines: computation (body) and warrant (proof); meet at semanticAnswer(withWhich, whichQ x)","the one carrying edge: appending the which-law","example IA/IB","misleading: Closure→Which import arrow; ask_sound_which closure; smaller import ≠ faster; statuses ≠ answer set"]}
}
json.dump(S,open('ce22/structure.json','w'),ensure_ascii=False,indent=1)
print(len(X),len(I),len(D))
