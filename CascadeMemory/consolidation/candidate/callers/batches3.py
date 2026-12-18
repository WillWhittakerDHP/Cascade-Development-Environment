# Third round: the caller moves made on d927a78b (the second round's head 89a16354 merged with PR #463 at
# a83548d5, plus ledger/s2-f-verdict.json) for the final candidate foundation at Cascade 75d6f443
# (cdcd895d + shared walks + common syntax + one verdict of an answer set + the relaxed section adopted).
# Run by move_callers.py after batches.py's and batches2.py's tree has been merged:
#     move_callers.py CHECKOUT batches3.py
# The recipes are the foundation ledger's (ledger/s2-f-verdict.json, outside_consumers).  The whole-tree build
# against 75d6f443 failed in twelve files and blocked fifteen behind them; batches 1-4 are those files.
# Batch 5 is not a caller move: it is the critic's own check of the reviewed definition in
# CriticB001/Forcing.lean (the lead's round-three item 2).

# ---- batch 1: the supplier verdict semanticAnswerA A I q is Verdict.ofPossible (PossibleAnsA A I q) ----
# Examples.Supplied.verdict_of p h is Verdict.ofPossible_eq_ofPoss (p := p), its hypothesis proved as a
# second goal (the adopted examples' own pattern); Supplied.run_eq_semanticAnswerA is run_eq_verdictA.
T = 'B1A01/Tokens.lean'
rep(T, '''theorem verdict_qC_eq {b c : Nat} (e : b = c) : semanticAnswerA (Aat c) (Iat b) qC = .determined .yes := by
  have hr : (if b = c then Ans.yes else Ans.no) = .yes := if_pos e
  rw [Examples.Supplied.verdict_of ⟨true, false, false⟩ (fun a => by
    rw [poss_qC, hr]; cases a <;> decide)]
  rfl
''', '''theorem verdict_qC_eq {b c : Nat} (e : b = c) :
    Verdict.ofPossible (PossibleAnsA (Aat c) (Iat b) qC) = .determined .yes := by
  have hr : (if b = c then Ans.yes else Ans.no) = .yes := if_pos e
  rw [Verdict.ofPossible_eq_ofPoss (p := ⟨true, false, false⟩)]; · rfl
  intro a
  rw [poss_qC, hr]; cases a <;> decide
''', 1)
rep(T, '''theorem verdict_qC_ne {b c : Nat} (e : b ≠ c) : semanticAnswerA (Aat c) (Iat b) qC = .determined .no := by
  have hr : (if b = c then Ans.yes else Ans.no) = .no := if_neg e
  rw [Examples.Supplied.verdict_of ⟨false, true, false⟩ (fun a => by
    rw [poss_qC, hr]; cases a <;> decide)]
  rfl
''', '''theorem verdict_qC_ne {b c : Nat} (e : b ≠ c) :
    Verdict.ofPossible (PossibleAnsA (Aat c) (Iat b) qC) = .determined .no := by
  have hr : (if b = c then Ans.yes else Ans.no) = .no := if_neg e
  rw [Verdict.ofPossible_eq_ofPoss (p := ⟨false, true, false⟩)]; · rfl
  intro a
  rw [poss_qC, hr]; cases a <;> decide
''', 1)
rx(T, r'    semanticAnswerA \(Aat (\d)\) \(Iat (\d)\) qC = ', r'    Verdict.ofPossible (PossibleAnsA (Aat \1) (Iat \2) qC) = ', 4)

F = 'B1A01/Refusal.lean'
rep(F, 'The classical semantics (`semanticAnswerA`) is total.', 'The classical semantics (`Verdict.ofPossible (PossibleAnsA A I q)`) is total.', 1)
rep(F, '`Supplied.run_eq_semanticAnswerA`', '`Supplied.run_eq_verdictA`', 1)
rep(F, '''    semanticAnswerA A Ione qDrain = .determined .inapplicable := by
  have hc : Ione.candOf 1 = [none] := by simp [Ione, InputA.candOf]
  rw [Examples.Supplied.verdict_of ⟨false, false, true⟩ (fun a => by
    rw [poss_qDrain hc (adm_Wat A 0)]; cases a <;> decide)]
  rfl
''', '''    Verdict.ofPossible (PossibleAnsA A Ione qDrain) = .determined .inapplicable := by
  have hc : Ione.candOf 1 = [none] := by simp [Ione, InputA.candOf]
  rw [Verdict.ofPossible_eq_ofPoss (p := ⟨false, false, true⟩)]; · rfl
  intro a
  rw [poss_qDrain hc (adm_Wat A 0)]; cases a <;> decide
''', 1)
rep(F, '''    semanticAnswerA A I1 qDrain = .determined .inapplicable := by
  have hc : I1.candOf 1 = [none] := by simp [I1, InputA.candOf]
  rw [Examples.Supplied.verdict_of ⟨false, false, true⟩ (fun a => by
    rw [poss_qDrain hc (adm_I1 A)]; cases a <;> decide)]
  rfl
''', '''    Verdict.ofPossible (PossibleAnsA A I1 qDrain) = .determined .inapplicable := by
  have hc : I1.candOf 1 = [none] := by simp [I1, InputA.candOf]
  rw [Verdict.ofPossible_eq_ofPoss (p := ⟨false, false, true⟩)]; · rfl
  intro a
  rw [poss_qDrain hc (adm_I1 A)]; cases a <;> decide
''', 1)
rep(F, '''    semanticAnswerA A Ione qLaw = .determined .no := by
  rw [Examples.Supplied.verdict_of ⟨false, true, false⟩ (fun a => by
    rw [poss_qLaw A]; cases a <;> decide)]
  rfl
''', '''    Verdict.ofPossible (PossibleAnsA A Ione qLaw) = .determined .no := by
  rw [Verdict.ofPossible_eq_ofPoss (p := ⟨false, true, false⟩)]; · rfl
  intro a
  rw [poss_qLaw A]; cases a <;> decide
''', 1)
rep(F, 'rw [Supplied.run_eq_semanticAnswerA I1 D0', 'rw [Supplied.run_eq_verdictA I1 D0', 1)
rep(F, '    (∀ A, semanticAnswerA A Ione qDrain = semanticAnswerA A I1 qDrain) ∧',
       '    (∀ A, Verdict.ofPossible (PossibleAnsA A Ione qDrain) =\n      Verdict.ofPossible (PossibleAnsA A I1 qDrain)) ∧', 1)

G = 'B1A01/RefusalConstraint.lean'
rep(G, '''    semanticAnswerA A I2 q = .noAdmissible := by
  rw [Examples.Supplied.verdict_of ⟨false, false, false⟩ (fun a => by
    constructor
    · intro h; cases a <;> exact absurd h (by decide)
    · rintro ⟨W, hW, _⟩; exact absurd hW (no_admissible_I2 A W))]
  rfl
''', '''    Verdict.ofPossible (PossibleAnsA A I2 q) = .noAdmissible :=
  Verdict.ofPossible_noAdmissible_iff.2 fun _ ⟨W, hW, _⟩ => no_admissible_I2 A W hW
''', 1)

K = 'Critic/B1A01Critic.lean'
rep(K, '''theorem sem0 (A : Atoms) : semanticAnswerA A Ione qAll = .determined .no := by
  rw [Examples.Supplied.verdict_of ⟨false, true, false⟩ (fun a => by
    constructor
    · intro ha; cases a <;> simp [Poss.has] at ha; exact ⟨Wat 0, adm_Wat A 0, ans0 (adm_Wat A 0)⟩
    · rintro ⟨W, hW, rfl⟩; rw [ans0 hW]; rfl)]
  rfl
''', '''theorem sem0 (A : Atoms) : Verdict.ofPossible (PossibleAnsA A Ione qAll) = .determined .no := by
  rw [Verdict.ofPossible_eq_ofPoss (p := ⟨false, true, false⟩)]; · rfl
  intro a
  constructor
  · intro ha; cases a <;> simp [Poss.has] at ha; exact ⟨Wat 0, adm_Wat A 0, ans0 (adm_Wat A 0)⟩
  · rintro ⟨W, hW, rfl⟩; rw [ans0 hW]; rfl
''', 1)
rep(K, '''theorem sem1 (A : Atoms) : semanticAnswerA A I1 qAll = .determined .yes := by
  rw [Examples.Supplied.verdict_of ⟨true, false, false⟩ (fun a => by
    constructor
    · intro ha; cases a <;> simp [Poss.has] at ha; exact ⟨Wat 0, adm_I1 A, ans1 (adm_I1 A)⟩
    · rintro ⟨W, hW, rfl⟩; rw [ans1 hW]; rfl)]
  rfl
''', '''theorem sem1 (A : Atoms) : Verdict.ofPossible (PossibleAnsA A I1 qAll) = .determined .yes := by
  rw [Verdict.ofPossible_eq_ofPoss (p := ⟨true, false, false⟩)]; · rfl
  intro a
  constructor
  · intro ha; cases a <;> simp [Poss.has] at ha; exact ⟨Wat 0, adm_I1 A, ans1 (adm_I1 A)⟩
  · rintro ⟨W, hW, rfl⟩; rw [ans1 hW]; rfl
''', 1)
rep(K, '    (∀ A, semanticAnswerA A Ione qAll = .determined .no) ∧\n    (∀ A, semanticAnswerA A I1 qAll = .determined .yes) ∧',
       '    (∀ A, Verdict.ofPossible (PossibleAnsA A Ione qAll) = .determined .no) ∧\n    (∀ A, Verdict.ofPossible (PossibleAnsA A I1 qAll) = .determined .yes) ∧', 1)
rep(K, 'rw [Supplied.run_eq_semanticAnswerA ', 'rw [Supplied.run_eq_verdictA ', 2)
rep(K, '''    semanticAnswerA A I qV = semanticAnswerA A I qDen := by
  have e : answerOfA A I qV = answerOfA A I qDen := funext fun W => by
    simp [answerOfA, qV, qDen, fsemA, Tm.eval]
  unfold semanticAnswerA possSemA PossibleAnsA
  rw [e]
''', '''    Verdict.ofPossible (PossibleAnsA A I qV) = Verdict.ofPossible (PossibleAnsA A I qDen) := by
  have e : answerOfA A I qV = answerOfA A I qDen := funext fun W => by
    simp [answerOfA, qV, qDen, fsemA, Tm.eval]
  unfold PossibleAnsA
  rw [e]
''', 1)

# ---- batch 2: the same verdict in RR-09, the register recovery, A002, A005 and the read profile ----
L = 'RECOVERIES/RR-09/Landing.lean'
rep(L, '''    semanticAnswerOver (family (laws a l b)).denote (input (laws a l b)) qLand =
      (if a && l && b then .determined .yes else .underdetermined ⟨true,true,false⟩) ∧
    semanticAnswerA (upper (laws a l b)).toAtoms (input (laws a l b)) qLand =
      semanticAnswerOver (family (laws a l b)).denote (input (laws a l b)) qLand := by
''', '''    Verdict.ofPossible (PossibleAnsOver (family (laws a l b)).denote (input (laws a l b)) qLand) =
      (if a && l && b then .determined .yes else .underdetermined ⟨true,true,false⟩) ∧
    Verdict.ofPossible (PossibleAnsA (upper (laws a l b)).toAtoms (input (laws a l b)) qLand) =
      Verdict.ofPossible (PossibleAnsOver (family (laws a l b)).denote (input (laws a l b)) qLand) := by
''', 1)
rep(L, '''      semanticAnswerOver (family (laws a l b)).denote (input (laws a l b)) qLand) ↔
''', '''      Verdict.ofPossible (PossibleAnsOver (family (laws a l b)).denote (input (laws a l b)) qLand)) ↔
''', 1)

N = 'RECOVERIES/register-recovery/lean/RegisterRecovery/Renaming.lean'
rep(N, '(`semanticAnswerA_ren`)', '(`verdictA_ren`)', 1)
rep(N, '''theorem semanticAnswerA_ren (A : Atoms) (I : InputA) (q : Question) :
    semanticAnswerA (Atoms.ren σ A) (InputA.ren σ I) (Question.ren σ q) = semanticAnswerA A I q := by
  unfold semanticAnswerA possSemA
  have e : ∀ a, (@decide (PossibleAnsA (Atoms.ren σ A) (InputA.ren σ I) (Question.ren σ q) a)
      (Classical.propDecidable _)) = @decide (PossibleAnsA A I q a) (Classical.propDecidable _) :=
    fun a => decide_eq_decide.mpr (possibleAnsA_ren σ A I q a)
  rw [e .yes, e .no, e .inapplicable]
''', '''theorem verdictA_ren (A : Atoms) (I : InputA) (q : Question) :
    Verdict.ofPossible (PossibleAnsA (Atoms.ren σ A) (InputA.ren σ I) (Question.ren σ q)) =
      Verdict.ofPossible (PossibleAnsA A I q) :=
  Verdict.ofPossible_inj.2 (possibleAnsA_ren σ A I q)
''', 1)
O = 'RECOVERIES/register-recovery/lean/RegisterRecovery/RenamingOrg.lean'
rep(O, '`RegisterRecovery.semanticAnswerA_ren`', '`RegisterRecovery.verdictA_ren`', 1)
rep(O, '''  show semanticAnswerA (Org.ren σ I.org).atoms _ _ = _
  rw [Org.atoms_ren, semanticAnswerA_ren]
''', '''  show Verdict.ofPossible (PossibleAnsA (Org.ren σ I.org).atoms _ _) = _
  rw [Org.atoms_ren, verdictA_ren]
''', 1)

CL = 'Research/A002/CallLocality.lean'
rep(CL, '`Cascade.Reference.semanticAnswerA_congr` nevertheless', '`Cascade.Reference.verdictA_congr` nevertheless', 1)
rep(CL, '`A002.semanticAnswerA_congrC`', '`A002.verdictA_congrC`', 1)
rep(CL, 'Sharpens `Cascade.Reference.semanticAnswerA_congr`', 'Sharpens `Cascade.Reference.verdictA_congr`', 1)
rep(CL, '''theorem semanticAnswerA_congrC {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeysC I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) :
    semanticAnswerA A I q = semanticAnswerA A' I q := by
  have hp := possibleAnsA_congrC h
  unfold semanticAnswerA possSemA
  rw [decide_eq_decide.2 (hp .yes), decide_eq_decide.2 (hp .no),
    decide_eq_decide.2 (hp .inapplicable)]
''', '''theorem verdictA_congrC {A A' : Atoms} {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeysC I q, ∀ b ∈ I.candBearers, (A.holds k b ↔ A'.holds k b)) :
    Verdict.ofPossible (PossibleAnsA A I q) = Verdict.ofPossible (PossibleAnsA A' I q) :=
  Verdict.ofPossible_inj.2 (possibleAnsA_congrC h)
''', 1)
rep(CL, '''    semanticAnswerA A I q = semanticAnswerA A' I q :=
  semanticAnswerA_congrC fun k hk b hb => h k (relevantKeysC_subset I q k hk) b hb
''', '''    Verdict.ofPossible (PossibleAnsA A I q) = Verdict.ofPossible (PossibleAnsA A' I q) :=
  verdictA_congrC fun k hk b hb => h k (relevantKeysC_subset I q k hk) b hb
''', 1)
rep(CL, '  exact semanticAnswerA_congrC (fun', '  exact verdictA_congrC (fun', 1)
for f, n in (('Research/A002/Prefix.lean', 4), ('Research/A002/Exact.lean', 2)):
    rep(f, 'semanticAnswerA_congrC', 'verdictA_congrC', n)

CV = 'Research/A002/Converse.lean'
rep(CV, '    semanticAnswerA A I q = .determined .yes := by', '    Verdict.ofPossible (PossibleAnsA A I q) = .determined .yes := by', 1)
rep(CV, '    semanticAnswerA A I q = .determined .no := by', '    Verdict.ofPossible (PossibleAnsA A I q) = .determined .no := by', 1)
rep(CV, '  unfold semanticAnswerA possSemA\n', '  unfold Verdict.ofPossible Poss.ofPossible\n', 2)
rx(CV, r'  show semanticAnswerA (S\'\.org\.atoms) (\S+) (\S+) = _', r'  show Verdict.ofPossible (PossibleAnsA \1 \2 \3) = _', 5)

TR = 'Research/A005/Transfer.lean'
rep(TR, '`Cascade.Reference.semanticAnswerA_congr`', '`Cascade.Reference.verdictA_congr`', 1)
# the research statement "the verdict is a function of the possible answers" is the adopted Verdict.ofPossible_inj
rep(TR, '''/-- The verdict is a function of the possible answers. -/
theorem semanticAnswerA_eq_of_poss {A A' : Atoms} {I I' : InputA} {q q' : Question}
    (hp : ∀ a, PossibleAnsA A I q a ↔ PossibleAnsA A' I' q' a) :
    semanticAnswerA A I q = semanticAnswerA A' I' q' := by
  unfold semanticAnswerA possSemA
  rw [decide_eq_decide.2 (hp .yes), decide_eq_decide.2 (hp .no),
    decide_eq_decide.2 (hp .inapplicable)]

''', '', 1)
rep(TR, '''theorem semanticAnswerA_supplier_free {I : InputA} {d : Nat} (hd : d < I.nDesc)
    (he : I.cands.getD d [] = []) (A A' : Atoms) (q : Question) :
    semanticAnswerA A I q = semanticAnswerA A' I q := by
''', '''theorem verdictA_supplier_free {I : InputA} {d : Nat} (hd : d < I.nDesc)
    (he : I.cands.getD d [] = []) (A A' : Atoms) (q : Question) :
    Verdict.ofPossible (PossibleAnsA A I q) = Verdict.ofPossible (PossibleAnsA A' I q) := by
''', 1)
rep(TR, '  refine semanticAnswerA_eq_of_poss fun a => ?_\n', '  refine Verdict.ofPossible_inj.2 fun a => ?_\n', 1)
rep(TR, '    semanticAnswerA A1 I0 q0 = .determined .yes ∧ semanticAnswerA Atoms.empty I0 q0 = .determined .no := by',
        '    Verdict.ofPossible (PossibleAnsA A1 I0 q0) = .determined .yes ∧\n      Verdict.ofPossible (PossibleAnsA Atoms.empty I0 q0) = .determined .no := by', 1)
rep(TR, '    unfold semanticAnswerA possSemA\n', '    unfold Verdict.ofPossible Poss.ofPossible\n', 2)

RP = 'Research/PartialClassification/ReadProfile.lean'
rep(RP, '  exact semanticAnswerA_congr (fun', '  exact verdictA_congr (fun', 2)
rep(RP, '  show semanticAnswerA S.org.atoms Cascade.Examples.Supplied.Ione _ = _',
        '  show Verdict.ofPossible (PossibleAnsA S.org.atoms Cascade.Examples.Supplied.Ione _) = _', 1)
# ---- batch 3: the verdict of a reading space, the joint verdict, the verdict over suppliers ----
AS = 'COMMISSIONS/B1-A05/AlternativeSlots.lean'
rep(AS, '''    (Jor .ff .tt).jVerdict qAttr = .underdetermined ⟨true, true, false⟩ ∧
''', '''    Cascade.Verdict.ofPossible ((Jor .ff .tt).JPossible qAttr) = .underdetermined ⟨true, true, false⟩ ∧
''', 1)
rep(AS, '''    (Jor .ff .ff).jVerdict qAttr = .noAdmissible ∧
''', '''    Cascade.Verdict.ofPossible ((Jor .ff .ff).JPossible qAttr) = .noAdmissible ∧
''', 1)
rep(AS, '''  show ((Jor .ff .tt).crSpace qAttr).verdict M = _
''', '''  show Cascade.Verdict.ofPossible (· ∈ ((Jor .ff .tt).crSpace qAttr).field M) = _
''', 1)
rep(AS, '''  show ((Jor .ff .ff).crSpace qAttr).verdict M = _
''', '''  show Cascade.Verdict.ofPossible (· ∈ ((Jor .ff .ff).crSpace qAttr).field M) = _
''', 1)

RS = 'RECOVERIES/B1-A07/Resolve.lean'
rep(RS, '''#check @Space.verdict
#check @Space.verdict_eq_iff
#check @Space.invariant_of_verdicts
#check @Space.possibleVerdict
#check @Space.verdict_of_invariant
''', '''#check @Cascade.Verdict.ofPossible
#check @Cascade.Verdict.ofPossible_inj
#check @Space.invariant_of_verdicts
#check @Space.verdict_of_invariant
''', 1)
rep(RS, '''#check @Space.AgreeOn.invariant_iff
#check @Space.AgreeOn.verdict_eq
''', '''#check @Space.AgreeOn.invariant_iff
''', 1)
rep(RS, '#check @Form.Joint.JInput.jVerdict_repackage', '#check @Form.Joint.JInput.verdict_repackage', 1)
rep(RS, '#check @Form.Joint.JInput.jVerdict_eq', '#check @Form.Joint.JInput.verdict_eq', 1)
rep(RS, '#check @Form.Joint.JInput.jVerdict_of_adequate', '#check @Form.Joint.JInput.verdict_of_adequate', 1)

FC = 'RECOVERIES/RR-93/critic-1/FidelityChecks.lean'
rep(FC, '''    (∃ v, ∀ M, S.Relative M → S.verdict M = v) ↔ S.Invariant := by
''', '''    (∃ v, ∀ M, S.Relative M → Verdict.ofPossible (· ∈ S.field M) = v) ↔ S.Invariant := by
''', 1)
rep(FC, '''      exact ⟨S.verdict M0, fun M hM => verdict_eq_iff.2 (hi M M0 hM hM0)⟩
''', '''      exact ⟨Verdict.ofPossible (· ∈ S.field M0), fun M hM =>
        Verdict.ofPossible_inj.2 fun a => by rw [hi M M0 hM hM0]⟩
''', 1)

# the research copy of the adopted `Poss.ofPossible` at a set of answers goes
SI = 'Research/B1A06/ScopeInstances.lean'
rep(SI, '''open Classical in
/-- The possible-answer set of a set of answers. -/
noncomputable def possOf (X : Set Ans) : Poss :=
  ⟨decide (.yes ∈ X), decide (.no ∈ X), decide (.inapplicable ∈ X)⟩

theorem possOf_has (X : Set Ans) (b : Ans) : (possOf X).has b = true ↔ b ∈ X := by
  cases b <;> simp [possOf, Poss.has]

/-- A verdict determines its set of possible answers. -/
theorem ofPoss_possOf_inj (X Y : Set Ans) (h : Verdict.ofPoss (possOf X) = Verdict.ofPoss (possOf Y)) :
    X = Y := by
  have h' := congrArg Verdict.toPoss h
  rw [Verdict.toPoss_ofPoss, Verdict.toPoss_ofPoss] at h'
  ext b
  rw [← possOf_has X b, ← possOf_has Y b, h']

''', '''/-! The verdict of a set `X` of answers is the core's `Verdict.ofPossible (· ∈ X)`, and a verdict
determines its set (`Verdict.ofPossible_inj`); both catalogues below encode a field by it. -/

''', 1)
rep(SI, '''  enc _ X := Verdict.ofPoss (possOf X)
  enc_inj _ X Y h := ofPoss_possOf_inj X Y h
''', '''  enc _ X := Verdict.ofPossible (· ∈ X)
  enc_inj _ X Y h := Set.ext (Verdict.ofPossible_inj.1 h)
''', 2)
rep(SI, '''    have : semanticAnswerOver (a.keepPremises K).family.denote (a.keepPremises K).input (a.keepPremises K).q =
        Verdict.ofPoss (possOf (Field (fam {x : Atoms × World | x.1 ∈ a.family.denote ∧
          AdmissibleA x.1 (keepInputPremises a.input (fun _ => false)) x.2} (suppliedPrem a.input)
          {i | i < suppliedCatalogue.size a ∧ K i = true}) (fun x => answerOfA x.1 a.input a.q x.2))) := by
      unfold semanticAnswerOver
      apply ofPoss_eq_of_has
      intro b
      rw [possSemOver_has, possOf_has, Field.mem_iff]
      show PossibleAnsOver a.family.denote (keepInputPremises a.input K) a.q b ↔ _
''', '''    have : Verdict.ofPossible (PossibleAnsOver (a.keepPremises K).family.denote (a.keepPremises K).input
          (a.keepPremises K).q) =
        Verdict.ofPossible (· ∈ Field (fam {x : Atoms × World | x.1 ∈ a.family.denote ∧
          AdmissibleA x.1 (keepInputPremises a.input (fun _ => false)) x.2} (suppliedPrem a.input)
          {i | i < suppliedCatalogue.size a ∧ K i = true}) (fun x => answerOfA x.1 a.input a.q x.2)) := by
      refine Verdict.ofPossible_inj.2 fun b => ?_
      rw [Field.mem_iff]
      show PossibleAnsOver a.family.denote (keepInputPremises a.input K) a.q b ↔ _
''', 1)
RC = 'Research/B1A06F1/RelationalConverse.lean'
rep(RC, '''open B1A06.ScopeConverse (ofPoss_possOf_inj possOf possOf_has relationalFamCat)
''', '''open B1A06.ScopeConverse (relationalFamCat)
''', 1)
rep(RC, '''The relational half of `ScopeInstances` (`possOf`, `possOf_has`, `ofPoss_possOf_inj`,
`relationalFamCat`) is imported from `Research/B1A06/ScopeInstances.lean` (it was first copied here
because the lab's checker built only one level of local imports), on top of
''', '''The relational half of `ScopeInstances` (`relationalFamCat`, which encodes a field by the core's
`Verdict.ofPossible`) is imported from `Research/B1A06/ScopeInstances.lean` (it was first copied here
because the lab's checker built only one level of local imports), on top of
''', 1)

# the research copy of the construction at `PossibleAnsWhere` goes
PE = 'COMMISSIONS/CE-02/preserved/formal-placed-exists/Research/PlacedExists.lean'
rep(PE, '''varying-supplier semantics `Cascade.Reference.semanticAnswerOver` (a family of atom suppliers,
''', '''varying-supplier semantics `Verdict.ofPossible` of `Cascade.Reference.PossibleAnsOver` (a family of atom suppliers,
''', 1)
rep(PE, '''* **Possible answers under an extra admissibility clause** (`PossibleAnsWhere R`,
  `semanticAnswerWhere R`): the release's `PossibleAnsOver` and `semanticAnswerOver` with only the
  situations satisfying `R A W` kept.''', '''* **Possible answers under an extra admissibility clause** (`PossibleAnsWhere R`, with the verdict
  `Verdict.ofPossible (PossibleAnsWhere R 𝒜 I q)`): the release's `PossibleAnsOver` and its verdict with only the
  situations satisfying `R A W` kept.''', 1)
rep(PE, '''open Classical in
noncomputable def possWhere (R : Atoms → World → Prop) (𝒜 : Set Atoms) (I : InputA)
    (q : Question) : Poss :=
  ⟨decide (PossibleAnsWhere R 𝒜 I q .yes), decide (PossibleAnsWhere R 𝒜 I q .no),
   decide (PossibleAnsWhere R 𝒜 I q .inapplicable)⟩

/-- The verdict over a supplier family under an extra admissibility clause. -/
noncomputable def semanticAnswerWhere (R : Atoms → World → Prop) (𝒜 : Set Atoms) (I : InputA)
    (q : Question) : Verdict :=
  Verdict.ofPoss (possWhere R 𝒜 I q)

theorem possWhere_has (R : Atoms → World → Prop) (𝒜 : Set Atoms) (I : InputA) (q : Question)
    (a : Ans) : (possWhere R 𝒜 I q).has a = true ↔ PossibleAnsWhere R 𝒜 I q a := by
  cases a <;> simp [possWhere, Poss.has]

''', '''/-! The verdict over a supplier family under an extra admissibility clause is the core's
`Verdict.ofPossible (PossibleAnsWhere R 𝒜 I q)`. -/

''', 1)
rep(PE, '''    semanticAnswerOver 𝒜 I q = .underdetermined ⟨true, true, false⟩ := by
  unfold semanticAnswerOver possSemOver
''', '''    Verdict.ofPossible (PossibleAnsOver 𝒜 I q) = .underdetermined ⟨true, true, false⟩ := by
  unfold Verdict.ofPossible Poss.ofPossible
''', 1)
rx(PE, r'semanticAnswerWhere \(Rule 0\) (\S+) (\S+) q0', r'Verdict.ofPossible (PossibleAnsWhere (Rule 0) \1 \2 q0)', 5)
rx(PE, r'semanticAnswerOver (F\w+\.denote) (I\d) q0', r'Verdict.ofPossible (PossibleAnsOver \1 \2 q0)', 6)
rep(PE, '''  unfold semanticAnswerWhere possWhere
''', '''  unfold Verdict.ofPossible Poss.ofPossible
''', 2)
rep(PE, '''theorem semanticAnswerWhere_rule_eq {𝒜 : Set Atoms} {b : Nat} (hcl : ∀ A ∈ 𝒜, unplace A b ∈ 𝒜)
    (I : InputA) (q : Question) : semanticAnswerWhere (Rule b) 𝒜 I q = semanticAnswerOver 𝒜 I q :=
  ofPoss_eq_of_has fun a => by rw [possWhere_has, possSemOver_has, rule_conservative hcl]
''', '''theorem verdictWhere_rule_eq {𝒜 : Set Atoms} {b : Nat} (hcl : ∀ A ∈ 𝒜, unplace A b ∈ 𝒜)
    (I : InputA) (q : Question) :
    Verdict.ofPossible (PossibleAnsWhere (Rule b) 𝒜 I q) = Verdict.ofPossible (PossibleAnsOver 𝒜 I q) :=
  Verdict.ofPossible_inj.2 (rule_conservative hcl I q)
''', 1)
rep(PE, 'semanticAnswerWhere_rule_eq (interval_closed', 'verdictWhere_rule_eq (interval_closed', 1)
# ---- batch 4: the relaxed section is the foundation's (Organization.Redescription.Gen.RelSection) ----
RX = 'Research/A003/RelaxedSection.lean'
rx(RX, r'(?s)/-!\n# A003 — relaxed sections: extras may be settled points\n.*?\n-/\n', '''/-!
# A003 — relaxed sections: the boundary case of a point extra that is also a coarse point

A relaxed section (`Organization.Redescription.Gen.RelSection`) is a section whose extras may be
settled points, with the side premise `extras_point`: a point extra that is also a coarse point is its
own chosen holder.  The definition, its certificate (`relSectionB`, `RelSection.ofCheck`), its lift
(`RelSection.lift`, `RelSection.lift_completes`, `RelSection.route_conservative`), the joint
conservativity it gives (`RelSection.jointConservative`, of which the theorem for sections is the case
`RelSection.ofSection`) and the relaxed section of `WithoutSection`
(`Organization.Redescription.Joint.WithoutSection.relSection`, `relaxed_strict`) are the foundation's.

This file keeps the one case the foundation does not carry: a presentation in which the side premise
is used, because a coarse completion may already contain the leaf that the point extra must receive
(`Settle`).
-/
''', 1)
rx(RX, r'(?s)/-- \*\*A relaxed section\*\*: as `Section`, except that extras may be points.*?end WithoutSection\n\n(?=/-! ## Boundary case)', '', 1)

BP = 'Research/A003/Bipartite.lean'
rep(BP, '''import Research.A003.RelaxedSection
import Organization.Redescription.WithoutSection
''', '''import Organization.Redescription.Joint
import Organization.Redescription.WithoutSection
''', 1)
rep(BP, '''open Research.A003.RelaxedSection Cascade.Agreement
''', '''open Cascade.Agreement
''', 1)
rep(BP, 'no_relSection (ofSection Sc)', 'no_relSection (RelSection.ofSection Sc)', 1)
# ---- batch 5: the critic of B001 checks the reviewed definition itself (CriticB001.Loc stays deleted) ----
CF = 'CriticB001/Forcing.lean'
rep(CF, '''* `Forces ι κ q 𝓘`: for every family (any `M`, any `Γ`, any `PreSurgery` with these readouts),
  field locality for `q`, every inside evidence in `𝓘` and every outside evidence implies `Amalg`.
  That hypothesis is stated as the adopted `Cascade.Assembly.LocalAmalg S q 𝓘`, its pointwise form:
  `B001.Local.fieldEqQ_class_iff_localAmalg` proves
  `(∀ i ∈ 𝓘, ∀ o, FieldEqQ S q i o) ↔ LocalAmalg S q 𝓘`.
''', '''* `Forces ι κ q 𝓘`: for every family (any `M`, any `Γ`, any `PreSurgery` with these readouts),
  field locality for `q`, every inside evidence in `𝓘` and every outside evidence implies `Amalg`.
  That hypothesis is stated as the adopted `Cascade.Assembly.LocalAmalg S q 𝓘`, the definition under
  review.  That it is the record's hypothesis, written with the field equation
  (`∀ i ∈ 𝓘, ∀ o, FieldEqQ S q i o`), is checked here and not taken from the reviewed file:
  `forces_iff_fieldEq` unfolds `LocalAmalg` against this file's own unfolding of the field equation
  (`fieldEqQ_iff`).  This file imports nothing of the reviewed development.
''', 1)
rep(CF, '''Results: `forces_iff` (proved); `critRecord_not_necessary` (the record's wording fails:
''', '''Results: `forces_iff` (proved), with `forces_iff_fieldEq` it is item (4) in the record's own wording;
`critRecord_not_necessary` (the record's wording fails:
''', 1)
rep(CF, '''def Isolated (ι : X → I) (q : X → A) (𝓘 : Set (X → Prop)) (x : X) : Prop :=
''', '''/-- **The hypothesis of `Forces` is the record's**: forcing, stated with `LocalAmalg`, is forcing
stated with the field equation for every inside evidence of the class and every outside evidence.
The two hypotheses are compared here from the definition of `LocalAmalg` and `fieldEqQ_iff` above:
an outside evidence is tested at the point evidences `· = S.out m'`. -/
theorem forces_iff_fieldEq {ι : X → I} {κ : Y → I} {q : X → A} {𝓘 : Set (X → Prop)} :
    Forces ι κ q 𝓘 ↔
      ∀ (M : Type) (Γ : Set M) (S : PreSurgery Γ X Y I), S.ι = ι → S.κ = κ →
        (∀ i ∈ 𝓘, ∀ o : Y → Prop, FieldEqQ S q i o) → Amalg S := by
  have key : ∀ (M : Type) (Γ : Set M) (S : PreSurgery Γ X Y I),
      (∀ i ∈ 𝓘, ∀ o : Y → Prop, FieldEqQ S q i o) ↔ LocalAmalg S q 𝓘 := by
    intro M Γ S
    constructor
    · intro h m hm m' hm' he i hi hix
      obtain ⟨m₃, hm₃, hi₃, ho₃, e⟩ :=
        (fieldEqQ_iff S q i (fun y => y = S.out m')).1 (h i hi _) m' hm' rfl m hm hix he
      exact ⟨m₃, hm₃, ho₃, hi₃, e⟩
    · intro h i hi o
      rw [fieldEqQ_iff]
      intro m₁ hm₁ ho m₂ hm₂ hi₂ he
      obtain ⟨m₃, hm₃, ho₃, hi₃, e⟩ := h m₂ hm₂ m₁ hm₁ he i hi hi₂
      exact ⟨m₃, hm₃, hi₃, by rw [ho₃]; exact ho, e⟩
  exact ⟨fun hF M Γ S hι hκ hL => hF M Γ S hι hκ ((key M Γ S).1 hL),
    fun hF M Γ S hι hκ hL => hF M Γ S hι hκ ((key M Γ S).2 hL)⟩

def Isolated (ι : X → I) (q : X → A) (𝓘 : Set (X → Prop)) (x : X) : Prop :=
''', 1)
