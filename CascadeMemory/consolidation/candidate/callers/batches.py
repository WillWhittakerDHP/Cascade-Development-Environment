# The caller moves made on 3f20db4e for the candidate foundation (Cascade cdcd895d), in the order applied.
# Run by move_callers.py; see its docstring.  Files deleted outright are listed at the end.

# ---- batch 1 ----
# A001/LiftAlgebra: Organization.Lift.comp -> Cascade.Relational.comp ; Organization.Lift.conv -> Organization.Incidence.dual
rep('A001/LiftAlgebra.lean', 'open Organization.Lift\n', 'open Organization.Lift\nopen Cascade.Relational (comp)\nopen Organization.Incidence (dual)\n', 1)
rep('A001/LiftAlgebra.lean', 'comp (conv L) M', 'comp (dual L) M', 2)
rep('A001/LiftAlgebra.lean', 'comp L (conv M)', 'comp L (dual M)', 1)
# zoomRel E f -> Relational.push f E
rep('A001/RegionRoute.lean', 'Cascade.Abstraction.zoomRel E f u v', 'Cascade.Relational.push f E u v', 1)
rep('Research/A003/CorrClosure.lean', 'Cascade.Abstraction.zoomRel E f', 'push f E', 1)
# CRAdequate / SuppliedRelative -> Space.Adequate / Space.Relative at crSpace
rep('COMMISSIONS/B1-A05/AlternativeSlots.lean', '(Jor .ff .tt).CRAdequate qAttr (.underdetermined ⟨true, true, false⟩)', '((Jor .ff .tt).crSpace qAttr).Adequate (.underdetermined ⟨true, true, false⟩)', 1)
rep('COMMISSIONS/B1-A05/AlternativeSlots.lean', '¬ (Jor .ff .tt).SuppliedRelative qAttr', '¬ ((Jor .ff .tt).crSpace qAttr).Relative (Jor .ff .tt).slotSem', 1)
rep('COMMISSIONS/B1-A05/AlternativeSlots.lean', '(Jor .ff .ff).CRAdequate qAttr (.underdetermined ⟨true, true, false⟩)', '((Jor .ff .ff).crSpace qAttr).Adequate (.underdetermined ⟨true, true, false⟩)', 1)

# ---- batch 2 ----
rep('A001/RegionRoute.lean', 'theorem zoomRel_iff_onRegions', 'theorem push_iff_onRegions', 1)
rep('Research/Fibres.lean', 'A001.RegionRoute.zoomRel_iff_onRegions', 'A001.RegionRoute.push_iff_onRegions', 1)
# imgAdmit was the body of upperS
rep('COMMISSIONS/B3-A04/harel/Config.lean', 'simp only [upperS, imgAdmit, ', 'simp only [upperS, ', 1)
# sat_canon_self S hT -> S.sat_canon_of_hom hT (Hom.id _)
rep('RECOVERIES/B1-A04/Listed.lean', '(Table.sat_canon_self S hB)', '(S.sat_canon_of_hom hB (Hom.id _))', 1)
# verdict_congr / field_eq_of_verdict_eq -> the two directions of Space.verdict_eq_iff
rep('RECOVERIES/B1-A07/Resolve.lean', '#check @Space.field_eq_of_verdict_eq\n', '#check @Space.verdict_eq_iff\n', 1)
rep('RECOVERIES/B1-A07/Resolve.lean', '#check @Space.verdict_congr\n', '', 1)
rep('RECOVERIES/B1-A07/Resolve.lean', '#check @Form.Joint.JInput.SuppliedRelative\n', '#check @Space.Relative\n', 1)
rep('RECOVERIES/B1-A07/Resolve.lean', '#check @Form.Joint.JInput.CRAdequate\n', '#check @Space.Adequate\n', 1)
# len_le_foldr_max L n h -> List.le_max_of_le h le_rfl
rep('RECOVERIES/RR-05/FullSplit.lean', 'have := len_le_foldr_max _ _ (List.mem_append_left P.refs h); unfold base; omega',
    'have : a ≤ (G.leaves ++ P.refs).foldr max 0 := List.le_max_of_le (List.mem_append_left P.refs h) le_rfl\n  unfold base; omega', 1)

# ---- batch 3 ----
# Organization.Integrated.sOf -> Organization.Indispensable.sOf
rep('RECOVERIES/RR-09/Decision.lean', 'open Organization.Rival Organization.Integrated Organization.Language.RivalTranslation\n', 'open Organization.Rival Organization.Integrated Organization.Language.RivalTranslation\nopen Organization.Indispensable (sOf)\n', 1)
rep('Research/A004/Join.lean', 'open Organization.Integrated Organization.IntegratedLaws\n', 'open Organization.Integrated Organization.IntegratedLaws\nopen Organization.Indispensable (sOf)\n', 1)
rep('RECOVERIES/RR-93/critic-1/FidelityChecks.lean', 'verdict_congr (hi M M0 hM hM0)', 'verdict_eq_iff.2 (hi M M0 hM hM0)', 1)
rep('RECOVERIES/SecondAssemblyRecovery/SecondAssemblyCells.lean', "getD_eq' j.2, getD_eq' k.2", 'List.getD_eq_getElem _ _ j.2, List.getD_eq_getElem _ _ k.2', 2)
rep('RECOVERIES/gen9-recovery/lean/Gen9Recovery/Correspondences.lean', 'Organization.Grain.comp', 'Cascade.Relational.comp', 5)
rep('RR91/A3.lean', '(fun p => J.AdmUnder p.1 p.2) s', '(fun p => J.JAdm p.1 p.2) s', 1)

# ---- batch 4 ----
# acyclic_of_check / check_of_acyclic -> the two directions of acyclicCheck_iff
rep('Research/A002/NestedProduct.lean', 'S.H.check_of_acyclic (S.H.acyclic_of_rank S.rankOK)', 'S.H.acyclicCheck_iff.2 (S.H.acyclic_of_rank S.rankOK)', 1)
rep('Research/A003/RefinementExamples.lean', 'O.H.acyclic_of_check hacyc', 'O.H.acyclicCheck_iff.1 hacyc', 1)
# Organization.CellGen.getD_eq' h d -> List.getD_eq_getElem l d h
rx('Research/A002/NestedProduct.lean', r"getD_eq' ([A-Za-z0-9_.]+)", r'List.getD_eq_getElem _ _ \1', 6)
# Pc_holder -> coarse_holder (stated over OneHolder.P)
rep('Research/A003/Bipartite.lean', 'Organization.Redescription.WithoutSection.Pc_holder', 'Organization.Redescription.WithoutSection.coarse_holder', 1)
# Verdict.poss -> Verdict.toPoss
rep('Research/A005/CriticChecks.lean', '(semanticAnswer I q).poss', '(semanticAnswer I q).toPoss', 2)
rep('RR91/A3.lean', '`extE` of `AdmUnder`', '`extE` of `JAdm` under a reading', 1)

# ---- batch 5 ----
# Amalg is now LocalAmalg at id and {True}: proofs that apply or introduce Amalg directly pass through amalg_iff
f='COMMISSIONS/B1-A02/critic-1/Probe.lean'
rep(f, 'obtain ⟨m, hm, h1, h2⟩ := h (false, false) rfl (true, true) rfl rfl', 'obtain ⟨m, hm, h1, h2⟩ := (amalg_iff _).1 h (false, false) rfl (true, true) rfl rfl', 1)
rep(f, 'exact ⟨fun _ h => h.elim, ⟨⟨0, rfl, rfl⟩', 'exact ⟨(amalg_iff _).2 fun _ h => h.elim, ⟨⟨0, rfl, rfl⟩', 1)
f='COMMISSIONS/B3-A05/exterior/Drain.lean'
rep(f, ': Amalg (fixtureS org (Γ0 org) (Γ0_sub org)) := by\n  rintro', ': Amalg (fixtureS org (Γ0 org) (Γ0_sub org)) := by\n  rw [amalg_iff]\n  rintro', 1)
rep(f, ': Amalg (fixtureS org (Γ1 org) (Γ1_sub org)) := by\n  rintro', ': Amalg (fixtureS org (Γ1 org) (Γ1_sub org)) := by\n  rw [amalg_iff]\n  rintro', 1)
rep(f, 'obtain ⟨m, hm, e1, e2⟩ := hA _ m1 _ m3 he', 'obtain ⟨m, hm, e1, e2⟩ := (amalg_iff S).1 hA _ m1 _ m3 he', 1)
f='COMMISSIONS/B3-A06/observability/CriticProbe.lean'
rep(f, ":= hA m hm m' hm' (hι.trans (S.compat m' hm'))", ":= (amalg_iff S).1 hA m hm m' hm' (hι.trans (S.compat m' hm'))", 1)
rep(f, ':= hA (false, false) (by simp [ell]) (true, true) (by simp [ell]) rfl', ':= (amalg_iff _).1 hA (false, false) (by simp [ell]) (true, true) (by simp [ell]) rfl', 1)
f='COMMISSIONS/B3-A06/observability/Interface.lean'
rep(f, ":= hA m hm m' hm' he", ":= (amalg_iff S).1 hA m hm m' hm' he", 1)
rep(f, ':= hA (true, true) rfl (false, false) rfl rfl', ':= (amalg_iff _).1 hA (true, true) rfl (false, false) rfl rfl', 1)
# Cascade.Assembly.diag -> Set.diagonal Bool
rep(f, 'Resolves diag diagS.out', 'Resolves (Set.diagonal Bool) diagS.out', 1)
rep(f, "∀ m ∈ diag, ∀ m' ∈ diag,", "∀ m ∈ Set.diagonal Bool, ∀ m' ∈ Set.diagonal Bool,", 1)

# ---- batch 6 ----
f='COMMISSIONS/B3-A12/attachment/Hiding.lean'
rep(f, "(S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ O))) ↔ Amalg S := by\n  constructor", "(S.ins '' Γ) ∩ S.ι ⁻¹' (S.κ '' (S.out '' Γ ∩ O))) ↔ Amalg S := by\n  rw [amalg_iff]\n  constructor", 1)
rep(f, 'theorem bc_point_iff_rect (Γ : Set (X × Y)) : Amalg (pointSquare Γ) ↔ Rect Γ := by\n  constructor', 'theorem bc_point_iff_rect (Γ : Set (X × Y)) : Amalg (pointSquare Γ) ↔ Rect Γ := by\n  rw [amalg_iff]\n  constructor', 1)
f='CriticB001/Forcing.lean'
rep(f, ":= hA (x, y₂) ⟨rfl, Or.inr rfl⟩ (x', y)", ":= (amalg_iff _).1 hA (x, y₂) ⟨rfl, Or.inr rfl⟩ (x', y)", 1)
rep(f, ":= hA (x, y') ⟨hy'κ, Or.inl ⟨rfl, hy'ne⟩⟩ (x₂, y)", ":= (amalg_iff _).1 hA (x, y') ⟨hy'κ, Or.inl ⟨rfl, hy'ne⟩⟩ (x₂, y)", 1)
rep(f, "    intro M Γ S hι hκ hL m hm m' hm' he\n", "    intro M Γ S hι hκ hL\n    rw [amalg_iff]\n    intro m hm m' hm' he\n", 2)
f='RECOVERIES/RR-08/Exchange.lean'
rep(f, 'theorem rectangle_amalg : Amalg (rectangle X Y) := by\n  intro a _ b _ _', 'theorem rectangle_amalg : Amalg (rectangle X Y) := by\n  rw [amalg_iff]\n  intro a _ b _ _', 1)
f='RECOVERIES/RR-14/Lead.lean'
rep(f, "    Amalg S := by\n  intro m hm m' hm' he\n  have key := h m hm m' hm'", "    Amalg S := by\n  rw [amalg_iff]\n  intro m hm m' hm' he\n  have key := h m hm m' hm'", 1)
rep(f, '  rw [FieldEq] at key\n', '  rw [fieldEq_iff] at key\n', 1)

# ---- batch 7 ----
f='Research/B002/CutAbstract.lean'
rep(f, "    Amalg S := by\n  intro m hm m' hm' he\n  have h1 :", "    Amalg S := by\n  rw [amalg_iff]\n  intro m hm m' hm' he\n  have h1 :", 1)
rep(f, ":= hA m hm m' hm' he\n    exact ⟨m'', hm'', by show (S.ins m'', S.out m'') = _; rw [e1, e2]⟩", ":= (amalg_iff S).1 hA m hm m' hm' he\n    exact ⟨m'', hm'', by show (S.ins m'', S.out m'') = _; rw [e1, e2]⟩", 1)
rep(f, "    Amalg S ↔ IRect S.ι S.κ ((fun m => (S.ins m, S.out m)) '' Γ) := by\n  constructor", "    Amalg S ↔ IRect S.ι S.κ ((fun m => (S.ins m, S.out m)) '' Γ) := by\n  rw [amalg_iff]\n  constructor", 1)
rep(f, "refine ⟨fun _ _ _ _ _ => ⟨(), trivial, rfl, rfl⟩, ?_, ?_⟩", "refine ⟨(amalg_iff _).2 fun _ _ _ _ _ => ⟨(), trivial, rfl, rfl⟩, ?_, ?_⟩", 2)
rep(f, "  refine ⟨fun _ hm => hm.elim, ?_⟩\n  rw [Set.image_empty]", "  refine ⟨(amalg_iff S).2 fun _ hm => hm.elim, ?_⟩\n  rw [Set.image_empty]", 1)
rep(f, ":= hA (true, true) rfl (false, false) rfl rfl\n    have hab' : a = b := hab", ":= (amalg_iff _).1 hA (true, true) rfl (false, false) rfl rfl\n    have hab' : a = b := hab", 1)
rx(f, r"'' diag\b", "'' Set.diagonal Bool", 6)

# ---- batch 8 ----
rep('Research/B026/Recon.lean', "    Amalg S ↔ img S = R (carrier S.ι S.κ) proj (E proj (img S)) := by\n  rw [E_img, R_sides]", "    Amalg S ↔ img S = R (carrier S.ι S.κ) proj (E proj (img S)) := by\n  rw [amalg_iff, E_img, R_sides]", 1)
rep('Research/PointDetermination.lean', "    (∀ y, col S y = predicted S y) ↔ Amalg S := by\n  constructor", "    (∀ y, col S y = predicted S y) ↔ Amalg S := by\n  rw [amalg_iff]\n  constructor", 1)

# ---- batch 9 ----
f='Research/B001/LocalAmalg.lean'
# header prose
rep(f, """`FieldEqQ S q i o` is the field equation of `Cascade.Assembly.FieldEq` for the question
`q ∘ S.ins` (it agrees definitionally with `FieldEq` at `q = id`: `fieldEqQ_id`).

`LocalAmalg S q 𝓘` is amalgamation weakened twice: the glued member need only share the outside
part, satisfy the inside evidence and give the same answer to `q`.  It is the general construction
of this file: the release's `Amalg S` is its case `q = id`, `𝓘 = {True}` (T3) and its case of any
question with every inside point evidence in `𝓘` (T4); the constant and the identity question on
the diagonal are two settings of it that differ (T7); the dual condition for an outside class is
`LocalAmalg` of the exchanged pre-surgery `swapS S` at a constant question (T8).  The two are
not merged into one definition here because the special case is the release's: `Amalg` would have
to be restated there as `LocalAmalg` at `id` and `{True}`.  In the other direction the question
alone can be absorbed into the pre-surgery (`LocalAmalg S q {True}` is `Amalg` of the pre-surgery
with inside readout `m ↦ (S.ι (S.ins m), q (S.ins m))` and interface `Prod.fst`), but an inside
class cannot be absorbed by restricting the family to the evidence: the member `m'` that supplies
the outside part is not required to satisfy it.
""", """`Cascade.Assembly.FieldEqQ S q i o` is the field equation for the question `q ∘ S.ins`;
`Cascade.Assembly.FieldEq` is `FieldEqQ` at `q = id` by definition.

`Cascade.Assembly.LocalAmalg S q 𝓘` is amalgamation weakened twice: the glued member need only
share the outside part, satisfy the inside evidence and give the same answer to `q`.  It is the
general construction: the foundation defines `Amalg S` as its case `q = id`, `𝓘 = {True}`
(`Cascade.Assembly.amalg_iff` gives the unfolded form), and `Amalg` is also its case of any
question with every inside point evidence in `𝓘` (T4); the constant and the identity question on
the diagonal are two settings of it that differ (T7); the dual condition for an outside class is
`LocalAmalg` of the exchanged pre-surgery `swapS S` at a constant question (T8).  Both definitions
were first stated in this file and are now the foundation's; this file keeps the theorems.  In the
other direction the question alone can be absorbed into the pre-surgery (`LocalAmalg S q {True}`
is `Amalg` of the pre-surgery with inside readout `m ↦ (S.ι (S.ins m), q (S.ins m))` and interface
`Prod.fst`), but an inside class cannot be absorbed by restricting the family to the evidence: the
member `m'` that supplies the outside part is not required to satisfy it.
""", 1)
rep(f, "* T3 `amalg_iff_localAmalg_id`, `amalg_of_localAmalg_fibreInj`.\n", "* T3 `amalg_of_localAmalg_fibreInj`, `amalg_of_localAmalg_true` (at the identity question and\n  `{True}` local amalgamation is `Amalg` by definition).\n", 1)
# research FieldEqQ, fieldEqQ_id, LocalAmalg: now Cascade.Assembly's
rep(f, """/-- The field equation for the question `q ∘ ins` under evidences `i`, `o`
(first stated as RR-14's `RR14.FieldEqQ`, and restated by the RR-13 and RR-14 critics; those files,
`RECOVERIES/RR-14/AnyQuestion.lean`, `RECOVERIES/RR-14/Critic2.lean` and `CriticRR13/Ch10.lean`,
now import this one). -/
def FieldEqQ (S : PreSurgery Γ X Y I) (q : X → A) (i : X → Prop) (o : Y → Prop) : Prop :=
  Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
    ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
      Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)

/-- At the identity question `FieldEqQ` is the release's `FieldEq`, definitionally. -/
theorem fieldEqQ_id (S : PreSurgery Γ X Y I) (i : X → Prop) (o : Y → Prop) :
    FieldEqQ S id i o = FieldEq S i o := rfl

/-- Pointwise form of `FieldEqQ`""", """/-- Pointwise form of `Cascade.Assembly.FieldEqQ` (the field equation for the question `q ∘ ins`
under evidences `i`, `o`; first stated as RR-14's `RR14.FieldEqQ`)""", 1)
rep(f, """/-- **Local amalgamation** for question `q` and inside class `𝓘`. -/
def LocalAmalg (S : PreSurgery Γ X Y I) (q : X → A) (𝓘 : Set (X → Prop)) : Prop :=
  ∀ m ∈ Γ, ∀ m' ∈ Γ, S.ι (S.ins m) = S.κ (S.out m') → ∀ i ∈ 𝓘, i (S.ins m) →
    ∃ m'' ∈ Γ, S.out m'' = S.out m' ∧ i (S.ins m'') ∧ q (S.ins m'') = q (S.ins m)

""", "", 1)
rep(f, "  intro m hm m' hm' he i _ him\n  obtain ⟨m'', hm'', e1, e2⟩ := hA m hm m' hm' he\n", "  intro m hm m' hm' he i _ him\n  obtain ⟨m'', hm'', e1, e2⟩ := (amalg_iff S).1 hA m hm m' hm' he\n", 1)
rep(f, "    (h𝓘 : ∀ m ∈ Γ, ∃ i ∈ 𝓘, i (S.ins m)) (h : LocalAmalg S q 𝓘) : Amalg S := by\n  intro m hm m' hm' he\n", "    (h𝓘 : ∀ m ∈ Γ, ∃ i ∈ 𝓘, i (S.ins m)) (h : LocalAmalg S q 𝓘) : Amalg S := by\n  rw [amalg_iff]\n  intro m hm m' hm' he\n", 1)
rep(f, """/-- **T3.** The identity question needs no inside evidence. -/
theorem amalg_iff_localAmalg_id (S : PreSurgery Γ X Y I) :
    Amalg S ↔ LocalAmalg S id {fun _ => True} :=
  ⟨fun h => localAmalg_of_amalg S h _ _,
    amalg_of_localAmalg_true S id (fun _ _ _ e => e)⟩

""", "", 1)
rep(f, "  refine ⟨fun h => ?_, fun h => localAmalg_of_amalg S h q 𝓘⟩\n  intro m hm m' hm' he\n", "  refine ⟨fun h => ?_, fun h => localAmalg_of_amalg S h q 𝓘⟩\n  rw [amalg_iff]\n  intro m hm m' hm' he\n", 1)
rep(f, "    (h : ∀ m ∈ Γ, ∀ m' ∈ Γ, FieldEqQ S q (· = S.ins m) (· = S.out m')) : Amalg S := by\n  intro m hm m' hm' he\n", "    (h : ∀ m ∈ Γ, ∀ m' ∈ Γ, FieldEqQ S q (· = S.ins m) (· = S.out m')) : Amalg S := by\n  rw [amalg_iff]\n  intro m hm m' hm' he\n", 1)
rep(f, "    (hI : Isolates S.ι S.κ q 𝓘) (h : LocalAmalg S q 𝓘) : Amalg S := by\n  intro m hm m' hm' he\n", "    (hI : Isolates S.ι S.κ q 𝓘) (h : LocalAmalg S q 𝓘) : Amalg S := by\n  rw [amalg_iff]\n  intro m hm m' hm' he\n", 1)
rep(f, "  obtain ⟨m'', hm'', e1, e2⟩ := h _ hc hL (x, y₂) ⟨rfl, Or.inr rfl⟩ (x₀, y)", "  obtain ⟨m'', hm'', e1, e2⟩ := (amalg_iff _).1 (h _ hc hL) (x, y₂) ⟨rfl, Or.inr rfl⟩ (x₀, y)", 1)
rep(f, "theorem diag_id_not_local : ¬ LocalAmalg diagS id {fun _ => True} :=\n  fun h => diag_not_amalg ((amalg_iff_localAmalg_id diagS).2 h)", "theorem diag_id_not_local : ¬ LocalAmalg diagS id {fun _ => True} :=\n  diag_not_amalg", 1)
rep(f, """theorem amalg_swapS_iff (S : PreSurgery Γ X Y I) : Amalg (swapS S) ↔ Amalg S := by
  constructor""", """theorem amalg_swapS_iff (S : PreSurgery Γ X Y I) : Amalg (swapS S) ↔ Amalg S := by
  rw [amalg_iff, amalg_iff]
  constructor""", 1)
rep(f, "  have hA := h Γ' hc' ((fieldEqQ_dual_iff _ 𝓞).2 hD)\n  intro m hm m' hm' he\n", "  have hA := (amalg_iff _).1 (h Γ' hc' ((fieldEqQ_dual_iff _ 𝓞).2 hD))\n  rw [amalg_iff]\n  intro m hm m' hm' he\n", 1)

# ---- batch 10 ----
f='RECOVERIES/RR-14/Critic2.lean'
rep(f, "import Research.B001.LocalAmalg\n", "", 1)
rep(f, "open B001.Local (FieldEqQ)\n", "", 1)
rep(f, """(1) `FieldEqQ` (RR14 AnyQuestion's notion, imported as `B001.Local.FieldEqQ`) at `q = id` is
    `FieldEq` by `rfl`;
    the forcing""", """(1) `FieldEqQ` (RR14 AnyQuestion's notion, now `Cascade.Assembly.FieldEqQ`) at `q = id` is
    `FieldEq`: by `rfl` when checked, and now by the foundation's definition of `FieldEq`;
    the forcing""", 1)
rep(f, """/-- (1a) At the identity question `FieldEqQ` is literally `FieldEq`. -/
theorem fieldEqQ_id (S : PreSurgery Γ X Y I) (i : X → Prop) (o : Y → Prop) :
    FieldEqQ S id i o ↔ FieldEq S i o := Iff.rfl

""", "", 1)
rep(f, "    Amalg S := by\n  intro m hm m' hm' he\n  have key := h (fun x => x = S.ins m) (fun y => y = S.out m')", "    Amalg S := by\n  rw [amalg_iff]\n  intro m hm m' hm' he\n  have key := h (fun x => x = S.ins m) (fun y => y = S.out m')", 1)
rep(f, "(h : Resolves Γ (val S) S.ins) : Amalg S := by\n  intro m hm m' hm' he", "(h : Resolves Γ (val S) S.ins) : Amalg S := by\n  rw [amalg_iff]\n  intro m hm m' hm' he", 1)
f='RECOVERIES/RR-14/AnyQuestion.lean'
rep(f, "import Research.B001.LocalAmalg\n\nopen B001.Local (FieldEqQ)\n", "", 1)
rep(f, """`FieldEqQ` and `fieldEq_q_iff_amalg` were first stated here; they are now declared once in
`Research/B001/LocalAmalg.lean` (as `B001.Local.FieldEqQ` and `B001.Local.fieldEqQ_iff_amalg`, a
corollary of B001's T4), which this file imports.""", """`FieldEqQ` and `fieldEq_q_iff_amalg` were first stated here.  `FieldEqQ` is now the foundation's
`Cascade.Assembly.FieldEqQ`, and `fieldEq_q_iff_amalg` is `B001.Local.fieldEqQ_iff_amalg` in
`Research/B001/LocalAmalg.lean` (a corollary of B001's T4).""", 1)
f='CriticRR13/Ch10.lean'
rep(f, "import Research.B001.LocalAmalg\n", "", 1)
rep(f, "open B001.Local (FieldEqQ)\n", "", 1)
rep(f, ":= h (true, true) rfl (false, false) rfl rfl\n    have hm' : m.1 = m.2 := hm", ":= (amalg_iff _).1 h (true, true) rfl (false, false) rfl rfl\n    have hm' : m.1 = m.2 := hm", 1)
rep(f, "∃ m ∈ diag, (diagS.out m = true)", "∃ m ∈ Set.diagonal Bool, (diagS.out m = true)", 1)
rep(f, "Field (restrict diag (fun m => True", "Field (restrict (Set.diagonal Bool) (fun m => True", 1)

# ---- batch 11 ----
f='Research/B023/MiddlePassage.lean'
rep(f, 'exImg (conv S) Z', 'exImg (dual S) Z', 2)
rep(f, 'simp only [Arr, Dep, exImg, conv, ', 'simp only [Arr, Dep, exImg, dual, ', 1)
f='Research/B030/JoinInterface.lean'
rep(f, "iff the two kernels permute iff two-reading gluing holds iff `Cascade.Assembly.EqRep K`.", "iff the two kernels permute iff two-reading gluing holds iff `K` is equality of two\n   single-valued interface readouts (`Cascade.Assembly.difunctional_iff_readouts`).", 1)
rep(f, """/-- **Via the release:** `K = Kσ` iff `K` is equality of single interface values
(`Cascade.Assembly.EqRep`), by `Cascade.Assembly.eqRep_iff_difunctional`. -/
theorem K_eq_Kσ_iff_eqRep (i j : ι) :
    K v i j = Kσ v i j ↔ Cascade.Assembly.EqRep (K v i j) := by
  rw [K_eq_Kσ_iff_difunctional, Cascade.Assembly.eqRep_iff_difunctional]""", """/-- **Via the foundation:** `K = Kσ` iff `K` is equality of single interface values, by
`Cascade.Assembly.difunctional_iff_readouts`. -/
theorem K_eq_Kσ_iff_readouts (i j : ι) :
    K v i j = Kσ v i j ↔
      ∃ (I : Type) (f : L i → I) (g : L j → I), ∀ x y, K v i j x y ↔ f x = g y := by
  rw [K_eq_Kσ_iff_difunctional, Cascade.Assembly.difunctional_iff_readouts]""", 1)
rep('COMMISSIONS/B3-A05/exterior/Drain.lean', "no single interface value represents it (`NonDifunctional.not_eqRep`)", "no single interface value represents it (`NonDifunctional.not_difunctional`, by\n`difunctional_iff_readouts`)", 1)

# ---- batch 12 ----
# jAnsS s q σ -> jAns s q σ (the reading is now an argument of jAns)
rep('Research/B1B90/JointBridge.lean', 'some (J.jAnsS s q (cur x))', 'some (J.jAns s q (cur x))', 1)
# ans_of_ans_bot_struct hs hG h -> P.bot_ans hs hG h
rep('Research/CT02/RouteTransfer.lean', 'ans_of_ans_bot_struct struct G_completes bot_yes', 'P.bot_ans struct G_completes bot_yes', 1)
# CE17Lex/Bridges: the examples that only connected a declaration to its (now deleted) restatement go
f='Research/CE17Lex/Bridges.lean'
rep(f, "/-! CE-17 lexicographer-1: bridges between restated declarations (release 1.0.1). -/", "/-! CE-17 lexicographer-1: bridges between restated declarations (release 1.0.1).\n\nThe foundation candidate consolidated the pairs `ans_of_ans_bot` / `ans_of_ans_bot_struct` /\n`Form.Pres.bot_ans`, `ans_top_of_hom` / `Form.Pres.ans_top`, and the four example-local identities\n(`Crossing.V`, `Implication.sig`, `Combined.gG'`, `Ops.sizeSel`); the `rfl` checks of those pairs\nthat stood here are gone with the restatements. -/", 1)
rep(f, """/-- `ans_of_ans_bot` and `Form.Pres.bot_ans` have one statement. -/
example : type_of% @ans_of_ans_bot = type_of% @Form.Pres.bot_ans := rfl

/-- `ans_of_ans_bot` follows from `ans_of_ans_bot_struct` by dropping `hr`. -/
example {P : Pres} {G : Comp} (hs : P.struct = true) (hr : P.resolved = true) (hG : P.Completes G)
    {S T : List ℕ} {ℓ : ℕ} (h : P.Ans P.bot S T ℓ) : P.Ans G S T ℓ :=
  ans_of_ans_bot_struct hs hG h

""", "", 1)
rep(f, """/-- `ans_top_of_hom` is `Form.Pres.ans_top` with an extra, unused hypothesis. -/
example {P : Pres} {G : Comp} (hG : P.Completes G) (_htop : P.Completes P.top) {S T : List ℕ} {ℓ : ℕ}
    (h : P.Ans G S T ℓ) : P.Ans P.top S T ℓ :=
  P.ans_top hG h

""", "", 1)
rep(f, """/-! ## Example-local identities -/

example : Cascade.Language.Examples.Implication.OneSided.V =
    Cascade.Language.Examples.Implication.Crossing.V := rfl
example : Cascade.Language.Boundary.sig = Cascade.Language.Examples.Implication.sig := rfl
example : Ops.gG = Combined.gG' := rfl
example : Ops.sizeSel = fun O V => Reduce.choosePlan O V := rfl

""", "", 1)

# ---- batch 13 ----
rep('Research/ReaderLoading.lean', """    (h : Set.InjOn (fun m => S.ι (S.ins m)) Γ) : Amalg S := by
  intro m hm m' hm' he""", """    (h : Set.InjOn (fun m => S.ι (S.ins m)) Γ) : Amalg S := by
  rw [amalg_iff]
  intro m hm m' hm' he""", 1)
rep('Research/ReaderLoading.lean', """theorem amalPS_amalg (E R g : K) : Amalg (amalPS E R g) := by
  rintro""", """theorem amalPS_amalg (E R g : K) : Amalg (amalPS E R g) := by
  rw [amalg_iff]
  rintro""", 1)
rep('Research/SpanMult.lean', 'Organization.Lift.comp', 'Cascade.Relational.comp', 3)

# ---- batch 14 ----
# Step 3: Research/EqvGenInvariant.lean -> Cascade.Agreement.eq_of_eqvGen (family B-a1c44db7fa3d32bb)
rep('Research/CoherentIdentification.lean', 'import Mathlib\nimport Research.EqvGenInvariant\n', 'import Mathlib\nimport Cascade.Agreement\n', 1)
rep('Research/CoherentIdentification.lean', 'namespace CoherentIdentification\n\nopen Relation\n', 'namespace CoherentIdentification\n\nopen Relation\nopen Cascade.Agreement (eq_of_eqvGen)\n', 1)
rep('Research/CoherentIdentificationProbe.lean', 'open Relation Network Triangle\n', 'open Relation Network Triangle\nopen Cascade.Agreement (eq_of_eqvGen)\n', 1)
rep('RECOVERIES/B052/CommonQuestion.lean', 'import Mathlib\nimport Research.EqvGenInvariant\n', 'import Mathlib\nimport Cascade.Agreement\n', 1)
rep('RECOVERIES/B052/CommonQuestion.lean', 'namespace B052\n', 'namespace B052\n\nopen Cascade.Agreement (eq_of_eqvGen)\n', 1)

# ---- batch 15 ----
# Step 3: the file's own empty world -> Cascade.Reference.World.empty
f='Critic/B1A01Critic.lean'
rep(f, 'def Wm : World := ⟨fun _ => none, fun _ => false, fun _ _ => false⟩\n', '', 1)
rx(f, r'\bWm\b', 'World.empty', 5)

# ---- batch 16 ----
# Step 3: the file's own ungated edge -> Prep.GEdge.ungated
f='Research/HiddenRouteCapExamples.lean'
rep(f, '/-- An ungated edge. -/\ndef ge (a b : Nat) : GEdge := ⟨a, b, .always⟩\n\n', '', 1)
rx(f, r'\bge (?=[0-9a-z(])', 'GEdge.ungated ', None)
rx('Research/HiddenRouteCapCritique.lean', r'\bge (?=[0-9a-z(])', 'GEdge.ungated ', 4)

# ---- batch 17 ----
# Step 3: CascadeResearch.Reference.noAtoms -> Cascade.Reference.Atoms.empty; Research/Reference/NoAtoms.lean deleted
f='Research/A005/Transfer.lean'
rep(f, 'import Research.Reference.NoAtoms\n', '', 1)
rep(f, '/-! The second supplier, in which nothing holds, is `CascadeResearch.Reference.noAtoms`. -/\nopen CascadeResearch.Reference (noAtoms)\n', '/-! The second supplier, in which nothing holds, is `Cascade.Reference.Atoms.empty`. -/\n', 1)
rx(f, r'(?<![\w.])noAtoms\b', 'Atoms.empty', None)
f='COMMISSIONS/B3-A01/degrees/Attribution.lean'
rep(f, 'import Research.Reference.NoAtoms\n', '', 1)
rep(f, 'open CascadeResearch.Reference (noAtoms)\n', '', 1)
rep(f, '`CascadeResearch.Reference.noAtoms`', '`Cascade.Reference.Atoms.empty`', 1)
rx(f, r'(?<![\w.])noAtoms\b', 'Atoms.empty', None)
f='COMMISSIONS/B3-A01/degrees/CriticProbe.lean'
rep(f, 'open CascadeResearch.Reference (noAtoms)\n', '', 1)
rep(f, '`CascadeResearch.Reference.noAtoms`', '`Cascade.Reference.Atoms.empty`', 1)
rx(f, r'(?<![\w.])noAtoms\b', 'Atoms.empty', None)
f='COMMISSIONS/CE-02/preserved/critic-placement/Critic/Placement.lean'
rep(f, 'import Research.Reference.NoAtoms\n', '', 1)
rep(f, 'open CascadeResearch.Reference (noAtoms)\n', '', 1)
rep(f, '`CascadeResearch.Reference.noAtoms`', '`Cascade.Reference.Atoms.empty`', 1)
rx(f, r'(?<![\w.])noAtoms\b', 'Atoms.empty', None)
f='COMMISSIONS/CE-02/preserved/lex-trial-bearer/LexTrial/VaryingPlacement.lean'
rep(f, 'import Research.Reference.NoAtoms\n', '', 1)
rep(f, 'open CascadeResearch.Reference (noAtoms)\n', '', 1)
rep(f, '`CascadeResearch.Reference.noAtoms`', '`Cascade.Reference.Atoms.empty`', 1)
rx(f, r'(?<![\w.])noAtoms\b', 'Atoms.empty', None)
f='COMMISSIONS/B3-A02/attribution/Designation.lean'
rep(f, 'open CascadeResearch.Reference (noAtoms)\n', '', 1)
rx(f, r'(?<![\w.])noAtoms\b', 'Atoms.empty', None)

# ---- batch 18 ----
# Step 3: B031.ResponseWarrants.B -> Organization.Incidence.wholesOf (family M-e60bd276ccdf69a8)
f='Research/Organized/ResponseWarrants.lean'
rep(f, 'import Mathlib\n', 'import Mathlib\nimport Organization.Incidence\n', 1)
rep(f, '`B R u = {x | R u x}`.', '`Organization.Incidence.wholesOf R u = {x | R u x}` (the adopted incidence fibre of the drive).', 1)
rep(f, 'open Function Filter Topology\n', 'open Function Filter Topology\nopen Organization.Incidence (wholesOf)\n', 1)
rep(f, '/-- The admitted response family at drive `u`. -/\ndef B (R : U → A → Prop) (u : U) : Set A := {x | R u x}\n\n', '', 1)
rep(f, '@[simp] theorem mem_B {R : U → A → Prop} {u : U} {x : A} : x ∈ B R u ↔ R u x := Iff.rfl', '@[simp] theorem mem_wholesOf {R : U → A → Prop} {u : U} {x : A} : x ∈ wholesOf R u ↔ R u x := Iff.rfl', 1)
rep(f, 'simp [DriveB, B]', 'simp [DriveB, wholesOf]', 1)
rep(f, 'simp only [mem_B, idBehaviour]', 'simp only [mem_wholesOf, idBehaviour]', 1)
rep(f, 'theorem B_eq_preimage', 'theorem wholesOf_eq_preimage', 1)
rep(f, 'is exactly `B R u` being', 'is exactly `wholesOf R u` being', 1)
rx(f, r'\bB (?=[R(i])', 'wholesOf ', None)
f='Research/Organized/ResponseWarrantsScalarInstance.lean'
rep(f, 'open B031.ResponseWarrants Function\n', 'open B031.ResponseWarrants Function\nopen Organization.Incidence (wholesOf)\n', 1)
rx(f, r'\bB (?=[R(i])', 'wholesOf ', 6)
f='Research/Organized/FeedbackWarrants.lean'
rep(f, 'open Function Filter Topology B031.ResponseWarrants\n', 'open Function Filter Topology B031.ResponseWarrants\nopen Organization.Incidence (wholesOf)\n', 1)
rx(f, r'\bB (?=[R(i])', 'wholesOf ', None)

# ---- batch 19 ----
# Amalg is LocalAmalg at id / {True}: proofs that used its old unfolded body go through amalg_iff (second layer)
rep('B1B91/Critic1.lean', "  rw [col_eq_predicted_iff]\n  constructor\n  · intro hA y ⟨n, hn, hy⟩", "  rw [col_eq_predicted_iff, amalg_iff]\n  constructor\n  · intro hA y ⟨n, hn, hy⟩", 1)
rep('B1B91/Lex1Probes.lean', "      join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) := by\n  constructor\n  · intro hA\n", "      join (S.ins '' Γ) (S.out '' Γ) (fun x y => S.ι x = S.κ y) := by\n  rw [amalg_iff]\n  constructor\n  · intro hA\n", 1)
f='COMMISSIONS/B3-A05/exterior/Redundant.lean'
rep(f, "theorem amalg_actInside (org : Org) : Amalg (actInside org) := by\n  rintro", "theorem amalg_actInside (org : Org) : Amalg (actInside org) := by\n  rw [amalg_iff]\n  rintro", 1)
rep(f, "  obtain ⟨m, hm, e1, e2⟩ := hA _ m1 _ m3 he", "  obtain ⟨m, hm, e1, e2⟩ := (amalg_iff S).1 hA _ m1 _ m3 he", 1)
f='RECOVERIES/B1-A03/Lead.lean'
rep(f, "    Amalg S ↔ Resolves (S.ins '' Γ) S.ι (sect S) := by\n  constructor", "    Amalg S ↔ Resolves (S.ins '' Γ) S.ι (sect S) := by\n  rw [amalg_iff]\n  constructor", 1)
rep(f, "(h : Resolves Γ (val S) S.out) : Amalg S := by\n  intro m hm m' hm' e", "(h : Resolves Γ (val S) S.out) : Amalg S := by\n  rw [amalg_iff]\n  intro m hm m' hm' e", 1)
rep(f, "  refine ⟨fun m _ m' _ _ => ⟨(m.1, m'.2), trivial, rfl, rfl⟩, fun h => ?_⟩", "  refine ⟨(amalg_iff _).2 fun m _ m' _ _ => ⟨(m.1, m'.2), trivial, rfl, rfl⟩, fun h => ?_⟩", 1)
rep('Research/B002/Reroot.lean', "  obtain ⟨s'', hs'', e1, e2⟩ := amalg_own T hp hne s hs s' hs' hv", "  obtain ⟨s'', hs'', e1, e2⟩ := (amalg_iff _).1 (amalg_own T hp hne) s hs s' hs' hv", 1)

# ---- batch 20 ----
# third layer of the Amalg shape change
rep('COMMISSIONS/B3-A05/exterior/CriticProbe.lean', "theorem amalg_whole_family (org : Org) : Amalg (splitT org) := by\n  rintro", "theorem amalg_whole_family (org : Org) : Amalg (splitT org) := by\n  rw [amalg_iff]\n  rintro", 1)
f='COMMISSIONS/B3-A05/exterior/Recovery.lean'
rep(f, "  obtain ⟨m, hm, hm1, hm2⟩ := amalg _ a _ c (by", "  obtain ⟨m, hm, hm1, hm2⟩ := (amalg_iff S).1 amalg _ a _ c (by", 1)
rep(f, "    rintro ⟨x,u⟩ hu ⟨y,t⟩ ht eqv\n    change Redundant.gasAtFixture org x = t.odor at eqv", "    rw [amalg_iff]\n    rintro ⟨x,u⟩ hu ⟨y,t⟩ ht eqv\n    change Redundant.gasAtFixture org x = t.odor at eqv", 1)

# ---- batch 21 ----
# the critic's own FieldEqQ is the definition now adopted as Cascade.Assembly.FieldEqQ (opened here)
f='CriticB001/Forcing.lean'
rep(f, """/-- The field equation for the question `q` under inside evidence `i`, outside evidence `o`. -/
def FieldEqQ {M : Type} {Γ : Set M} (S : PreSurgery Γ X Y I) (q : X → A)
    (i : X → Prop) (o : Y → Prop) : Prop :=
  Field (restrict Γ (fun m => i (S.ins m) ∧ o (S.out m))) (q ∘ S.ins) =
    ⋃ v ∈ {v | ∃ m ∈ Γ, o (S.out m) ∧ S.κ (S.out m) = v},
      Field (restrict Γ (fun m => i (S.ins m) ∧ S.ι (S.ins m) = v)) (q ∘ S.ins)

""", "", 1)
rep(f, "* `FieldEqQ` is the field equation for a question `q : X → A` (as `RR14.FieldEqQ` /\n  the statement of `B1B91.Ladder.fieldEq_q_iff_amalg`).", "* The field equation for a question `q : X → A` is the adopted `Cascade.Assembly.FieldEqQ`\n  (the statement of `B1B91.Ladder.fieldEq_q_iff_amalg`).", 1)

# ---- batch 22 ----
# F-d2ad93e851050aeb: the research theorem is the candidate's Cascade.Assembly.difunctional_iff_readouts with its sides swapped
f='COMMISSIONS/B3-A10/histories/Records.lean'
rx(f, r"/-- \*\*Global identifiers represent exactly the difunctional alignments\.\*\* -/\ntheorem globalIds_iff_difunctional(?s:.*?)        exact this\n\n", "", 1)
rep(f, "(`globalIds_iff_difunctional`), and satisfaction", "(the adopted `Cascade.Assembly.difunctional_iff_readouts`), and satisfaction", 1)

# ---- batch 23 (docstring rewrap after batch 9) ----
rep('Research/B001/LocalAmalg.lean', """under evidences `i`, `o`; first stated as RR-14's `RR14.FieldEqQ`): the left side is always contained in the right (by `compat`),
so the equation says exactly that every right-side witness has a left-side witness with the same
answer. -/""", """under evidences `i`, `o`; first stated as RR-14's `RR14.FieldEqQ`): the left side is always
contained in the right (by `compat`), so the equation says exactly that every right-side witness
has a left-side witness with the same answer. -/""", 1)

# ---- files deleted (git rm), not expressed as replacements ----
# Research/CE17Lex/Named.lean        its one theorem compared two statements the candidate made one
# Research/RR14C3/MinimalAlways.lean its two theorems are Cascade.Support.shrink_all_false / shrink_minimal
# Research/EqvGenInvariant.lean      eq_of_eqvGen is Cascade.Agreement.eq_of_eqvGen
# Research/Reference/NoAtoms.lean    noAtoms is Cascade.Reference.Atoms.empty
