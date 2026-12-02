import ASIDyn.Dynamics01.Interp.ThermalWitness
import ASIDyn.Dynamics02.Math.Partition
import ASIDyn.Dynamics04.Math.Replay

/-!
# ASIDyn.Dynamics04.Interp.ThermalEvent — the thermal shared event with differently cut histories

STATUS: Private candidate of the isolated ASI extension (Dynamics04; not accepted, not promoted; Cascade
unchanged).  A fully checked test of `ASIMath.Dynamics.EventAssembly` in the declared model of
`ASIDyn.Dynamics01.Interp.ThermalJunction`; not a thermal theory.  Namespace
`ASIInterp.Dynamics.EventAssembly.Thermal`.

## What is inherited, unchanged (Dynamics01)

The one-way pair `thermal` (two quasi-static junctions, the first junction's temperature is the second's
hot-side reference); its declared laws (formation = balance with installed positive conductances and the
reference in the installed range; segments = formed throughout with constant bearer, NO continuity or rate
condition; operation `addCold g`, guard `0 < g`); the joint segments `pA₁` on `[0, 1]` and `pA₂` on `[1, 2]`;
the shared event `evA` of `op = addCold 1` at time `1`; the other formed start `xB` with the same joint key
and different installed splits.  Durations are positive on both sides and the event time is `1`.

## The four presentations (new here)

Each component is presented separately on each side, with its own retained profile and its own cuts:

| | before the event, from `0` | after the event, from `1` |
|---|---|---|
| initiator | `wI`: cuts `1/3, 1` | `vI`: cuts `3/2, 2` |
| passive | `wP`: cuts `1/2, 1` | `vP`: cuts `5/4, 2` |

No interior cut is shared (`cuts_differ`).  The derived common cells are `1/3, 1/2, 1` before and
`5/4, 3/2, 2` after (`common_pre`, `common_post`), each derived on its own side.

## Results

* `frame`, `parts`: the cut hypotheses and the component data at the four actual joint presents
  `pA₁ 0`, `pA₁ 1`, `pA₂ 1`, `pA₂ 2`.
* `join_of_law`: the joined history obtained END-TO-END FROM THE COMPONENT LAWS: the initiator's local
  operation between its actual presents (`hop_actual`, from `op_intro`), the passive bearer kept
  (`bearer_actual`), and the connector premise on each block.  `joined` is the same through the typed
  event of Dynamics01.
* `word`, `run`: the labelled realization with one `OpPiece.evt` at `1`, and the timed joint run on `[0, 2]`.
* `readouts_jump`, `passive_changed'`: the recorded readouts before and after differ and the passive
  present actually changes; nothing equates them.
* `erasure_not_equivalent`: the erased pieces of the `addCold 2` word are realized between the witnessed
  outer presents and the labelled `addCold 2` word is not.
* `carriers`: the named-witness route: one joint behaviour per block that IS `pA₁` on `[0, 1]` and `pA₂` on
  `[1, 2]`; so at the passive part's own cut `1/2` the initiator's present is its segment's value there,
  and the event relates the two behaviours at `1`.
* `recover_originals`: every joined history on the derived cells gives back the four original
  presentations between the components of its own four presents.
* `replay_xB`: replay from the distinct same-key start `xB`: the same derived words and operation; the
  four original presentations for the replay's own presents; the typed event there; the initiator's
  operation and the kept passive bearer; a FURTHER CUT at `3/4` of the first block joined through the same
  replay presents; and the timed run.
* `component_cut_keeps_junction`: cutting the passive presentation further and deriving the common cells
  again keeps the four presents of every joined history.
* `replay_own_presents`: in EVERY such replay the passive bearer through the event is the start's own
  `βB` and the initiator's is `βi₂`, so the replay's event presents are not the witnessed ones.

Scope.  One model, one operation, one history, concrete numbers.  The inherited thermal laws are supplied
laws of an idealized model.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics.EventAssembly.Thermal

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly ASIInterp.Dynamics.Thermal

noncomputable section

/-! ## Generic facts used by the two thermal files

`common_lt_cuts`, `common_gt_cuts`, `carries_bearers`, `realizes_bearers` (and `agree_of_wagree` below) are
not thermal: they are placed here because only these tests use them. -/

/-- The common subdivision of two two-cell words whose interior cuts are `c₁ < c₂`. -/
theorem common_lt_cuts {K₁ K₂ : Type} (q₁ : ℝ → K₁) (q₂ : ℝ → K₂) {c₁ c₂ e : ℝ} (h : c₁ < c₂)
    (h' : c₂ < e) :
    cPair (common (constWord q₁ [c₁, e]) (constWord q₂ [c₂, e])) =
      constWord (fun t => (q₁ t, q₂ t)) [c₁, c₂, e] := by
  have hc : common [(c₁, q₁), (e, q₁)] [(c₂, q₂), (e, q₂)] =
      [(c₁, q₁, q₂), (c₂, q₁, q₂), (e, q₁, q₂)] := by
    rw [common_lt h, common_gt h', common_eq, common_nil_left]
  exact congrArg cPair hc

/-- The common subdivision of two two-cell words whose interior cuts are `c₂ < c₁`. -/
theorem common_gt_cuts {K₁ K₂ : Type} (q₁ : ℝ → K₁) (q₂ : ℝ → K₂) {c₁ c₂ e : ℝ} (h : c₂ < c₁)
    (h' : c₁ < e) :
    cPair (common (constWord q₁ [c₁, e]) (constWord q₂ [c₂, e])) =
      constWord (fun t => (q₁ t, q₂ t)) [c₂, c₁, e] := by
  have hc : common [(c₁, q₁), (e, q₁)] [(c₂, q₂), (e, q₂)] =
      [(c₂, q₁, q₂), (c₁, q₁, q₂), (e, q₁, q₂)] := by
    rw [common_gt h, common_lt h', common_eq, common_nil_left]
  exact congrArg cPair hc

/-- **Bearers along a carried joint word.**  If both bearers are constant on every admissible segment of a
joint dynamics of junction pairs, they are the same at the end of a carried word as at its start. -/
theorem carries_bearers {K : Type} {D : Dyn ℝ (Junction × Junction)} {π : Junction × Junction → K}
    (hL : ∀ {a b : ℝ} {p : ℝ → Junction × Junction}, D.L.Adm a b p → ∀ t, a ≤ t → t ≤ b →
      (p t).1.b = (p a).1.b ∧ (p t).2.b = (p a).2.b) {g : ℝ → Junction × Junction} :
    ∀ {w : SegWord K} {a : ℝ}, Carries D π g a w →
      (g (endT a w)).1.b = (g a).1.b ∧ (g (endT a w)).2.b = (g a).2.b
  | [], _, _ => ⟨rfl, rfl⟩
  | (b, _) :: w, a, h => by
      obtain ⟨hab, hp, -, hR⟩ := h
      obtain ⟨i₁, i₂⟩ := carries_bearers hL (w := w) hR
      obtain ⟨j₁, j₂⟩ := hL hp b hab (le_refl b)
      exact ⟨i₁.trans j₁, i₂.trans j₂⟩

/-- The same for a realization between two presents. -/
theorem realizes_bearers {K : Type} {D : Dyn ℝ (Junction × Junction)} {π : Junction × Junction → K}
    (hL : ∀ {a b : ℝ} {p : ℝ → Junction × Junction}, D.L.Adm a b p → ∀ t, a ≤ t → t ≤ b →
      (p t).1.b = (p a).1.b ∧ (p t).2.b = (p a).2.b) {w : SegWord K} {a : ℝ}
    {X Y : Junction × Junction} (h : Realizes D π (pieces a w) X Y) :
    Y.1.b = X.1.b ∧ Y.2.b = X.2.b := by
  obtain ⟨g, hc, rfl, rfl⟩ := realizes_carrier h
  exact carries_bearers hL hc

/-- In the thermal joint dynamics both bearers are constant on a segment. -/
theorem thermal_seg_bearers {a b : ℝ} {p : ℝ → Junction × Junction}
    (hp : thermal.conn.dyn.L.Adm a b p) (t : ℝ) (h1 : a ≤ t) (h2 : t ≤ b) :
    (p t).1.b = (p a).1.b ∧ (p t).2.b = (p a).2.b :=
  ⟨hp.1.2 t h1 h2, hp.2.1.2 t h1 h2⟩

/-! ## The four component presentations -/

/-- The initiator's behaviour before the event. -/
def uI₁ : ℝ → Junction := fun t => (pA₁ t).1

/-- The passive junction's behaviour before the event. -/
def uP₁ : ℝ → Junction := fun t => (pA₁ t).2

/-- The initiator's behaviour after the event. -/
def uI₂ : ℝ → Junction := fun t => (pA₂ t).1

/-- The passive junction's behaviour after the event. -/
def uP₂ : ℝ → Junction := fun t => (pA₂ t).2

/-- The initiator's word before the event: cuts `1/3`, `1`. -/
def wI : SegWord JKey := constWord (fun t => (uI₁ t).key) [1 / 3, 1]

/-- The passive word before the event: cuts `1/2`, `1`. -/
def wP : SegWord JKey := constWord (fun t => (uP₁ t).key) [1 / 2, 1]

/-- The initiator's word after the event: cuts `3/2`, `2`. -/
def vI : SegWord JKey := constWord (fun t => (uI₂ t).key) [3 / 2, 2]

/-- The passive word after the event: cuts `5/4`, `2`. -/
def vP : SegWord JKey := constWord (fun t => (uP₂ t).key) [5 / 4, 2]

/-- **The component cuts differ on each side**: no interior cut is shared. -/
theorem cuts_differ :
    ((1 / 3 : ℝ) ∈ cuts wI ∧ (1 / 3 : ℝ) ∉ cuts wP ∧ (1 / 2 : ℝ) ∈ cuts wP ∧ (1 / 2 : ℝ) ∉ cuts wI) ∧
      ((3 / 2 : ℝ) ∈ cuts vI ∧ (3 / 2 : ℝ) ∉ cuts vP ∧ (5 / 4 : ℝ) ∈ cuts vP ∧
        (5 / 4 : ℝ) ∉ cuts vI) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> norm_num [wI, wP, vI, vP, cuts, constWord]

theorem ascI₁ : AscL (0 : ℝ) [1 / 3, 1] := ⟨by norm_num, by norm_num, trivial⟩

theorem ascP₁ : AscL (0 : ℝ) [1 / 2, 1] := ⟨by norm_num, by norm_num, trivial⟩

theorem ascI₂ : AscL (1 : ℝ) [3 / 2, 2] := ⟨by norm_num, by norm_num, trivial⟩

theorem ascP₂ : AscL (1 : ℝ) [5 / 4, 2] := ⟨by norm_num, by norm_num, trivial⟩

/-- **The cut frame**: before the event both words run from `0` to the event time `1`, after it from `1`
to `2`.  (`Frame` states strictly increasing cuts and the ends; positive span of each side follows here
because the words are nonempty.) -/
theorem frame : Frame 0 1 wI wP vI vP :=
  ⟨ascI₁, ascP₁, rfl, rfl, ascI₂, ascP₂, rfl⟩

/-- The initiator realizes its word before the event through its own segment. -/
theorem realI₁ : Realizes initDyn Junction.key (pieces 0 wI) (pA₁ 0).1 (pA₁ 1).1 :=
  (segment_partition_run (D := initDyn) (π := Junction.key) (p := uI₁) pA₁_adm.1 ascI₁ rfl).1

/-- The passive junction realizes its word before the event through its own segment. -/
theorem realP₁ : Realizes passDyn Junction.key (pieces 0 wP) (pA₁ 0).2 (pA₁ 1).2 :=
  (segment_partition_run (D := passDyn) (π := Junction.key) (p := uP₁) pA₁_adm.2.1 ascP₁ rfl).1

/-- The initiator realizes its word after the event. -/
theorem realI₂ : Realizes initDyn Junction.key (pieces 1 vI) (pA₂ 1).1 (pA₂ 2).1 :=
  (segment_partition_run (D := initDyn) (π := Junction.key) (p := uI₂) pA₂_adm.1 ascI₂ rfl).1

/-- The passive junction realizes its word after the event. -/
theorem realP₂ : Realizes passDyn Junction.key (pieces 1 vP) (pA₂ 1).2 (pA₂ 2).2 :=
  (segment_partition_run (D := passDyn) (π := Junction.key) (p := uP₂) pA₂_adm.2.1 ascP₂ rfl).1

/-- **The connector premise before the event**, from the pointwise connection of the two behaviours. -/
theorem compat_pre : PCompat thermal.conn.C 0 wI wP :=
  pcompat_of_carriers (D₁ := initDyn) (D₂ := passDyn) (π₁ := Junction.key) (π₂ := Junction.key)
    (segment_carries (D := initDyn) (π := Junction.key) (p := uI₁) pA₁_adm.1 (le_refl 0) ascI₁ rfl)
    (segment_carries (D := passDyn) (π := Junction.key) (p := uP₁) pA₁_adm.2.1 (le_refl 0) ascP₁ rfl)
    (fun t h1 h2 => pA₁_adm.2.2 t h1 h2)

/-- **The connector premise after the event**, separately. -/
theorem compat_post : PCompat thermal.conn.C 1 vI vP :=
  pcompat_of_carriers (D₁ := initDyn) (D₂ := passDyn) (π₁ := Junction.key) (π₂ := Junction.key)
    (segment_carries (D := initDyn) (π := Junction.key) (p := uI₂) pA₂_adm.1 (le_refl 1) ascI₂ rfl)
    (segment_carries (D := passDyn) (π := Junction.key) (p := uP₂) pA₂_adm.2.1 (le_refl 1) ascP₂ rfl)
    (fun t h1 h2 => pA₂_adm.2.2 t h1 h2)

/-- **The component data** at the actual joint presents: start `pA₁ 0`, pre-event `pA₁ 1`, post-event
`pA₂ 1`, end `pA₂ 2`. -/
theorem parts : Parts thermal.conn 0 1 wI wP vI vP (pA₁ 0) (pA₁ 1) (pA₂ 1) (pA₂ 2) :=
  ⟨realI₁, realP₁, realI₂, realP₂, compat_pre, compat_post, pA₁_adm.2.2 0 (le_refl 0) zero_le_one⟩

/-! ## The derived common cells -/

/-- Before the event the derived cells end at `1/3`, `1/2`, `1` and carry Dynamics01's joint profile. -/
theorem common_pre : cPair (common wI wP) = constWord qA₁ [1 / 3, 1 / 2, 1] :=
  common_lt_cuts _ _ (by norm_num) (by norm_num)

/-- After the event the derived cells end at `5/4`, `3/2`, `2`. -/
theorem common_post : cPair (common vI vP) = constWord qA₂ [5 / 4, 3 / 2, 2] :=
  common_gt_cuts _ _ (by norm_num) (by norm_num)

/-! ## Target A on the test -/

/-- The initiator's local operation at reference `12`, from its own law (`op_intro`): one more unit cold
branch, the reference kept, the present re-formed on the enlarged bearer. -/
theorem hop_lit : OpRel op (solve βi 12) (solve (βi.add 1) 12) :=
  op_intro one_pos
    (solve_formed βi_inst (by show (0 : ℝ) ≤ 12; norm_num) (by show (12 : ℝ) ≤ 100; norm_num))

/-- The initiator's local operation between its ACTUAL pre- and post-event presents, from its own law. -/
theorem hop_actual : thermal.Op op (pA₁ 1).1 (pA₂ 1).1 := by
  rw [pA₁_one, pA₂_one]
  exact hop_lit

/-- The passive bearer is kept between the passive part's actual presents. -/
theorem bearer_actual : thermal.F.bearer (pA₂ 1).2 = thermal.F.bearer (pA₁ 1).2 := rfl

/-- **The joined history, end-to-end from the component laws**: the four presentations, the connector
premise on each block, the initiator's operation and the kept bearer. -/
theorem join_of_law :
    Parts thermal.conn 0 1 wI wP vI vP (pA₁ 0) (pA₁ 1) (pA₂ 1) (pA₂ 2) ∧
      thermal.conn.SEv op (pA₁ 1) (pA₂ 1) ∧
      EvJoin thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 (cPair (common wI wP)) 1 op
        (cPair (common vI vP)) (pA₁ 0) (pA₁ 1) (pA₂ 1) (pA₂ 2) :=
  assemble_of_op_pos thermal frame zero_lt_one (by show (1 : ℝ) < 2; norm_num) realI₁ realP₁ realI₂
    realP₂ compat_pre compat_post hop_actual bearer_actual

/-- The same through the typed-event interface, with Dynamics01's witnessed event `evA`. -/
theorem joined :
    EvJoin thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 (cPair (common wI wP)) 1 op
      (cPair (common vI vP)) (pA₁ 0) (pA₁ 1) (pA₂ 1) (pA₂ 2) :=
  assemble frame parts evA

/-- **The labelled history on the derived cells**: three cells, the operation `addCold 1` at time `1` with
the readouts of the actual event presents, three cells. -/
theorem word :
    OpRealizes thermal.conn.dyn thermal.conn.SEv thermal.conn.key
      (blockWord 0 (constWord qA₁ [1 / 3, 1 / 2, 1]) 1 op (qA₁ 1) (qA₂ 1)
        (constWord qA₂ [5 / 4, 3 / 2, 2])) (pA₁ 0) (pA₂ 2) := by
  have h := assemble_word frame parts evA
  rw [common_pre, common_post] at h
  exact h

/-- **The timed joint run** over `[0, 2]`. -/
theorem run : Run thermal.conn.dyn 0 2 (pA₁ 0) (pA₂ 2) :=
  assemble_run frame parts evA

/-- **The readouts jump at the event**: the recorded retained values before and after differ (initiator
temperature `6` before, `4` after). -/
theorem readouts_jump : qA₁ 1 ≠ qA₂ 1 := by
  intro h
  have h' : (qA₁ 1).1.T = (qA₂ 1).1.T := by rw [h]
  rw [qA₁_T1, qA₂_T1] at h'
  norm_num at h'

/-- **The passive present actually changes** across the event. -/
theorem passive_changed' : (pA₂ 1).2 ≠ (pA₁ 1).2 := passive_changed

/-! ## The named-witness route -/

/-- A behaviour agreeing with ONE behaviour `p` as the named witness of every cell of a nonempty partition
of an admissible segment of `p` is `p` on the whole span. -/
theorem agree_of_wagree {V K : Type} {D : Dyn ℝ V} {π : V → K} {p g : ℝ → V} {A c : ℝ}
    (hp : D.L.Adm A c p) {bs : List ℝ} (h : AscL A bs) (he : endL A bs = c) (hne : bs ≠ [])
    (hg : WAgree g A (constWord (fun t => π (p t)) bs)
      (List.replicate (constWord (fun t => π (p t)) bs).length p)) :
    ∀ t, A ≤ t → t ≤ c → g t = p t := by
  have hc := segment_carries (D := D) (π := π) hp (le_refl A) h he
  have hw := carries_wreal hc
  have hne' : constWord (fun t => π (p t)) bs ≠ [] := by
    intro e
    apply hne
    have e' := congrArg cuts e
    rw [cuts_constWord] at e'
    exact e'
  have hE : endT A (constWord (fun t => π (p t)) bs) = c := by
    show endL A (cuts (constWord (fun t => π (p t)) bs)) = c
    rw [cuts_constWord]
    exact he
  intro t h1 h2
  exact wagree_unique hw hne' hg (wagree_self p _ A) t h1 (by rw [hE]; exact h2)

/-- **One joint behaviour per block, through the supplied witnesses.**  The joined history is carried by
a behaviour `G` that is `pA₁` on `[0, 1]` and a behaviour `G'` that is `pA₂` on `[1, 2]`.  So at `1/2`, a
cut of the passive word only, the initiator's present is `(pA₁ (1/2)).1`, the value of its own segment
there; and the event relates `G 1 = pA₁ 1` to `G' 1 = pA₂ 1`. -/
theorem carriers :
    ∃ G G' : ℝ → Junction × Junction,
      EvCarry thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 (cPair (common wI wP)) 1 op
        (cPair (common vI vP)) G G' ∧
      (∀ t, 0 ≤ t → t ≤ 1 → G t = pA₁ t) ∧ (∀ t, 1 ≤ t → t ≤ 2 → G' t = pA₂ t) := by
  have cI₁ := carries_wreal
    (segment_carries (D := initDyn) (π := Junction.key) (p := uI₁) pA₁_adm.1 (le_refl 0) ascI₁ rfl)
  have cP₁ := carries_wreal
    (segment_carries (D := passDyn) (π := Junction.key) (p := uP₁) pA₁_adm.2.1 (le_refl 0) ascP₁ rfl)
  have cI₂ := carries_wreal
    (segment_carries (D := initDyn) (π := Junction.key) (p := uI₂) pA₂_adm.1 (le_refl 1) ascI₂ rfl)
  have cP₂ := carries_wreal
    (segment_carries (D := passDyn) (π := Junction.key) (p := uP₂) pA₂_adm.2.1 (le_refl 1) ascP₂ rfl)
  obtain ⟨g₁, g₂, k₁, k₂, ⟨a₁, a₂, b₁, b₂⟩, -, hc⟩ :=
    assemble_carriers (S := thermal.conn) (X := pA₁ 0) (Y := pA₁ 1) (Z := pA₂ 1) (U := pA₂ 2)
      frame cI₁ cP₁ cI₂ cP₂ compat_pre compat_post (pA₁_adm.2.2 0 (le_refl 0) zero_le_one) evA
  have e₁ := agree_of_wagree (D := initDyn) (π := Junction.key) pA₁_adm.1 ascI₁ rfl
    (List.cons_ne_nil _ _) a₁
  have e₂ := agree_of_wagree (D := passDyn) (π := Junction.key) pA₁_adm.2.1 ascP₁ rfl
    (List.cons_ne_nil _ _) a₂
  have f₁ := agree_of_wagree (D := initDyn) (π := Junction.key) pA₂_adm.1 ascI₂ rfl
    (List.cons_ne_nil _ _) b₁
  have f₂ := agree_of_wagree (D := passDyn) (π := Junction.key) pA₂_adm.2.1 ascP₂ rfl
    (List.cons_ne_nil _ _) b₂
  exact ⟨_, _, hc, fun t h1 h2 => Prod.ext (e₁ t h1 h2) (e₂ t h1 h2),
    fun t h1 h2 => Prod.ext (f₁ t h1 h2) (f₂ t h1 h2)⟩

/-! ## A realized erased word without a labelled realization

Adopted from the reviewer's probe `P05` (review D04-A, finding M2). -/

/-- No joined history of the OTHER operation `addCold 2` on the same derived blocks joins the witnessed
outer presents: along it the initiator's bearer at the end would be `βi.add 2`, and it is `βi.add 1`. -/
theorem other_op_not_joined :
    ¬ ∃ Y Z : Junction × Junction,
      EvJoin thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 (cPair (common wI wP)) 1
        (JOp.addCold 2) (cPair (common vI vP)) (pA₁ 0) Y Z (pA₂ 2) := by
  rintro ⟨Y, Z, h⟩
  obtain ⟨i₁, -⟩ := realizes_bearers (D := thermal.conn.dyn)
    (fun hp t h1 h2 => thermal_seg_bearers hp t h1 h2) h.pre
  obtain ⟨j₁, -⟩ := realizes_bearers (D := thermal.conn.dyn)
    (fun hp t h1 h2 => thermal_seg_bearers hp t h1 h2) h.post
  have hop : OpRel (JOp.addCold 2) Y.1 Z.1 := h.ev.1
  have hZ : Z.1.b = Y.1.b.add 2 := hop.2.2.2.1
  have hY : Y.1.b = βi := i₁
  have hU : (pA₂ 2).1.b = βi.add 1 := rfl
  rw [hU, hZ, hY] at j₁
  have hc : ([1, 1] : List ℝ) = [2, 1] := congrArg Bearer.cold j₁
  have h12 : (1 : ℝ) = 2 := (List.cons.inj hc).1
  norm_num at h12

/-- **An erased realization without a labelled one.**  The ERASED pieces of the `addCold 2` word on the
derived cells are realized between the witnessed outer presents (they are the erased pieces of the
witnessed `addCold 1` word), and the labelled `addCold 2` word is not.  So a realized erased word does not
entail the labelled word with that erasure.  This does NOT show that the erased history leaves the
operation undetermined: in this model the two recorded readouts fix the operand (the key keeps the total
cold conductance). -/
theorem erasure_not_equivalent :
    Realizes thermal.conn.dyn thermal.conn.key
        ((blockWord 0 (cPair (common wI wP)) 1 (JOp.addCold 2) (thermal.conn.key (pA₁ 1))
          (thermal.conn.key (pA₂ 1)) (cPair (common vI vP))).map OpPiece.forget) (pA₁ 0) (pA₂ 2) ∧
      ¬ OpRealizes thermal.conn.dyn thermal.conn.SEv thermal.conn.key
        (blockWord 0 (cPair (common wI wP)) 1 (JOp.addCold 2) (thermal.conn.key (pA₁ 1))
          (thermal.conn.key (pA₂ 1)) (cPair (common vI vP))) (pA₁ 0) (pA₂ 2) := by
  refine ⟨?_, ?_⟩
  · rw [blockWord_forget]
    exact joined.erased thermal.conn.labels
  · intro h
    obtain ⟨Y, Z, hJ, -, -⟩ := evJoin_of_realizes thermal.conn.labels h
    exact other_op_not_joined ⟨Y, Z, hJ⟩

/-! ## Recovery of the four original presentations -/

/-- **Every joined history on the derived cells gives back the four originals**, between the components
of its own four presents, with the typed event at its own event presents. -/
theorem recover_originals {X Y Z U : Junction × Junction}
    (h : EvJoin thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 (cPair (common wI wP)) 1 op
      (cPair (common vI vP)) X Y Z U) :
    Parts thermal.conn 0 1 wI wP vI vP X Y Z U ∧ thermal.conn.SEv op Y Z :=
  recover frame h

/-! ## Replay from the distinct same-key start, and a further cut -/

/-- A further cut at `3/4` of the first derived block (a cut of neither component). -/
theorem further_cut :
    Refines 0 (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) (cPair (common wI wP)) := by
  rw [common_pre]
  show Refines 0 [((1 / 3 : ℝ), qA₁), ((1 / 2 : ℝ), qA₁), ((3 / 4 : ℝ), qA₁), ((1 : ℝ), qA₁)]
    [((1 / 3 : ℝ), qA₁), ((1 / 2 : ℝ), qA₁), ((1 : ℝ), qA₁)]
  exact Refines.last (fun _ _ _ => rfl) (Refines.last (fun _ _ _ => rfl)
    (Refines.cut (by norm_num) (by norm_num) (fun _ _ _ => rfl)
      (Refines.last (fun _ _ _ => rfl) (Refines.nil 1))))

/-- The passive word before the event with one more cut, at `3/4`. -/
def wP' : SegWord JKey := constWord (fun t => (uP₁ t).key) [1 / 2, 3 / 4, 1]

/-- It subdivides the passive word. -/
theorem wP'_refines : Refines 0 wP' wP := by
  show Refines 0 [((1 / 2 : ℝ), fun t => (uP₁ t).key), ((3 / 4 : ℝ), fun t => (uP₁ t).key),
      ((1 : ℝ), fun t => (uP₁ t).key)]
    [((1 / 2 : ℝ), fun t => (uP₁ t).key), ((1 : ℝ), fun t => (uP₁ t).key)]
  exact Refines.last (fun _ _ _ => rfl) (Refines.cut (by norm_num) (by norm_num) (fun _ _ _ => rfl)
    (Refines.last (fun _ _ _ => rfl) (Refines.nil 1)))

theorem frame' : Frame 0 1 wI wP' vI vP :=
  ⟨ascI₁, ⟨by norm_num, by norm_num, by norm_num, trivial⟩, rfl, rfl, ascI₂, ascP₂, rfl⟩

/-- **Recutting ONE component presentation keeps every junction.**  With the passive word cut further at
`3/4` and the common cells derived again, the joined histories pass through the same four presents as
before — for the witnessed history and for every replay alike. -/
theorem component_cut_keeps_junction {X Y Z U : Junction × Junction} :
    EvJoin thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 (cPair (common wI wP')) 1 op
        (cPair (common vI vP)) X Y Z U ↔
      EvJoin thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 (cPair (common wI wP)) 1 op
        (cPair (common vI vP)) X Y Z U :=
  component_recut_iff frame frame' (refines_refl _ 0) wP'_refines (refines_refl _ 1) (refines_refl _ 1)

/-- The other start has the joint key of the witnessed start. -/
theorem xB_key' : thermal.conn.key xB = thermal.conn.key (pA₁ 0) := xB_key

/-- **Replay from `xB`.**  The witnessed history is the one obtained from the component laws
(`join_of_law`).  From the formed start with the other installed splits and the same joint key:
the SAME derived words and the SAME operation at time `1` are joined through the replay's own presents
`Y'`, `Z'`, `U'`; their retained values are the witnessed ones; the four ORIGINAL component presentations
hold between the components of `xB`, `Y'`, `Z'`, `U'`; the typed event holds at `Y'`, `Z'`, with the
initiator's operation and the kept passive bearer; the first block cut further at `3/4` is joined through
the SAME `Y'`, `Z'`; and it is a timed joint run over `[0, 2]`. -/
theorem replay_xB :
    ∃ Y' Z' U' : Junction × Junction,
      EvJoin thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 (cPair (common wI wP)) 1 op
        (cPair (common vI vP)) xB Y' Z' U' ∧
      (thermal.conn.key Y' = qA₁ 1 ∧ thermal.conn.key Z' = qA₂ 1 ∧
        thermal.conn.key U' = thermal.conn.key (pA₂ 2)) ∧
      (Parts thermal.conn 0 1 wI wP vI vP xB Y' Z' U' ∧ thermal.conn.SEv op Y' Z') ∧
      (thermal.Op op Y'.1 Z'.1 ∧ thermal.F.bearer Z'.2 = thermal.F.bearer Y'.2) ∧
      EvJoin thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0
        (constWord qA₁ [1 / 3, 1 / 2, 3 / 4, 1]) 1 op (cPair (common vI vP)) xB Y' Z' U' ∧
      Run thermal.conn.dyn 0 2 xB U' := by
  obtain ⟨Y', Z', U', hJ, hk, hP, hop, hrec⟩ :=
    replay_of_parts thermal frame join_of_law.1 join_of_law.2.1 initDyn_segFit passDyn_segFit
      (op_pfit op)
      (fun x y x' h _ hx' hπ => passive_hex x y x' h hx' hπ)
      (fun x y x' y' h _ h' hπ hr => passive_hread x y x' y' h h' hπ hr) xB_formed xB_key'
  exact ⟨Y', Z', U', hJ, hk, hP, hop, hrec further_cut (refines_refl _ 1), replay_run frame hJ⟩

/-- **The replay has its own event presents.**  In EVERY joined history on the derived cells from `xB`,
the initiator's bearer before the event is the start's own `βi₂` and the passive bearer before and after
the event is the start's own `βB`; so its event presents are not the witnessed `pA₁ 1`, `pA₂ 1`. -/
theorem replay_own_presents {Y' Z' U' : Junction × Junction}
    (h : EvJoin thermal.conn.dyn thermal.conn.SEv thermal.conn.key 0 (cPair (common wI wP)) 1 op
      (cPair (common vI vP)) xB Y' Z' U') :
    (Y'.1.b = βi₂ ∧ Y'.2.b = βB ∧ Z'.2.b = βB) ∧ Y' ≠ pA₁ 1 ∧ Z' ≠ pA₂ 1 := by
  obtain ⟨i₁, i₂⟩ := realizes_bearers (D := thermal.conn.dyn)
    (fun hp t h1 h2 => thermal_seg_bearers hp t h1 h2) h.pre
  have hY₁ : Y'.1.b = βi₂ := i₁
  have hY₂ : Y'.2.b = βB := i₂
  have hZ₂ : Z'.2.b = βB := (thermal.sev_bearer h.ev).trans hY₂
  refine ⟨⟨hY₁, hY₂, hZ₂⟩, ?_, ?_⟩
  · intro e
    have e' : Y'.2.b = (pA₁ 1).2.b := by rw [e]
    rw [hY₂] at e'
    exact βB_ne_βA e'
  · intro e
    have e' : Z'.2.b = (pA₂ 1).2.b := by rw [e]
    rw [hZ₂] at e'
    exact βB_ne_βA e'

end

end ASIInterp.Dynamics.EventAssembly.Thermal
