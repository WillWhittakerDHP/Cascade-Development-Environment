import ASIDyn.Dynamics02.Math.Assemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ASIDyn.Dynamics02.Math.Adverse — what a cut list and retained values do NOT certify

Module path `ASIDyn.Dynamics02.Math.Adverse` (Governor layout clarification for Dynamics02, so that the private leaves lie
outside the accepted library's `ASIMath.+` glob).  Declarations stay in the namespace `ASIMath.Dynamics.TimeSubdivision`.

STATUS: Private candidate of the isolated ASI extension (Dynamics02; not accepted, not promoted; Cascade
unchanged).  Real time.  Two checked obstructions, each stated at the interface of this development.

## A. At a cut: equal retained values, incompatible full junction (`heldDyn`)

`heldDyn K H`: a present is a retained value together with a HELD datum; a segment may move the retained
value freely but cannot change the held datum, and there are no events (an event-free block).  The retained
description is the first component.

* `held_keeps`: every realization of every event-free word keeps the held datum from start to end.
* `cut_keys_agree_not_glue`: for a profile `q`, a cut `c` with `a ≤ c < b` and held data `h ≠ h'`:
  the piece on `[a, c]` is realized with `h` and the piece on `[c, b]` with `h'`; their retained values at
  the cut are equal and their full presents differ; the retained-level run `KRun` of the two-piece word
  exists.  Then
  - (**particular witnesses**) the join of those two witnesses is not an admissible segment on `[a, b]`;
    `held_no_join_any` gives the same for ANY witness holding `h` and ANY admissible witness of the second
    piece starting with `h' ≠ h`;
  - (**any realization with the anchors**) NO realization of the two-piece word, and none of the unsplit
    word, goes from `(q a, h)` to `(q b, h')` — whatever witnesses are chosen.
* What addresses it.  Exact agreement of the full presents at the cut (then `ILaw.join_adm_iff` /
  `wreal_glue` glue).  Or fitting: `held_segFit` holds, and `held_refit` derives through it (by
  `refit_both`) what fitting gives — a realization of the same word from the chosen start `(q a, h)` with
  the same retained end value, whose end holds `h`: a different end present from the anchor `(q b, h')`.
  `held_fit_other_end` is the direct construction of that realization.

## A′. The retained level without fitting (`modeDyn`)

`modeDyn`: retained value with a held mode, rising-only or falling-only.  For the tent profile cut at its
peak, the retained run `KRun` of the two-piece word exists (`tent_krun_cut`) and that of the unsplit word
does not (`tent_no_krun`).  Hence `krun_rejoin` cannot drop `SegFit`, and this dynamics has none
(`modeDyn_not_segFit`).  (Construction supplied by the separated reviewer as a probe; adopted here.)

## B. Inside a cell: compatible at every listed cut, not pointwise

The existing identity-versus-square components (`trackDyn id`, `trackDyn (· ^ 2)`, connector `=`), as words.

* `cut_compat_not_pointwise`: with the cut list `{1}` on `[0, 1]`, both words are realized from `0` to `1`,
  the connector holds at the start and at every listed cut, yet `PCompat` fails and the joint word on the
  common cells has NO joint realization from `(0, 0)` (by the existing `hidden_independent_not_joint`).
* `finer_list_refutes`: recutting the first history at `1/2` puts `1/2` in the common cut list, and the
  connector fails there.  A cut list CAN refute compatibility, at a time it lists.
* `no_cut_list_certifies`: for EVERY strictly increasing finite cut list from `0` there are two realized
  histories on that list whose values are equal at the start and at every listed cut, for which `PCompat`
  fails and the joint word has no joint realization.  No finite cut list certifies the pointwise premise.
  Scope of the statement: start time `0`; a nonempty list; BOTH histories presented on the same list (so
  the common cuts are that list); agreement stated at `0` and at each listed cut; the components are the
  existing `trackDyn` with identity retained value (no hidden state).  It refutes the general rule; it is
  not a classification of which pairs fail.

Downstream (comment pointer only, no import): `ASIDyn.Dynamics02.Interp.HeldDatum` reads case A
as an installed datum hidden by a boundary reading.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.TimeSubdivision

open ASIMath ASIMath.TimedInput

noncomputable section

/-! ## A. A held datum at a cut -/

section Held

/-- **A component with a held datum.**  Presents `(retained value, held datum)`.  A segment keeps the held
datum equal to its value at the segment start; the retained value is unconstrained.  No events. -/
def heldDyn (K H : Type) : Dyn ℝ (K × H) where
  L := { Adm := fun a b p => ∀ t, a ≤ t → t ≤ b → (p t).2 = (p a).2
         ext := by
           intro a b p q h hp t h1 h2
           have e1 : p t = q t := h t h1 h2
           have e2 : p a = q a := h a (le_refl a) (le_trans h1 h2)
           rw [← e1, ← e2]
           exact hp t h1 h2
         glue := by
           intro a b c p hab hbc h₁ h₂ t h1 h2
           by_cases ht : t ≤ b
           · exact h₁ t h1 ht
           · exact (h₂ t (le_of_lt (not_le.mp ht)) h2).trans (h₁ b hab (le_refl b))
         mono := by
           intro a b a' b' p h1 h2 h3 hp t ht1 ht2
           exact (hp t (le_trans h1 ht1) (le_trans ht2 h3)).trans (hp a' h1 (le_trans h2 h3)).symm }
  Φ := fun _ => True
  E := fun _ _ => False
  formed := fun _ _ _ _ => trivial
  unit := fun _ _ _ => fun _ _ _ => rfl
  ev_valid := fun h => h.elim

variable {K H : Type}

/-- **No event-free word changes the held datum**, whatever its cuts and whatever witnesses realize it. -/
theorem held_keeps : ∀ {w : SegWord K} {a : ℝ} {x y : K × H},
    Realizes (heldDyn K H) Prod.fst (pieces a w) x y → y.2 = x.2
  | [], _, _, _, h => by rw [h.1]
  | (b, _) :: w, _, _, _, h => by
      obtain ⟨p, hab, hp, hpa, -, hR⟩ := h
      have hy := held_keeps (w := w) hR
      rw [hy, hp b hab (le_refl b), hpa]

/-- One piece with any profile is realized with any held datum. -/
theorem held_piece (q : ℝ → K) (h : H) {a b : ℝ} (hab : a ≤ b) :
    Realizes (heldDyn K H) Prod.fst (pieces a [(b, q)]) (q a, h) (q b, h) :=
  ⟨fun t => (q t, h), hab, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, trivial⟩

/-- The retained value fits every start: the held datum of the new start is kept instead. -/
theorem held_segFit : SegFit (heldDyn K H) (Prod.fst : K × H → K) := by
  intro a c p _ _ x' _ hπ
  exact ⟨fun t => ((p t).1, x'.2), fun _ _ _ => rfl, Prod.ext hπ.symm rfl, fun _ _ _ => rfl⟩

/-- The two chosen witnesses do not glue: their join changes the held datum inside `[a, b]`. -/
theorem held_no_join (q : ℝ → K) {h h' : H} (hne : h ≠ h') {a c b : ℝ} (hac : a ≤ c) (hcb : c < b) :
    ¬ (heldDyn K H).L.Adm a b (join (fun t => (q t, h)) (fun t => (q t, h')) c) := by
  intro hadm
  have e := hadm b (le_trans hac (le_of_lt hcb)) (le_refl b)
  rw [join_gt (not_le.mpr hcb), join_le hac] at e
  exact hne e.symm

/-- **No witnesses with different held data glue**, whichever they are: for ANY behaviour `p` holding `h`
at the start and ANY admissible segment `p'` on `[c, b]` starting with `h' ≠ h`, the join at `c` is not an
admissible segment on `[a, b]`. -/
theorem held_no_join_any {h h' : H} (hne : h ≠ h') {a c b : ℝ} (hac : a ≤ c) (hcb : c < b)
    {p p' : ℝ → K × H} (hp' : (heldDyn K H).L.Adm c b p') (e : (p a).2 = h) (e' : (p' c).2 = h') :
    ¬ (heldDyn K H).L.Adm a b (join p p' c) := by
  intro hadm
  have k := hadm b (le_trans hac (le_of_lt hcb)) (le_refl b)
  rw [join_gt (not_le.mpr hcb), join_le hac] at k
  have k' := hp' b (le_of_lt hcb) (le_refl b)
  exact hne (by rw [← e, ← e', ← k, k'])

/-- What fitting gives: the two-piece word IS realized from the chosen start, ending with the start's own
held datum (not with the other piece's). -/
theorem held_fit_other_end (q : ℝ → K) (h : H) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    Realizes (heldDyn K H) Prod.fst (pieces a [(c, q), (b, q)]) (q a, h) (q b, h) :=
  ⟨fun t => (q t, h), hac, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl,
    fun t => (q t, h), hcb, fun _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, trivial⟩

/-- **What fitting gives, derived through `SegFit`.**  Start from a realization of the two-piece word with
held datum `h'`.  Fitting (`refit_both` with `held_segFit`) from the chosen start `(q a, h)` yields a
realization of the same word with the same retained end value, and its end holds `h`, the start's datum. -/
theorem held_refit (q : ℝ → K) (h h' : H) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    ∃ y' : K × H, Realizes (heldDyn K H) Prod.fst (pieces a [(c, q), (b, q)]) (q a, h) y' ∧
      y'.1 = q b ∧ y'.2 = h := by
  obtain ⟨y', hR, -, hy'⟩ := refit_both held_segFit (refines_refl _ _)
    (held_fit_other_end q h' hac hcb) (q a, h) trivial rfl
  exact ⟨y', hR, hy', held_keeps hR⟩

/-- **Adverse at a cut.**  Independently realized neighbouring pieces with equal retained values at the
cut and different full presents there: the retained-level run exists, the two witnesses do not glue, and no
realization at all — of the two-piece word or of the unsplit word — has the outer anchors. -/
theorem cut_keys_agree_not_glue (q : ℝ → K) {h h' : H} (hne : h ≠ h') {a c b : ℝ} (hac : a ≤ c)
    (hcb : c < b) :
    Realizes (heldDyn K H) Prod.fst (pieces a [(c, q)]) (q a, h) (q c, h) ∧
      Realizes (heldDyn K H) Prod.fst (pieces c [(b, q)]) (q c, h') (q b, h') ∧
      Prod.fst (q c, h) = Prod.fst (q c, h') ∧ (q c, h) ≠ (q c, h') ∧
      KRun (heldDyn K H) Prod.fst (pieces a [(c, q), (b, q)]) (q a) (q b) ∧
      ¬ (heldDyn K H).L.Adm a b (join (fun t => (q t, h)) (fun t => (q t, h')) c) ∧
      ¬ Realizes (heldDyn K H) Prod.fst (pieces a [(c, q), (b, q)]) (q a, h) (q b, h') ∧
      ¬ Realizes (heldDyn K H) Prod.fst (pieces a [(b, q)]) (q a, h) (q b, h') := by
  refine ⟨held_piece q h hac, held_piece q h' (le_of_lt hcb), rfl, ?_, ?_, held_no_join q hne hac hcb,
    ?_, ?_⟩
  · intro e
    exact hne (congrArg Prod.snd e)
  · exact realizes_krun _ _ _ (held_fit_other_end q h hac (le_of_lt hcb))
  · intro hR
    exact hne (held_keeps hR).symm
  · intro hR
    exact hne (held_keeps hR).symm

end Held

/-! ## A′. The retained level: a run of the subdivision without a run of the original -/

section Mode

/-- **A component with a held MODE.**  Presents `(retained value, mode)`.  Along a segment the mode is
constant; with mode `true` the retained value may only rise, with `false` only fall.  No events. -/
def modeDyn : Dyn ℝ (ℝ × Bool) where
  L := { Adm := fun a b p => ∃ h : Bool, (∀ t, a ≤ t → t ≤ b → (p t).2 = h) ∧
           ∀ s t, a ≤ s → s ≤ t → t ≤ b →
             (h = true → (p s).1 ≤ (p t).1) ∧ (h = false → (p t).1 ≤ (p s).1)
         ext := by
           rintro a b p q hpq ⟨h, h1, h2⟩
           refine ⟨h, fun t ta tb => by rw [← hpq t ta tb]; exact h1 t ta tb, fun s t hs hst ht => ?_⟩
           rw [← hpq s hs (le_trans hst ht), ← hpq t (le_trans hs hst) ht]
           exact h2 s t hs hst ht
         glue := by
           rintro a b c p hab hbc ⟨h, h1, h2⟩ ⟨h', h1', h2'⟩
           have e : h = h' := (h1 b hab (le_refl b)).symm.trans (h1' b (le_refl b) hbc)
           subst e
           refine ⟨h, fun t ta tc => ?_, fun s t hs hst ht => ?_⟩
           · by_cases htb : t ≤ b
             · exact h1 t ta htb
             · exact h1' t (le_of_lt (not_le.mp htb)) tc
           · by_cases htb : t ≤ b
             · exact h2 s t hs hst htb
             · have hbt : b ≤ t := le_of_lt (not_le.mp htb)
               by_cases hbs : b ≤ s
               · exact h2' s t hbs hst ht
               · have hsb : s ≤ b := le_of_lt (not_le.mp hbs)
                 have x₁ := h2 s b hs hsb (le_refl b)
                 have x₂ := h2' b t (le_refl b) hbt ht
                 exact ⟨fun hh => le_trans (x₁.1 hh) (x₂.1 hh), fun hh => le_trans (x₂.2 hh) (x₁.2 hh)⟩
         mono := by
           rintro a b a' b' p h1 h2 h3 ⟨h, k1, k2⟩
           exact ⟨h, fun t ta tb => k1 t (le_trans h1 ta) (le_trans tb h3),
             fun s t hs hst ht => k2 s t (le_trans h1 hs) hst (le_trans ht h3)⟩ }
  Φ := fun _ => True
  E := fun _ _ => False
  formed := fun _ _ _ _ => trivial
  unit := fun _ x _ =>
    ⟨x.2, fun _ _ _ => rfl, fun _ _ _ _ _ => ⟨fun _ => le_refl _, fun _ => le_refl _⟩⟩
  ev_valid := fun h => h.elim

/-- A retained profile that rises on `[0, 1]` and falls on `[1, 2]`. -/
def tent : ℝ → ℝ := fun t => if t ≤ 1 then t else 2 - t

theorem tent_refines : Refines 0 [((1 : ℝ), tent), (2, tent)] [((2 : ℝ), tent)] :=
  Refines.cut (by norm_num) (by norm_num) (fun _ _ _ => rfl)
    (Refines.last (fun _ _ _ => rfl) (Refines.nil 2))

/-- The retained run of the SUBDIVISION exists: the first piece with the rising mode, the second with the
falling mode.  The two piece witnesses have different full presents at the cut. -/
theorem tent_krun_cut :
    KRun modeDyn Prod.fst (pieces 0 [((1 : ℝ), tent), (2, tent)]) (tent 0) (tent 2) := by
  refine ⟨by norm_num, ⟨fun t => (tent t, true), ⟨true, fun _ _ _ => rfl, fun s t hs hst ht => ?_⟩,
    fun _ _ _ => rfl⟩, rfl, by norm_num, ⟨fun t => (tent t, false), ⟨false, fun _ _ _ => rfl,
    fun s t hs hst ht => ?_⟩, fun _ _ _ => rfl⟩, rfl, rfl, (tent 2, true), trivial, rfl⟩
  · refine ⟨fun _ => ?_, fun hh => absurd hh (by decide)⟩
    show tent s ≤ tent t
    unfold tent
    split_ifs <;> linarith
  · refine ⟨fun hh => absurd hh (by decide), fun _ => ?_⟩
    show tent t ≤ tent s
    unfold tent
    split_ifs <;> linarith

/-- The retained run of the ORIGINAL (uncut) word does not exist: no single mode both rises and falls. -/
theorem tent_no_krun : ¬ KRun modeDyn Prod.fst (pieces 0 [((2 : ℝ), tent)]) (tent 0) (tent 2) := by
  rintro ⟨-, ⟨p, ⟨h, -, h2⟩, hag⟩, -, -⟩
  have e0 : (p 0).1 = tent 0 := hag 0 (by norm_num) (by norm_num)
  have e1 : (p 1).1 = tent 1 := hag 1 (by norm_num) (by norm_num)
  have e2 : (p 2).1 = tent 2 := hag 2 (by norm_num) (by norm_num)
  have t0 : tent 0 = 0 := by norm_num [tent]
  have t1 : tent 1 = 1 := by norm_num [tent]
  have t2 : tent 2 = 0 := by norm_num [tent]
  cases h with
  | true =>
      have k := (h2 1 2 (by norm_num) (by norm_num) (by norm_num)).1 rfl
      rw [e1, e2, t1, t2] at k
      linarith
  | false =>
      have k := (h2 0 1 (by norm_num) (by norm_num) (by norm_num)).2 rfl
      rw [e1, e0, t1, t0] at k
      linarith

/-- **Rejoining at the retained level can fail without fitting.**  Here the retained run of a subdivision
exists and that of the original word does not, so `krun_rejoin` cannot drop `SegFit`; in particular this
dynamics has no `SegFit` for its retained value. -/
theorem modeDyn_not_segFit : ¬ SegFit modeDyn (Prod.fst : ℝ × Bool → ℝ) :=
  fun hs => tent_no_krun (krun_rejoin hs tent_refines tent_krun_cut)

end Mode

/-! ## B. Compatible at every listed cut, not pointwise -/

section Inside

/-- The identity history on `[0, 1]`, uncut. -/
def wId : SegWord ℝ := [(1, id)]

/-- The square history on `[0, 1]`, uncut. -/
def wSq : SegWord ℝ := [(1, fun t => t ^ 2)]

/-- The identity history on `[0, 1]`, cut at `1/2`. -/
def wIdHalf : SegWord ℝ := [(1 / 2, id), (1, id)]

theorem common_wId_wSq : common wId wSq = [(1, id, fun t => t ^ 2)] := by
  show common [((1 : ℝ), (id : ℝ → ℝ))] [((1 : ℝ), fun t : ℝ => t ^ 2)] = _
  rw [common_eq, common_nil_left]

theorem common_wIdHalf_wSq :
    common wIdHalf wSq = [(1 / 2, id, fun t => t ^ 2), (1, id, fun t => t ^ 2)] := by
  show common [((1 / 2 : ℝ), (id : ℝ → ℝ)), ((1 : ℝ), (id : ℝ → ℝ))]
    [((1 : ℝ), fun t : ℝ => t ^ 2)] = _
  rw [common_lt (by norm_num), common_eq, common_nil_left]

theorem wId_real : Realizes (trackDyn id) id (pieces 0 wId) 0 1 :=
  ⟨id, by norm_num, fun _ _ _ _ _ => rfl, rfl, fun _ _ _ => rfl, rfl, trivial⟩

theorem wSq_real : Realizes (trackDyn (fun t => t ^ 2)) id (pieces 0 wSq) 0 1 :=
  ⟨fun t => t ^ 2, by norm_num, fun _ _ _ _ _ => rfl, by norm_num, fun _ _ _ => rfl, by norm_num,
    trivial⟩

/-- The connector fails pointwise between the two uncut histories (at `1/2`). -/
theorem wId_wSq_not_pcompat : ¬ PCompat (fun x y : ℝ => x = y) 0 wId wSq := by
  intro h
  have e := h (s₁ := 0) (e₁ := 1) (q₁ := id) (s₂ := 0) (e₂ := 1) (q₂ := fun t => t ^ 2)
    (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inl ⟨rfl, rfl, rfl⟩) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num [id] at e

/-- The joint word on the common cells of the two uncut histories has no joint realization. -/
theorem wId_wSq_no_joint :
    ¬ ∃ y : ℝ × ℝ, Realizes
      (pairDyn (trackDyn id) (trackDyn (fun t => t ^ 2)) id id (fun a b => a = b)) (pairKey id id)
      (pieces 0 (cPair (common wId wSq))) (0, 0) y := by
  rintro ⟨y, hR⟩
  rw [common_wId_wSq] at hR
  exact hidden_independent_not_joint.2.2.2.2 ⟨y, word_run hR⟩

/-- **Adverse inside a cell.**  Two realized histories on `[0, 1]` with the single listed cut `1`: the
connector `=` holds at the start and at every listed common cut, the pointwise premise fails, and there is
no joint realization of the joint word. -/
theorem cut_compat_not_pointwise :
    Realizes (trackDyn id) id (pieces 0 wId) 0 1 ∧
      Realizes (trackDyn (fun t => t ^ 2)) id (pieces 0 wSq) 0 1 ∧
      (id (0 : ℝ) = (0 : ℝ) ^ 2 ∧ ∀ c ∈ ccuts (common wId wSq), id c = c ^ 2) ∧
      ¬ PCompat (fun x y : ℝ => x = y) 0 wId wSq ∧
      ¬ ∃ y : ℝ × ℝ, Realizes
        (pairDyn (trackDyn id) (trackDyn (fun t => t ^ 2)) id id (fun a b => a = b)) (pairKey id id)
        (pieces 0 (cPair (common wId wSq))) (0, 0) y := by
  refine ⟨wId_real, wSq_real, ⟨by norm_num, ?_⟩, wId_wSq_not_pcompat, wId_wSq_no_joint⟩
  intro c hc
  rw [common_wId_wSq] at hc
  simp at hc
  subst hc
  norm_num

/-- **A finer cut list can refute.**  The identity history recut at `1/2` is a subdivision of the same
history; `1/2` is then a common cut, and the connector fails at that listed time. -/
theorem finer_list_refutes :
    Refines 0 wIdHalf wId ∧ (1 / 2 : ℝ) ∈ ccuts (common wIdHalf wSq) ∧
      id (1 / 2 : ℝ) ≠ (1 / 2 : ℝ) ^ 2 := by
  refine ⟨Refines.cut (by norm_num) (by norm_num) (fun _ _ _ => rfl)
    (Refines.last (fun _ _ _ => rfl) (Refines.nil 1)), ?_, by norm_num⟩
  rw [common_wIdHalf_wSq]
  simp

end Inside

/-! ## The premise on unrealized profile lists -/

section Unrealized

/-- **On profile lists that are not realized, `PCompat` can be strictly stronger than `JCompat` of the common
cells.**  Both words: profile `0` on `[0, 1]`, profile `1` on `[1, 2]`, connector `=`.  Each common cell is
compatible, but the first cell of one word meets the second cell of the other at the instant `1`, where
`0 ≠ 1`.  (No realized word has such a jump of the retained value at a cut; see
`pcompat_of_ccompat_carried`.) -/
theorem pcompat_stronger_unrealized :
    JCompat (fun x y : ℝ => x = y)
        (pieces 0 (cPair (common [((1 : ℝ), fun _ => (0 : ℝ)), (2, fun _ => 1)]
          [((1 : ℝ), fun _ => (0 : ℝ)), (2, fun _ => 1)]))) ∧
      ¬ PCompat (fun x y : ℝ => x = y) 0 [((1 : ℝ), fun _ => (0 : ℝ)), (2, fun _ => 1)]
        [((1 : ℝ), fun _ => (0 : ℝ)), (2, fun _ => 1)] := by
  constructor
  · rw [common_eq, common_eq, common_nil_left]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, trivial⟩
  · intro h
    have e := h (s₁ := 0) (e₁ := 1) (q₁ := fun _ => (0 : ℝ)) (s₂ := 1) (e₂ := 2)
      (q₂ := fun _ => (1 : ℝ)) (Or.inl ⟨rfl, rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) 1
      (by norm_num) (le_refl _) (le_refl _) (by norm_num)
    norm_num at e

end Unrealized

/-! ## No finite cut list certifies the pointwise premise -/

section NoList

/-- A tracked profile carries its own word on any ascending cut list. -/
theorem track_carries (g : ℝ → ℝ) : ∀ {bs : List ℝ} {a : ℝ}, AscL a bs →
    Carries (trackDyn g) id g a (constWord g bs)
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨le_of_lt h.1, fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, track_carries g h.2⟩

/-- A profile vanishing at `0` and at every listed cut: `t ↦ t · ∏ (t − c)`. -/
def bump (bs : List ℝ) : ℝ → ℝ := fun t => t * (bs.map (fun c => t - c)).prod

theorem bump_zero (bs : List ℝ) : bump bs 0 = 0 := by
  simp [bump]

theorem bump_cut (bs : List ℝ) {c : ℝ} (hc : c ∈ bs) : bump bs c = 0 := by
  have h0 : (0 : ℝ) ∈ bs.map (fun d => c - d) := List.mem_map.2 ⟨c, hc, sub_self c⟩
  show c * (bs.map (fun d => c - d)).prod = 0
  rw [List.prod_eq_zero h0, mul_zero]

/-- Strictly inside the first cell the profile does not vanish. -/
theorem bump_half_ne (b : ℝ) (bs : List ℝ) (h : AscL 0 (b :: bs)) : bump (b :: bs) (b / 2) ≠ 0 := by
  have hb : 0 < b := h.1
  have hnz : (0 : ℝ) ∉ (b :: bs).map (fun c => b / 2 - c) := by
    intro h0
    obtain ⟨c, hc, e⟩ := List.mem_map.1 h0
    have hbc : b ≤ c := by
      rcases List.mem_cons.1 hc with rfl | hc'
      · exact le_refl _
      · exact le_of_lt (ascL_lt_mem h.2 c hc')
    linarith
  exact mul_ne_zero (by linarith) (List.prod_ne_zero hnz)

/-- **No finite cut list certifies the pointwise premise.**  For every strictly increasing cut list from
`0` there are two realized histories on that list — the zero history and `bump` — equal at the start and at
every listed cut, whose pointwise premise fails and whose joint word has no joint realization. -/
theorem no_cut_list_certifies (b : ℝ) (bs : List ℝ) (h : AscL 0 (b :: bs)) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ (∀ c ∈ b :: bs, g c = 0) ∧
      (∃ y : ℝ, Realizes (trackDyn (fun _ => (0 : ℝ))) id
        (pieces 0 (constWord (fun _ => (0 : ℝ)) (b :: bs))) 0 y) ∧
      (∃ y : ℝ, Realizes (trackDyn g) id (pieces 0 (constWord g (b :: bs))) 0 y) ∧
      ¬ PCompat (fun x y : ℝ => x = y) 0 (constWord (fun _ => (0 : ℝ)) (b :: bs))
        (constWord g (b :: bs)) ∧
      ¬ ∃ y : ℝ × ℝ, Realizes
        (pairDyn (trackDyn (fun _ => (0 : ℝ))) (trackDyn g) id id (fun x y => x = y)) (pairKey id id)
        (pieces 0 (cPair (common (constWord (fun _ => (0 : ℝ)) (b :: bs)) (constWord g (b :: bs)))))
        (0, 0) y := by
  have hg0 : bump (b :: bs) 0 = 0 := bump_zero _
  have hA₁ : Asc 0 (constWord (fun _ => (0 : ℝ)) (b :: bs)) := by
    show AscL 0 (cuts (constWord (fun _ => (0 : ℝ)) (b :: bs)))
    rw [cuts_constWord]
    exact h
  have hA₂ : Asc 0 (constWord (bump (b :: bs)) (b :: bs)) := by
    show AscL 0 (cuts (constWord (bump (b :: bs)) (b :: bs)))
    rw [cuts_constWord]
    exact h
  have he : endT 0 (constWord (fun _ => (0 : ℝ)) (b :: bs)) =
      endT 0 (constWord (bump (b :: bs)) (b :: bs)) := by
    show endL 0 (cuts (constWord (fun _ => (0 : ℝ)) (b :: bs))) =
      endL 0 (cuts (constWord (bump (b :: bs)) (b :: bs)))
    rw [cuts_constWord, cuts_constWord]
  have hend : b ≤ endT 0 (constWord (fun _ => (0 : ℝ)) (b :: bs)) := by
    show b ≤ endL 0 (cuts (constWord (fun _ => (0 : ℝ)) (b :: bs)))
    rw [cuts_constWord]
    exact ascL_le_endL h.2
  have R₁ : Realizes (trackDyn (fun _ => (0 : ℝ))) id
      (pieces 0 (constWord (fun _ => (0 : ℝ)) (b :: bs))) 0
      ((fun _ => (0 : ℝ)) (endT 0 (constWord (fun _ => (0 : ℝ)) (b :: bs)))) :=
    carries_realizes (track_carries (fun _ => (0 : ℝ)) h)
  have R₂ : Realizes (trackDyn (bump (b :: bs))) id (pieces 0 (constWord (bump (b :: bs)) (b :: bs))) 0
      (bump (b :: bs) (endT 0 (constWord (bump (b :: bs)) (b :: bs)))) := by
    have h' := carries_realizes (track_carries (bump (b :: bs)) h)
    rw [hg0] at h'
    exact h'
  have hno : ¬ ∃ y : ℝ × ℝ, Realizes
      (pairDyn (trackDyn (fun _ => (0 : ℝ))) (trackDyn (bump (b :: bs))) id id (fun x y => x = y))
      (pairKey id id)
      (pieces 0 (cPair (common (constWord (fun _ => (0 : ℝ)) (b :: bs))
        (constWord (bump (b :: bs)) (b :: bs))))) (0, 0) y := by
    rintro ⟨y, hR⟩
    have r := word_run hR
    rw [(common_endT hA₁ hA₂ he).2.2] at r
    have hb : 0 < b := h.1
    obtain ⟨w, hw, r₁, -⟩ := r.cut_witness (t := b / 2) (by linarith) (by linarith)
    obtain ⟨p₁, p₂⟩ := pair_run_proj r₁
    have e₁ := trackDyn_run p₁
    have e₂ := trackDyn_run p₂
    have hC : w.1 = w.2 := hw.2.2
    dsimp only at e₁ e₂
    have hz : bump (b :: bs) (b / 2) = 0 := by linarith
    exact bump_half_ne b bs h hz
  refine ⟨bump (b :: bs), hg0, fun c hc => bump_cut _ hc, ⟨_, R₁⟩, ⟨_, R₂⟩, ?_, hno⟩
  intro hP
  exact hno ⟨_, (common_assemble hA₁ hA₂ he R₁ R₂ hP rfl).2.2.2.2.1⟩

end NoList

end

end ASIMath.Dynamics.TimeSubdivision
