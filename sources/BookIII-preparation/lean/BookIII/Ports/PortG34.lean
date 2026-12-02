import BookIII.History.Keyed
import Mathlib.Tactic

/-!
# Cascade.Port.G34 — the bearing cut/join of ASI Generalization34, restated over Book III's `Hist`

Draft (research port; no `sorry`, no new axiom).  Source restated:
`history/asi/returns/Generalization/34/working/ASIInterp/ResponseBoundary/MemberEdits/BearingCutJoin.lean`
(v2, sha256 `f0cc9d3d…c4a3`) with its generic layer `ASIMath/ResponseBoundary/MemberEdits/CutJoin.lean` and
the G27 leaf `BearingOuterLift.lean` it instantiates.  Nothing of the source is imported: the model below is a
self-contained reduction of the source's declared bearing case, stated in the Book III vocabulary
(`Hist`, `prefixRel`, `contRel`, `MiddleExchange`, `TransportData`).

## The model (the source's operands, reduced)

A rigid plate settles by `s ≥ 0` under a loading spring of stiffness `2` driven at displacement `u`.  It bears on
* a base contact of stiffness `1` at gap `0` and two HIDDEN zero-gap contacts of stiffness `hid.1`, `hid.2`
  (not editable; the source's `base`, `h1`, `h2`);
* the editable SECONDARY contacts, named `sep` and `nw`, each either absent or installed with a datum
  `(k, g)` (stiffness, gap), reacting with `k · max (s − g) 0`.
Formation: positive stiffnesses, nonnegative gaps, `0 ≤ s`, and the balance
`(1 + hid.1 + hid.2) s + R_sec(s) = 2 (u − s)`.
Typed steps are the source's named member edits `add n d`, `rem n d`, `rep n d d'` with their bearer guards
(`rem`/`rep` disclose and test the prior datum of the NAMED member).  A segment keeps the bearer and is formed
throughout; the drive is free on a segment (the source's rate corridor `[1, 3]` is dropped: no statement here
uses it, and the explicit profiles below have rate `2`).

## Three keys of a junction present

* the present itself (`Hist.append`): `joined`, `join_through_D` — (a);
* `kFine` (hidden stiffness SUM, the secondary with its names and data, drive, settlement): it forgets the
  hidden split and still supports every labelled continuation — `transport_kFine`, `exchange_kFine`,
  `kFine_merges` — (b).  The proof is Book III's `transportData_of_symmetry`: the symmetry re-splits the
  hidden stiffness;
* `kEnc` (hidden sum, the pooled secondary reaction FUNCTION, drive, settlement — the source's enclosing
  present, names forgotten): too coarse.  `zD` and `zA2` have one `kEnc` (`kEnc_zD`) and different labelled
  continuations (`contA`, `no_seam_from_D`, `no_mixed_from_D`); `not_transport_kEnc`,
  `exchange_kEnc_fails` — (c).

What the source's positive result keeps at `kEnc` is weaker and is restated as `relabelled_join`: read through
the enclosing asks (`ask`, the change of the pooled reaction a label requests), the joined history from `A'`
has `A`'s enclosing log and `A`'s enclosing end, by the guarded alternative labels `eAlt`, `q3`.  A guarded
relabelling is exhibited, not derived from the key.

`hist_chain` is the native form of the source's `lreal_chain` / `join_chain` / `lreal_bearer`; `end_unique`
is the native form of `lreal_end_unique` (the end is fixed by start, log and END DRIVE; the source's words
record the drive, Book III's logs do not, so the drive is a premise here).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Port.G34

open ASIMath ASIMath.Inquiry ASIMath.Dynamics Cascade.History Cascade.Relational

noncomputable section

/-! ## The model -/

/-- The editable (secondary) names. -/
inductive Nm where
  | sep | nw
  deriving DecidableEq

/-- A contact datum: stiffness and gap. -/
abbrev Dat : Type := ℝ × ℝ

/-- The secondary bearer: the installed datum of each editable name. -/
abbrev Sec : Type := Nm → Option Dat

/-- The reaction of an optional unilateral contact at settlement `s`. -/
def react : Option Dat → ℝ → ℝ
  | none, _ => 0
  | some d, s => d.1 * max (s - d.2) 0

/-- **The pooled secondary reaction** (the enclosing law of the secondary subassembly). -/
def secR (σ : Sec) (s : ℝ) : ℝ := react (σ Nm.sep) s + react (σ Nm.nw) s

/-- The class floor of an installed datum: positive stiffness, nonnegative gap. -/
def ok : Option Dat → Prop
  | none => True
  | some d => 0 < d.1 ∧ 0 ≤ d.2

/-- A present: hidden stiffness split, secondary bearer, drive, settlement. -/
@[ext] structure Pres where
  hid : ℝ × ℝ
  sec : Sec
  u : ℝ
  s : ℝ

/-- **Formation**: the class floor, the settlement domain and the balance at the plate. -/
def Formed (x : Pres) : Prop :=
  0 < x.hid.1 ∧ 0 < x.hid.2 ∧ ok (x.sec Nm.sep) ∧ ok (x.sec Nm.nw) ∧ 0 ≤ x.s ∧
    (1 + x.hid.1 + x.hid.2) * x.s + secR x.sec x.s = 2 * (x.u - x.s)

/-- **A member edit with its disclosed operands** (the source's `Edit`). -/
inductive Edit where
  | add (n : Nm) (d : Dat)
  | rem (n : Nm) (d : Dat)
  | rep (n : Nm) (d d' : Dat)

/-- The bearer guard: admission needs the name free; removal and replacement test the named member's datum. -/
def Edit.guard : Edit → Sec → Prop
  | Edit.add n _, σ => σ n = none
  | Edit.rem n d, σ => σ n = some d
  | Edit.rep n d _, σ => σ n = some d

/-- The bearer after the edit. -/
def Edit.app : Edit → Sec → Sec
  | Edit.add n d, σ => fun m => if m = n then some d else σ m
  | Edit.rem n _, σ => fun m => if m = n then none else σ m
  | Edit.rep n _ d', σ => fun m => if m = n then some d' else σ m

/-- **A typed step**: both presents formed, the guard at the bearer before, the bearer transported by the edit,
hidden members and drive kept.  (The settlement re-forms.) -/
def Ev (e : Edit) (x z : Pres) : Prop :=
  Formed x ∧ Formed z ∧ e.guard x.sec ∧ z.sec = e.app x.sec ∧ z.hid = x.hid ∧ z.u = x.u

/-- **The bearing dynamics**: segments formed throughout with a constant bearer; events are the edit steps. -/
def bear : Dyn ℝ Pres :=
  Dyn.ofFormation Formed (ConstOn (fun x : Pres => (x.hid, x.sec))) (fun x z => ∃ e, Ev e x z)
    (fun a x _ => constOn_unit _ a x) (fun h => by
      obtain ⟨e, he⟩ := h
      exact ⟨he.1, he.2.1⟩)

theorem ev_formed_left (e : Edit) (x z : Pres) (h : Ev e x z) : bear.Φ x := h.1

/-! ## Histories carry their guard chain (the source's `lreal_chain`, `lreal_bearer`) -/

/-- Labels guarded in order from a bearer. -/
def Chain : List Edit → Sec → Prop
  | [], _ => True
  | e :: es, σ => e.guard σ ∧ Chain es (e.app σ)

theorem seg_bearer {a b : ℝ} {p : ℝ → Pres} (hab : a ≤ b) (hp : bear.L.Adm a b p) :
    (p b).hid = (p a).hid ∧ (p b).sec = (p a).sec := by
  have h : ((p b).hid, (p b).sec) = ((p a).hid, (p a).sec) := hp.2 b hab le_rfl
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- **A history carries its guard chain, and its log fixes the bearer of its end.** -/
theorem hist_chain : ∀ {a c : ℝ} {x y : Pres} (h : Hist bear Ev a c x y),
    Chain (h.ops.map Prod.snd) x.sec ∧
      y.sec = (h.ops.map Prod.snd).foldl (fun σ e => e.app σ) x.sec ∧ y.hid = x.hid
  | _, _, _, _, Hist.done _ _ _ => ⟨trivial, rfl, rfl⟩
  | _, _, _, _, Hist.seg p hab hp hx rest => by
    obtain ⟨h1, h2, h3⟩ := hist_chain rest
    obtain ⟨e1, e2⟩ := seg_bearer hab hp
    rw [hx] at e1 e2
    rw [e2] at h1 h2
    exact ⟨h1, h2, h3.trans e1⟩
  | _, _, _, _, Hist.evt o hE rest => by
    obtain ⟨h1, h2, h3⟩ := hist_chain rest
    rw [hE.2.2.2.1] at h1 h2
    exact ⟨⟨hE.2.2.1, h1⟩, h2, h3.trans hE.2.2.2.2.1⟩

/-- A first label whose guard fails at the start bearer admits no history (the source's
`no_lreal_of_not_guard`). -/
theorem no_hist_of_not_guard {a c : ℝ} {x y : Pres} (h : Hist bear Ev a c x y) {τ : ℝ} {e : Edit}
    {l : List (ℝ × Edit)} (hops : h.ops = (τ, e) :: l) : e.guard x.sec := by
  have hc := (hist_chain h).1
  rw [hops] at hc
  exact hc.1

/-! ## The settlement is unique; the end of a history is fixed by start, log and end drive -/

theorem react_mono {o : Option Dat} (ho : ok o) {s s' : ℝ} (h : s ≤ s') : react o s ≤ react o s' := by
  cases o with
  | none => exact le_rfl
  | some d =>
    show d.1 * max (s - d.2) 0 ≤ d.1 * max (s' - d.2) 0
    exact mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) ho.1.le

/-- **The settlement of a formed present is fixed** by the hidden sum, the pooled secondary reaction and the
drive (the source's `b_unique`). -/
theorem settlement_unique {x x' : Pres} (hx : Formed x) (hx' : Formed x')
    (hh : x.hid.1 + x.hid.2 = x'.hid.1 + x'.hid.2) (hR : secR x.sec = secR x'.sec) (hu : x.u = x'.u) :
    x.s = x'.s := by
  have o1' : ok (x'.sec Nm.sep) := hx'.2.2.1
  have o2' : ok (x'.sec Nm.nw) := hx'.2.2.2.1
  obtain ⟨h1, h2, -, -, -, hb⟩ := hx
  obtain ⟨h1', h2', -, -, -, hb'⟩ := hx'
  rw [hR] at hb
  have hH : 0 < 3 + x'.hid.1 + x'.hid.2 := by linarith
  have hb2 : (1 + x'.hid.1 + x'.hid.2) * x.s + secR x'.sec x.s = 2 * (x'.u - x.s) := by
    have e : 1 + x'.hid.1 + x'.hid.2 = 1 + x.hid.1 + x.hid.2 := by linarith
    rw [e, ← hu]
    exact hb
  have mono : ∀ {s s' : ℝ}, s ≤ s' → secR x'.sec s ≤ secR x'.sec s' := fun h =>
    add_le_add (react_mono o1' h) (react_mono o2' h)
  rcases lt_trichotomy x.s x'.s with hlt | heq | hgt
  · have hm := mono hlt.le
    have hp := mul_pos hH (sub_pos.2 hlt)
    nlinarith [hb2, hb', hm, hp]
  · exact heq
  · have hm := mono hgt.le
    have hp := mul_pos hH (sub_pos.2 hgt)
    nlinarith [hb2, hb', hm, hp]

/-- **The end of a history is fixed by its start, its log and its end drive** (native form of the source's
`lreal_end_unique`; there the word records the drive). -/
theorem end_unique {a c a' c' : ℝ} {x y y' : Pres} (h : Hist bear Ev a c x y) (h' : Hist bear Ev a' c' x y')
    (hops : h.ops.map Prod.snd = h'.ops.map Prod.snd) (hu : y.u = y'.u) : y = y' := by
  obtain ⟨-, e2, e3⟩ := hist_chain h
  obtain ⟨-, e2', e3'⟩ := hist_chain h'
  have hsec : y.sec = y'.sec := by rw [e2, e2', hops]
  have hhid : y.hid = y'.hid := e3.trans e3'.symm
  have hs : y.s = y'.s :=
    settlement_unique (stop_formed h) (stop_formed h') (by rw [hhid]) (by rw [hsec]) hu
  exact Pres.ext hhid hsec hu hs

/-! ## (b) The key that suffices: forget the hidden split, keep the editable names and data -/

/-- **The sufficient key**: hidden stiffness sum, the secondary with its names and data, drive, settlement. -/
def kFine (x : Pres) : ℝ × Sec × ℝ × ℝ := (x.hid.1 + x.hid.2, x.sec, x.u, x.s)

open Classical in
/-- Re-split the hidden stiffness: presents with hidden split `h` get the split `h'`. -/
def reHid (h h' : ℝ × ℝ) (x : Pres) : Pres := if x.hid = h then { x with hid := h' } else x

theorem reHid_sec (h h' : ℝ × ℝ) (x : Pres) : (reHid h h' x).sec = x.sec := by
  unfold reHid; split_ifs <;> rfl

theorem reHid_u (h h' : ℝ × ℝ) (x : Pres) : (reHid h h' x).u = x.u := by
  unfold reHid; split_ifs <;> rfl

theorem reHid_s (h h' : ℝ × ℝ) (x : Pres) : (reHid h h' x).s = x.s := by
  unfold reHid; split_ifs <;> rfl

open Classical in
theorem reHid_hid (h h' : ℝ × ℝ) (x : Pres) : (reHid h h' x).hid = if x.hid = h then h' else x.hid := by
  unfold reHid; split_ifs <;> rfl

theorem reHid_hid_congr (h h' : ℝ × ℝ) {x z : Pres} (e : z.hid = x.hid) :
    (reHid h h' z).hid = (reHid h h' x).hid := by
  rw [reHid_hid, reHid_hid, e]

theorem reHid_formed {h h' : ℝ × ℝ} (h1 : 0 < h'.1) (h2 : 0 < h'.2) (hs : h.1 + h.2 = h'.1 + h'.2)
    {x : Pres} (hx : Formed x) : Formed (reHid h h' x) := by
  unfold reHid
  split_ifs with hc
  · obtain ⟨-, -, o1, o2, s0, hb⟩ := hx
    refine ⟨h1, h2, o1, o2, s0, ?_⟩
    show (1 + h'.1 + h'.2) * x.s + secR x.sec x.s = 2 * (x.u - x.s)
    rw [hc] at hb
    have : 1 + h'.1 + h'.2 = 1 + h.1 + h.2 := by linarith
    rw [this]
    exact hb
  · exact hx

theorem reHid_kFine {h h' : ℝ × ℝ} (hs : h.1 + h.2 = h'.1 + h'.2) (x : Pres) :
    kFine (reHid h h' x) = kFine x := by
  unfold kFine
  rw [reHid_sec, reHid_u, reHid_s, reHid_hid]
  split_ifs with hc
  · rw [hc, hs]
  · rfl

/-- **(b) Data-level transport at `kFine`.**  A continuation recorded from a present restarts at any formed
present with the same hidden sum, the same named secondary, drive and settlement, with the same labelled log
and the same end key.  Book III's `transportData_of_symmetry`, the symmetry being the hidden re-split. -/
theorem transport_kFine : TransportData bear Ev kFine := by
  refine transportData_of_symmetry ev_formed_left kFine fun w w' hw hw' hk => ?_
  have hs : w.hid.1 + w.hid.2 = w'.hid.1 + w'.hid.2 := congrArg Prod.fst hk
  have hsec : w.sec = w'.sec := congrArg (fun k => k.2.1) hk
  have hu : w.u = w'.u := congrArg (fun k => k.2.2.1) hk
  have hσ : w.s = w'.s := congrArg (fun k => k.2.2.2) hk
  refine ⟨reHid w.hid w'.hid, ?_, reHid_kFine hs, fun x hx => reHid_formed hw'.1 hw'.2.1 hs hx, ?_, ?_⟩
  · refine Pres.ext ?_ ((reHid_sec _ _ _).trans hsec) ((reHid_u _ _ _).trans hu) ((reHid_s _ _ _).trans hσ)
    rw [reHid_hid]; simp
  · intro a b p hp
    refine ⟨fun t h1 h2 => reHid_formed hw'.1 hw'.2.1 hs (hp.1 t h1 h2), fun t h1 h2 => ?_⟩
    have h : ((p t).hid, (p t).sec) = ((p a).hid, (p a).sec) := hp.2 t h1 h2
    show ((reHid w.hid w'.hid (p t)).hid, (reHid w.hid w'.hid (p t)).sec) =
      ((reHid w.hid w'.hid (p a)).hid, (reHid w.hid w'.hid (p a)).sec)
    have hh' : (p t).hid = (p a).hid := congrArg Prod.fst h
    have hs' : (p t).sec = (p a).sec := congrArg Prod.snd h
    rw [reHid_sec, reHid_sec, reHid_hid_congr _ _ hh', hs']
  · intro e x z hE
    obtain ⟨fx, fz, g, hsz, hhz, huz⟩ := hE
    refine ⟨reHid_formed hw'.1 hw'.2.1 hs fx, reHid_formed hw'.1 hw'.2.1 hs fz, ?_, ?_,
      reHid_hid_congr _ _ hhz, ?_⟩
    · rw [reHid_sec]; exact g
    · rw [reHid_sec, reHid_sec]; exact hsz
    · rw [reHid_u, reHid_u]; exact huz

/-- **(b) The keyed join at `kFine`**: for prefixes and labelled continuations, meeting at a common `kFine`
value is meeting at a common present (Book I's middle exchange, with the continuation's end key retained). -/
theorem exchange_kFine (a t c : ℝ) (x : Pres) :
    MiddleExchange (prefixRel bear Ev a t x) kFine (contRel bear Ev kFine t c) :=
  history_exchange_of_transport kFine transport_kFine a t c x

/-- The keyed join at `kFine`, as history data: the actual prefix, then a continuation with the recorded
labelled log and end key. -/
theorem join_kFine {a t c : ℝ} {x w w' z : Pres} (h₁ : Hist bear Ev a t x w') (h₂ : Hist bear Ev t c w z)
    (hk : kFine w = kFine w') :
    ∃ (z' : Pres) (H : Hist bear Ev a c x z'), kFine z' = kFine z ∧ H.ops = h₁.ops ++ h₂.ops := by
  obtain ⟨z', h₂', hz, hops⟩ := transport_data kFine transport_kFine h₁ h₂ hk
  exact ⟨z', h₁.append h₂', hz, hops⟩

/-! ## The declared case: drive, profiles, bearers -/

/-- The drive of the declared case. -/
def u (t : ℝ) : ℝ := 1 / 2 + 2 * t

def s1 (t : ℝ) : ℝ := u t / 4
def s2 (t : ℝ) : ℝ := if u t ≤ 4 then u t / 4 else (2 * u t + 1) / 9
def s3 (t : ℝ) : ℝ := (2 * u t + 1) / 8
def s4 (t : ℝ) : ℝ := 2 * (u t + 1) / 9

/-- The present of the declared case with hidden split `(1, 3)` (the source's `A`-split). -/
def P (σ : Sec) (t s : ℝ) : Pres := ⟨(1, 3), σ, u t, s⟩

/-- The present with the other hidden split `(2, 2)` (the source's `B`-split). -/
def PB (σ : Sec) (t s : ℝ) : Pres := ⟨(2, 2), σ, u t, s⟩

theorem formed_P {σ : Sec} {t s : ℝ} (h1 : ok (σ Nm.sep)) (h2 : ok (σ Nm.nw)) (hs : 0 ≤ s)
    (hb : 5 * s + (react (σ Nm.sep) s + react (σ Nm.nw) s) = 2 * (u t - s)) : Formed (P σ t s) := by
  refine ⟨show (0 : ℝ) < 1 by norm_num, show (0 : ℝ) < 3 by norm_num, h1, h2, hs, ?_⟩
  show (1 + (1 : ℝ) + 3) * s + (react (σ Nm.sep) s + react (σ Nm.nw) s) = 2 * (u t - s)
  linarith

theorem react_loaded {k g s : ℝ} (h : g ≤ s) : react (some (k, g)) s = k * (s - g) := by
  show k * max (s - g) 0 = k * (s - g)
  rw [max_eq_left (by linarith)]

theorem react_unloaded {k g s : ℝ} (h : s ≤ g) : react (some (k, g)) s = 0 := by
  show k * max (s - g) 0 = 0
  rw [max_eq_right (by linarith), mul_zero]

theorem react_none (s : ℝ) : react none s = 0 := rfl

/-- `A'`: the zero-gap separate contact carried under the name `nw`. -/
def σA' : Sec
  | Nm.sep => none
  | Nm.nw => some (1, 0)

/-- `D`: the reached junction bearer, names swapped against `A`'s junction. -/
def σD : Sec
  | Nm.sep => some (1, 1)
  | Nm.nw => some (1, 0)

def σD2 : Sec
  | Nm.sep => some (1, 1)
  | Nm.nw => none

def σD3 : Sec
  | Nm.sep => some (2, 1)
  | Nm.nw => none

/-- `A`'s junction bearer at the cut. -/
def σA1 : Sec
  | Nm.sep => some (1, 0)
  | Nm.nw => some (1, 1)

def σA2 : Sec
  | Nm.sep => none
  | Nm.nw => some (1, 1)

def σA3 : Sec
  | Nm.sep => none
  | Nm.nw => some (2, 1)

/-- The labels of the reached prefix and of the guarded alternative continuation (the source's `q1`, `eAlt`,
`q3`). -/
def q1 : Edit := Edit.add Nm.sep (1, 1)
def eAlt : Edit := Edit.rem Nm.nw (1, 0)
def q3 : Edit := Edit.rep Nm.sep (1, 1) (2, 1)

/-- The labels of `A`'s own history (the source's `eAdd`, `eRem`, `eRep`). -/
def eAdd : Edit := Edit.add Nm.nw (1, 1)
def eRem : Edit := Edit.rem Nm.sep (1, 0)
def eRep : Edit := Edit.rep Nm.nw (1, 1) (2, 1)

theorem q1_app : q1.app σA' = σD := by funext m; cases m <;> rfl
theorem eAlt_app : eAlt.app σD = σD2 := by funext m; cases m <;> rfl
theorem q3_app : q3.app σD2 = σD3 := by funext m; cases m <;> rfl
theorem eRem_app : eRem.app σA1 = σA2 := by funext m; cases m <;> rfl
theorem eRep_app : eRep.app σA2 = σA3 := by funext m; cases m <;> rfl

theorem ok10 : ok (some ((1 : ℝ), (0 : ℝ))) := ⟨by norm_num, by norm_num⟩
theorem ok11 : ok (some ((1 : ℝ), (1 : ℝ))) := ⟨by norm_num, by norm_num⟩
theorem ok21 : ok (some ((2 : ℝ), (1 : ℝ))) := ⟨by norm_num, by norm_num⟩

/-! ### Formation along the profiles -/

theorem u_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ u t := by unfold u; linarith

theorem formA' {t : ℝ} (ht : 0 ≤ t) : Formed (P σA' t (s1 t)) := by
  have hu := u_nonneg ht
  have hs : 0 ≤ s1 t := by unfold s1; linarith
  refine formed_P trivial ok10 hs ?_
  show 5 * s1 t + (react none (s1 t) + react (some (1, 0)) (s1 t)) = 2 * (u t - s1 t)
  rw [react_none, react_loaded hs]
  unfold s1; ring

/-- Formation at the bearer `D`, in the unloaded and the loaded regime of the gap-`1` contact. -/
theorem formD_of {t s : ℝ} (h : (0 ≤ s ∧ s ≤ 1 ∧ 8 * s = 2 * u t) ∨ (1 ≤ s ∧ 9 * s = 2 * u t + 1)) :
    Formed (P σD t s) := by
  rcases h with ⟨h0, h1, hb⟩ | ⟨h1, hb⟩
  · refine formed_P ok11 ok10 h0 ?_
    show 5 * s + (react (some (1, 1)) s + react (some (1, 0)) s) = 2 * (u t - s)
    rw [react_unloaded h1, react_loaded h0]; linarith
  · refine formed_P ok11 ok10 (by linarith) ?_
    show 5 * s + (react (some (1, 1)) s + react (some (1, 0)) s) = 2 * (u t - s)
    rw [react_loaded h1, react_loaded (by linarith : (0 : ℝ) ≤ s)]; linarith

theorem s2_cases {t : ℝ} (ht : 0 ≤ t) :
    (0 ≤ s2 t ∧ s2 t ≤ 1 ∧ 8 * s2 t = 2 * u t) ∨ (1 ≤ s2 t ∧ 9 * s2 t = 2 * u t + 1) := by
  have hu := u_nonneg ht
  by_cases h : u t ≤ 4
  · left
    have e : s2 t = u t / 4 := by simp [s2, h]
    rw [e]; refine ⟨by linarith, by linarith, by ring⟩
  · right
    have e : s2 t = (2 * u t + 1) / 9 := by simp [s2, h]
    have h' : 4 < u t := lt_of_not_ge h
    rw [e]; refine ⟨by linarith, by ring⟩

theorem formD {t : ℝ} (ht : 0 ≤ t) : Formed (P σD t (s2 t)) := formD_of (s2_cases ht)

theorem s3_ge {t : ℝ} (ht : 2 ≤ t) : 1 ≤ s3 t := by unfold s3 u; linarith
theorem s4_ge {t : ℝ} (ht : 2 ≤ t) : 1 ≤ s4 t := by unfold s4 u; linarith

theorem formD2 {t : ℝ} (ht : 2 ≤ t) : Formed (P σD2 t (s3 t)) := by
  have h1 := s3_ge ht
  refine formed_P ok11 trivial (by linarith) ?_
  show 5 * s3 t + (react (some (1, 1)) (s3 t) + react none (s3 t)) = 2 * (u t - s3 t)
  rw [react_none, react_loaded h1]
  unfold s3; ring

theorem formD3 {t : ℝ} (ht : 2 ≤ t) : Formed (P σD3 t (s4 t)) := by
  have h1 := s4_ge ht
  refine formed_P ok21 trivial (by linarith) ?_
  show 5 * s4 t + (react (some (2, 1)) (s4 t) + react none (s4 t)) = 2 * (u t - s4 t)
  rw [react_none, react_loaded h1]
  unfold s4; ring

theorem formA1_of {t s : ℝ} (h : (0 ≤ s ∧ s ≤ 1 ∧ 8 * s = 2 * u t) ∨ (1 ≤ s ∧ 9 * s = 2 * u t + 1)) :
    Formed (P σA1 t s) := by
  rcases h with ⟨h0, h1, hb⟩ | ⟨h1, hb⟩
  · refine formed_P ok10 ok11 h0 ?_
    show 5 * s + (react (some (1, 0)) s + react (some (1, 1)) s) = 2 * (u t - s)
    rw [react_unloaded h1, react_loaded h0]; linarith
  · refine formed_P ok10 ok11 (by linarith) ?_
    show 5 * s + (react (some (1, 0)) s + react (some (1, 1)) s) = 2 * (u t - s)
    rw [react_loaded h1, react_loaded (by linarith : (0 : ℝ) ≤ s)]; linarith

theorem formA2 {t : ℝ} (ht : 2 ≤ t) : Formed (P σA2 t (s3 t)) := by
  have h1 := s3_ge ht
  refine formed_P trivial ok11 (by linarith) ?_
  show 5 * s3 t + (react none (s3 t) + react (some (1, 1)) (s3 t)) = 2 * (u t - s3 t)
  rw [react_none, react_loaded h1]
  unfold s3; ring

theorem formA3 {t : ℝ} (ht : 2 ≤ t) : Formed (P σA3 t (s4 t)) := by
  have h1 := s4_ge ht
  refine formed_P trivial ok21 (by linarith) ?_
  show 5 * s4 t + (react none (s4 t) + react (some (2, 1)) (s4 t)) = 2 * (u t - s4 t)
  rw [react_none, react_loaded h1]
  unfold s4; ring

/-- A constant-bearer profile formed throughout is an admissible segment. -/
theorem adm_P (σ : Sec) (sp : ℝ → ℝ) (a b : ℝ) (h : ∀ t, a ≤ t → t ≤ b → Formed (P σ t (sp t))) :
    bear.L.Adm a b (fun t => P σ t (sp t)) := ⟨h, fun _ _ _ => rfl⟩

/-! ### The named presents -/

/-- The start `A'`. -/
def xA' : Pres := P σA' 0 (s1 0)
/-- **The reached junction `D`** at the cut `t = 2`. -/
def zD : Pres := P σD 2 (s2 2)
/-- **`A`'s junction** at the cut `t = 2`. -/
def zA2 : Pres := P σA1 2 (s2 2)
/-- The end of the joined history. -/
def yD : Pres := P σD3 4 (s4 4)
/-- The end of `A`'s history. -/
def yA : Pres := P σA3 4 (s4 4)

theorem zD_formed : Formed zD := formD (by norm_num)
theorem zA2_formed : Formed zA2 := formA1_of (s2_cases (by norm_num))

/-! ### The typed steps -/

theorem ev_q1 : Ev q1 (P σA' 1 (s1 1)) (P σD 1 (s2 1)) :=
  ⟨formA' (by norm_num), formD (by norm_num), rfl, q1_app.symm, rfl, rfl⟩

theorem ev_alt : Ev eAlt (P σD 2 (s2 2)) (P σD2 2 (s3 2)) :=
  ⟨formD (by norm_num), formD2 le_rfl, rfl, eAlt_app.symm, rfl, rfl⟩

theorem ev_q3 : Ev q3 (P σD2 3 (s3 3)) (P σD3 3 (s4 3)) :=
  ⟨formD2 (by norm_num), formD3 (by norm_num), rfl, q3_app.symm, rfl, rfl⟩

theorem ev_rem : Ev eRem (P σA1 2 (s2 2)) (P σA2 2 (s3 2)) :=
  ⟨zA2_formed, formA2 le_rfl, rfl, eRem_app.symm, rfl, rfl⟩

theorem ev_rep : Ev eRep (P σA2 3 (s3 3)) (P σA3 3 (s4 3)) :=
  ⟨formA2 (by norm_num), formA3 (by norm_num), rfl, eRep_app.symm, rfl, rfl⟩

/-! ## (a) The join through the actual middle -/

/-- **The reached prefix**: from `A'` over `[0, 2]`, admitting `sep (1,1)` at clock `1`, ending at `D`. -/
def preD : Hist bear Ev 0 2 xA' zD :=
  Hist.seg (fun t => P σA' t (s1 t)) (by norm_num)
    (adm_P σA' s1 0 1 fun t h _ => formA' h) rfl
    (Hist.evt q1 ev_q1
      (Hist.seg (fun t => P σD t (s2 t)) (by norm_num)
        (adm_P σD s2 1 2 fun t h _ => formD (by linarith)) rfl
        (Hist.done 2 zD zD_formed)))

/-- **The continuation from `D`**: over `[2, 4]`, removing `nw (1,0)` at clock `2` and replacing
`sep (1,1)` by `(2,1)` at clock `3`. -/
def contD : Hist bear Ev 2 4 zD yD :=
  Hist.evt eAlt ev_alt
    (Hist.seg (fun t => P σD2 t (s3 t)) (by norm_num)
      (adm_P σD2 s3 2 3 fun t h _ => formD2 h) rfl
      (Hist.evt q3 ev_q3
        (Hist.seg (fun t => P σD3 t (s4 t)) (by norm_num)
          (adm_P σD3 s4 3 4 fun t h _ => formD3 (by linarith)) rfl
          (Hist.done 4 yD (formD3 (by norm_num))))))

/-- **`A`'s own continuation from its junction `zA2`**: the original seam `rem sep (1,0)`, `rep nw (1,1) (2,1)`. -/
def contA : Hist bear Ev 2 4 zA2 yA :=
  Hist.evt eRem ev_rem
    (Hist.seg (fun t => P σA2 t (s3 t)) (by norm_num)
      (adm_P σA2 s3 2 3 fun t h _ => formA2 h) rfl
      (Hist.evt eRep ev_rep
        (Hist.seg (fun t => P σA3 t (s4 t)) (by norm_num)
          (adm_P σA3 s4 3 4 fun t h _ => formA3 (by linarith)) rfl
          (Hist.done 4 yA (formA3 (by norm_num))))))

theorem preD_ops : preD.ops = [(1, q1)] := rfl
theorem contD_ops : contD.ops = [(2, eAlt), (3, q3)] := rfl
theorem contA_ops : contA.ops = [(2, eRem), (3, eRep)] := rfl

/-- **(a) The joined history**: the actual prefix, then the continuation from the present it reached. -/
def joined : Hist bear Ev 0 4 xA' yD := preD.append contD

theorem joined_ops : joined.ops = [(1, q1), (2, eAlt), (3, q3)] := by
  unfold joined; rw [append_ops, preD_ops, contD_ops]; rfl

/-- The joined history is at `D` at the cut. -/
theorem joined_visits_D : joined.Visits 2 zD :=
  (BookIII.History.visits_append_iff preD contD 2 zD).2 (Or.inl (Hist.visits_stop preD))

/-- The end of the joined history: drive `17/2`, settlement `19/9` (the source's `yD_values`). -/
theorem yD_values : yD.u = 17 / 2 ∧ yD.s = 19 / 9 :=
  ⟨show u 4 = 17 / 2 by unfold u; norm_num, show s4 4 = 19 / 9 by unfold s4 u; norm_num⟩

/-- The settlement at the cut is `10/9`, and the removal moves it to `5/4` (the source's `bearing_jumps`). -/
theorem cut_values : zD.s = 10 / 9 ∧ zD.u = 9 / 2 ∧ s3 2 = 5 / 4 := by
  refine ⟨?_, show u 2 = 9 / 2 by unfold u; norm_num, show s3 2 = 5 / 4 by unfold s3 u; norm_num⟩
  show s2 2 = 10 / 9
  have h : ¬ u 2 ≤ 4 := by unfold u; norm_num
  simp only [s2, h, ↓reduceIte]; unfold u; norm_num

/-! ## (c) The enclosing key is too coarse -/

/-- **The enclosing key**: hidden sum, the pooled secondary reaction FUNCTION (names forgotten), drive,
settlement. -/
def kEnc (x : Pres) : ℝ × (ℝ → ℝ) × ℝ × ℝ := (x.hid.1 + x.hid.2, secR x.sec, x.u, x.s)

theorem secR_D : secR σD = secR σA1 := by
  funext s
  show react (some (1, 1)) s + react (some (1, 0)) s = react (some (1, 0)) s + react (some (1, 1)) s
  ring

theorem secR_D3 : secR σD3 = secR σA3 := by
  funext s
  show react (some (2, 1)) s + react none s = react none s + react (some (2, 1)) s
  ring

/-- **Two middles with one enclosing key**: the reached junction and `A`'s junction. -/
theorem kEnc_zD : kEnc zD = kEnc zA2 := by
  show ((1 : ℝ) + 3, secR σD, u 2, s2 2) = ((1 : ℝ) + 3, secR σA1, u 2, s2 2)
  rw [secR_D]

theorem zD_ne_zA2 : zD ≠ zA2 := by
  intro h
  have h1 : σD Nm.sep = σA1 Nm.sep := congrFun (congrArg Pres.sec h) Nm.sep
  have h2 : (some ((1 : ℝ), (1 : ℝ)) : Option Dat) = some (1, 0) := h1
  simp at h2

/-- The ends have one enclosing key too. -/
theorem kEnc_yD : kEnc yD = kEnc yA := by
  show ((1 : ℝ) + 3, secR σD3, u 4, s4 4) = ((1 : ℝ) + 3, secR σA3, u 4, s4 4)
  rw [secR_D3]

theorem not_guard_rem_D : ¬ eRem.guard σD := by
  intro h
  have h2 : (some ((1 : ℝ), (1 : ℝ)) : Option Dat) = some (1, 0) := h
  simp at h2

theorem not_guard_rep_after_alt : ¬ eRep.guard (eAlt.app σD) := by
  intro h
  have h2 : (none : Option Dat) = some (1, 1) := h
  simp at h2

/-- **The original seam has no history from `D`**, over any span, to any end: `rem sep (1,0)` tests the datum
of the member NAMED `sep`, and at `D` that is `(1,1)`. -/
theorem no_seam_from_D {c : ℝ} {z : Pres} (h : Hist bear Ev 2 c zD z) (τ : ℝ) (l : List (ℝ × Edit)) :
    h.ops ≠ (τ, eRem) :: l := fun hops => not_guard_rem_D (no_hist_of_not_guard h hops)

/-- **After the surviving alternative first step the original second label fails**: `nw` is gone. -/
theorem no_mixed_from_D {c : ℝ} {z : Pres} (h : Hist bear Ev 2 c zD z) (τ τ' : ℝ) (l : List (ℝ × Edit)) :
    h.ops ≠ (τ, eAlt) :: (τ', eRep) :: l := by
  intro hops
  have hc := (hist_chain h).1
  rw [hops] at hc
  exact not_guard_rep_after_alt hc.2.1

/-- **(c) Same enclosing key, different continuations.**  The two junctions are formed, distinct, and have one
`kEnc`; the original seam continues from `zA2` to `yA`; from `D` no history has a log beginning with its first
label; the alternative seam continues from `D` to an end with `A`'s enclosing key. -/
theorem same_key_different_continuations :
    Formed zD ∧ Formed zA2 ∧ zD ≠ zA2 ∧ kEnc zD = kEnc zA2 ∧
    contRel bear Ev kEnc 2 4 zA2 ([(2, eRem), (3, eRep)], kEnc yA) ∧
    (∀ (lκ : List (ℝ × Edit) × (ℝ × (ℝ → ℝ) × ℝ × ℝ)), lκ.1.head? = some (2, eRem) →
      ¬ contRel bear Ev kEnc 2 4 zD lκ) ∧
    contRel bear Ev kEnc 2 4 zD ([(2, eAlt), (3, q3)], kEnc yA) := by
  refine ⟨zD_formed, zA2_formed, zD_ne_zA2, kEnc_zD, ⟨yA, contA, rfl, rfl⟩, ?_, ⟨yD, contD, rfl, kEnc_yD⟩⟩
  rintro ⟨l, κ⟩ hhead ⟨z, h, hops, -⟩
  cases l with
  | nil => simp at hhead
  | cons p l' =>
    have hp : p = (2, eRem) := by simpa using hhead
    subst hp
    exact no_seam_from_D h 2 l' hops

/-- **(c) Data-level transport fails at the enclosing key.** -/
theorem not_transport_kEnc : ¬ TransportData bear Ev kEnc := by
  intro hT
  obtain ⟨z', h', -, hops⟩ := hT 2 4 zA2 zD yA zD_formed kEnc_zD.symm contA
  exact no_seam_from_D h' 2 [(3, eRep)] (hops.trans contA_ops)

/-- **(c) The middle exchange fails at the enclosing key.**  The prefix `add sep (1,1)` reaches `D`; the seam
`rem sep (1,0)`, `rep nw (1,1) (2,1)` is recorded from `zA2`; the keys agree, so the rejoin promises the log
`add sep (1,1)`, `rem sep (1,0)`, `rep nw (1,1) (2,1)` from `A'`.  No history from `A'` has it. -/
theorem exchange_kEnc_fails :
    ¬ MiddleExchange (prefixRel bear Ev 0 2 xA') kEnc (contRel bear Ev kEnc 2 4) := by
  intro hME
  have hv : viaValue (prefixRel bear Ev 0 2 xA') kEnc (contRel bear Ev kEnc 2 4) [(1, q1)]
      ([(2, eRem), (3, eRep)], kEnc yA) :=
    ⟨kEnc zD, ⟨zD, ⟨preD, rfl⟩, rfl⟩, ⟨zA2, kEnc_zD.symm, ⟨yA, contA, rfl, rfl⟩⟩⟩
  obtain ⟨z, H, hops, -⟩ := hist_of_comp kEnc (hME _ _ hv)
  have hc := (hist_chain H).1
  rw [hops] at hc
  have hg : eRem.guard (q1.app σA') := hc.2.1
  rw [q1_app] at hg
  exact not_guard_rem_D hg

/-- **(a) in relational form**: the composite through the actual middle `D`, with the alternative labels and
`A`'s enclosing end key. -/
theorem join_through_D :
    comp (prefixRel bear Ev 0 2 xA') (contRel bear Ev kEnc 2 4) [(1, q1)] ([(2, eAlt), (3, q3)], kEnc yA) :=
  ⟨zD, ⟨preD, rfl⟩, ⟨yD, contD, rfl, kEnc_yD⟩⟩

/-! ## What the enclosing key does keep: the continuation read through enclosing asks -/

/-- **The enclosing ask of a label**: the change of the pooled secondary reaction it requests.  The name is
not read. -/
def ask : Edit → ℝ → ℝ
  | Edit.add _ d => react (some d)
  | Edit.rem _ d => fun s => - react (some d) s
  | Edit.rep _ d d' => fun s => react (some d') s - react (some d) s

theorem ask_q1 : ask q1 = ask eAdd := rfl
theorem ask_alt : ask eAlt = ask eRem := rfl
theorem ask_q3 : ask q3 = ask eRep := rfl

/-- **A guarded edit changes the pooled reaction by its ask** (the source's `sm_app`, on the secondary). -/
theorem secR_app (e : Edit) (σ : Sec) (hg : e.guard σ) (s : ℝ) : secR (e.app σ) s = secR σ s + ask e s := by
  cases e with
  | add n d =>
    have hn : σ n = none := hg
    cases n
    · show react (some d) s + react (σ Nm.nw) s = react (σ Nm.sep) s + react (σ Nm.nw) s + react (some d) s
      rw [hn, react_none]; ring
    · show react (σ Nm.sep) s + react (some d) s = react (σ Nm.sep) s + react (σ Nm.nw) s + react (some d) s
      rw [hn, react_none]; ring
  | rem n d =>
    have hn : σ n = some d := hg
    cases n
    · show react none s + react (σ Nm.nw) s = react (σ Nm.sep) s + react (σ Nm.nw) s + - react (some d) s
      rw [hn, react_none]; ring
    · show react (σ Nm.sep) s + react none s = react (σ Nm.sep) s + react (σ Nm.nw) s + - react (some d) s
      rw [hn, react_none]; ring
  | rep n d d' =>
    have hn : σ n = some d := hg
    cases n
    · show react (some d') s + react (σ Nm.nw) s =
        react (σ Nm.sep) s + react (σ Nm.nw) s + (react (some d') s - react (some d) s)
      rw [hn]; ring
    · show react (σ Nm.sep) s + react (some d') s =
        react (σ Nm.sep) s + react (σ Nm.nw) s + (react (some d') s - react (some d) s)
      rw [hn]; ring

/-- **The source's positive result, restated.**  Read through the enclosing asks, the joined history from
`A'` through `D` has exactly the enclosing log of `A`'s history (`add nw (1,1)` at `1`, `rem sep (1,0)` at
`2`, `rep nw (1,1) (2,1)` at `3`) and `A`'s enclosing end; its labels are the guarded alternatives. -/
theorem relabelled_join :
    ∃ H : Hist bear Ev 0 4 xA' yD,
      H.ops = [(1, q1), (2, eAlt), (3, q3)] ∧
      H.ops.map (fun p => (p.1, ask p.2)) = [(1, ask eAdd), (2, ask eRem), (3, ask eRep)] ∧
      H.Visits 2 zD ∧ kEnc zD = kEnc zA2 ∧ kEnc yD = kEnc yA :=
  ⟨joined, joined_ops, by rw [joined_ops]; rfl, joined_visits_D, kEnc_zD, kEnc_yD⟩

/-! ## A limit: even read through asks, the enclosing key does not transport one label for one label

The source says it does not claim that a guarded relabelling exists at every junction with the same enclosing
present.  In this model it does not: one contact `sep (2,0)` and two contacts `sep (1,0)`, `nw (1,0)` have the
same pooled reaction; removing the single contact asks for `−2·max s 0`; from the two-contact present no
single edit asks for that (two removals do). -/

/-- A step read through its enclosing ask: the label is forgotten. -/
def EvAsk (α : ℝ → ℝ) (x z : Pres) : Prop := ∃ e, ask e = α ∧ Ev e x z

/-- The first entry of an ask-log is the ask of an edit stepping from a present with the start bearer. -/
theorem first_ask : ∀ {a c : ℝ} {x y : Pres} (h : Hist bear EvAsk a c x y) {τ : ℝ} {α : ℝ → ℝ}
    {l : List (ℝ × (ℝ → ℝ))}, h.ops = (τ, α) :: l →
      ∃ (x' z : Pres) (e : Edit), x'.sec = x.sec ∧ ask e = α ∧ Ev e x' z
  | _, _, _, _, Hist.done _ _ _, _, _, _, hops => by
    have h' : ([] : List (ℝ × (ℝ → ℝ))) = _ := hops
    cases h'
  | _, _, _, _, Hist.seg p hab hp hx rest, _, _, _, hops => by
    obtain ⟨x', z, e, h1, h2, h3⟩ := first_ask rest hops
    exact ⟨x', z, e, h1.trans ((seg_bearer hab hp).2.trans (congrArg Pres.sec hx)), h2, h3⟩
  | _, _, _, _, Hist.evt o hE rest, _, _, _, hops => by
    obtain ⟨e, he, hEv⟩ := hE
    have h' : (_, o) :: rest.ops = _ := hops
    have ho : o = _ := congrArg Prod.snd (List.cons.inj h').1
    exact ⟨_, _, e, rfl, he.trans ho, hEv⟩

def σ2 : Sec
  | Nm.sep => some (2, 0)
  | Nm.nw => none

def σ11 : Sec
  | Nm.sep => some (1, 0)
  | Nm.nw => some (1, 0)

def σ0 : Sec := fun _ => none

/-- One zero-gap contact of stiffness `2`. -/
def w2 : Pres := ⟨(1, 3), σ2, 9, 2⟩
/-- Two zero-gap contacts of stiffness `1`: the same pooled reaction. -/
def w11 : Pres := ⟨(1, 3), σ11, 9, 2⟩
/-- After the single contact is removed. -/
def w0 : Pres := ⟨(1, 3), σ0, 9, 18 / 7⟩

/-- The single removal and its ask. -/
def eRem2 : Edit := Edit.rem Nm.sep (2, 0)

theorem w2_formed : Formed w2 := by
  refine ⟨show (0 : ℝ) < 1 by norm_num, show (0 : ℝ) < 3 by norm_num,
    show ok (some ((2 : ℝ), (0 : ℝ))) from ⟨by norm_num, by norm_num⟩, trivial, show (0 : ℝ) ≤ 2 by norm_num, ?_⟩
  show (1 + (1 : ℝ) + 3) * 2 + (react (some (2, 0)) 2 + react none 2) = 2 * (9 - 2)
  rw [react_none, react_loaded (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

theorem w11_formed : Formed w11 := by
  refine ⟨show (0 : ℝ) < 1 by norm_num, show (0 : ℝ) < 3 by norm_num, ok10, ok10,
    show (0 : ℝ) ≤ 2 by norm_num, ?_⟩
  show (1 + (1 : ℝ) + 3) * 2 + (react (some (1, 0)) 2 + react (some (1, 0)) 2) = 2 * (9 - 2)
  rw [react_loaded (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

theorem w0_formed : Formed w0 := by
  refine ⟨show (0 : ℝ) < 1 by norm_num, show (0 : ℝ) < 3 by norm_num, trivial, trivial,
    show (0 : ℝ) ≤ 18 / 7 by norm_num, ?_⟩
  show (1 + (1 : ℝ) + 3) * (18 / 7) + (react none (18 / 7) + react none (18 / 7)) = 2 * (9 - 18 / 7)
  rw [react_none]; norm_num

theorem kEnc_w2 : kEnc w2 = kEnc w11 := by
  have h : secR σ2 = secR σ11 := by
    funext s
    show (2 : ℝ) * max (s - 0) 0 + 0 = (1 : ℝ) * max (s - 0) 0 + (1 : ℝ) * max (s - 0) 0
    ring
  show ((1 : ℝ) + 3, secR σ2, (9 : ℝ), (2 : ℝ)) = ((1 : ℝ) + 3, secR σ11, (9 : ℝ), (2 : ℝ))
  rw [h]

theorem ev_rem2 : Ev eRem2 w2 w0 :=
  ⟨w2_formed, w0_formed, rfl, by funext m; cases m <;> rfl, rfl, rfl⟩

/-- **No single edit from the two-contact bearer asks for the removal of the pooled stiffness `2`.** -/
theorem no_single_ask (x z : Pres) (e : Edit) (hx : x.sec = σ11) (hE : Ev e x z) : ask e ≠ ask eRem2 := by
  intro ha
  have h1 : ask e 1 = ask eRem2 1 := congrFun ha 1
  have hm : max ((1 : ℝ) - 0) 0 = 1 := by norm_num
  obtain ⟨-, fz, hg, hsz, -, -⟩ := hE
  rw [hx] at hg hsz
  cases e with
  | add n d =>
    have hn : σ11 n = none := hg
    cases n
    · have h2 : (some ((1 : ℝ), (0 : ℝ)) : Option Dat) = none := hn
      simp at h2
    · have h2 : (some ((1 : ℝ), (0 : ℝ)) : Option Dat) = none := hn
      simp at h2
  | rem n d =>
    have hn : σ11 n = some d := hg
    have hd : d = (1, 0) := by
      cases n
      · exact (Option.some.inj hn).symm
      · exact (Option.some.inj hn).symm
    subst hd
    have h2 : -((1 : ℝ) * max (1 - 0) 0) = -((2 : ℝ) * max (1 - 0) 0) := h1
    rw [hm] at h2
    norm_num at h2
  | rep n d d' =>
    have hn : σ11 n = some d := hg
    have hd : d = (1, 0) := by
      cases n
      · exact (Option.some.inj hn).symm
      · exact (Option.some.inj hn).symm
    subst hd
    have hpos : 0 < d'.1 := by
      cases n
      · have o : ok (z.sec Nm.sep) := fz.2.2.1
        rw [hsz] at o
        exact o.1
      · have o : ok (z.sec Nm.nw) := fz.2.2.2.1
        rw [hsz] at o
        exact o.1
    have h2 : d'.1 * max (1 - d'.2) 0 - (1 : ℝ) * max (1 - 0) 0 = -((2 : ℝ) * max (1 - 0) 0) := h1
    rw [hm] at h2
    have h3 := mul_nonneg hpos.le (le_max_right (1 - d'.2) 0)
    linarith

/-- The single removal from `w2`, as a history read through asks. -/
def stepW : Hist bear EvAsk 0 0 w2 w0 :=
  Hist.evt (ask eRem2) ⟨eRem2, rfl, ev_rem2⟩ (Hist.done 0 w0 w0_formed)

/-- **The enclosing key does not transport ask-logs either**: `w2` and `w11` are formed with one `kEnc`; the
one-entry ask-log of the removal is realized from `w2` and from `w11` by no history. -/
theorem not_transport_kEnc_asks : ¬ TransportData bear EvAsk kEnc := by
  intro hT
  obtain ⟨z', h', -, hops⟩ := hT 0 0 w2 w11 w0 w11_formed kEnc_w2 stepW
  have hops' : h'.ops = (0, ask eRem2) :: [] := hops
  obtain ⟨x', z, e, hx, ha, hE⟩ := first_ask h' hops'
  exact no_single_ask x' z e hx hE ha

/-! ## `kFine` is a proper coarsening of the present -/

theorem formed_PB {σ : Sec} {t s : ℝ} (h : Formed (P σ t s)) : Formed (PB σ t s) := by
  obtain ⟨-, -, o1, o2, hs, hb⟩ := h
  refine ⟨show (0 : ℝ) < 2 by norm_num, show (0 : ℝ) < 2 by norm_num, o1, o2, hs, ?_⟩
  have hb' : (1 + (1 : ℝ) + 3) * s + secR σ s = 2 * (u t - s) := hb
  show (1 + (2 : ℝ) + 2) * s + secR σ s = 2 * (u t - s)
  linarith

/-- **`kFine` merges distinct formed presents** (the hidden splits `(1,3)` and `(2,2)`), so (b) is not the
trivial case of an injective key. -/
theorem kFine_merges :
    Formed zD ∧ Formed (PB σD 2 (s2 2)) ∧ zD ≠ PB σD 2 (s2 2) ∧ kFine zD = kFine (PB σD 2 (s2 2)) := by
  refine ⟨zD_formed, formed_PB zD_formed, ?_, ?_⟩
  · intro h
    have h1 : ((1 : ℝ), (3 : ℝ)) = (2, 2) := congrArg Pres.hid h
    have h2 : (1 : ℝ) = 2 := congrArg Prod.fst h1
    norm_num at h2
  · show ((1 : ℝ) + 3, σD, u 2, s2 2) = ((2 : ℝ) + 2, σD, u 2, s2 2)
    norm_num

/-- **(b) used**: the alternative seam recorded from `D` with hidden split `(1,3)` restarts after any prefix
that reaches the `(2,2)`-split present with the same `kFine`, keeping the labelled log. -/
theorem join_kFine_used {a : ℝ} {x : Pres} (h₁ : Hist bear Ev a 2 x (PB σD 2 (s2 2))) :
    ∃ (z' : Pres) (H : Hist bear Ev a 4 x z'), kFine z' = kFine yD ∧
      H.ops = h₁.ops ++ [(2, eAlt), (3, q3)] := by
  obtain ⟨z', H, hz, hops⟩ := join_kFine h₁ contD kFine_merges.2.2.2
  exact ⟨z', H, hz, by rw [hops, contD_ops]⟩

end

end Cascade.Port.G34

/-! ## Axiom audit (expected: `propext`, `Classical.choice`, `Quot.sound` only) -/

#print axioms Cascade.Port.G34.hist_chain
#print axioms Cascade.Port.G34.end_unique
#print axioms Cascade.Port.G34.transport_kFine
#print axioms Cascade.Port.G34.exchange_kFine
#print axioms Cascade.Port.G34.join_kFine_used
#print axioms Cascade.Port.G34.kFine_merges
#print axioms Cascade.Port.G34.joined_ops
#print axioms Cascade.Port.G34.join_through_D
#print axioms Cascade.Port.G34.same_key_different_continuations
#print axioms Cascade.Port.G34.not_transport_kEnc
#print axioms Cascade.Port.G34.exchange_kEnc_fails
#print axioms Cascade.Port.G34.no_mixed_from_D
#print axioms Cascade.Port.G34.secR_app
#print axioms Cascade.Port.G34.relabelled_join
#print axioms Cascade.Port.G34.not_transport_kEnc_asks
#print axioms Cascade.Port.G34.yD_values
#print axioms Cascade.Port.G34.cut_values
