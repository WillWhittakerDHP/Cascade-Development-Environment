import BookIII.Source.HistDuration
import ASIMath.Context
import ASIMath.Rate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# BookIII.Source.Basin — the declared basin model of the Dynamics sources, verbatim

Historical source, not new mathematics: byte-for-byte excerpts of `ASIDyn/Dynamics13/Interp/Basin.lean`
(presents, formation, typed steps, the segment law with a rate bound, `steadyOpen`, `dip`),
`ASIDyn/Dynamics16/Interp/Basin.lean` (time at level at least `θ`), `ASIDyn/Dynamics17/Interp/Basin.lean`
(`peak`, joint times) and `ASIDyn/Dynamics17/Math/Joint.lean` (`jointTimes`).  A declared model.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIInterp.Dynamics13.Basin

open ASIMath ASIMath.Inquiry

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: Mode  (source lines 96-100)
/-- The outlet mode. -/
inductive Mode : Type
  | opened
  | closed
  deriving DecidableEq
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: Pres  (source lines 102-106)
/-- A present of the basin model: installed capacity, outlet mode, level. -/
structure Pres : Type where
  cap : ℝ
  mode : Mode
  level : ℝ
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: Formed  (source lines 108-109)
/-- Formation: the level is between `0` and the installed capacity. -/
def Formed (x : Pres) : Prop := 0 ≤ x.level ∧ x.level ≤ x.cap
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: BOp  (source lines 111-116)
/-- The operations. -/
inductive BOp : Type
  | openOutlet
  | closeOutlet
  | dump
  deriving DecidableEq
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: Switch  (source lines 118-126)
/-- **A mode switch that keeps the actual level**: both presents formed, the mode goes from `m` to `m'`, the
capacity and the level are the same on both sides. -/
structure Switch (m m' : Mode) (x y : Pres) : Prop where
  formed_in : Formed x
  formed_out : Formed y
  mode_in : x.mode = m
  mode_out : y.mode = m'
  cap_eq : y.cap = x.cap
  level_eq : y.level = x.level
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: BEv  (source lines 128-134)
/-- **The typed steps.**  `openOutlet` and `closeOutlet` are level-keeping switches.  `dump` exists only when
`allowDump = true`; it sets the level to `0` and keeps capacity and mode. -/
def BEv (allowDump : Bool) (o : BOp) (x y : Pres) : Prop :=
  match o with
  | BOp.openOutlet => Switch Mode.closed Mode.opened x y
  | BOp.closeOutlet => Switch Mode.opened Mode.closed x y
  | BOp.dump => allowDump = true ∧ Formed x ∧ y = { x with level := 0 }
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: bEv_open  (source lines 136-137)
theorem bEv_open {d : Bool} {x y : Pres} : BEv d BOp.openOutlet x y ↔ Switch Mode.closed Mode.opened x y :=
  Iff.rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: bEv_close  (source lines 139-140)
theorem bEv_close {d : Bool} {x y : Pres} : BEv d BOp.closeOutlet x y ↔ Switch Mode.opened Mode.closed x y :=
  Iff.rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: bEv_dump  (source lines 142-144)
theorem bEv_dump {d : Bool} {x y : Pres} :
    BEv d BOp.dump x y ↔ d = true ∧ Formed x ∧ y = { x with level := 0 } :=
  Iff.rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: formed_mk  (source lines 146-147)
/-- A present written out is formed when its level is between `0` and its capacity. -/
theorem formed_mk {cap l : ℝ} (m : Mode) (h0 : 0 ≤ l) (h1 : l ≤ cap) : Formed ⟨cap, m, l⟩ := ⟨h0, h1⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: pres_eq  (source lines 149-151)
/-- Two presents written out with equal levels (same capacity and mode) are equal. -/
theorem pres_eq {cap : ℝ} {m : Mode} {l l' : ℝ} (h : l = l') : (⟨cap, m, l⟩ : Pres) = ⟨cap, m, l'⟩ := by
  rw [h]
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: formed_dump  (source lines 153-155)
/-- Emptying a formed present leaves a formed present. -/
theorem formed_dump {x : Pres} (hx : Formed x) : Formed { x with level := 0 } :=
  ⟨le_refl 0, le_trans hx.1 hx.2⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: bEv_formed  (source lines 157-163)
/-- Every typed step relates formed presents. -/
theorem bEv_formed {d : Bool} {o : BOp} {x y : Pres} (h : BEv d o x y) : Formed x ∧ Formed y := by
  cases o
  · exact ⟨(bEv_open.1 h).formed_in, (bEv_open.1 h).formed_out⟩
  · exact ⟨(bEv_close.1 h).formed_in, (bEv_close.1 h).formed_out⟩
  · obtain ⟨-, hx, rfl⟩ := bEv_dump.1 h
    exact ⟨hx, formed_dump hx⟩
-- END EXCERPT

noncomputable section

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: segLaw  (source lines 169-173)
/-- **The segment law beyond formation**: capacity fixed, mode fixed, and the supplied rate bound `ρ` on the
level.  No storage or discharge law. -/
def segLaw (ρ : ℝ) : ILaw ℝ Pres :=
  ILaw.inf (ConstOn fun x : Pres => x.cap)
    (ILaw.inf (ConstOn fun x : Pres => x.mode) (RBoundLaw (fun x : Pres => x.level) ρ))
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: segLaw_unit  (source lines 175-177)
/-- A constant behaviour at one instant satisfies the segment law. -/
theorem segLaw_unit (ρ a : ℝ) (x : Pres) : (segLaw ρ).Adm a a (fun _ => x) :=
  ⟨constOn_unit _ a x, constOn_unit _ a x, rbound_unit _ ρ a x⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: basin  (source lines 179-183)
/-- **The declared basin dynamics** with rate bound `ρ`; `allowDump` says whether `dump` is a step.  An event is a
typed step of some operation. -/
def basin (ρ : ℝ) (allowDump : Bool) : Dyn ℝ Pres :=
  Dyn.ofFormation Formed (segLaw ρ) (fun x y => ∃ o, BEv allowDump o x y)
    (fun a x _ => segLaw_unit ρ a x) (fun h => Exists.elim h fun _ ho => bEv_formed ho)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: bEv_event  (source lines 185-187)
/-- Every typed step is an event of the dynamics. -/
theorem bEv_event (ρ : ℝ) (d : Bool) : ∀ o x y, BEv d o x y → (basin ρ d).E x y :=
  fun o _ _ h => ⟨o, h⟩
-- END EXCERPT

section SegmentParts
variable {ρ : ℝ} {d : Bool} {a b : ℝ} {p : ℝ → Pres}

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: seg_formed  (source lines 192-194)
/-- An admissible segment is formed at each of its instants. -/
theorem seg_formed (hp : (basin ρ d).L.Adm a b p) {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) : Formed (p t) :=
  hp.1 t hat htb
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: seg_cap  (source lines 196-198)
/-- An admissible segment keeps the installed capacity. -/
theorem seg_cap (hp : (basin ρ d).L.Adm a b p) {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) : (p t).cap = (p a).cap :=
  hp.2.1 t hat htb
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: seg_mode  (source lines 200-203)
/-- An admissible segment keeps the outlet mode. -/
theorem seg_mode (hp : (basin ρ d).L.Adm a b p) {t : ℝ} (hat : a ≤ t) (htb : t ≤ b) :
    (p t).mode = (p a).mode :=
  hp.2.2.1 t hat htb
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: seg_rate  (source lines 205-207)
/-- An admissible segment satisfies the supplied rate bound on the level. -/
theorem seg_rate (hp : (basin ρ d).L.Adm a b p) : (RBoundLaw (fun x : Pres => x.level) ρ).Adm a b p :=
  hp.2.2.2
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: seg_level_step  (source lines 209-212)
/-- The supplied rate bound, written out between two instants of an admissible segment. -/
theorem seg_level_step (hp : (basin ρ d).L.Adm a b p) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    (p t).level - (p s).level ≤ ρ * (t - s) ∧ (p s).level - (p t).level ≤ ρ * (t - s) :=
  seg_rate hp s t hs hst ht
-- END EXCERPT

end SegmentParts

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: hold  (source lines 218-219)
/-- The behaviour that stays at one present. -/
def hold (x : Pres) : ℝ → Pres := fun _ => x
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: ramp  (source lines 221-222)
/-- The behaviour with fixed capacity and mode whose level is `L + r·t`. -/
def ramp (cap : ℝ) (m : Mode) (L r : ℝ) : ℝ → Pres := fun t => ⟨cap, m, L + r * t⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: hold_rate  (source lines 224-230)
/-- A held present satisfies every nonnegative rate bound. -/
theorem hold_rate {ρ : ℝ} (hρ : 0 ≤ ρ) (x : Pres) (a b : ℝ) :
    (RBoundLaw (fun y : Pres => y.level) ρ).Adm a b (hold x) := by
  intro s t _ hst _
  have h : 0 ≤ ρ * (t - s) := mul_nonneg hρ (sub_nonneg.2 hst)
  simp only [hold]
  constructor <;> linarith
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: hold_adm  (source lines 232-235)
/-- Holding a formed present is an admissible segment of the basin, for a nonnegative rate bound. -/
theorem hold_adm {ρ : ℝ} (hρ : 0 ≤ ρ) (d : Bool) {x : Pres} (hx : Formed x) (a b : ℝ) :
    (basin ρ d).L.Adm a b (hold x) :=
  ⟨fun _ _ _ => hx, fun _ _ _ => rfl, fun _ _ _ => rfl, hold_rate hρ x a b⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: ramp_rate  (source lines 237-245)
/-- A ramp of slope `r` satisfies the rate bound `ρ` when `-ρ ≤ r ≤ ρ`. -/
theorem ramp_rate {ρ r : ℝ} (hr₁ : -ρ ≤ r) (hr₂ : r ≤ ρ) (cap : ℝ) (m : Mode) (L a b : ℝ) :
    (RBoundLaw (fun x : Pres => x.level) ρ).Adm a b (ramp cap m L r) := by
  intro s t _ hst _
  have hd : 0 ≤ t - s := sub_nonneg.2 hst
  have h₁ : r * (t - s) ≤ ρ * (t - s) := mul_le_mul_of_nonneg_right hr₂ hd
  have h₂ : -ρ * (t - s) ≤ r * (t - s) := mul_le_mul_of_nonneg_right hr₁ hd
  simp only [ramp]
  constructor <;> linarith
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: ramp_adm  (source lines 247-251)
/-- A ramp that stays formed on `[a, b]` and has slope within the rate bound is an admissible segment. -/
theorem ramp_adm {ρ : ℝ} {d : Bool} {cap L r a b : ℝ} {m : Mode} (hr₁ : -ρ ≤ r) (hr₂ : r ≤ ρ)
    (hF : ∀ t, a ≤ t → t ≤ b → 0 ≤ L + r * t ∧ L + r * t ≤ cap) :
    (basin ρ d).L.Adm a b (ramp cap m L r) :=
  ⟨hF, fun _ _ _ => rfl, fun _ _ _ => rfl, ramp_rate hr₁ hr₂ cap m L a b⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: o10  (source lines 262-263)
/-- Capacity `20`, opened, level `10`. -/
def o10 : Pres := ⟨20, Mode.opened, 10⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: o10_formed  (source lines 270-270)
theorem o10_formed : Formed o10 := formed_mk Mode.opened (by norm_num) (by norm_num)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: Case  (source lines 520-521)
/-- The cases: actual labelled histories of `basin ρ d` over `[0, 4]`. -/
abbrev Case (ρ : ℝ) (d : Bool) : Type := HistCase (basin ρ d) (BEv d) (0 : ℝ) 4
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: holdCase  (source lines 618-620)
/-- The one-segment case that holds a formed present `x` over `[0, 4]`. -/
def holdCase (ρ : ℝ) (d : Bool) (hρ : 0 ≤ ρ) (x : Pres) (hx : Formed x) : Case ρ d :=
  ⟨x, x, Hist.seg (hold x) (by norm_num) (hold_adm hρ d hx 0 4) rfl (Hist.done 4 x hx)⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: holdCase_visits  (source lines 622-627)
/-- A held case visits only the held present. -/
theorem holdCase_visits {ρ : ℝ} {d : Bool} (hρ : 0 ≤ ρ) (x : Pres) (hx : Formed x) {t : ℝ} {v : Pres}
    (hv : (holdCase ρ d hρ x hx).hist.Visits t v) : v = x := by
  rcases Hist.visits_seg_iff.1 hv with ⟨-, -, hv⟩ | hv
  · exact hv
  · exact (Hist.visits_done_iff.1 hv).2
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: steadyOpen  (source lines 985-986)
/-- Holding the opened present at level `10` over `[0, 4]`. -/
def steadyOpen : Case 2 false := holdCase 2 false (by norm_num) o10 o10_formed
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: dipDown  (source lines 988-989)
/-- Level `10 − 2t` on `[0, 2]`. -/
def dipDown : ℝ → Pres := ramp 20 Mode.opened 10 (-2)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: dipUp  (source lines 991-992)
/-- Level `2 + 2t` on `[2, 4]`. -/
def dipUp : ℝ → Pres := ramp 20 Mode.opened 2 2
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: dipDown_adm  (source lines 994-995)
theorem dipDown_adm : (basin 2 false).L.Adm 0 2 dipDown :=
  ramp_adm (by norm_num) (by norm_num) fun t h0 h2 => ⟨by linarith, by linarith⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: dipUp_adm  (source lines 997-998)
theorem dipUp_adm : (basin 2 false).L.Adm 2 4 dipUp :=
  ramp_adm (by norm_num) (by norm_num) fun t h2 h4 => ⟨by linarith, by linarith⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: dipDown_zero  (source lines 1000-1000)
theorem dipDown_zero : dipDown 0 = o10 := pres_eq (by norm_num)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: dipUp_two  (source lines 1002-1002)
theorem dipUp_two : dipUp 2 = dipDown 2 := pres_eq (by norm_num)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: dipUp_four  (source lines 1004-1004)
theorem dipUp_four : dipUp 4 = o10 := pres_eq (by norm_num)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: dip  (source lines 1006-1012)
/-- A history with the same endpoint presents as `steadyOpen`: opened throughout, level `10` down to `6` at time
`2` and back to `10` at time `4`. -/
def dip : Case 2 false :=
  ⟨o10, dipUp 4,
    Hist.seg (b := 2) dipDown (by norm_num) dipDown_adm dipDown_zero
      (Hist.seg dipUp (by norm_num) dipUp_adm dipUp_two
        (Hist.done 4 (dipUp 4) (seg_formed dipUp_adm (by norm_num) (le_refl 4))))⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics13/Interp/Basin.lean :: dip_visits_mid  (source lines 1025-1027)
/-- `dip` visits level `6` at time `2`. -/
theorem dip_visits_mid : dip.hist.Visits 2 (dipDown 2) :=
  Hist.visits_seg_iff.2 (Or.inl ⟨by norm_num, le_refl 2, rfl⟩)
-- END EXCERPT

end

end ASIInterp.Dynamics13.Basin

namespace ASIMath.Inquiry

open ASIMath ASIMath.Duration

universe v₁ v₂ z

section Separate
variable {V₁ : Type v₁} {V₂ : Type v₂} {O : Type z} {D₁ : Dyn ℝ V₁} {Ev₁ : O → V₁ → V₁ → Prop}
  {D₂ : Dyn ℝ V₂} {Ev₂ : O → V₂ → V₂ → Prop}

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Math/Joint.lean :: jointTimes  (source lines 218-221)
/-- **The common-clock joint time set of two separate histories.** -/
def jointTimes {a₁ c₁ a₂ c₂ : ℝ} {x₁ y₁ : V₁} {x₂ y₂ : V₂} (h₁ : Hist D₁ Ev₁ a₁ c₁ x₁ y₁) (P : V₁ → Prop)
    (h₂ : Hist D₂ Ev₂ a₂ c₂ x₂ y₂) (Q : V₂ → Prop) : Set ℝ :=
  h₁.timesAny P ∩ h₂.timesAny Q
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Math/Joint.lean :: jointTime_le_left  (source lines 223-227)
/-- The joint time is at most the time of the first history in its condition. -/
theorem jointTime_le_left {a₁ c₁ a₂ c₂ : ℝ} {x₁ y₁ : V₁} {x₂ y₂ : V₂} (h₁ : Hist D₁ Ev₁ a₁ c₁ x₁ y₁)
    (P : V₁ → Prop) (h₂ : Hist D₂ Ev₂ a₂ c₂ x₂ y₂) (Q : V₂ → Prop) {s e d d₁ : ℝ}
    (hd : Dur (jointTimes h₁ P h₂ Q) s e d) (hd₁ : h₁.TimeIn P s e d₁) : d ≤ d₁ :=
  hd₁.mono hd fun _ _ _ ht => ht.1
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Math/Joint.lean :: jointTime_le_right  (source lines 229-232)
theorem jointTime_le_right {a₁ c₁ a₂ c₂ : ℝ} {x₁ y₁ : V₁} {x₂ y₂ : V₂} (h₁ : Hist D₁ Ev₁ a₁ c₁ x₁ y₁)
    (P : V₁ → Prop) (h₂ : Hist D₂ Ev₂ a₂ c₂ x₂ y₂) (Q : V₂ → Prop) {s e d d₂ : ℝ}
    (hd : Dur (jointTimes h₁ P h₂ Q) s e d) (hd₂ : h₂.TimeIn Q s e d₂) : d ≤ d₂ :=
  hd₂.mono hd fun _ _ _ ht => ht.2
-- END EXCERPT

end Separate

end ASIMath.Inquiry

namespace ASIInterp.Dynamics16.Basin

open ASIMath ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics13.Basin

noncomputable section

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Basin.lean :: Above  (source lines 53-54)
/-- The level is at least `θ`. -/
def Above (θ : ℝ) (v : Pres) : Prop := θ ≤ v.level
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Basin.lean :: StrictAbove  (source lines 56-57)
/-- The level is strictly above `θ`. -/
def StrictAbove (θ : ℝ) (v : Pres) : Prop := θ < v.level
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Basin.lean :: instance (θ : ℝ) : DecidablePred (Above θ) := fun v => inferInstanceAs (Decidable (θ ≤ v.level))  (source lines 59-59)
instance (θ : ℝ) : DecidablePred (Above θ) := fun v => inferInstanceAs (Decidable (θ ≤ v.level))
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Basin.lean :: dipDown_level  (source lines 64-64)
theorem dipDown_level (t : ℝ) : (dipDown t).level = 10 + -2 * t := rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Basin.lean :: dipUp_level  (source lines 65-65)
theorem dipUp_level (t : ℝ) : (dipUp t).level = 2 + 2 * t := rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Basin.lean :: dip_visits_iff  (source lines 67-69)
theorem dip_visits_iff (t : ℝ) (v : Pres) :
    dip.hist.Visits t v ↔ (0 ≤ t ∧ t ≤ 2 ∧ v = dipDown t) ∨ (2 ≤ t ∧ t ≤ 4 ∧ v = dipUp t) ∨ (t = 4 ∧ v = dipUp 4) :=
  Iff.rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Basin.lean :: steady_above  (source lines 73-76)
/-- **`steadyOpen` spends the whole span above `8`.** -/
theorem steady_above : steadyOpen.hist.TimeIn (Above 8) 0 4 4 :=
  (Dur.full (S := steadyOpen.hist.timesAny (Above 8)) (by norm_num) fun t h1 h2 =>
    ⟨o10, Or.inl ⟨le_of_lt h1, le_of_lt h2, rfl⟩, show (8 : ℝ) ≤ 10 by norm_num⟩).of_eq (by norm_num)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics16/Interp/Basin.lean :: dip_above  (source lines 78-92)
/-- **`dip` spends `2` above `8`.**  Pieces `[0, 1]` (in), `[1, 3]` (out), `[3, 4]` (in). -/
theorem dip_above : dip.hist.TimeIn (Above 8) 0 4 2 := by
  have p₁ : Dur (dip.hist.timesAny (Above 8)) 0 1 (1 - 0) := Dur.full (by norm_num) fun t h1 h2 =>
    ⟨dipDown t, (dip_visits_iff t _).2 (Or.inl ⟨le_of_lt h1, by linarith, rfl⟩),
      show (8 : ℝ) ≤ (dipDown t).level by rw [dipDown_level]; linarith⟩
  have p₂ : Dur (dip.hist.timesAny (Above 8)) 1 3 0 := Dur.empty (by norm_num) fun t h1 h2 ⟨v, hv, hp⟩ => by
    unfold Above at hp
    rcases (dip_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
    · rw [dipDown_level] at hp; linarith
    · rw [dipUp_level] at hp; linarith
    · linarith
  have p₃ : Dur (dip.hist.timesAny (Above 8)) 3 4 (4 - 3) := Dur.full (by norm_num) fun t h1 h2 =>
    ⟨dipUp t, (dip_visits_iff t _).2 (Or.inr (Or.inl ⟨by linarith, le_of_lt h2, rfl⟩)),
      show (8 : ℝ) ≤ (dipUp t).level by rw [dipUp_level]; linarith⟩
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by norm_num)
-- END EXCERPT

end

end ASIInterp.Dynamics16.Basin

namespace ASIInterp.Dynamics17.Basin

open ASIMath ASIMath.Inquiry ASIMath.Duration
open ASIInterp.Dynamics13.Basin ASIInterp.Dynamics16.Basin

noncomputable section

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: peakUp  (source lines 247-248)
/-- Level `6 + 2t` on `[0, 2]`. -/
def peakUp : ℝ → Pres := ramp 20 Mode.opened 6 2
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: peakDown  (source lines 250-251)
/-- Level `14 − 2t` on `[2, 4]`. -/
def peakDown : ℝ → Pres := ramp 20 Mode.opened 14 (-2)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: peakUp_adm  (source lines 253-254)
theorem peakUp_adm : (basin 2 false).L.Adm 0 2 peakUp :=
  ramp_adm (by norm_num) (by norm_num) fun t h0 h2 => ⟨by linarith, by linarith⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: peakDown_adm  (source lines 256-257)
theorem peakDown_adm : (basin 2 false).L.Adm 2 4 peakDown :=
  ramp_adm (by norm_num) (by norm_num) fun t h2 h4 => ⟨by linarith, by linarith⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: peakDown_two  (source lines 259-259)
theorem peakDown_two : peakDown 2 = peakUp 2 := pres_eq (by norm_num)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: peakUp_level  (source lines 261-261)
theorem peakUp_level (t : ℝ) : (peakUp t).level = 6 + 2 * t := rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: peakDown_level  (source lines 262-262)
theorem peakDown_level (t : ℝ) : (peakDown t).level = 14 + -2 * t := rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: peak  (source lines 264-269)
/-- **The peaking history**: level `6` up to `10` at time `2` and back to `6`. -/
def peak : Case 2 false :=
  ⟨peakUp 0, peakDown 4,
    Hist.seg (b := 2) peakUp (by norm_num) peakUp_adm rfl
      (Hist.seg peakDown (by norm_num) peakDown_adm peakDown_two
        (Hist.done 4 (peakDown 4) (seg_formed peakDown_adm (by norm_num) (le_refl 4))))⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: peak_visits_iff  (source lines 271-274)
theorem peak_visits_iff (t : ℝ) (v : Pres) :
    peak.hist.Visits t v ↔ (0 ≤ t ∧ t ≤ 2 ∧ v = peakUp t) ∨ (2 ≤ t ∧ t ≤ 4 ∧ v = peakDown t) ∨
      (t = 4 ∧ v = peakDown 4) :=
  Iff.rfl
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: peak_above  (source lines 276-296)
/-- `peak` spends `2` above `8`: `[1, 3]`. -/
theorem peak_above : peak.hist.TimeIn (Above 8) 0 4 2 := by
  have p₁ : Dur (peak.hist.timesAny (Above 8)) 0 1 0 := Dur.empty (by norm_num) fun t h1 h2 ⟨v, hv, hp⟩ => by
    unfold Above at hp
    rcases (peak_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨h, _, rfl⟩ | ⟨e, _⟩
    · rw [peakUp_level] at hp; linarith
    · linarith
    · linarith
  have p₂ : Dur (peak.hist.timesAny (Above 8)) 1 3 (3 - 1) := Dur.full (by norm_num) fun t h1 h2 => by
    rcases le_total t 2 with ht | ht
    · exact ⟨peakUp t, (peak_visits_iff t _).2 (Or.inl ⟨by linarith, ht, rfl⟩),
        show (8 : ℝ) ≤ (peakUp t).level by rw [peakUp_level]; linarith⟩
    · exact ⟨peakDown t, (peak_visits_iff t _).2 (Or.inr (Or.inl ⟨ht, by linarith, rfl⟩)),
        show (8 : ℝ) ≤ (peakDown t).level by rw [peakDown_level]; linarith⟩
  have p₃ : Dur (peak.hist.timesAny (Above 8)) 3 4 0 := Dur.empty (by norm_num) fun t h1 h2 ⟨v, hv, hp⟩ => by
    unfold Above at hp
    rcases (peak_visits_iff t v).1 hv with ⟨_, h, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
    · linarith
    · rw [peakDown_level] at hp; linarith
    · linarith
  exact (Dur.cat (Dur.cat p₁ p₂) p₃).of_eq (by norm_num)
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: dip_dip_joint  (source lines 309-310)
theorem dip_dip_joint : Dur (jointTimes dip.hist (Above 8) dip.hist (Above 8)) 0 4 2 :=
  dip_above.congr fun _ _ _ => ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: dip_peak_joint  (source lines 312-327)
theorem dip_peak_joint : Dur (jointTimes dip.hist (Above 8) peak.hist (Above 8)) 0 4 0 :=
  Dur.of_finite [1, 3] (by norm_num) fun t _ _ ⟨⟨v, hv, hp⟩, ⟨w, hw, hq⟩⟩ => by
    unfold Above at hp hq
    have hd : t ≤ 1 ∨ 3 ≤ t := by
      rcases (dip_visits_iff t v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨rfl, _⟩
      · rw [dipDown_level] at hp; left; linarith
      · rw [dipUp_level] at hp; right; linarith
      · right; norm_num
    have hk : 1 ≤ t ∧ t ≤ 3 := by
      rcases (peak_visits_iff t w).1 hw with ⟨_, h2, rfl⟩ | ⟨h2, _, rfl⟩ | ⟨rfl, rfl⟩
      · rw [peakUp_level] at hq; exact ⟨by linarith, by linarith⟩
      · rw [peakDown_level] at hq; exact ⟨by linarith, by linarith⟩
      · rw [peakDown_level] at hq; norm_num at hq
    rcases hd with hd | hd
    · exact List.mem_cons.2 (Or.inl (le_antisymm hd hk.1))
    · exact List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl (le_antisymm hk.2 hd)))
-- END EXCERPT

-- BEGIN EXCERPT asi/source/Dynamics18/ASIDyn/Dynamics17/Interp/Basin.lean :: clock_reading_separates  (source lines 344-358)
/-- **A common-clock reading separates the two pairs**: at time `2` the second history of the first pair visits
level `6` only, that of the second pair level `10` only. -/
theorem clock_reading_separates :
    (∀ v, dip.hist.Visits 2 v → v.level = 6) ∧ (∀ v, peak.hist.Visits 2 v → v.level = 10) := by
  constructor
  · intro v hv
    rcases (dip_visits_iff 2 v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
    · rw [dipDown_level]; norm_num
    · rw [dipUp_level]; norm_num
    · norm_num at e
  · intro v hv
    rcases (peak_visits_iff 2 v).1 hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨e, _⟩
    · rw [peakUp_level]; norm_num
    · rw [peakDown_level]; norm_num
    · norm_num at e
-- END EXCERPT

end

end ASIInterp.Dynamics17.Basin
