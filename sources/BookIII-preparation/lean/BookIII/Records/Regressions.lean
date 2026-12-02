import BookIII.Records.Stamped

/-!
# BookIII.Records.Regressions — the constraint recorder on a two-state channel

A second model besides the furnace, small enough to exhibit every clause: one Boolean channel (`false` = off /
absent, `true` = on / present), constant between occurrences, with the operations `on` and `off`.  Histories are
the project's own `Hist` over the span `[0, 6]`.  Each result below is stated in the real history type with the
semantics of `BookIII.Records.Constraint`.

**Whose occurrence supplies the witness** — `witness_scope`: "an onset in `[0, 3]`" and "an onset in `[3, 6]`".
Said of ONE occurrence, the history with onsets at `1` and `5` does not satisfy them and the history with one
onset at `3` does.  Said as two separate mentions, both histories satisfy them.

**At an instant against within a window** —
`within_not_from_at`, `at_not_from_within`: over the histories admitted by "off at 2", "on at some time of
`[0, 2]`" is open; over those admitted by "on at some time of `[0, 2]`", "on at 2" is open.  The entailment that
does hold is `Cascade.Record.reading_imp_sometime`.
`both_sides_at_stamp`, `no_both_sides_off_stamp`: "on at `t`" and "off at `t`" are jointly satisfiable exactly
when an occurrence is stamped `t`; away from stamps they conflict.

**Two looks, with and without a persistence law** —
the report "off at 1 (every side); on at 4".
* Under the law "one onset, never lost" (`single`): `looks_single_true_iff`, `looks_single_false_iff`,
  `looks_single_open` — "on at `s`" is determined true exactly from `4`, false exactly up to `1`, open strictly
  between.  This is the first return's `onset_determined_*`, recovered: the old `onsets 1 4` is
  `sat_twoLooks_onAt_iff`.
* Without that law (`looks_lawless_open_after`): "on at 5" is open — the channel may have been lost again
  after the second look.  The persistence that made the old statement true was the model's, not the record's.

**Order without duration** — `precedence_fixes_no_duration`,
`elapsed_field_of_order`: the report "an onset, then a loss" admits a history for every elapsed time in
`[0, 6]`.

**Coverage and locality** — `covers_not_local`: "nothing occurred, ever" is satisfied by a history up to `2` and
not by a continuation of it: a completeness claim whose window is not closed before `τ` is not local.

**An aggregate as evidence** — `Furnace.aggregate_settles`: on the furnace, the complete same-clock record plus
"time firing over `[0, 15]` is `11`" determines the final present.

See `BookIII.Records.Aggregate` for averages.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Record

open ASIMath ASIMath.Inquiry Cascade.Answer Cascade.Family Cascade.History

/-- **Away from stamps two contrary point readings conflict.**  If no occurrence is stamped `t`, no history
satisfies both "`P` at `t`" and "not `P` at `t`". -/
theorem no_both_sides_off_stamp {N O V : Type} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {a c : ℝ}
    (h : HistCase D Ev a c) {t : ℝ} (hst : ¬ h.hist.StepAt t) (P : V → Prop) :
    ¬ Sat ([Clause.reading P t, Clause.reading (fun v => ¬ P v) t] : Report N O V) h := by
  rintro ⟨w, hw⟩
  obtain ⟨v, hv, hP⟩ := hw (Clause.reading P t) (by simp)
  obtain ⟨v', hv', hP'⟩ := hw (Clause.reading (fun v => ¬ P v) t) (by simp)
  have e : v = v' := Hist.visits_unique_of_no_step h.hist hst hv hv'
  exact hP' (e ▸ hP)

namespace Switch

/-- The two operations of the channel. -/
inductive SOp where
  | on | off
  deriving DecidableEq

/-- `on` takes off to on; `off` takes on to off. -/
def SEv : SOp → Bool → Bool → Prop
  | SOp.on, x, y => x = false ∧ y = true
  | SOp.off, x, y => x = true ∧ y = false

noncomputable section

/-- The channel: every present formed, constant on segments. -/
def sw : Dyn ℝ Bool :=
  Dyn.ofFormation (fun _ => True) (ConstOn fun x : Bool => x) (fun x y => ∃ o, SEv o x y)
    (fun a x _ => constOn_unit _ a x) (fun _ => ⟨trivial, trivial⟩)

/-- Hold a value over `[a, b]`, then continue. -/
def hold (x : Bool) {a b c : ℝ} {y : Bool} (hab : a ≤ b) (tail : Hist sw SEv b c x y) : Hist sw SEv a c x y :=
  Hist.seg (fun _ => x) hab ⟨fun _ _ _ => trivial, fun _ _ _ => rfl⟩ rfl tail

/-- Histories of the channel over `[0, 6]`. -/
abbrev SCase : Type := HistCase sw SEv (0 : ℝ) 6

/-- Off throughout. -/
def quiet : SCase := ⟨false, false, hold false (by norm_num) (Hist.done 6 false trivial)⟩

/-- Off until `τ`, on from `τ`. -/
def onAt (τ : ℝ) (h0 : 0 ≤ τ) (h6 : τ ≤ 6) : SCase :=
  ⟨false, true, hold false h0 (Hist.evt SOp.on ⟨rfl, rfl⟩ (hold true h6 (Hist.done 6 true trivial)))⟩

/-- Off, on over `[s, e]`, off again. -/
def pulse (s e : ℝ) (h0 : 0 ≤ s) (hse : s ≤ e) (h6 : e ≤ 6) : SCase :=
  ⟨false, false, hold false h0 (Hist.evt SOp.on ⟨rfl, rfl⟩ (hold true hse (Hist.evt SOp.off ⟨rfl, rfl⟩
    (hold false h6 (Hist.done 6 false trivial)))))⟩

/-- On at `1`, off at `2`, on again at `5`. -/
def twoOn : SCase :=
  ⟨false, true, hold false (b := 1) (by norm_num) (Hist.evt SOp.on ⟨rfl, rfl⟩ (hold true (b := 2) (by norm_num)
    (Hist.evt SOp.off ⟨rfl, rfl⟩ (hold false (b := 5) (by norm_num) (Hist.evt SOp.on ⟨rfl, rfl⟩
      (hold true (b := 6) (by norm_num) (Hist.done 6 true trivial)))))))⟩

end

theorem quiet_ops : quiet.ops = [] := rfl
theorem onAt_ops (τ : ℝ) (h0 : 0 ≤ τ) (h6 : τ ≤ 6) : (onAt τ h0 h6).ops = [(τ, SOp.on)] := rfl
theorem pulse_ops (s e : ℝ) (h0 : 0 ≤ s) (hse : s ≤ e) (h6 : e ≤ 6) :
    (pulse s e h0 hse h6).ops = [(s, SOp.on), (e, SOp.off)] := rfl
theorem twoOn_ops : twoOn.ops = [(1, SOp.on), (2, SOp.off), (5, SOp.on)] := rfl

theorem quiet_visits (t : ℝ) (v : Bool) : quiet.hist.Visits t v ↔ 0 ≤ t ∧ t ≤ 6 ∧ v = false := by
  show ((0 ≤ t ∧ t ≤ 6 ∧ v = false) ∨ (t = 6 ∧ v = false)) ↔ _
  constructor
  · rintro (h | ⟨rfl, hv⟩)
    · exact h
    · exact ⟨by norm_num, le_refl _, hv⟩
  · exact Or.inl

theorem onAt_visits (τ : ℝ) (h0 : 0 ≤ τ) (h6 : τ ≤ 6) (t : ℝ) (v : Bool) :
    (onAt τ h0 h6).hist.Visits t v ↔ (0 ≤ t ∧ t ≤ τ ∧ v = false) ∨ (τ ≤ t ∧ t ≤ 6 ∧ v = true) := by
  show ((0 ≤ t ∧ t ≤ τ ∧ v = false) ∨ ((t = τ ∧ v = false) ∨ ((τ ≤ t ∧ t ≤ 6 ∧ v = true) ∨
    (t = 6 ∧ v = true)))) ↔ _
  constructor
  · rintro (h | ⟨rfl, hv⟩ | h | ⟨rfl, hv⟩)
    · exact Or.inl h
    · exact Or.inl ⟨h0, le_refl _, hv⟩
    · exact Or.inr h
    · exact Or.inr ⟨h6, le_refl _, hv⟩
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

theorem pulse_visits (s e : ℝ) (h0 : 0 ≤ s) (hse : s ≤ e) (h6 : e ≤ 6) (t : ℝ) (v : Bool) :
    (pulse s e h0 hse h6).hist.Visits t v ↔
      (0 ≤ t ∧ t ≤ s ∧ v = false) ∨ (s ≤ t ∧ t ≤ e ∧ v = true) ∨ (e ≤ t ∧ t ≤ 6 ∧ v = false) := by
  show ((0 ≤ t ∧ t ≤ s ∧ v = false) ∨ ((t = s ∧ v = false) ∨ ((s ≤ t ∧ t ≤ e ∧ v = true) ∨
    ((t = e ∧ v = true) ∨ ((e ≤ t ∧ t ≤ 6 ∧ v = false) ∨ (t = 6 ∧ v = false)))))) ↔ _
  constructor
  · rintro (h | ⟨rfl, hv⟩ | h | ⟨rfl, hv⟩ | h | ⟨rfl, hv⟩)
    · exact Or.inl h
    · exact Or.inl ⟨h0, le_refl _, hv⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl ⟨hse, le_refl _, hv⟩)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr ⟨h6, le_refl _, hv⟩)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- "On": the channel reads present. -/
def On (v : Bool) : Prop := v = true

/-- "Off": the channel reads absent. -/
def Off (v : Bool) : Prop := v = false

/-- The question "is the channel on at `s`" (on some side of `s`). -/
def onAtQ (s : ℝ) (h : SCase) : Prop := ∃ v, h.hist.Visits s v ∧ On v

/-! ## Whose occurrence supplies the witness -/

/-- An onset with valid time in `[0, 3]`. -/
def earlyOn : Set (ℝ × SOp) := {e | e.2 = SOp.on ∧ 0 ≤ e.1 ∧ e.1 ≤ 3}

/-- An onset with valid time in `[3, 6]`. -/
def lateOn : Set (ℝ × SOp) := {e | e.2 = SOp.on ∧ 3 ≤ e.1 ∧ e.1 ≤ 6}

/-- Two clauses about ONE occurrence. -/
def sameOcc : Report ℕ SOp Bool := [Clause.occ 0 earlyOn, Clause.occ 0 lateOn]

/-- The same two clauses as two separate mentions. -/
def twoOccs : Report ℕ SOp Bool := [Clause.occ 0 earlyOn, Clause.occ 1 lateOn]

/-- **The finite case that distinguishes a shared witness from separate ones.** -/
theorem witness_scope :
    Sat twoOccs twoOn ∧ ¬ Sat sameOcc twoOn ∧
      Sat sameOcc (onAt 3 (by norm_num) (by norm_num)) ∧ Sat twoOccs (onAt 3 (by norm_num) (by norm_num)) := by
  refine ⟨⟨fun n => if n = 0 then 0 else 2, fun cl hcl => ?_⟩, ?_, ⟨fun _ => 0, fun cl hcl => ?_⟩,
    ⟨fun _ => 0, fun cl hcl => ?_⟩⟩
  · simp only [twoOccs, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact ⟨(1, SOp.on), rfl, rfl, by show (0 : ℝ) ≤ 1; norm_num, by show (1 : ℝ) ≤ 3; norm_num⟩
    · exact ⟨(5, SOp.on), rfl, rfl, by show (3 : ℝ) ≤ 5; norm_num, by show (5 : ℝ) ≤ 6; norm_num⟩
  · rintro ⟨w, hw⟩
    obtain ⟨e, hmem, hE, hE'⟩ := sameName_forces_common (hw (Clause.occ 0 earlyOn) (by simp [sameOcc]))
      (hw (Clause.occ 0 lateOn) (by simp [sameOcc]))
    have h3 : e.1 = 3 := le_antisymm hE.2.2 hE'.2.1
    rw [show twoOn.ops = _ from twoOn_ops] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · have : (1 : ℝ) = 3 := h3
      norm_num at this
    · have : (2 : ℝ) = 3 := h3
      norm_num at this
    · have : (5 : ℝ) = 3 := h3
      norm_num at this
  · simp only [sameOcc, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact ⟨(3, SOp.on), rfl, rfl, by show (0 : ℝ) ≤ 3; norm_num, by show (3 : ℝ) ≤ 3; norm_num⟩
    · exact ⟨(3, SOp.on), rfl, rfl, by show (3 : ℝ) ≤ 3; norm_num, by show (3 : ℝ) ≤ 6; norm_num⟩
  · simp only [twoOccs, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · exact ⟨(3, SOp.on), rfl, rfl, by show (0 : ℝ) ≤ 3; norm_num, by show (3 : ℝ) ≤ 3; norm_num⟩
    · exact ⟨(3, SOp.on), rfl, rfl, by show (3 : ℝ) ≤ 3; norm_num, by show (3 : ℝ) ≤ 6; norm_num⟩

/-! ## At an instant against within a window -/

/-- A report with no occurrence names is satisfied when each clause holds under any assignment. -/
theorem sat_of_forall {R : Report ℕ SOp Bool} {h : SCase} (hR : ∀ cl ∈ R, cl.Holds h (fun _ => 0)) : Sat R h :=
  ⟨fun _ => 0, hR⟩

/-- **"Off at 2" does not say "never on within `[0, 2]`".** -/
theorem within_not_from_at :
    Field.Underdetermined (Admits (Set.univ : Set SCase) ([Clause.reading Off 2] : Report ℕ SOp Bool))
      (fun h => ∃ t, 0 ≤ t ∧ t ≤ 2 ∧ ∃ v, h.hist.Visits t v ∧ On v) := by
  refine ⟨quiet, ⟨trivial, sat_of_forall fun cl hcl => ?_⟩,
    pulse 1 1 (by norm_num) (le_refl _) (by norm_num), ⟨trivial, sat_of_forall fun cl hcl => ?_⟩, fun e => ?_⟩
  · rw [List.mem_singleton.1 hcl]
    exact ⟨false, (quiet_visits 2 false).2 ⟨by norm_num, by norm_num, rfl⟩, rfl⟩
  · rw [List.mem_singleton.1 hcl]
    exact ⟨false, (pulse_visits 1 1 _ _ _ 2 false).2 (Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩)), rfl⟩
  · have hyes : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧ ∃ v, (pulse 1 1 (by norm_num) (le_refl _) (by norm_num)).hist.Visits t v ∧
        On v :=
      ⟨1, by norm_num, by norm_num, true,
        (pulse_visits 1 1 _ _ _ 1 true).2 (Or.inr (Or.inl ⟨le_refl _, le_refl _, rfl⟩)), rfl⟩
    obtain ⟨t, -, -, v, hv, hon⟩ := Eq.mpr e hyes
    have hoff := ((quiet_visits t v).1 hv).2.2
    exact Bool.noConfusion (hon.symm.trans hoff)

/-- **"On at some time of `[0, 2]`" does not say "on at 2".** -/
theorem at_not_from_within :
    Field.Underdetermined (Admits (Set.univ : Set SCase) ([Clause.sometime On (Set.Icc 0 2)] : Report ℕ SOp Bool))
      (onAtQ 2) := by
  refine ⟨onAt 1 (by norm_num) (by norm_num), ⟨trivial, sat_of_forall fun cl hcl => ?_⟩,
    pulse 1 1 (by norm_num) (le_refl _) (by norm_num), ⟨trivial, sat_of_forall fun cl hcl => ?_⟩, fun e => ?_⟩
  · rw [List.mem_singleton.1 hcl]
    exact ⟨1, ⟨by norm_num, by norm_num⟩, true,
      (onAt_visits 1 _ _ 1 true).2 (Or.inr ⟨le_refl _, by norm_num, rfl⟩), rfl⟩
  · rw [List.mem_singleton.1 hcl]
    exact ⟨1, ⟨by norm_num, by norm_num⟩, true,
      (pulse_visits 1 1 _ _ _ 1 true).2 (Or.inr (Or.inl ⟨le_refl _, le_refl _, rfl⟩)), rfl⟩
  · have hyes : onAtQ 2 (onAt 1 (by norm_num) (by norm_num)) :=
      ⟨true, (onAt_visits 1 _ _ 2 true).2 (Or.inr ⟨by norm_num, by norm_num, rfl⟩), rfl⟩
    obtain ⟨v, hv, hon⟩ := Eq.mp e hyes
    have hon' : v = true := hon
    subst hon'
    rcases (pulse_visits 1 1 _ _ _ 2 true).1 hv with ⟨-, -, hf⟩ | ⟨-, h21, -⟩ | ⟨-, -, hf⟩
    · exact Bool.noConfusion hf
    · norm_num at h21
    · exact Bool.noConfusion hf

/-- **At a stamp both sides are read**: "on at 1" and "off at 1" are jointly satisfied by the history whose
onset is stamped `1`.  (Away from stamps they conflict: `Cascade.Record.no_both_sides_off_stamp`.) -/
theorem both_sides_at_stamp :
    Sat ([Clause.reading On 1, Clause.reading (fun v => ¬ On v) 1] : Report ℕ SOp Bool)
      (onAt 1 (by norm_num) (by norm_num)) := by
  refine sat_of_forall fun cl hcl => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · exact ⟨true, (onAt_visits 1 _ _ 1 true).2 (Or.inr ⟨le_refl _, by norm_num, rfl⟩), rfl⟩
  · exact ⟨false, (onAt_visits 1 _ _ 1 false).2 (Or.inl ⟨by norm_num, le_refl _, rfl⟩),
      fun h => Bool.noConfusion (h : false = true)⟩

/-! ## Two looks -/

/-- "Off at 1, on every side; on at 4." -/
def twoLooks : Report ℕ SOp Bool := [Clause.throughout Off {1}, Clause.reading On 4]

/-- **The persistence law, as a family**: exactly one onset, never lost. -/
def single : Set SCase := {h | ∃ τ : ℝ, ∃ (h0 : 0 ≤ τ) (h6 : τ ≤ 6), h = onAt τ h0 h6}

/-- The two looks admit exactly the onsets in `(1, 4]`: the first return's `onsets 1 4`. -/
theorem sat_twoLooks_onAt_iff (τ : ℝ) (h0 : 0 ≤ τ) (h6 : τ ≤ 6) : Sat twoLooks (onAt τ h0 h6) ↔ 1 < τ ∧ τ ≤ 4 := by
  constructor
  · rintro ⟨w, hw⟩
    have h1 := hw (Clause.throughout Off {1}) (by simp [twoLooks])
    obtain ⟨v, hv, hon⟩ := hw (Clause.reading On 4) (by simp [twoLooks])
    constructor
    · by_contra hle
      have hvis : (onAt τ h0 h6).hist.Visits 1 true :=
        (onAt_visits τ h0 h6 1 true).2 (Or.inr ⟨not_lt.1 hle, by norm_num, rfl⟩)
      exact Bool.noConfusion (h1 1 rfl true hvis : true = false)
    · have hon' : v = true := hon
      subst hon'
      rcases (onAt_visits τ h0 h6 4 true).1 hv with ⟨-, -, hf⟩ | ⟨h4, -, -⟩
      · exact Bool.noConfusion hf
      · exact h4
  · rintro ⟨h1, h4⟩
    refine sat_of_forall fun cl hcl => ?_
    simp only [twoLooks, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · intro t ht v hv
      have ht' : t = 1 := ht
      subst ht'
      rcases (onAt_visits τ h0 h6 1 v).1 hv with ⟨-, -, hf⟩ | ⟨hle, -, -⟩
      · exact hf
      · exact absurd hle (not_le.2 h1)
    · exact ⟨true, (onAt_visits τ h0 h6 4 true).2 (Or.inr ⟨h4, by norm_num, rfl⟩), rfl⟩

theorem onAtQ_onAt (s τ : ℝ) (h0 : 0 ≤ τ) (h6 : τ ≤ 6) : onAtQ s (onAt τ h0 h6) ↔ τ ≤ s ∧ s ≤ 6 := by
  constructor
  · rintro ⟨v, hv, hon⟩
    have hon' : v = true := hon
    subst hon'
    rcases (onAt_visits τ h0 h6 s true).1 hv with ⟨-, -, hf⟩ | ⟨h1, h2, -⟩
    · exact Bool.noConfusion hf
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨true, (onAt_visits τ h0 h6 s true).2 (Or.inr ⟨h1, h2, rfl⟩), rfl⟩

theorem onAt_four_admitted : onAt 4 (by norm_num) (by norm_num) ∈ Admits single twoLooks :=
  ⟨⟨4, by norm_num, by norm_num, rfl⟩, (sat_twoLooks_onAt_iff 4 _ _).2 ⟨by norm_num, le_refl _⟩⟩

/-- **With the persistence law, "on at `s`" is determined true exactly from the second look on.** -/
theorem looks_single_true_iff {s : ℝ} (hs : s ≤ 6) :
    Field.Determined (Admits single twoLooks) (onAtQ s) True ↔ 4 ≤ s := by
  constructor
  · rintro ⟨-, hall⟩
    exact ((onAtQ_onAt s 4 _ _).1 (of_eq_true (hall _ onAt_four_admitted))).1
  · intro h4
    refine ⟨⟨_, onAt_four_admitted⟩, ?_⟩
    rintro m ⟨⟨τ, h0, h6, rfl⟩, hsat⟩
    exact eq_true ((onAtQ_onAt s τ h0 h6).2 ⟨le_trans ((sat_twoLooks_onAt_iff τ h0 h6).1 hsat).2 h4, hs⟩)

/-- **... and determined false exactly up to the first look.** -/
theorem looks_single_false_iff {s : ℝ} (hs : s ≤ 6) :
    Field.Determined (Admits single twoLooks) (onAtQ s) False ↔ s ≤ 1 := by
  constructor
  · rintro ⟨-, hall⟩
    by_contra hns
    have h1 : 1 < s := not_le.1 hns
    have hτ0 : (0 : ℝ) ≤ min s 4 := le_min (by linarith) (by norm_num)
    have hτ6 : min s 4 ≤ 6 := le_trans (min_le_right _ _) (by norm_num)
    have hadm : onAt (min s 4) hτ0 hτ6 ∈ Admits single twoLooks :=
      ⟨⟨_, hτ0, hτ6, rfl⟩, (sat_twoLooks_onAt_iff _ _ _).2 ⟨lt_min h1 (by norm_num), min_le_right _ _⟩⟩
    exact of_eq_false (hall _ hadm) ((onAtQ_onAt s _ hτ0 hτ6).2 ⟨min_le_left _ _, hs⟩)
  · intro h1
    refine ⟨⟨_, onAt_four_admitted⟩, ?_⟩
    rintro m ⟨⟨τ, h0, h6, rfl⟩, hsat⟩
    refine eq_false fun hq => ?_
    have := ((onAtQ_onAt s τ h0 h6).1 hq).1
    have := ((sat_twoLooks_onAt_iff τ h0 h6).1 hsat).1
    linarith

/-- **Strictly between the looks it is open, law or no law.** -/
theorem looks_single_open {s : ℝ} (h1 : 1 < s) (h4 : s < 4) :
    Field.Underdetermined (Admits single twoLooks) (onAtQ s) := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs6 : s ≤ 6 := by linarith
  refine ⟨onAt s hs0 hs6, ⟨⟨s, hs0, hs6, rfl⟩, (sat_twoLooks_onAt_iff s _ _).2 ⟨h1, le_of_lt h4⟩⟩,
    _, onAt_four_admitted, fun e => ?_⟩
  have hyes : onAtQ s (onAt s hs0 hs6) := (onAtQ_onAt s s _ _).2 ⟨le_refl _, hs6⟩
  have := ((onAtQ_onAt s 4 _ _).1 (Eq.mp e hyes)).1
  linarith

/-- **Without the persistence law, the second look settles nothing later.**  Over ALL histories of the channel
the two looks leave "on at 5" open: on from `3` and never lost, or on from `3` and lost at `4.5`. -/
theorem looks_lawless_open_after : Field.Underdetermined (Admits (Set.univ : Set SCase) twoLooks) (onAtQ 5) := by
  have hp0 : (0 : ℝ) ≤ 3 := by norm_num
  have hpse : (3 : ℝ) ≤ 9 / 2 := by norm_num
  have hp6 : (9 / 2 : ℝ) ≤ 6 := by norm_num
  refine ⟨onAt 3 (by norm_num) (by norm_num), ⟨trivial, (sat_twoLooks_onAt_iff 3 _ _).2 ⟨by norm_num, by norm_num⟩⟩,
    pulse 3 (9 / 2) hp0 hpse hp6, ⟨trivial, sat_of_forall fun cl hcl => ?_⟩, fun e => ?_⟩
  · simp only [twoLooks, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · intro t ht v hv
      have ht' : t = 1 := ht
      subst ht'
      rcases (pulse_visits 3 (9 / 2) hp0 hpse hp6 1 v).1 hv with ⟨-, -, hf⟩ | ⟨h31, -, -⟩ | ⟨h91, -, -⟩
      · exact hf
      · norm_num at h31
      · norm_num at h91
    · exact ⟨true, (pulse_visits 3 (9 / 2) hp0 hpse hp6 4 true).2 (Or.inr (Or.inl ⟨by norm_num, by norm_num, rfl⟩)),
        rfl⟩
  · have hyes : onAtQ 5 (onAt 3 (by norm_num) (by norm_num)) := (onAtQ_onAt 5 3 _ _).2 ⟨by norm_num, by norm_num⟩
    obtain ⟨v, hv, hon⟩ := Eq.mp e hyes
    have hon' : v = true := hon
    subst hon'
    rcases (pulse_visits 3 (9 / 2) hp0 hpse hp6 5 true).1 hv with ⟨-, -, hf⟩ | ⟨-, h59, -⟩ | ⟨-, -, hf⟩
    · exact Bool.noConfusion hf
    · norm_num at h59
    · exact Bool.noConfusion hf

/-! ## Order without duration -/

/-- "An onset, and a loss, the onset first" — no valid times. -/
def onThenOff : Report ℕ SOp Bool :=
  [Clause.occ 0 {e | e.2 = SOp.on}, Clause.occ 1 {e | e.2 = SOp.off}, Clause.precedes 0 1]

/-- **An order clause fixes no duration.**  For every `d` in `[0, 6]` the report admits the history with onset
at `0` and loss at `d`. -/
theorem precedence_fixes_no_duration {d : ℝ} (h0 : 0 ≤ d) (h6 : d ≤ 6) :
    pulse 0 d (le_refl _) h0 h6 ∈ Admits (Set.univ : Set SCase) onThenOff := by
  refine ⟨trivial, fun n => n, fun cl hcl => ?_⟩
  simp only [onThenOff, List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl | rfl
  · exact ⟨(0, SOp.on), rfl, rfl⟩
  · exact ⟨(d, SOp.off), rfl, rfl⟩
  · exact ⟨by decide, by show 1 < 2; decide⟩

/-- The elapsed time between the first two occurrences of a history (zero if there are not exactly two). -/
def elapsed (h : SCase) : ℝ :=
  match h.ops with
  | [e₁, e₂] => e₂.1 - e₁.1
  | _ => 0

/-- So the elapsed time from onset to loss takes every value of `[0, 6]` on the order report. -/
theorem elapsed_field_of_order : Set.Icc (0 : ℝ) 6 ⊆ Field (Admits (Set.univ : Set SCase) onThenOff) elapsed := by
  rintro d ⟨h0, h6⟩
  refine ⟨pulse 0 d (le_refl _) h0 h6, precedence_fixes_no_duration h0 h6, ?_⟩
  show d - 0 = d
  ring

/-! ## Coverage and locality -/

noncomputable section

/-- Off over `[0, 2]`. -/
def offToTwo : Hist sw SEv 0 2 false false := hold false (by norm_num) (Hist.done 2 false trivial)

/-- From `2`: an onset at `3`. -/
def thenOn : Hist sw SEv 2 6 false true :=
  hold false (b := 3) (by norm_num) (Hist.evt SOp.on ⟨rfl, rfl⟩ (hold true (b := 6) (by norm_num)
    (Hist.done 6 true trivial)))

end

/-- **A completeness claim over all time is not local.**  "Nothing occurred, ever" is satisfied by the history up
to `2` and not by a continuation of it.  (`Cascade.Record.sat_local` asks that the coverage window be closed
before the cut.) -/
theorem covers_not_local :
    Sat ([Clause.covers Set.univ []] : Report ℕ SOp Bool) (⟨false, false, offToTwo⟩ : HistCase sw SEv 0 2) ∧
      ¬ Sat ([Clause.covers Set.univ []] : Report ℕ SOp Bool)
        (⟨false, true, offToTwo.append thenOn⟩ : HistCase sw SEv 0 6) := by
  constructor
  · refine ⟨fun _ => 0, fun cl hcl => ?_⟩
    rw [List.mem_singleton.1 hcl]
    intro i e hi
    have hops : (⟨false, false, offToTwo⟩ : HistCase sw SEv 0 2).ops = [] := rfl
    rw [hops] at hi
    exact absurd hi (by simp)
  · rintro ⟨w, hw⟩
    obtain ⟨n, hn, -⟩ := hw (Clause.covers Set.univ []) (by simp) 0 (3, SOp.on) rfl trivial
    exact absurd hn List.not_mem_nil

end Switch

/-! ## An aggregate as evidence, on the furnace -/

namespace Furnace

open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace
open Cascade.History.Furnace Cascade.Record.Furnace ASIMath.Duration

/-- The complete same-clock record together with one aggregate: "time firing over `[0, 15]` is `11`". -/
def withAggregate : Report ℕ Op Pres := completeReport (claims delayed) ++ [Clause.timeIn Firing 0 15 11]

/-- **An aggregate reading settles what the unordered record leaves open.**  The four entries at clock `4`
admit two histories; with the total firing time the final present is determined. -/
theorem aggregate_settles : Field (Admits family withAggregate) (fun h => h.stop) = {sR} := by
  ext y
  constructor
  · rintro ⟨h, ⟨hf, w, hw⟩, rfl⟩
    rw [withAggregate, forall_mem_append] at hw
    have hat : h ∈ atFour := by
      rw [← admits_complete_eq_atFour]; exact ⟨hf, w, hw.1⟩
    have hagg : h.hist.TimeIn Firing 0 15 11 := hw.2 (Clause.timeIn Firing 0 15 11) (by simp)
    have h11 : firingTime h = 11 := dur_eq hagg
    rcases ops_atFour hat with ⟨-, hstop⟩ | ⟨e, -⟩
    · exact hstop
    · exfalso
      rw [firingTime_eq_scan hf, e] at h11
      norm_num [Hist.logScan, burnerStep, fireThenRelease] at h11
  · intro hy
    have hy' : y = sR := hy
    subst hy'
    refine ⟨relThenFire, ⟨rfl, ?_⟩, rfl⟩
    refine (sat_append_of_disjoint (fun cl₁ _ cl₂ hcl₂ n _ => ?_) relThenFire).2
      ⟨(complete_iff delayed relThenFire).2 delayed_record_two_histories.2.2.1,
        ⟨fun _ => 0, fun cl hcl => ?_⟩⟩
    · rw [List.mem_singleton.1 hcl₂]
      exact List.not_mem_nil
    · rw [List.mem_singleton.1 hcl]
      exact relThenFire_firing

end Furnace

end Cascade.Record
