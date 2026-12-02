import ASIDyn.Dynamics14.Math.Sides

/-!
# ASIDyn.Dynamics14.Math.Instants — where several presents share one timestamp, and where they cannot

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics14 construction.  Generic.  Added in v2, after the separated review of v1 was dispatched; covered by the
delta check, not by that review.

## The question

An observer has to name a side only where a timestamp carries more than one present.  Where is that?

## Results

`Hist.StepAt h t`: some operation occurrence of `h` is stamped `t` (`Hist.stepAt_iff_ops`: some entry of the typed
log has time `t`).

* `Hist.visits_unique_of_no_step` (**away from operation stamps one present is visited**): if no occurrence is
  stamped `t`, any two presents the history visits at `t` are equal.  So every channel has at most one reading at
  such a time, and a COMPLETE log with no entry at `t` tells the observer no side has to be named there
  (`Hist.no_stepAt_of_complete`; `Hist.no_stepAt_of_log` for the exact log).  `Hist.reads_unique_of_no_op` is the
  same for the retained word at every key.
* `Hist.visits_side_of_step`, `Hist.visits_iff_side` (**at an operation stamp the visited presents are exactly the
  sides**): if some occurrence is stamped `t`, a present is visited at `t` exactly when it is the present before or
  the present after an occurrence stamped `t`.  A side MAY have to be named there: a step that does not change the
  present leaves one present at its stamp.
* `Hist.pre_of_first_step_at_start` (**a pairing premise**): if the FIRST occurrence is stamped at the start time,
  the present before it is the start present.  Both parts of the premise are needed: a later occurrence stamped at
  the start time can have another present before it, and a first occurrence stamped later may follow a segment on
  which the present changes.  The instances are in the probes of the separated review (`Q20`, `Q24`), not in
  declarations of this candidate; the second is inside the Dynamics13 basin witness.
* `Hist.stop_is_post` (**the mirror at the stop**): if an occurrence is stamped at the stop time, the stop present
  is the present after some occurrence with that stamp.
* `Hist.visits_start_unique`, `Hist.start_is_pre`: the two lemmas about the start time the above rest on.

Scope.  "One present" is at the full key.  At a coarser key two different presents can have one retained value, so
a retained reading can be single-valued at an operation stamp (`Interp/Basin.lean`, `witness_level_at_one`); the
converse direction, single-valued away from stamps, holds at every key.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Inquiry

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.Readings

universe u v w z

section Instants
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop}

namespace Hist

/-- **Some operation occurrence is stamped `t`.** -/
def StepAt {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) : Prop := ∃ s, s ∈ h.stepList ∧ s.time = t

/-- An occurrence is stamped `t` exactly when the typed log has an entry at `t`. -/
theorem stepAt_iff_ops {a c : T} {x y : V} (h : Hist D Ev a c x y) (t : T) : h.StepAt t ↔ ∃ o, (t, o) ∈ h.ops := by
  constructor
  · rintro ⟨s, hs, ht⟩
    refine ⟨s.op, ?_⟩
    rw [← stepList_stamp h]
    exact List.mem_map.2 ⟨s, hs, by show (s.time, s.op) = (t, s.op); rw [ht]⟩
  · rintro ⟨o, ho⟩
    rw [← stepList_stamp h] at ho
    obtain ⟨s, hs, e⟩ := List.mem_map.1 ho
    exact ⟨s, hs, congrArg Prod.fst e⟩

/-- **A complete log with no entry at `t` shows that no occurrence is stamped `t`.**  Completeness (every timed
operation of the history is an entry of `l`) is all that is used.  (Weakened from the exact log after the delta
check of the separated review, probe `Q20`.) -/
theorem no_stepAt_of_complete {a c : T} {x y : V} (h : Hist D Ev a c x y) {l : List (T × O)}
    (hc : ∀ e, e ∈ h.ops → e ∈ l) {t : T} (hno : ∀ e, e ∈ l → e.1 ≠ t) : ¬ h.StepAt t := fun hst => by
  obtain ⟨o, ho⟩ := (stepAt_iff_ops h t).1 hst
  exact hno (t, o) (hc _ ho) rfl

/-- The same from the exact log. -/
theorem no_stepAt_of_log {a c : T} {x y : V} (h : Hist D Ev a c x y) {l : List (T × O)} (hl : h.ops = l) {t : T}
    (hno : ∀ e, e ∈ l → e.1 ≠ t) : ¬ h.StepAt t :=
  no_stepAt_of_complete h (fun _ he => hl ▸ he) hno

/-- **With no occurrence stamped at its start time, a history visits only its start present at that time.** -/
theorem visits_start_unique : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), ¬ h.StepAt a →
    ∀ v, h.Visits a v → v = x
  | _, _, _, _, done _ _ _, _, _, hv => hv.2
  | a, _, _, _, seg (b := b) p hab _ hx rest, hn, v, hv => by
    rcases hv with ⟨-, -, e⟩ | hv
    · rw [e]
      exact hx
    · have e : b = a := tle_antisymm (visits_time rest hv).1 hab
      have hn' : ¬ rest.StepAt b := fun ⟨s, hs, ht⟩ => hn ⟨s, hs, ht.trans e⟩
      rw [← e] at hv
      exact (visits_start_unique rest hn' v hv).trans ((congrArg p e).trans hx)
  | _, _, _, _, evt _ _ _, hn, _, _ => absurd ⟨_, List.mem_cons_self, rfl⟩ hn

/-- **Away from operation stamps one present is visited.**  If no occurrence is stamped `t`, any two presents
visited at `t` are equal. -/
theorem visits_unique_of_no_step : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T}, ¬ h.StepAt t →
    ∀ {v v' : V}, h.Visits t v → h.Visits t v' → v = v'
  | _, _, _, _, done _ _ _, _, _, _, _, hv, hv' => hv.2.trans hv'.2.symm
  | _, _, _, _, seg (b := b) p _ _ _ rest, t, hn, v, v', hv, hv' => by
    have hn' : ¬ rest.StepAt t := hn
    rcases hv with ⟨-, h2, e⟩ | hv <;> rcases hv' with ⟨-, h2', e'⟩ | hv'
    · rw [e, e']
    · have htb : t = b := tle_antisymm h2 (visits_time rest hv').1
      rw [htb] at hv' hn'
      rw [e, visits_start_unique rest hn' v' hv', htb]
    · have htb : t = b := tle_antisymm h2' (visits_time rest hv).1
      rw [htb] at hv hn'
      rw [e', visits_start_unique rest hn' v hv, htb]
    · exact visits_unique_of_no_step rest hn' hv hv'
  | a, _, _, _, evt _ _ rest, t, hn, _, _, hv, hv' => by
    have hta : t ≠ a := fun e => hn ⟨_, List.mem_cons_self, e.symm⟩
    have hn' : ¬ rest.StepAt t := fun ⟨s, hs, ht⟩ => hn ⟨s, List.mem_cons_of_mem _ hs, ht⟩
    rcases hv with ⟨e, -⟩ | hv
    · exact absurd e hta
    · rcases hv' with ⟨e, -⟩ | hv'
      · exact absurd e hta
      · exact visits_unique_of_no_step rest hn' hv hv'

/-- **If an occurrence is stamped at the start time, the start present is the present before some occurrence
with that stamp.** -/
theorem start_is_pre : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.StepAt a →
    ∃ s, s ∈ h.stepList ∧ s.time = a ∧ s.pre = x
  | _, _, _, _, done _ _ _, ⟨_, hs, _⟩ => absurd hs List.not_mem_nil
  | a, _, _, _, seg (b := b) p hab _ hx rest, ⟨s, hs, ht⟩ => by
    have hs' : s ∈ rest.stepList := hs
    have hbs : b ≤ s.time := (stepList_time rest hs').1
    rw [ht] at hbs
    have e : b = a := tle_antisymm hbs hab
    obtain ⟨s', hs'', ht', hpre⟩ := start_is_pre rest ⟨s, hs', ht.trans e.symm⟩
    exact ⟨s', hs'', ht'.trans e, hpre.trans ((congrArg p e).trans hx)⟩
  | _, _, _, _, evt _ _ _, _ => ⟨_, List.mem_cons_self, rfl, rfl⟩

/-- **A pairing premise.**  If the FIRST occurrence is stamped at the start time, the present before it is the
start present. -/
theorem pre_of_first_step_at_start : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {st : Step T O V},
    h.stepList[0]? = some st → st.time = a → st.pre = x
  | _, _, _, _, done _ _ _, _, hst, _ => by cases hst
  | a, _, _, _, seg (b := b) p hab _ hx rest, st, hst, ht => by
    have hst' : rest.stepList[0]? = some st := hst
    have hbs : b ≤ st.time := (stepList_time rest (mem_of_getElem? rest hst')).1
    rw [ht] at hbs
    have e : b = a := tle_antisymm hbs hab
    exact (pre_of_first_step_at_start rest hst' (ht.trans e.symm)).trans ((congrArg p e).trans hx)
  | _, _, _, _, evt _ _ _, st, hst, _ => by
    have e : some _ = some st := hst
    rw [← Option.some.inj e]

/-- **At an operation stamp every visited present is a side.**  If some occurrence is stamped `t`, every present
visited at `t` is the present before, or the present after, an occurrence stamped `t`. -/
theorem visits_side_of_step : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T}, h.StepAt t →
    ∀ {v : V}, h.Visits t v → ∃ s, s ∈ h.stepList ∧ s.time = t ∧ (v = s.pre ∨ v = s.post)
  | _, _, _, _, done _ _ _, _, ⟨_, hs, _⟩, _, _ => absurd hs List.not_mem_nil
  | _, _, _, _, seg (b := b) p _ _ _ rest, t, hst, v, hv => by
    have hst' : rest.StepAt t := hst
    rcases hv with ⟨-, h2, e⟩ | hv
    · obtain ⟨s, hs, ht⟩ := hst'
      have hbt : b ≤ s.time := (stepList_time rest hs).1
      rw [ht] at hbt
      have htb : t = b := tle_antisymm h2 hbt
      obtain ⟨s', hs', ht', hpre⟩ := start_is_pre rest ⟨s, hs, ht.trans htb⟩
      refine ⟨s', hs', ht'.trans htb.symm, Or.inl ?_⟩
      rw [e, htb, hpre]
    · exact visits_side_of_step rest hst' hv
  | a, _, _, _, evt _ _ rest, t, hst, v, hv => by
    rcases hv with ⟨e, ev⟩ | hv
    · exact ⟨_, List.mem_cons_self, e.symm, Or.inl ev⟩
    · by_cases hr : rest.StepAt t
      · obtain ⟨s, hs, ht, hside⟩ := visits_side_of_step rest hr hv
        exact ⟨s, List.mem_cons_of_mem _ hs, ht, hside⟩
      · obtain ⟨s, hs, ht⟩ := hst
        rcases List.mem_cons.1 hs with e | hs'
        · have hta : t = a := ht.symm.trans (congrArg Step.time e)
          rw [hta] at hv hr
          exact ⟨_, List.mem_cons_self, hta.symm, Or.inr (visits_start_unique rest hr v hv)⟩
        · exact absurd ⟨s, hs', ht⟩ hr

/-- **At an operation stamp the visited presents are exactly the sides of the occurrences with that stamp.**
(Adopted from the delta check of the separated review, probe `Q20`.) -/
theorem visits_iff_side {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T} (hst : h.StepAt t) (v : V) :
    h.Visits t v ↔ ∃ s, s ∈ h.stepList ∧ s.time = t ∧ (v = s.pre ∨ v = s.post) := by
  constructor
  · exact fun hv => visits_side_of_step h hst hv
  · rintro ⟨s, hs, rfl, (e | e)⟩
    · exact e ▸ (stepList_visits h hs).1
    · exact e ▸ (stepList_visits h hs).2

/-- **The mirror at the stop time.**  If an occurrence is stamped at the stop time, the stop present is the present
after some occurrence with that stamp.  (Adopted from the delta check of the separated review, probe `Q20`.) -/
theorem stop_is_post : ∀ {a c : T} {x y : V} (h : Hist D Ev a c x y), h.StepAt c →
    ∃ s, s ∈ h.stepList ∧ s.time = c ∧ s.post = y
  | _, _, _, _, done _ _ _, ⟨_, hs, _⟩ => absurd hs List.not_mem_nil
  | _, _, _, _, seg _ _ _ _ rest, hst => stop_is_post rest hst
  | a, c, _, _, evt (z := z) (y := y) _ _ rest, hst => by
    by_cases hr : rest.StepAt c
    · obtain ⟨s, hs, ht, hp⟩ := stop_is_post rest hr
      exact ⟨s, List.mem_cons_of_mem _ hs, ht, hp⟩
    · obtain ⟨s, hs, ht⟩ := hst
      rcases List.mem_cons.1 hs with e | hs'
      · have hca : c = a := ht.symm.trans (congrArg Step.time e)
        have hr' : ¬ rest.StepAt a := hca ▸ hr
        have hv : rest.Visits a y := hca ▸ visits_stop rest
        have hy : y = z := visits_start_unique rest hr' y hv
        exact ⟨_, List.mem_cons_self, hca.symm, hy.symm⟩
      · exact absurd ⟨s, hs', ht⟩ hr

/-- **Away from the stamps of the typed log the retained word has at most one reading**, at every key. -/
theorem reads_unique_of_no_op (π : V → K) {a c : T} {x y : V} (h : Hist D Ev a c x y) {t : T}
    (hno : ∀ o, (t, o) ∉ opsOf (h.word π)) {k k' : K} (hk : Reads (h.word π) t k) (hk' : Reads (h.word π) t k') :
    k = k' := by
  have hn : ¬ h.StepAt t := fun hst => by
    obtain ⟨o, ho⟩ := (stepAt_iff_ops h t).1 hst
    rw [← opsOf_word π h] at ho
    exact hno o ho
  obtain ⟨v, hv, e⟩ := visits_of_reads_word π h hk
  obtain ⟨v', hv', e'⟩ := visits_of_reads_word π h hk'
  rw [← e, ← e', visits_unique_of_no_step h hn hv hv']

end Hist

end Instants

end ASIMath.Inquiry
