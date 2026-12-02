import ASIDyn.Dynamics07.Math.OneEvent

/-!
# ASIDyn.Dynamics07.Math.FeasibilityGap — feasibility determined, successor keys conflated

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics07 adverse model.  One labelled graph on four presents.

Presents `(mark, stage)`.  The one operation moves stage `false` to stage `true` and keeps the mark.  The key shows
nothing at stage `false` and shows the mark at stage `true`:

    (true, false)  --()-->  (true, true)        key: none --> some true
    (false, false) --()-->  (false, true)       key: none --> some false

Every present is formed.  Then

* `both_feasible`, `key_eq`: the two stage-`false` starts have the same key and both have the operation available;
* `feasible_determined`: the key determines feasibility of the operation on the full family of formed starts;
* `succ_conflated`, `succ_not_determined`: the key conflates the two starts on their successor keys
  (`{some true}` against `{some false}`), so it does not determine them;
* `not_opFitAt`: the operation does not replay at the key.  With `opFitAt_iff_succKeys_determines` (file
  `OneEvent`) this is the same fact as the previous one;
* `kEnds_not_attained`: without replay the answer built from `OpKRun` is only an upper bound: it contains a
  retained end that the actual start does not reach;
* `singleton_family_determined`: on a one-case family the successor keys are determined although the operation
  does not replay.  This is the degenerate witness (every question is determined on a one-case family); it shows
  the converse of the one-event boundary is a statement about a family reaching every formed present.
* `smaller_class`: on the FULL family, a one-word class whose word is attained from no start has its question
  determined while `ClassFit` is false.  `ClassFit` is sufficient, not necessary, for a given class.

Scope.  The model separates two questions.  It carries no physical reading.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.RecordBridge.FeasibilityGap

open ASIMath ASIMath.Dynamics ASIMath.Dynamics.RecordBridge

noncomputable section

/-- The one operation: from stage `false` to stage `true`, mark kept. -/
def gEv : Unit → Bool × Bool → Bool × Bool → Prop := fun _ x y => x.2 = false ∧ y = (x.1, true)

/-- Every present formed, constant segments, events the operation's steps. -/
def gDyn : Dyn ℝ (Bool × Bool) :=
  Dyn.ofFormation (fun _ => True) (ConstOn (fun x : Bool × Bool => x)) (gEv ())
    (fun a x _ => constOn_unit _ a x) (fun _ => ⟨trivial, trivial⟩)

/-- The key: nothing at stage `false`, the mark at stage `true`. -/
def gKey : Bool × Bool → Option Bool := fun x => if x.2 then some x.1 else none

/-- The two starts. -/
def xT : Bool × Bool := (true, false)

def xF : Bool × Bool := (false, false)

/-- Event inclusion. -/
theorem labels : ∀ (o : Unit) (x y : Bool × Bool), gEv o x y → gDyn.E x y := fun _ _ _ h => h

theorem key_eq : gKey xT = gKey xF := rfl

theorem xT_ne_xF : xT ≠ xF := by
  intro h
  have h1 : true = false := congrArg Prod.fst h
  cases h1

/-- Both starts have the operation available. -/
theorem both_feasible : opFeasible gEv () xT ∧ opFeasible gEv () xF :=
  ⟨⟨(true, true), rfl, rfl⟩, ⟨(false, true), rfl, rfl⟩⟩

theorem feas_iff (x : Bool × Bool) : opFeasible gEv () x ↔ x.2 = false :=
  ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨(x.1, true), h, rfl⟩⟩

theorem key_none_iff (x : Bool × Bool) : gKey x = none ↔ x.2 = false := by
  obtain ⟨m, s⟩ := x
  cases s
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · constructor
    · intro e
      have e' : (some m : Option Bool) = none := e
      cases e'
    · intro e
      have e' : true = false := e
      cases e'

/-- **Feasibility is determined** by the key on the full family of formed starts. -/
theorem feasible_determined :
    Cascade.Determination.Determines (formedStarts gDyn) gKey (opFeasible gEv ()) := by
  refine (determines_formed_iff gDyn gKey _).2 ?_
  intro x x' _ _ e
  apply propext
  rw [feas_iff, feas_iff, ← key_none_iff, ← key_none_iff, e]

theorem succ_xT_mem : some true ∈ succKeys gEv gKey () xT := ⟨(true, true), ⟨rfl, rfl⟩, rfl⟩

theorem succ_xF_not_mem : some true ∉ succKeys gEv gKey () xF := by
  rintro ⟨y, ⟨-, hy⟩, hk⟩
  subst hy
  have hk' : (some false : Option Bool) = some true := hk
  cases hk'

/-- **The key conflates the two starts on their successor keys.** -/
theorem succ_conflated :
    Cascade.Determination.Conflates (formedStarts gDyn) gKey (succKeys gEv gKey ()) := by
  refine ⟨⟨xT, trivial⟩, ⟨xF, trivial⟩, ?_, key_eq⟩
  intro h
  have h' : succKeys gEv gKey () xT = succKeys gEv gKey () xF := h
  have hm := succ_xT_mem
  rw [h'] at hm
  exact succ_xF_not_mem hm

/-- So the key does not determine the successor keys, by Cascade. -/
theorem succ_not_determined :
    ¬ Cascade.Determination.Determines (formedStarts gDyn) gKey (succKeys gEv gKey ()) :=
  Cascade.Determination.not_determines_of_conflates succ_conflated

/-- And the operation does not replay at the key. -/
theorem not_opFitAt : ¬ OpFitAt gDyn gEv gKey () :=
  fun h => succ_not_determined (succKeys_determines _ h (fun j => j.2))

/-- **Feasibility determined, successor keys not**: the two questions are different. -/
theorem feasibility_weaker :
    Cascade.Determination.Determines (formedStarts gDyn) gKey (opFeasible gEv ()) ∧
      ¬ Cascade.Determination.Determines (formedStarts gDyn) gKey (succKeys gEv gKey ()) :=
  ⟨feasible_determined, succ_not_determined⟩

/-- **Without replay the `OpKRun` answer is only an upper bound.**  The one-event word with readouts
`none → some true` is witnessed piecewise from the key of `xF` (by the step from `xT`), and no realization from
`xF` ends at `some true`. -/
theorem kEnds_not_attained :
    some true ∈ kEnds gDyn gEv gKey [OpPiece.evt (0 : ℝ) () none (some true)] (gKey xF) ∧
      some true ∉ ends gDyn gEv gKey [OpPiece.evt (0 : ℝ) () none (some true)] xF := by
  constructor
  · exact ⟨rfl, ⟨xT, (true, true), ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, ⟨(true, true), trivial, rfl⟩⟩
  · rintro ⟨y, ⟨z, hE, -, hl, -⟩, -⟩
    obtain ⟨-, hz⟩ := hE
    subst hz
    have hl' : (some false : Option Bool) = some true := hl
    cases hl'

/-- **On a one-case family the successor keys are determined**, though the operation does not replay.  A one-case
family determines every question, so this is the degenerate witness that the converse of the one-event boundary
needs a family reaching every formed present. -/
theorem singleton_family_determined :
    Cascade.Determination.Determines (fun _ : Unit => xT) gKey (succKeys gEv gKey ()) ∧
      ¬ OpFitAt gDyn gEv gKey () :=
  ⟨fun _ _ _ => rfl, not_opFitAt⟩

/-! ## A smaller class on the full family -/

/-- A one-word class: the operation with first readout `some true`, a key that no source of a step has. -/
def Wbad : List (OpPiece ℝ (Option Bool) Unit) → Prop := fun w => w = [OpPiece.evt 0 () (some true) none]

/-- Its word is attained from no start. -/
theorem attain_Wbad_empty (x : Bool × Bool) : attain gDyn gEv gKey 0 0 Wbad x = ∅ := by
  refine Set.ext fun m => ⟨?_, fun hm => ((Set.mem_empty_iff_false m).1 hm).elim⟩
  rintro ⟨hw, -, he⟩
  obtain ⟨w, l'⟩ := m
  have hw' : w = [OpPiece.evt 0 () (some true) none] := hw
  subst hw'
  obtain ⟨y, ⟨z, hE, hk, -⟩, -⟩ := he
  obtain ⟨hx2, -⟩ := hE
  have hn : gKey x = none := (key_none_iff x).2 hx2
  rw [hn] at hk
  cases hk

/-- **Full family, verdict positive, `ClassFit` false.**  (Adopted from the separated review of v1,
`REVIEW_DYN07_A` in the Dynamics07 return, probe `P04`.) -/
theorem smaller_class :
    Cascade.Determination.Determines (formedStarts gDyn) gKey (attain gDyn gEv gKey 0 0 Wbad) ∧
      ¬ ClassFit gDyn gEv gKey Wbad := by
  constructor
  · intro j j' _
    show attain gDyn gEv gKey 0 0 Wbad j.1 = attain gDyn gEv gKey 0 0 Wbad j'.1
    rw [attain_Wbad_empty, attain_Wbad_empty]
  · intro h
    exact not_opFitAt (h _ rfl 0 () (some true) none (List.mem_cons.2 (Or.inl rfl)))

end

end ASIMath.Dynamics.RecordBridge.FeasibilityGap
