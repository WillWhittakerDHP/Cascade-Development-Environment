import ASIDyn.Dynamics06.Math.Assemble
import ASIDyn.Dynamics10.Math.SchedWord

/-!
# ASIDyn.Dynamics10.Math.Assemble — independently cut component histories across a finite schedule

STATUS: Private candidate of the isolated ASI extension (Dynamics10; not accepted, not promoted; Cascade
unchanged).  Real time.  A connected pair `S : Conn V₁ V₂ K₁ K₂ O` of Dynamics01 (two dynamics, two keys,
a connector read on the keys, typed participation).  The connector is fixed and supplied; so is the
schedule.  Namespace `ASIMath.Dynamics.Schedule`.

## Setting

A first block, then finitely many stages.  Each block is a PAIR of event-free component words, cut
independently of each other and of every other block.  Each stage has a supplied time, an ordered
nonempty list of typed operations at that time, and the pair of component words of the block that
follows.

* `SFrame a w₁ w₂ sts` — the cut hypotheses: on every block both words have strictly increasing cuts and
  the same end; each block ends at the time of the next stage; every stage has an operation.  Outer
  blocks may be empty (`sframe_first_empty`, `cEnd_last_empty`): an event at either endpoint of the
  overall interval.  `Strict sts` adds that the stage times strictly increase; under `SFrame` this says
  exactly that every block between two stages is not the one-instant block (`sframe_strict_step`,
  `sframe_strict_iff`).  NO theorem here takes `Strict` as a hypothesis: `SFrame` gives weakly increasing
  stage times, so the assembly theorems also cover two stages at one time around an empty block.
* `SData S a w₁ w₂ sts X Y wts` — the component data at the named joint presents: on every block each
  component realizes its OWN word between its parts of the block's two named presents, and the
  pointwise connector premise `PCompat` holds on that block; at every stage the typed chain
  `EvPath S.SEv` runs from the actual end of the block before through the named `after` presents.
  `SParts` adds that the start is connected.
* The derived joint schedule `jointStages sts` puts Dynamics02's common cells `cPair (common v₁ v₂)` on
  every block.

## Results

* `sched_assemble`, `sched_recover`, `sched_assemble_iff` (**assembly and recovery at fixed
  witnesses**): the joint scheduled history on the derived common cells exists through the named presents
  exactly when the component data do.  The same presents, the same typed chain, both directions.
  Built from Dynamics04's `block_assemble` / `block_recover` on each block.
* `sched_word_iff` (**existential corollary**, stated separately): a labelled realization of the schedule
  word exists iff component data exist at SOME junction presents with the recorded readouts.
* `sched_word`, `sched_events`, `sched_ops`, `sched_chain`, `sched_run`: the labelled realization, its
  events (labels, order, stamps, readouts), the time chain and the `Run` over the overall span.
* `sched_cell_components`: every derived joint cell lies in a cell of each ORIGINAL component word of
  its own block and carries the pair of their profiles on the cell.
* `sdata_recut_iff`, `sched_component_recut_iff`, `sched_recut_iff_parts`, `sched_recut_keeps`:
  recutting any component presentation, or any derived joint block, keeps every named junction.
* `sdata_append_iff`, `sframe_split`, `sched_split`, `sched_split_assembled`, `sched_split_compose`: the
  assembly law under splitting at a named stage junction: assembling the whole is assembling the two
  parts and joining them through the named chain.  It is one equivalence at fixed witnesses; that it
  does not depend on the split point follows from the representation.
* `split_ops_joint`, `split_ops_parts`, `sframe_split_ops`: splitting BETWEEN successive operations at
  one instant, on the derived cells and on component data: one stage with `os ++ os'` is two stages at
  the same time around an empty block at the named intermediate.
* `event_free_iff`, `event_free_common`, `one_event_iff`, `two_event_iff`, `two_event_recut_keeps`: the
  event-free case of Dynamics02, the one-event case of Dynamics04 and the two-event fixed order of
  Dynamics06 are the schedules with no stage, one operation, two operations.  The equivalences
  (statements of `block_iff`, `assemble_iff`, `assemble2_iff`) and the full statement of `recut2_keeps`
  are derived from the finite theorems.  `inherited_iff_agree` and `two_event_recut_agree` are the
  cross-checks: the same statements proved from the inherited theorems themselves, without the finite
  ones.

Not claimed.  No exchange of operations, no event-time discovery, no nested connector.  The typed chain
is a premise at the actual presents: equal retained readouts do not in general supply it (one checked
instance: `ASIDyn.Dynamics10.Interp.ThermalUnshared`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.Schedule

open ASIMath ASIMath.TimedInput ASIMath.Dynamics ASIMath.Dynamics.TimeSubdivision
open ASIMath.Dynamics.EventAssembly ASIMath.Dynamics.TwoEvent

noncomputable section

/-! ## The component schedule, its frame and its data -/

section Data

variable {V₁ V₂ K₁ K₂ O : Type}

/-- **One stage of a component schedule**: the event time, the ordered typed operations at that time and
the two component words of the block that follows, each with its own cuts. -/
structure Stage (K₁ K₂ O : Type) where
  time : ℝ
  ops : List O
  v₁ : SegWord K₁
  v₂ : SegWord K₂

/-- The stage on Dynamics02's derived common cells. -/
def Stage.joint (st : Stage K₁ K₂ O) : GStage (K₁ × K₂) O :=
  ⟨st.time, st.ops, cPair (common st.v₁ st.v₂)⟩

/-- The derived joint schedule. -/
def jointStages : List (Stage K₁ K₂ O) → List (GStage (K₁ × K₂) O)
  | [] => []
  | st :: sts => st.joint :: jointStages sts

theorem jointStages_append : ∀ (sts₁ sts₂ : List (Stage K₁ K₂ O)),
    jointStages (sts₁ ++ sts₂) = jointStages sts₁ ++ jointStages sts₂
  | [], _ => rfl
  | st :: sts₁, sts₂ => congrArg (List.cons st.joint) (jointStages_append sts₁ sts₂)

theorem jointStages_length : ∀ (sts : List (Stage K₁ K₂ O)), (jointStages sts).length = sts.length
  | [] => rfl
  | _ :: sts => congrArg Nat.succ (jointStages_length sts)

/-- **The cut hypotheses of a schedule.**  On every block both component words have strictly increasing
cuts and a common end; each block ends at the time of the stage that follows; each stage has at least
one operation. -/
def SFrame : ℝ → SegWord K₁ → SegWord K₂ → List (Stage K₁ K₂ O) → Prop
  | a, w₁, w₂, [] => Asc a w₁ ∧ Asc a w₂ ∧ endT a w₁ = endT a w₂
  | a, w₁, w₂, st :: sts =>
      Asc a w₁ ∧ Asc a w₂ ∧ endT a w₁ = st.time ∧ endT a w₂ = st.time ∧ st.ops ≠ [] ∧
        SFrame st.time st.v₁ st.v₂ sts

/-- The end time of the schedule, read on the first component. -/
def cEnd : ℝ → SegWord K₁ → List (Stage K₁ K₂ O) → ℝ
  | a, w₁, [] => endT a w₁
  | _, _, st :: sts => cEnd st.time st.v₁ sts

/-- The stage times strictly increase. -/
def Strict : List (Stage K₁ K₂ O) → Prop
  | [] => True
  | [_] => True
  | st :: st' :: sts => st.time < st'.time ∧ Strict (st' :: sts)

variable {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {sts : List (Stage K₁ K₂ O)}

/-- The first block's own cut hypotheses. -/
theorem SFrame.block : ∀ {sts : List (Stage K₁ K₂ O)}, SFrame a w₁ w₂ sts →
    Asc a w₁ ∧ Asc a w₂ ∧ endT a w₁ = endT a w₂
  | [], F => F
  | _ :: _, F => ⟨F.1, F.2.1, F.2.2.1.trans F.2.2.2.1.symm⟩

/-- Every stage of a framed schedule has an operation. -/
theorem SFrame.ops_ne : ∀ {sts : List (Stage K₁ K₂ O)} {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂},
    SFrame a w₁ w₂ sts → ∀ st ∈ sts, st.ops ≠ []
  | [], _, _, _, _, _, hst => by simp at hst
  | st₀ :: sts, _, _, _, F, st, hst => by
      rcases List.mem_cons.1 hst with rfl | hst'
      · exact F.2.2.2.2.1
      · exact SFrame.ops_ne (sts := sts) F.2.2.2.2.2 st hst'

theorem jointStages_ops_ne (h : ∀ st ∈ sts, st.ops ≠ []) :
    ∀ g ∈ jointStages sts, g.ops ≠ [] := by
  induction sts with
  | nil => intro g hg; simp [jointStages] at hg
  | cons st sts ih =>
    intro g hg
    have hg' : g ∈ st.joint :: jointStages sts := hg
    rcases List.mem_cons.1 hg' with rfl | hg''
    · exact h st (List.mem_cons.2 (Or.inl rfl))
    · exact ih (fun s hs => h s (List.mem_cons.2 (Or.inr hs))) g hg''

/-- The derived joint schedule satisfies the generic time hypotheses. -/
theorem SFrame.tframe : ∀ {sts : List (Stage K₁ K₂ O)} {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂},
    SFrame a w₁ w₂ sts → TFrame a (cPair (common w₁ w₂)) (jointStages sts)
  | [], _, _, _, _ => trivial
  | st :: sts, a, w₁, w₂, F => by
      obtain ⟨h₁, h₂, e₁, e₂, -, F'⟩ := F
      exact ⟨((common_endT h₁ h₂ (e₁.trans e₂.symm)).2.2).trans e₁, SFrame.tframe (sts := sts) F'⟩

/-- Every derived joint block has strictly increasing cuts. -/
theorem SFrame.ascAll : ∀ {sts : List (Stage K₁ K₂ O)} {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂},
    SFrame a w₁ w₂ sts → AscAll a (cPair (common w₁ w₂)) (jointStages sts)
  | [], _, _, _, F => (common_asc F.1 F.2.1).2.2
  | _ :: sts, _, _, _, F => ⟨(common_asc F.1 F.2.1).2.2, SFrame.ascAll (sts := sts) F.2.2.2.2.2⟩

/-- The derived joint schedule ends where the component schedule ends. -/
theorem SFrame.schedEnd : ∀ {sts : List (Stage K₁ K₂ O)} {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂},
    SFrame a w₁ w₂ sts → schedEnd a (cPair (common w₁ w₂)) (jointStages sts) = cEnd a w₁ sts
  | [], _, _, _, F => (common_endT F.1 F.2.1 F.2.2).2.2
  | _ :: sts, _, _, _, F => SFrame.schedEnd (sts := sts) F.2.2.2.2.2

/-- **Every scheduled time lies in the overall closed interval** `[a, cEnd a w₁ sts]`. -/
theorem sframe_time_mem (F : SFrame a w₁ w₂ sts) :
    a ≤ cEnd a w₁ sts ∧ ∀ st ∈ sts, a ≤ st.time ∧ st.time ≤ cEnd a w₁ sts := by
  have hA := F.ascAll
  have hT := F.tframe
  have hE := F.schedEnd
  refine ⟨?_, fun st hst => ?_⟩
  · rw [← hE]
    exact schedule_le_end hA hT
  · have hmem : st.joint ∈ jointStages sts := by
      clear hA hT hE F
      induction sts with
      | nil => simp at hst
      | cons s sts ih =>
        rcases List.mem_cons.1 hst with rfl | h
        · exact List.mem_cons.2 (Or.inl rfl)
        · exact List.mem_cons.2 (Or.inr (ih h))
    have h := sched_time_mem hA hT st.joint hmem
    rw [hE] at h
    exact h

/-- **An event at the start of the overall interval**: with an empty first block the first stage is at
`a`. -/
theorem sframe_first_empty {st : Stage K₁ K₂ O} {w₂ : SegWord K₂}
    (F : SFrame a ([] : SegWord K₁) w₂ (st :: sts)) : st.time = a :=
  F.2.2.1.symm

/-- **An event at the end of the overall interval**: when the last stage has an empty block, the overall
end is that stage's time.  (General form adapted from the separated review, probe P08.) -/
theorem cEnd_last_empty (t : ℝ) (os : List O) : ∀ (sts : List (Stage K₁ K₂ O)) (a : ℝ)
    (w₁ : SegWord K₁), cEnd a w₁ (sts ++ [⟨t, os, [], []⟩]) = t
  | [], _, _ => rfl
  | st :: sts, _, _ => cEnd_last_empty t os sts st.time st.v₁

/-- Under the frame, consecutive stage times strictly increase exactly when the block between them is
not the one-instant block. -/
theorem sframe_strict_step {st st' : Stage K₁ K₂ O}
    (F : SFrame a w₁ w₂ (st :: st' :: sts)) : st.time < st'.time ↔ st.v₁ ≠ [] := by
  obtain ⟨-, -, -, -, -, F'⟩ := F
  have hA : Asc st.time st.v₁ := F'.1
  have he : endT st.time st.v₁ = st'.time := F'.2.2.1
  constructor
  · intro h hnil
    rw [hnil] at he
    have he' : st.time = st'.time := he
    exact absurd he' (ne_of_lt h)
  · intro hne
    have h := asc_lt_endT hA hne
    rw [he] at h
    exact h

/-- **Under the frame, strictly increasing stage times say exactly that every block between two stages
is not the one-instant block.**  (Adapted from the separated review, probe P05.) -/
theorem sframe_strict_iff : ∀ {sts : List (Stage K₁ K₂ O)} {a : ℝ} {w₁ : SegWord K₁}
    {w₂ : SegWord K₂}, SFrame a w₁ w₂ sts →
      (Strict sts ↔ ∀ (pre : List (Stage K₁ K₂ O)) (st st' : Stage K₁ K₂ O)
        (post : List (Stage K₁ K₂ O)), sts = pre ++ st :: st' :: post → st.v₁ ≠ [])
  | [], _, _, _, _ => ⟨fun _ pre st st' post h => by simp at h, fun _ => trivial⟩
  | [s], _, _, _, _ => ⟨fun _ pre st st' post h => by
        cases pre with
        | nil => simp at h
        | cons p pre => cases pre <;> simp at h, fun _ => trivial⟩
  | s :: s' :: sts, a, w₁, w₂, F => by
      have F' : SFrame s.time s.v₁ s.v₂ (s' :: sts) := F.2.2.2.2.2
      have ih := sframe_strict_iff (sts := s' :: sts) F'
      have step := sframe_strict_step F
      constructor
      · rintro ⟨h1, h2⟩ pre st st' post e
        cases pre with
        | nil =>
          obtain ⟨rfl, e'⟩ := List.cons.inj e
          exact step.1 h1
        | cons p pre =>
          obtain ⟨-, e'⟩ := List.cons.inj e
          exact ih.1 h2 pre st st' post e'
      · intro h
        exact ⟨step.2 (h [] s s' sts rfl), ih.2 (fun pre st st' post e =>
          h (s :: pre) st st' post (by rw [e]; rfl))⟩

/-! ### The component data at named presents -/

/-- **One block of component data**: each component realizes its own word between its parts of the two
presents, and the pointwise connector premise holds on the block. -/
def BlockData (S : Conn V₁ V₂ K₁ K₂ O) (a : ℝ) (w₁ : SegWord K₁) (w₂ : SegWord K₂)
    (X Y : V₁ × V₂) : Prop :=
  Realizes S.D₁ S.π₁ (pieces a w₁) X.1 Y.1 ∧ Realizes S.D₂ S.π₂ (pieces a w₂) X.2 Y.2 ∧
    PCompat S.C a w₁ w₂

/-- **The component data of a schedule at named joint presents.**  Each block's component data between
the block's own two presents; at each stage the typed chain from the actual end of the block before
through the named `after` presents.  Nothing else relates one block to the next. -/
def SData (S : Conn V₁ V₂ K₁ K₂ O) :
    ℝ → SegWord K₁ → SegWord K₂ → List (Stage K₁ K₂ O) → V₁ × V₂ → V₁ × V₂ →
      List (StageWit (V₁ × V₂)) → Prop
  | a, w₁, w₂, [], X, Y, [] => BlockData S a w₁ w₂ X Y
  | a, w₁, w₂, st :: sts, X, Y, wt :: wts =>
      BlockData S a w₁ w₂ X Y ∧ EvPath S.SEv Y st.ops wt.after ∧
        SData S st.time st.v₁ st.v₂ sts (lastP Y wt.after) wt.stop wts
  | _, _, _, [], _, _, _ :: _ => False
  | _, _, _, _ :: _, _, _, [] => False

/-- The component data with a connected start. -/
def SParts (S : Conn V₁ V₂ K₁ K₂ O) (a : ℝ) (w₁ : SegWord K₁) (w₂ : SegWord K₂)
    (sts : List (Stage K₁ K₂ O)) (X Y : V₁ × V₂) (wts : List (StageWit (V₁ × V₂))) : Prop :=
  S.C (S.π₁ X.1) (S.π₂ X.2) ∧ SData S a w₁ w₂ sts X Y wts

variable {S : Conn V₁ V₂ K₁ K₂ O}

/-- The present after a nonempty typed chain is a connected joint present. -/
theorem path_end_connected {Y : V₁ × V₂} {os : List O} {ns : List (V₁ × V₂)}
    (h : EvPath S.SEv Y os ns) (hne : os ≠ []) :
    S.C (S.π₁ (lastP Y ns).1) (S.π₂ (lastP Y ns).2) := by
  obtain ⟨o, m, hE⟩ := evPath_last_step h hne
  exact hE.post.2.2

theorem sdata_length : ∀ {sts : List (Stage K₁ K₂ O)} {wts : List (StageWit (V₁ × V₂))} {a : ℝ}
    {w₁ : SegWord K₁} {w₂ : SegWord K₂} {X Y : V₁ × V₂}, SData S a w₁ w₂ sts X Y wts →
      wts.length = sts.length
  | [], [], _, _, _, _, _, _ => rfl
  | _ :: sts, _ :: wts, _, _, _, _, _, h =>
      congrArg Nat.succ (sdata_length (sts := sts) (wts := wts) h.2.2)
  | [], _ :: _, _, _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, _, _, h => False.elim h

end Data

/-! ## Assembly and recovery at fixed witnesses -/

section Assemble

variable {V₁ V₂ K₁ K₂ O : Type} (S : Conn V₁ V₂ K₁ K₂ O)

/-- **Assembly across a finite schedule.**  The component presentations of every block between the named
presents, the connector premise on each block, a connected start and the typed chain of every stage at
the ACTUAL junction presents give ONE joint scheduled history on the derived common cells, through the
same presents.  Each block is assembled by Dynamics04's `block_assemble`; the start of each later block is
connected because it is the target of the last typed step before it. -/
theorem sched_assemble : ∀ {sts : List (Stage K₁ K₂ O)} {wts : List (StageWit (V₁ × V₂))} {a : ℝ}
    {w₁ : SegWord K₁} {w₂ : SegWord K₂} {X Y : V₁ × V₂}, SFrame a w₁ w₂ sts →
      S.C (S.π₁ X.1) (S.π₂ X.2) → SData S a w₁ w₂ sts X Y wts →
        SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) (jointStages sts) X Y wts
  | [], [], _, _, _, _, _, F, hx, P => block_assemble S F.1 F.2.1 F.2.2 P.1 P.2.1 P.2.2 hx
  | st :: sts, wt :: wts, a, w₁, w₂, X, Y, F, hx, P => by
      obtain ⟨hA₁, hA₂, he₁, he₂, hne, F'⟩ := F
      obtain ⟨B, hp, P'⟩ := P
      have hz := path_end_connected hp hne
      exact ⟨block_assemble S hA₁ hA₂ (he₁.trans he₂.symm) B.1 B.2.1 B.2.2 hx, hp,
        sched_assemble (sts := sts) (wts := wts) F' hz P'⟩
  | [], _ :: _, _, _, _, _, _, _, _, P => False.elim P
  | _ :: _, [], _, _, _, _, _, _, _, P => False.elim P

/-- **The inverse projection.**  The joint scheduled history on the derived cells gives back the
ORIGINAL component presentation of every block between the components of the same named presents, the
connector premise on each block, the connected start, and the same typed chain at every stage
(Dynamics04's `block_recover` on each block). -/
theorem sched_recover : ∀ {sts : List (Stage K₁ K₂ O)} {wts : List (StageWit (V₁ × V₂))} {a : ℝ}
    {w₁ : SegWord K₁} {w₂ : SegWord K₂} {X Y : V₁ × V₂}, SFrame a w₁ w₂ sts →
      SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) (jointStages sts) X Y wts →
        SParts S a w₁ w₂ sts X Y wts
  | [], [], _, _, _, _, _, F, h => by
      obtain ⟨r₁, r₂, hP, hx⟩ := block_recover S F.1 F.2.1 F.2.2 h
      exact ⟨hx, r₁, r₂, hP⟩
  | st :: sts, wt :: wts, a, w₁, w₂, X, Y, F, h => by
      obtain ⟨hA₁, hA₂, he₁, he₂, -, F'⟩ := F
      have h' : Realizes S.dyn S.key (pieces a (cPair (common w₁ w₂))) X Y ∧
          EvPath S.SEv Y st.ops wt.after ∧
          SchedJoin S.dyn S.SEv S.key st.time (cPair (common st.v₁ st.v₂)) (jointStages sts)
            (lastP Y wt.after) wt.stop wts := h
      obtain ⟨hb, hp, hrest⟩ := h'
      obtain ⟨r₁, r₂, hP, hx⟩ := block_recover S hA₁ hA₂ (he₁.trans he₂.symm) hb
      obtain ⟨-, P'⟩ := sched_recover (sts := sts) (wts := wts) F' hrest
      exact ⟨hx, ⟨r₁, r₂, hP⟩, hp, P'⟩
  | [], _ :: _, _, _, _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, _, _, _, h => False.elim h

variable {S}
variable {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {sts : List (Stage K₁ K₂ O)}
variable {X Y : V₁ × V₂} {wts : List (StageWit (V₁ × V₂))}

/-- **Assembly and recovery are inverse at fixed witnesses.**  Through the SAME named presents — the two
ends of every block and the present after every operation — the joint scheduled history on the derived
common cells exists exactly when the component data with a connected start do. -/
theorem sched_assemble_iff (F : SFrame a w₁ w₂ sts) :
    SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) (jointStages sts) X Y wts ↔
      SParts S a w₁ w₂ sts X Y wts :=
  ⟨sched_recover S F, fun h => sched_assemble S F h.1 h.2⟩

/-- **The labelled history**: the schedule word on the derived cells, whose recorded readouts are the
retained values of the actual junction presents. -/
theorem sched_word (F : SFrame a w₁ w₂ sts) (P : SParts S a w₁ w₂ sts X Y wts) :
    OpRealizes S.dyn S.SEv S.key
      (schedWord a (cPair (common w₁ w₂)) (jointStages sts) (keysOf S.key Y wts)) X
      (finalP Y wts) :=
  (sched_assemble S F P.1 P.2).realizes

/-- **Existential corollary.**  A labelled realization of the schedule word on the derived cells exists
between `X` and `U` exactly when the component data exist at SOME junction presents with the recorded
readouts.  The junction presents are existential here; `sched_assemble_iff` is the statement at fixed
witnesses. -/
theorem sched_word_iff (F : SFrame a w₁ w₂ sts) {kls : List ((K₁ × K₂) × List (K₁ × K₂))}
    (hk : KShape (jointStages sts) kls) {U : V₁ × V₂} :
    OpRealizes S.dyn S.SEv S.key (schedWord a (cPair (common w₁ w₂)) (jointStages sts) kls) X U ↔
      ∃ (Y : V₁ × V₂) (wts : List (StageWit (V₁ × V₂))), SParts S a w₁ w₂ sts X Y wts ∧
        keysOf S.key Y wts = kls ∧ finalP Y wts = U := by
  rw [realizes_schedWord_iff S.labels hk]
  constructor
  · rintro ⟨Y, wts, h, hkl, hU⟩
    exact ⟨Y, wts, (sched_assemble_iff F).1 h, hkl, hU⟩
  · rintro ⟨Y, wts, h, hkl, hU⟩
    exact ⟨Y, wts, (sched_assemble_iff F).2 h, hkl, hU⟩

/-- The events of the schedule word on the derived cells are the event records of the schedule: for
readout lists that fit the schedule (`KShape`, e.g. `sched_shape`), the scheduled operations in order,
stamped with their stage times, with the supplied readouts.  On lists that do not fit both sides
truncate alike.  (Syntax of the word; the time statement is `sched_chain`.) -/
theorem sched_events (kls : List ((K₁ × K₂) × List (K₁ × K₂))) :
    evtsOf (schedWord a (cPair (common w₁ w₂)) (jointStages sts) kls) =
      schedEvts (jointStages sts) kls :=
  evtsOf_schedWord _ _ _ _

/-- The readouts of an assembled history fit its schedule. -/
theorem sched_shape (F : SFrame a w₁ w₂ sts)
    (h : SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) (jointStages sts) X Y wts) :
    KShape (jointStages sts) (keysOf S.key Y wts) :=
  keysOf_shape h (jointStages_ops_ne F.ops_ne)

/-- The typed operations of the assembled history in the scheduled order, each STAMPED with its stage's
time.  (Syntax of the word: the frame is used only for the shape of the readouts; the time statement is
`sched_chain`.) -/
theorem sched_ops (F : SFrame a w₁ w₂ sts) (P : SParts S a w₁ w₂ sts X Y wts) :
    opsOf (schedWord a (cPair (common w₁ w₂)) (jointStages sts) (keysOf S.key Y wts)) =
      schedOps (jointStages sts) :=
  opsOf_schedWord _ _ (sched_shape F (sched_assemble S F P.1 P.2))

/-- **The time chain.**  The erased pieces of the schedule word on the derived cells are chained in
time from `a` to the end of the component schedule; the event pieces of each stage stand at its time.
(One readout entry per stage is assumed; for the readouts of an assembled history, which fit the
schedule, every scheduled event piece is in the chain.) -/
theorem sched_chain (F : SFrame a w₁ w₂ sts) {kls : List ((K₁ × K₂) × List (K₁ × K₂))}
    (hl : kls.length = sts.length) :
    KChain a ((schedWord a (cPair (common w₁ w₂)) (jointStages sts) kls).map OpPiece.forget)
      (cEnd a w₁ sts) := by
  have h := schedWord_chain (kls := kls) F.tframe (hl.trans (jointStages_length sts).symm)
  rw [F.schedEnd] at h
  exact h

/-- **The timed joint run** over the overall span, between the overall endpoint presents. -/
theorem sched_run (F : SFrame a w₁ w₂ sts) (P : SParts S a w₁ w₂ sts X Y wts) :
    Run S.dyn a (cEnd a w₁ sts) X (finalP Y wts) := by
  have r := (sched_assemble S F P.1 P.2).run S.labels F.tframe
  rw [F.schedEnd] at r
  exact r

/-- `CBlock a w₁ w₂ sts lo u₁ u₂`: `u₁`, `u₂` are the two component words of a block of the schedule
that is read from `lo`. -/
def CBlock : ℝ → SegWord K₁ → SegWord K₂ → List (Stage K₁ K₂ O) → ℝ → SegWord K₁ → SegWord K₂ → Prop
  | a, w₁, w₂, [], lo, u₁, u₂ => lo = a ∧ u₁ = w₁ ∧ u₂ = w₂
  | a, w₁, w₂, st :: sts, lo, u₁, u₂ =>
      (lo = a ∧ u₁ = w₁ ∧ u₂ = w₂) ∨ CBlock st.time st.v₁ st.v₂ sts lo u₁ u₂

/-- **On-cell profiles of the assembled history.**  Every cell of the derived joint schedule lies in a
cell of each of the two ORIGINAL component words of its own block, and on the cell its profile is the
pair of those two cells' profiles (Dynamics02 `common_cell_within`, block by block). -/
theorem sched_cell_components : ∀ {sts : List (Stage K₁ K₂ O)} {a : ℝ} {w₁ : SegWord K₁}
    {w₂ : SegWord K₂} {lo hi s e : ℝ} {r : ℝ → K₁ × K₂}, SFrame a w₁ w₂ sts →
      SCell a (cPair (common w₁ w₂)) (jointStages sts) lo hi s e r →
        ∃ (u₁ : SegWord K₁) (u₂ : SegWord K₂), CBlock a w₁ w₂ sts lo u₁ u₂ ∧
          ∃ (s₁ e₁ : ℝ) (q₁ : ℝ → K₁) (s₂ e₂ : ℝ) (q₂ : ℝ → K₂), Cell lo u₁ s₁ e₁ q₁ ∧
            Cell lo u₂ s₂ e₂ q₂ ∧ s₁ ≤ s ∧ e ≤ e₁ ∧ s₂ ≤ s ∧ e ≤ e₂ ∧
            ∀ t, s ≤ t → t ≤ e → r t = (q₁ t, q₂ t)
  | [], _, w₁, w₂, _, _, _, _, _, F, hc => by
      obtain ⟨rfl, -, hc'⟩ := hc
      exact ⟨w₁, w₂, ⟨rfl, rfl, rfl⟩, common_cell_within F.1 F.2.1 F.2.2 hc'⟩
  | st :: sts, a, w₁, w₂, lo, hi, s, e, r, F, hc => by
      obtain ⟨hA₁, hA₂, he₁, he₂, -, F'⟩ := F
      have hc' : (lo = a ∧ hi = endT a (cPair (common w₁ w₂)) ∧
            Cell a (cPair (common w₁ w₂)) s e r) ∨
          SCell st.time (cPair (common st.v₁ st.v₂)) (jointStages sts) lo hi s e r := hc
      rcases hc' with ⟨rfl, -, hc''⟩ | hc''
      · exact ⟨w₁, w₂, Or.inl ⟨rfl, rfl, rfl⟩,
          common_cell_within hA₁ hA₂ (he₁.trans he₂.symm) hc''⟩
      · obtain ⟨u₁, u₂, hb, h⟩ := sched_cell_components (sts := sts) F' hc''
        exact ⟨u₁, u₂, Or.inr hb, h⟩

end Assemble

/-! ## Recutting -/

section Recut

variable {V₁ V₂ K₁ K₂ O : Type} {S : Conn V₁ V₂ K₁ K₂ O}

/-- Stage-by-stage subdivision of the component words: the same times and operations. -/
def CRefines : List (Stage K₁ K₂ O) → List (Stage K₁ K₂ O) → Prop
  | [], [] => True
  | st' :: sts', st :: sts =>
      st'.time = st.time ∧ st'.ops = st.ops ∧ Refines st.time st'.v₁ st.v₁ ∧
        Refines st.time st'.v₂ st.v₂ ∧ CRefines sts' sts
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- One block of component data is kept by subdividing either component word, in both directions. -/
theorem blockData_recut_iff {a : ℝ} {w₁' w₁ : SegWord K₁} {w₂' w₂ : SegWord K₂} {X Y : V₁ × V₂}
    (r₁ : Refines a w₁' w₁) (r₂ : Refines a w₂' w₂) :
    BlockData S a w₁' w₂' X Y ↔ BlockData S a w₁ w₂ X Y :=
  ⟨fun h => ⟨(realizes_refines_iff r₁).1 h.1, (realizes_refines_iff r₂).1 h.2.1,
      pcompat_coarsen r₁ r₂ h.2.2⟩,
    fun h => ⟨(realizes_refines_iff r₁).2 h.1, (realizes_refines_iff r₂).2 h.2.1,
      pcompat_refines h.2.2 r₁ r₂⟩⟩

/-- **Recutting component presentations keeps every named junction.**  Subdivide any component word of
any block: the component data hold at the SAME named presents, with the same typed chains. -/
theorem sdata_recut_iff : ∀ {sts' sts : List (Stage K₁ K₂ O)} {wts : List (StageWit (V₁ × V₂))}
    {a : ℝ} {w₁' w₁ : SegWord K₁} {w₂' w₂ : SegWord K₂} {X Y : V₁ × V₂}, Refines a w₁' w₁ →
      Refines a w₂' w₂ → CRefines sts' sts →
        (SData S a w₁' w₂' sts' X Y wts ↔ SData S a w₁ w₂ sts X Y wts)
  | [], [], [], _, _, _, _, _, _, _, r₁, r₂, _ => blockData_recut_iff r₁ r₂
  | [], [], _ :: _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | st' :: sts', st :: sts, wt :: wts, a, w₁', w₁, w₂', w₂, X, Y, r₁, r₂, hs => by
      obtain ⟨t', os', u₁', u₂'⟩ := st'
      obtain ⟨t, os, u₁, u₂⟩ := st
      obtain ⟨ht, ho, s₁, s₂, hs'⟩ := hs
      have ht' : t' = t := ht
      have ho' : os' = os := ho
      subst ht' ho'
      have ih := sdata_recut_iff (wts := wts) (X := lastP Y wt.after) (Y := wt.stop) s₁ s₂ hs'
      exact ⟨fun h => ⟨(blockData_recut_iff r₁ r₂).1 h.1, h.2.1, ih.1 h.2.2⟩,
        fun h => ⟨(blockData_recut_iff r₁ r₂).2 h.1, h.2.1, ih.2 h.2.2⟩⟩
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, hs => False.elim hs
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, hs => False.elim hs

variable {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {sts : List (Stage K₁ K₂ O)}
variable {X Y : V₁ × V₂} {wts : List (StageWit (V₁ × V₂))}

/-- **Recutting a component presentation and deriving the common cells again.**  The joint scheduled
history on the newly derived cells and the one on the originally derived cells exist through the SAME
named presents with the same typed chains.  No relation between the two derived joint schedules is used
or claimed. -/
theorem sched_component_recut_iff {w₁' : SegWord K₁} {w₂' : SegWord K₂} {sts' : List (Stage K₁ K₂ O)}
    (F : SFrame a w₁ w₂ sts) (F' : SFrame a w₁' w₂' sts') (r₁ : Refines a w₁' w₁)
    (r₂ : Refines a w₂' w₂) (hs : CRefines sts' sts) :
    SchedJoin S.dyn S.SEv S.key a (cPair (common w₁' w₂')) (jointStages sts') X Y wts ↔
      SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) (jointStages sts) X Y wts := by
  rw [sched_assemble_iff F', sched_assemble_iff F]
  exact ⟨fun h => ⟨h.1, (sdata_recut_iff r₁ r₂ hs).1 h.2⟩,
    fun h => ⟨h.1, (sdata_recut_iff r₁ r₂ hs).2 h.2⟩⟩

/-- **A further cut of any derived joint block keeps the named presents and the originals.**  For a
blockwise subdivision of the derived joint schedule, the recut joint history through the named presents
exists exactly when the original component data do, at the SAME presents. -/
theorem sched_recut_iff_parts (F : SFrame a w₁ w₂ sts) {J' : SegWord (K₁ × K₂)}
    {gs' : List (GStage (K₁ × K₂) O)} (hr : Refines a J' (cPair (common w₁ w₂)))
    (hs : SRefines gs' (jointStages sts)) :
    SchedJoin S.dyn S.SEv S.key a J' gs' X Y wts ↔ SParts S a w₁ w₂ sts X Y wts :=
  (schedJoin_recut hr hs).trans (sched_assemble_iff F)

/-- **What a recut of the assembled history keeps**: every named junction; the scheduled events in
order with the readouts of the actual junction presents; the time chain to the same end; on-cell
agreement of every recut cell with a derived cell of the same block; and no recut cell straddling a
scheduled time. -/
theorem sched_recut_keeps (F : SFrame a w₁ w₂ sts) {J' : SegWord (K₁ × K₂)}
    {gs' : List (GStage (K₁ × K₂) O)} (hr : Refines a J' (cPair (common w₁ w₂)))
    (hs : SRefines gs' (jointStages sts))
    (h : SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) (jointStages sts) X Y wts) :
    SchedJoin S.dyn S.SEv S.key a J' gs' X Y wts ∧
      evtsOf (schedWord a J' gs' (keysOf S.key Y wts)) =
        schedEvts (jointStages sts) (keysOf S.key Y wts) ∧
      KChain a ((schedWord a J' gs' (keysOf S.key Y wts)).map OpPiece.forget) (cEnd a w₁ sts) ∧
      (∀ {lo hi s e : ℝ} {r : ℝ → K₁ × K₂}, SCell a J' gs' lo hi s e r →
        ∃ s₀ e₀ q₀, SCell a (cPair (common w₁ w₂)) (jointStages sts) lo hi s₀ e₀ q₀ ∧ s₀ ≤ s ∧
          e ≤ e₀ ∧ Agree s e r q₀) ∧
      (∀ {lo hi s e : ℝ} {r : ℝ → K₁ × K₂}, SCell a J' gs' lo hi s e r →
        ∀ g ∈ jointStages sts, e ≤ g.time ∨ g.time ≤ s) := by
  have hJ := (schedJoin_recut hr hs).2 h
  have hT : TFrame a J' gs' := (tframe_recut hr hs).2 F.tframe
  have hlen : (keysOf S.key Y wts).length = gs'.length :=
    (keysOf_length S.key wts Y).trans (schedJoin_length hJ)
  have hch := schedWord_chain (kls := keysOf S.key Y wts) hT hlen
  rw [schedEnd_recut hr hs, F.schedEnd] at hch
  refine ⟨hJ, ?_, hch, fun hc => srefines_scell_within hr hs hc, fun hc g hg => ?_⟩
  · rw [evtsOf_schedWord, schedEvts_recut _ hs]
  · obtain ⟨s₀, e₀, q₀, hc₀, h1, h2, -⟩ := srefines_scell_within hr hs hc
    rcases scell_separated F.ascAll F.tframe hc₀ g hg with h3 | h3
    · exact Or.inl (le_trans h2 h3)
    · exact Or.inr (le_trans h3 h1)

end Recut

/-! ## The assembly law under splitting at a named junction -/

section Split

variable {V₁ V₂ K₁ K₂ O : Type} {S : Conn V₁ V₂ K₁ K₂ O}

/-- The frame of a schedule split at a stage: the frame of the part before, the stage's own nonempty
operation list, and the frame of the part from that stage's block on. -/
theorem sframe_split : ∀ {sts₁ : List (Stage K₁ K₂ O)} {st : Stage K₁ K₂ O}
    {sts₂ : List (Stage K₁ K₂ O)} {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂},
    SFrame a w₁ w₂ (sts₁ ++ st :: sts₂) →
      SFrame a w₁ w₂ sts₁ ∧ st.ops ≠ [] ∧ SFrame st.time st.v₁ st.v₂ sts₂
  | [], _, _, _, _, _, F => ⟨⟨F.1, F.2.1, F.2.2.1.trans F.2.2.2.1.symm⟩, F.2.2.2.2.1, F.2.2.2.2.2⟩
  | s :: sts₁, st, sts₂, a, w₁, w₂, F => by
      have F' : Asc a w₁ ∧ Asc a w₂ ∧ endT a w₁ = s.time ∧ endT a w₂ = s.time ∧ s.ops ≠ [] ∧
          SFrame s.time s.v₁ s.v₂ (sts₁ ++ st :: sts₂) := F
      obtain ⟨h₁, h₂, e₁, e₂, hne, G⟩ := F'
      obtain ⟨G₁, hst, G₂⟩ := sframe_split (sts₁ := sts₁) G
      exact ⟨⟨h₁, h₂, e₁, e₂, hne, G₁⟩, hst, G₂⟩

/-- **The component data split at a named stage junction.** -/
theorem sdata_append_iff : ∀ {sts₁ : List (Stage K₁ K₂ O)} {wts₁ : List (StageWit (V₁ × V₂))}
    {st : Stage K₁ K₂ O} {sts₂ : List (Stage K₁ K₂ O)} {wt : StageWit (V₁ × V₂)}
    {wts₂ : List (StageWit (V₁ × V₂))} {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂}
    {X Y : V₁ × V₂}, wts₁.length = sts₁.length →
      (SData S a w₁ w₂ (sts₁ ++ st :: sts₂) X Y (wts₁ ++ wt :: wts₂) ↔
        SData S a w₁ w₂ sts₁ X Y wts₁ ∧ EvPath S.SEv (finalP Y wts₁) st.ops wt.after ∧
          SData S st.time st.v₁ st.v₂ sts₂ (lastP (finalP Y wts₁) wt.after) wt.stop wts₂)
  | [], [], _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | s :: sts₁, t :: wts₁, st, sts₂, wt, wts₂, a, w₁, w₂, X, Y, hl => by
      have ih := sdata_append_iff (sts₁ := sts₁) (wts₁ := wts₁) (st := st) (sts₂ := sts₂)
        (wt := wt) (wts₂ := wts₂) (a := s.time) (w₁ := s.v₁) (w₂ := s.v₂)
        (X := lastP Y t.after) (Y := t.stop) (Nat.succ.inj hl)
      constructor
      · intro h
        have h' : BlockData S a w₁ w₂ X Y ∧ EvPath S.SEv Y s.ops t.after ∧
            SData S s.time s.v₁ s.v₂ (sts₁ ++ st :: sts₂) (lastP Y t.after) t.stop
              (wts₁ ++ wt :: wts₂) := h
        obtain ⟨k₁, k₂, k₃⟩ := ih.1 h'.2.2
        exact ⟨⟨h'.1, h'.2.1, k₁⟩, k₂, k₃⟩
      · rintro ⟨⟨h₁, h₂, k₁⟩, k₂, k₃⟩
        exact ⟨h₁, h₂, ih.2 ⟨k₁, k₂, k₃⟩⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, _, _, _, _, _, hl => by simp at hl

variable {sts₁ : List (Stage K₁ K₂ O)} {wts₁ : List (StageWit (V₁ × V₂))} {st : Stage K₁ K₂ O}
  {sts₂ : List (Stage K₁ K₂ O)} {wt : StageWit (V₁ × V₂)} {wts₂ : List (StageWit (V₁ × V₂))}
  {a : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {X Y : V₁ × V₂}

/-- **The assembled history split at a named stage junction, on the derived cells.**  The joint history
of the whole schedule is the joint history of the part before, the typed chain of the stage from that
part's final present, and the joint history of the part after, through the same presents. -/
theorem sched_split_assembled (hl : wts₁.length = sts₁.length) :
    SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) (jointStages (sts₁ ++ st :: sts₂)) X Y
        (wts₁ ++ wt :: wts₂) ↔
      SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) (jointStages sts₁) X Y wts₁ ∧
        EvPath S.SEv (finalP Y wts₁) st.ops wt.after ∧
        SchedJoin S.dyn S.SEv S.key st.time (cPair (common st.v₁ st.v₂)) (jointStages sts₂)
          (lastP (finalP Y wts₁) wt.after) wt.stop wts₂ := by
  rw [jointStages_append]
  exact schedJoin_append_iff (st := st.joint) (hl.trans (jointStages_length sts₁).symm)

/-- **One assembly law under splitting.**  Assemble the whole schedule from its component data, or
assemble the part before the named junction and the part after it separately and join them through the
named typed chain: at fixed witnesses these are the same proposition (the two maps are the two
directions of this equivalence).  The joint history of the whole on
the derived cells exists exactly when the component data of the part before (with a connected start),
the named chain, and the component data of the part after do. -/
theorem sched_split (F : SFrame a w₁ w₂ (sts₁ ++ st :: sts₂)) (hl : wts₁.length = sts₁.length) :
    SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) (jointStages (sts₁ ++ st :: sts₂)) X Y
        (wts₁ ++ wt :: wts₂) ↔
      SParts S a w₁ w₂ sts₁ X Y wts₁ ∧ EvPath S.SEv (finalP Y wts₁) st.ops wt.after ∧
        SData S st.time st.v₁ st.v₂ sts₂ (lastP (finalP Y wts₁) wt.after) wt.stop wts₂ := by
  rw [sched_assemble_iff F]
  constructor
  · rintro ⟨hx, P⟩
    obtain ⟨P₁, hp, P₂⟩ := (sdata_append_iff hl).1 P
    exact ⟨⟨hx, P₁⟩, hp, P₂⟩
  · rintro ⟨⟨hx, P₁⟩, hp, P₂⟩
    exact ⟨hx, (sdata_append_iff hl).2 ⟨P₁, hp, P₂⟩⟩

/-- **The composing map, by the separate route.**  Assemble the part before and the part after with
`sched_assemble`, each under its own frame (`sframe_split`), and join them through the named chain
(`sched_split_assembled`): the result is the assembled whole.  As a statement this is the reverse
direction of `sched_split`; the proof goes through the two partial assemblies instead of the assembly of
the whole.  That the two routes give one proposition is by the representation. -/
theorem sched_split_compose (F : SFrame a w₁ w₂ (sts₁ ++ st :: sts₂))
    (hl : wts₁.length = sts₁.length) (P₁ : SParts S a w₁ w₂ sts₁ X Y wts₁)
    (hp : EvPath S.SEv (finalP Y wts₁) st.ops wt.after)
    (P₂ : SData S st.time st.v₁ st.v₂ sts₂ (lastP (finalP Y wts₁) wt.after) wt.stop wts₂) :
    SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) (jointStages (sts₁ ++ st :: sts₂)) X Y
      (wts₁ ++ wt :: wts₂) := by
  obtain ⟨F₁, hne, F₂⟩ := sframe_split F
  exact (sched_split_assembled hl).2
    ⟨sched_assemble S F₁ P₁.1 P₁.2, hp, sched_assemble S F₂ (path_end_connected hp hne) P₂⟩

/-! ### Splitting between successive operations at one instant -/

/-- The derived common cells of the empty pair of words are the empty word. -/
theorem cPair_common_nil : cPair (common ([] : SegWord K₁) ([] : SegWord K₂)) = [] := by
  rw [common_nil_left]
  rfl

/-- **Splitting between operations, on the derived cells.**  One stage with the operations `os ++ os'`
through `ns ++ ns'` is the same joint history as two stages at the same time: `os` through `ns`, the
EMPTY pair of component words at the named intermediate `lastP Y ns`, then `os'` through `ns'`.
(Adapted from the separated review, probe P03.) -/
theorem split_ops_joint {t : ℝ} {v₁ : SegWord K₁} {v₂ : SegWord K₂} {os os' : List O}
    {sts : List (Stage K₁ K₂ O)} {ns ns' : List (V₁ × V₂)} {U : V₁ × V₂}
    {wts : List (StageWit (V₁ × V₂))} (hl : ns.length = os.length) :
    SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂))
        (jointStages (⟨t, os ++ os', v₁, v₂⟩ :: sts)) X Y (⟨ns ++ ns', U⟩ :: wts) ↔
      SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂))
        (jointStages (⟨t, os, [], []⟩ :: ⟨t, os', v₁, v₂⟩ :: sts)) X Y
        (⟨ns, lastP Y ns⟩ :: ⟨ns', U⟩ :: wts) := by
  show SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂))
        (⟨t, os ++ os', cPair (common v₁ v₂)⟩ :: jointStages sts) X Y (⟨ns ++ ns', U⟩ :: wts) ↔
      SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂))
        (⟨t, os, cPair (common [] [])⟩ :: ⟨t, os', cPair (common v₁ v₂)⟩ :: jointStages sts) X Y
        (⟨ns, lastP Y ns⟩ :: ⟨ns', U⟩ :: wts)
  rw [cPair_common_nil]
  exact schedJoin_split_ops S.labels hl

/-- The frame of the split presentation, from the frame of the one-stage presentation, when both parts
of the operation list are nonempty.  (The split presentation has two stages at one time: it is framed
and not `Strict`.) -/
theorem sframe_split_ops {t : ℝ} {v₁ : SegWord K₁} {v₂ : SegWord K₂} {os os' : List O}
    {sts : List (Stage K₁ K₂ O)} (h : os ≠ []) (h' : os' ≠ [])
    (F : SFrame a w₁ w₂ (⟨t, os ++ os', v₁, v₂⟩ :: sts)) :
    SFrame a w₁ w₂ (⟨t, os, [], []⟩ :: ⟨t, os', v₁, v₂⟩ :: sts) :=
  ⟨F.1, F.2.1, F.2.2.1, F.2.2.2.1, h, trivial, trivial, rfl, rfl, h', F.2.2.2.2.2⟩

/-- **Splitting between operations, on component data.**  Under the frames of both presentations the
component data of the one-stage schedule through `ns ++ ns'` are the component data of the two-stage
schedule with the one-instant component realizations at the named intermediate.  (The first frame
follows from the second; both are taken as hypotheses.  The second exists only when both parts of the
operation list are nonempty.  Adapted from the separated review, probe P03.) -/
theorem split_ops_parts {t : ℝ} {v₁ : SegWord K₁} {v₂ : SegWord K₂} {os os' : List O}
    {sts : List (Stage K₁ K₂ O)} {ns ns' : List (V₁ × V₂)} {U : V₁ × V₂}
    {wts : List (StageWit (V₁ × V₂))} (hl : ns.length = os.length)
    (F : SFrame a w₁ w₂ (⟨t, os ++ os', v₁, v₂⟩ :: sts))
    (F' : SFrame a w₁ w₂ (⟨t, os, [], []⟩ :: ⟨t, os', v₁, v₂⟩ :: sts)) :
    SParts S a w₁ w₂ (⟨t, os ++ os', v₁, v₂⟩ :: sts) X Y (⟨ns ++ ns', U⟩ :: wts) ↔
      SParts S a w₁ w₂ (⟨t, os, [], []⟩ :: ⟨t, os', v₁, v₂⟩ :: sts) X Y
        (⟨ns, lastP Y ns⟩ :: ⟨ns', U⟩ :: wts) := by
  rw [← sched_assemble_iff F, ← sched_assemble_iff F']
  exact split_ops_joint hl

end Split

/-! ## The inherited cases recovered -/

section Inherited

variable {V₁ V₂ K₁ K₂ O : Type} {S : Conn V₁ V₂ K₁ K₂ O}
variable {a b : ℝ} {w₁ : SegWord K₁} {w₂ : SegWord K₂} {v₁ : SegWord K₁} {v₂ : SegWord K₂}
variable {X Y N Z U : V₁ × V₂}

/-- **The event-free case (Dynamics02 / Dynamics04 `block_iff`).**  A schedule with no stage: the joint
realization on the common cells exists exactly when the two component presentations, the connector
premise and the connected start do. -/
theorem event_free_iff (h₁ : Asc a w₁) (h₂ : Asc a w₂) (he : endT a w₁ = endT a w₂) :
    Realizes S.dyn S.key (pieces a (cPair (common w₁ w₂))) X Y ↔
      Realizes S.D₁ S.π₁ (pieces a w₁) X.1 Y.1 ∧ Realizes S.D₂ S.π₂ (pieces a w₂) X.2 Y.2 ∧
        PCompat S.C a w₁ w₂ ∧ S.C (S.π₁ X.1) (S.π₂ X.2) :=
  (sched_assemble_iff (S := S) (sts := []) (wts := []) (X := X) (Y := Y)
      (show SFrame a w₁ w₂ ([] : List (Stage K₁ K₂ O)) from ⟨h₁, h₂, he⟩)).trans
    ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2, h.1⟩, fun h => ⟨h.2.2.2, h.1, h.2.1, h.2.2.1⟩⟩

/-- The event-free schedule is Dynamics02's common-cell assembly: the same joint realization in the
inherited idle-partner `pairDyn`. -/
theorem event_free_common (h₁ : Asc a w₁) (h₂ : Asc a w₂) (he : endT a w₁ = endT a w₂)
    (P : SParts S a w₁ w₂ ([] : List (Stage K₁ K₂ O)) X Y []) :
    Realizes (pairDyn S.D₁ S.D₂ S.π₁ S.π₂ S.C) (pairKey S.π₁ S.π₂)
      (pieces a (cPair (common w₁ w₂))) X Y :=
  (common_assemble h₁ h₂ he P.2.1 P.2.2.1 P.2.2.2 P.1).2.2.2.2.1

/-- Dynamics04's `Frame` is the frame of the schedule with one stage. -/
theorem sframe_one_iff {os : List O} (hne : os ≠ []) :
    SFrame a w₁ w₂ [⟨b, os, v₁, v₂⟩] ↔ Frame a b w₁ w₂ v₁ v₂ :=
  ⟨fun F => ⟨F.1, F.2.1, F.2.2.1, F.2.2.2.1, F.2.2.2.2.2.1, F.2.2.2.2.2.2.1, F.2.2.2.2.2.2.2⟩,
    fun F => ⟨F.asc_pre₁, F.asc_pre₂, F.end_pre₁, F.end_pre₂, hne, F.asc_post₁, F.asc_post₂,
      F.end_post⟩⟩

/-- Dynamics04's `Parts` with one typed event is the component data of the one-operation schedule. -/
theorem sparts_one_iff {o : O} :
    SParts S a w₁ w₂ [⟨b, [o], v₁, v₂⟩] X Y [⟨[Z], U⟩] ↔
      Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o Y Z :=
  ⟨fun h => ⟨⟨h.2.1.1, h.2.1.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1.2.2, h.2.2.2.2.2, h.1⟩,
      h.2.2.1.1⟩,
    fun h => ⟨h.1.start, ⟨h.1.pre₁, h.1.pre₂, h.1.compat_pre⟩, ⟨h.2, trivial⟩,
      h.1.post₁, h.1.post₂, h.1.compat_post⟩⟩

/-- Dynamics06's `Parts` with two typed events through one intermediate is the component data of the
two-operation schedule. -/
theorem sparts_two_iff {o₁ o₂ : O} :
    SParts S a w₁ w₂ [⟨b, [o₁, o₂], v₁, v₂⟩] X Y [⟨[N, Z], U⟩] ↔
      Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o₁ Y N ∧ S.SEv o₂ N Z :=
  ⟨fun h => ⟨⟨h.2.1.1, h.2.1.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1.2.2, h.2.2.2.2.2, h.1⟩,
      h.2.2.1.1, h.2.2.1.2.1⟩,
    fun h => ⟨h.1.start, ⟨h.1.pre₁, h.1.pre₂, h.1.compat_pre⟩, ⟨h.2.1, h.2.2, trivial⟩,
      h.1.post₁, h.1.post₂, h.1.compat_post⟩⟩

/-- **The one-event case recovered** (the statement of Dynamics04's `assemble_iff`), from the finite
theorem. -/
theorem one_event_iff {o : O} (F : Frame a b w₁ w₂ v₁ v₂) :
    EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X Y Z U ↔
      Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o Y Z :=
  schedJoin_one_iff.symm.trans
    ((sched_assemble_iff (S := S) (sts := [⟨b, [o], v₁, v₂⟩]) (wts := [⟨[Z], U⟩])
      ((sframe_one_iff (List.cons_ne_nil o [])).2 F)).trans sparts_one_iff)

/-- **Two ordered events at one instant recovered** (the statement of Dynamics06's `assemble2_iff`),
from the finite theorem: fixed-order assembly and projection at the five presents. -/
theorem two_event_iff {o₁ o₂ : O} (F : Frame a b w₁ w₂ v₁ v₂) :
    Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂)) X Y N Z U ↔
      Parts S a b w₁ w₂ v₁ v₂ X Y Z U ∧ S.SEv o₁ Y N ∧ S.SEv o₂ N Z :=
  schedJoin_two_iff.symm.trans
    ((sched_assemble_iff (S := S) (sts := [⟨b, [o₁, o₂], v₁, v₂⟩]) (wts := [⟨[N, Z], U⟩])
      ((sframe_one_iff (List.cons_ne_nil o₁ [o₂])).2 F)).trans sparts_two_iff)

/-- **Cross-check from the inherited side.**  Dynamics04's `assemble_iff` and Dynamics06's
`assemble2_iff` THEMSELVES give the equivalence of the inherited joined histories with the component data
of the one- and two-operation schedules.  This theorem does not use the finite theorem; `one_event_iff`
and `two_event_iff` do not use the inherited ones.  The two routes prove the same statements. -/
theorem inherited_iff_agree {o o₁ o₂ : O} (F : Frame a b w₁ w₂ v₁ v₂) :
    (EvJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o (cPair (common v₁ v₂)) X Y Z U ↔
        SParts S a w₁ w₂ [⟨b, [o], v₁, v₂⟩] X Y [⟨[Z], U⟩]) ∧
      (Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
          X Y N Z U ↔ SParts S a w₁ w₂ [⟨b, [o₁, o₂], v₁, v₂⟩] X Y [⟨[N, Z], U⟩]) :=
  ⟨(assemble_iff F).trans sparts_one_iff.symm, (assemble2_iff F).trans sparts_two_iff.symm⟩

/-- **Dynamics06's `recut2_keeps` recovered from the finite recut theorem.**  The full statement of
`recut2_keeps` — the five presents, both events with their stamps and readouts, the time chain, on-cell
agreement on each block, no recut cell around the event time — is derived from `sched_recut_keeps` on
the two-operation schedule.  Dynamics06's theorem is not used.  (Adapted from the separated review,
probe P06.) -/
theorem two_event_recut_keeps {o₁ o₂ : O} (F : Frame a b w₁ w₂ v₁ v₂)
    {J₁' J₂' : SegWord (K₁ × K₂)}
    (hr₁ : Refines a J₁' (cPair (common w₁ w₂))) (hr₂ : Refines b J₂' (cPair (common v₁ v₂)))
    (h : Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
      X Y N Z U) :
    Ev2Join S.dyn S.SEv S.key a J₁' b o₁ o₂ J₂' X Y N Z U ∧
      evtsOf (blockWord2 a J₁' b o₁ o₂ (S.key Y) (S.key N) (S.key Z) J₂') =
        [(b, o₁, S.key Y, S.key N), (b, o₂, S.key N, S.key Z)] ∧
      KChain a ((blockWord2 a J₁' b o₁ o₂ (S.key Y) (S.key N) (S.key Z) J₂').map OpPiece.forget)
        (endT b v₁) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell a J₁' s e r →
        ∃ s₀ e₀ q₀, Cell a (cPair (common w₁ w₂)) s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell b J₂' s e r →
        ∃ s₀ e₀ q₀, Cell b (cPair (common v₁ v₂)) s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell a J₁' s e r → e ≤ b) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell b J₂' s e r → b ≤ s) := by
  have SF : SFrame a w₁ w₂ [(⟨b, [o₁, o₂], v₁, v₂⟩ : Stage K₁ K₂ O)] :=
    (sframe_one_iff (List.cons_ne_nil o₁ [o₂])).2 F
  have hs : SRefines [(⟨b, [o₁, o₂], J₂'⟩ : GStage (K₁ × K₂) O)]
      (jointStages [(⟨b, [o₁, o₂], v₁, v₂⟩ : Stage K₁ K₂ O)]) := ⟨rfl, rfl, hr₂, trivial⟩
  have hJ0 : SchedJoin S.dyn S.SEv S.key a (cPair (common w₁ w₂))
      (jointStages [(⟨b, [o₁, o₂], v₁, v₂⟩ : Stage K₁ K₂ O)]) X Y [⟨[N, Z], U⟩] :=
    schedJoin_two_iff.2 h
  obtain ⟨hJ, hev, hch, hcell, -⟩ := sched_recut_keeps SF hr₁ hs hJ0
  have hApre := F.asc_joint.1
  have hApost := F.asc_joint.2
  have hEpre := F.end_joint_pre
  have c₁ : ∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell a J₁' s e r →
      ∃ s₀ e₀ q₀, Cell a (cPair (common w₁ w₂)) s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀ := by
    intro s e r hc
    obtain ⟨s₀, e₀, q₀, hc₀, k1, k2, k3⟩ :=
      hcell (lo := a) (hi := endT a J₁') (Or.inl ⟨rfl, rfl, hc⟩)
    have hc₀' : (a = a ∧ endT a J₁' = endT a (cPair (common w₁ w₂)) ∧
          Cell a (cPair (common w₁ w₂)) s₀ e₀ q₀) ∨
        (a = b ∧ endT a J₁' = endT b (cPair (common v₁ v₂)) ∧
          Cell b (cPair (common v₁ v₂)) s₀ e₀ q₀) := hc₀
    rcases hc₀' with ⟨-, -, g⟩ | ⟨hab, hhi, g⟩
    · exact ⟨s₀, e₀, q₀, g, k1, k2, k3⟩
    · exfalso
      obtain ⟨g1, g2, g3⟩ := cell_span hApost g
      have : endT a J₁' = b := (refines_endT hr₁).trans hEpre
      rw [← hhi, this] at g3
      linarith
  have c₂ : ∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell b J₂' s e r →
      ∃ s₀ e₀ q₀, Cell b (cPair (common v₁ v₂)) s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀ := by
    intro s e r hc
    obtain ⟨s₀, e₀, q₀, hc₀, k1, k2, k3⟩ :=
      hcell (lo := b) (hi := endT b J₂') (Or.inr ⟨rfl, rfl, hc⟩)
    have hc₀' : (b = a ∧ endT b J₂' = endT a (cPair (common w₁ w₂)) ∧
          Cell a (cPair (common w₁ w₂)) s₀ e₀ q₀) ∨
        (b = b ∧ endT b J₂' = endT b (cPair (common v₁ v₂)) ∧
          Cell b (cPair (common v₁ v₂)) s₀ e₀ q₀) := hc₀
    rcases hc₀' with ⟨hba, -, g⟩ | ⟨-, -, g⟩
    · exfalso
      obtain ⟨g1, g2, g3⟩ := cell_span hApre g
      rw [hEpre] at g3
      linarith
    · exact ⟨s₀, e₀, q₀, g, k1, k2, k3⟩
  refine ⟨schedJoin_two_iff.1 hJ, hev.trans rfl, hch, c₁, c₂, ?_, ?_⟩
  · intro s e r hc
    obtain ⟨s₀, e₀, q₀, g, -, k2, -⟩ := c₁ hc
    have := (cell_span hApre g).2.2
    rw [hEpre] at this
    exact le_trans k2 this
  · intro s e r hc
    obtain ⟨s₀, e₀, q₀, g, k1, -, -⟩ := c₂ hc
    exact le_trans (cell_span hApost g).1 k1

/-- **Cross-check from the inherited side**: Dynamics06's `recut2_keeps` itself proves, word for word,
the statement that `two_event_recut_keeps` derives from the finite theorem.  This proof does not use the
finite theorems; `two_event_recut_keeps` does not use `recut2_keeps`. -/
theorem two_event_recut_agree {o₁ o₂ : O} (F : Frame a b w₁ w₂ v₁ v₂) {J₁' J₂' : SegWord (K₁ × K₂)}
    (hr₁ : Refines a J₁' (cPair (common w₁ w₂))) (hr₂ : Refines b J₂' (cPair (common v₁ v₂)))
    (h : Ev2Join S.dyn S.SEv S.key a (cPair (common w₁ w₂)) b o₁ o₂ (cPair (common v₁ v₂))
      X Y N Z U) :
    Ev2Join S.dyn S.SEv S.key a J₁' b o₁ o₂ J₂' X Y N Z U ∧
      evtsOf (blockWord2 a J₁' b o₁ o₂ (S.key Y) (S.key N) (S.key Z) J₂') =
        [(b, o₁, S.key Y, S.key N), (b, o₂, S.key N, S.key Z)] ∧
      KChain a ((blockWord2 a J₁' b o₁ o₂ (S.key Y) (S.key N) (S.key Z) J₂').map OpPiece.forget)
        (endT b v₁) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell a J₁' s e r →
        ∃ s₀ e₀ q₀, Cell a (cPair (common w₁ w₂)) s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell b J₂' s e r →
        ∃ s₀ e₀ q₀, Cell b (cPair (common v₁ v₂)) s₀ e₀ q₀ ∧ s₀ ≤ s ∧ e ≤ e₀ ∧ Agree s e r q₀) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell a J₁' s e r → e ≤ b) ∧
      (∀ {s e : ℝ} {r : ℝ → K₁ × K₂}, Cell b J₂' s e r → b ≤ s) :=
  recut2_keeps F hr₁ hr₂ h

end Inherited

end

end ASIMath.Dynamics.Schedule
