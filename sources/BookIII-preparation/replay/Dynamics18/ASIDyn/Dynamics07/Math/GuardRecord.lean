import ASIDyn.Dynamics01.Math.SuppliedGuard
import ASIDyn.Dynamics07.Math.OneEvent
import ASIDyn.Dynamics07.Math.ConstSegments

/-!
# ASIDyn.Dynamics07.Math.GuardRecord — a hidden flag that does not change the answer

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics07 positive witness, in the supplied-guard switch model of `Dynamics01.Math.SuppliedGuard` (model
unchanged; nothing there is re-proved).

The model: a switch `false → true` (the one operation) supplies `0` when off and `1` when on to a passive part
`(flag, reference)`.  The joint key keeps the switch and the reference; the flag is hidden.

* `st f = (false, (f, 0))`: for `f = true, false` two different formed joint starts with the same key
  (`st_formed`, `st_key`, `st_ne`).
* `cm_segFit`: the joint switch dynamics fits segments at its key, from the two declared constant-segment laws
  (`segFit_ofFormation_const`, file `ConstSegments`) through the inherited `Conn.segFit`.
* `cm_hasAnswerKey`, `cm_determines`: the bridge of `Record` applies for every class and all bounds (the one
  operation replays: `SuppliedGuard.opFitAt_holds`).
* `gWord`: rest on `[0, 1]` at key `(false, 0)`, the operation at `1`, rest on `[1, 2]` at key `(true, 1)`.
  `common_future`: the pair `(gWord, (true, 1))` is attained from both starts.  `timed_witness`: the labelled
  realization and the timed run over `[0, 2]`, with the explicit end `en f = (true, (f, 1))`.
* `end_is`, `ends_differ`: EVERY realization of `gWord` from `st f` ends at `en f`.  The two actual histories end
  at different presents with one key.  The record determines the retained future and does not identify the
  history, because it does not identify the start.  `history_is`: here the whole history is fixed by the start
  (both segments are rest).
* `flip`, `flip_key`, `flip_formed`, `flip_ev`, `flip_adm`, `flip_invol`: the hidden flag is inert in the joint
  dynamics.  Flipping it is an involution that keeps the key, joint formation, the shared event and admissible
  segments (the switch only ever supplies references `0` and `1`, which the guard never excludes).  The witness
  with an operative hidden difference is the thermal one (file `ThermalRecord`, `hidden_difference`).

Scope.  One model, one word.  The physical reading stays that of `SuppliedGuard`: a hidden installed flag whose
guard excludes only a reference the operation never supplies.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.RecordBridge

open ASIMath ASIMath.TimedInput ASIMath.Dynamics

namespace GuardRecord

open ASIMath.Dynamics.SuppliedGuard

noncomputable section

/-! ## Fitting -/

theorem sw_segFit : SegFit swDyn (id : Bool → Bool) := segFit_ofFormation_const _ _ _ _ _

theorem p_segFit : SegFit pDyn (Prod.snd : Bool × Nat → Nat) :=
  segFit_ofFormation_const pΦ (fun _ _ => False) (fun a x _ => constOn_unit _ a x) (fun h => h.elim) _

/-- **Joint segment fitting from the two declared constant-segment laws.** -/
theorem cm_segFit : SegFit cm.conn.dyn cm.conn.key := Conn.segFit (S := cm.conn) sw_segFit p_segFit

/-- Every class fits: the one operation replays. -/
theorem cm_classFit (W : List (OpPiece ℝ (Bool × Nat) Unit) → Prop) :
    ClassFit cm.conn.dyn cm.conn.SEv cm.conn.key W :=
  fun ms _ => wordFit_of_opFit (fun _ => opFitAt_holds) ms

/-! ## The verdicts in this model -/

/-- **Answer key**, for every class and all bounds, on the full family of formed joint starts. -/
theorem cm_hasAnswerKey (a c : ℝ) (W : List (OpPiece ℝ (Bool × Nat) Unit) → Prop) :
    Cascade.AnswerKey.HasAnswerKey (formedStarts cm.conn.dyn) cm.conn.key
      (attain cm.conn.dyn cm.conn.SEv cm.conn.key a c W) :=
  attain_hasAnswerKey_formed cm.conn.labels cm_segFit (cm_classFit W) a c

/-- **Determination**, for every class and all bounds. -/
theorem cm_determines (a c : ℝ) (W : List (OpPiece ℝ (Bool × Nat) Unit) → Prop) :
    Cascade.Determination.Determines (formedStarts cm.conn.dyn) cm.conn.key
      (attain cm.conn.dyn cm.conn.SEv cm.conn.key a c W) :=
  attain_determines_formed cm.conn.labels cm_segFit (cm_classFit W) a c

/-! ## Two formed starts with one key and different hidden flags -/

/-- Switch off, reference `0`, hidden flag `f`. -/
def st (f : Bool) : Bool × (Bool × Nat) := (false, (f, 0))

/-- Switch on, reference `1`, hidden flag `f`. -/
def en (f : Bool) : Bool × (Bool × Nat) := (true, (f, 1))

/-- The retained start and end. -/
def kS : Bool × Nat := (false, 0)

def kE : Bool × Nat := (true, 1)

theorem st_formed (f : Bool) : cm.conn.dyn.Φ (st f) := ⟨trivial, Or.inl (Nat.zero_le 1), rfl⟩

theorem en_formed (f : Bool) : cm.conn.dyn.Φ (en f) := ⟨trivial, Or.inl (Nat.le_refl 1), rfl⟩

theorem st_key (f : Bool) : cm.conn.key (st f) = kS := rfl

theorem en_key (f : Bool) : cm.conn.key (en f) = kE := rfl

/-- The two starts are different presents: the hidden flags differ. -/
theorem st_ne : st true ≠ st false := by
  intro h
  have h1 : true = false := congrArg (fun x : Bool × (Bool × Nat) => x.2.1) h
  cases h1

theorem en_ne : en true ≠ en false := by
  intro h
  have h1 : true = false := congrArg (fun x : Bool × (Bool × Nat) => x.2.1) h
  cases h1

/-- The shared event from `st f`: the switch closes, the passive part re-forms at reference `1`, flag kept. -/
theorem ev_st (f : Bool) : cm.conn.SEv () (st f) (en f) :=
  (cm.sev_iff () (st f) (en f)).2
    ⟨⟨rfl, rfl⟩, ⟨Or.inl (Nat.zero_le 1), Or.inl (Nat.le_refl 1), rfl⟩, rfl, rfl⟩

/-- Rest at a formed joint present is an admissible segment over any interval. -/
theorem rest_adm {x : Bool × (Bool × Nat)} (hx : cm.conn.dyn.Φ x) (a b : ℝ) :
    cm.conn.dyn.L.Adm a b (fun _ => x) :=
  ⟨⟨fun _ _ _ => trivial, fun _ _ _ => rfl⟩, ⟨fun _ _ _ => hx.2.1, fun _ _ _ => rfl⟩, fun _ _ _ => hx.2.2⟩

/-! ## A common retained future over a positive span -/

/-- Rest at `kS` on `[0, 1]`, the operation at `1`, rest at `kE` on `[1, 2]`. -/
def gWord : List (OpPiece ℝ (Bool × Nat) Unit) := sesWord 0 1 2 (fun _ => kS) (fun _ => kE) ()

/-- The realization from `st f`, unpacked. -/
theorem ses_st (f : Bool) :
    SESReal cm.conn.dyn cm.conn.SEv cm.conn.key 0 1 2 (fun _ => kS) (fun _ => kE) () (st f)
      (fun _ => st f) (fun _ => en f) :=
  ⟨zero_le_one, one_le_two, rest_adm (st_formed f) 0 1, rfl, fun _ _ _ => rfl, ev_st f,
    rest_adm (en_formed f) 1 2, fun _ _ _ => rfl⟩

/-- The word is attained from `st f`, with retained end `kE`. -/
theorem gWord_attained (f : Bool) :
    (gWord, kE) ∈ attain cm.conn.dyn cm.conn.SEv cm.conn.key 0 2 (fun w => w = gWord) (st f) :=
  mem_attain.2 ⟨rfl, sesWord_chain 0 1 2 _ _ (), en f, (ses_st f).realizes, rfl⟩

/-- **A common feasible retained future** of the two starts. -/
theorem common_future :
    (gWord, kE) ∈ attain cm.conn.dyn cm.conn.SEv cm.conn.key 0 2 (fun w => w = gWord) (st true) ∧
      (gWord, kE) ∈ attain cm.conn.dyn cm.conn.SEv cm.conn.key 0 2 (fun w => w = gWord) (st false) :=
  ⟨gWord_attained true, gWord_attained false⟩

/-- **The two starts have the same question**, for every class and all bounds, by the determination. -/
theorem same_question (a c : ℝ) (W : List (OpPiece ℝ (Bool × Nat) Unit) → Prop) :
    attain cm.conn.dyn cm.conn.SEv cm.conn.key a c W (st true) =
      attain cm.conn.dyn cm.conn.SEv cm.conn.key a c W (st false) :=
  (determines_formed_iff cm.conn.dyn cm.conn.key _).1 (cm_determines a c W) (st true) (st false)
    (st_formed true) (st_formed false) rfl

/-- **The timed labelled witness** from `st f`: a labelled realization of `gWord` ending at `en f`, with retained
end `kE`, which is a run of the joint dynamics over `[0, 2]`. -/
theorem timed_witness (f : Bool) :
    OpRealizes cm.conn.dyn cm.conn.SEv cm.conn.key gWord (st f) (en f) ∧ cm.conn.key (en f) = kE ∧
      Run cm.conn.dyn 0 2 (st f) (en f) :=
  ⟨(ses_st f).realizes, rfl, (ses_st f).run cm.conn.labels⟩

/-- The same witness obtained through the answer key, from the realization at the OTHER start: the pair attained
from `st (!f)` is realized from `st f` as a timed run. -/
theorem transferred_witness (f : Bool) :
    ∃ y : Bool × (Bool × Nat), OpRealizes cm.conn.dyn cm.conn.SEv cm.conn.key gWord (st f) y ∧
      cm.conn.key y = kE ∧ Run cm.conn.dyn 0 2 (st f) y :=
  attain_transfer (x := st (!f)) (m := (gWord, kE)) cm.conn.labels cm_segFit (cm_classFit _) (st_formed f) rfl
    (gWord_attained (!f))

/-! ## The record does not identify the history -/

/-- **Every realization of the word from `st f` ends at `en f`**: the hidden flag is kept by both segments and by
the event. -/
theorem end_is (f : Bool) {y : Bool × (Bool × Nat)}
    (h : OpRealizes cm.conn.dyn cm.conn.SEv cm.conn.key gWord (st f) y) : y = en f := by
  obtain ⟨p₁, p₂, hs, hend⟩ := sesReal_of_realizes h
  have h1 : (p₁ 1).2 = (p₁ 0).2 := hs.adm₁.2.1.2 1 zero_le_one (le_refl 1)
  have h0 : (p₁ 0).2 = (f, 0) := by
    rw [hs.start]
    rfl
  have hb : (p₂ 1).2.1 = (p₁ 1).2.1 := cm.sev_bearer hs.ev
  have h2 : (p₂ 2).2 = (p₂ 1).2 := hs.adm₂.2.1.2 2 one_le_two (le_refl 2)
  have hk : cm.conn.key (p₂ 2) = kE := hs.prof₂ 2 one_le_two (le_refl 2)
  have hk1 : (p₂ 2).1 = true := congrArg Prod.fst hk
  have hk2 : (p₂ 2).2.2 = 1 := congrArg Prod.snd hk
  have hf : (p₂ 2).2.1 = f := by rw [h2, hb, h1, h0]
  rw [← hend]
  exact Prod.ext hk1 (Prod.ext hf hk2)

/-- **Same record, same retained future, different actual ends.**  Any realization from `st true` and any from
`st false` end at different presents with the same key. -/
theorem ends_differ {y y' : Bool × (Bool × Nat)}
    (h : OpRealizes cm.conn.dyn cm.conn.SEv cm.conn.key gWord (st true) y)
    (h' : OpRealizes cm.conn.dyn cm.conn.SEv cm.conn.key gWord (st false) y') :
    y ≠ y' ∧ cm.conn.key y = cm.conn.key y' := by
  rw [end_is true h, end_is false h']
  exact ⟨en_ne, rfl⟩

/-- **The whole history is fixed by the start.**  In every realization of the word from `st f` the first segment
is rest at `st f` on `[0, 1]` and the second is rest at `en f` on `[1, 2]`.  (Adopted from the delta check of the
separated review, `REVIEW_DYN07_A_DELTA` in the Dynamics07 return, probe `Q02`.) -/
theorem history_is (f : Bool) {p₁ p₂ : ℝ → Bool × (Bool × Nat)}
    (hs : SESReal cm.conn.dyn cm.conn.SEv cm.conn.key 0 1 2 (fun _ => kS) (fun _ => kE) () (st f) p₁ p₂) :
    (∀ t, 0 ≤ t → t ≤ 1 → p₁ t = st f) ∧ (∀ t, 1 ≤ t → t ≤ 2 → p₂ t = en f) := by
  have hend : p₂ 2 = en f := end_is f hs.realizes
  constructor
  · intro t h1 h2
    have a1 : (p₁ t).1 = (p₁ 0).1 := hs.adm₁.1.2 t h1 h2
    have a2 : (p₁ t).2 = (p₁ 0).2 := hs.adm₁.2.1.2 t h1 h2
    rw [← hs.start]
    exact Prod.ext a1 a2
  · intro t h1 h2
    have a1 : (p₂ t).1 = (p₂ 1).1 := hs.adm₂.1.2 t h1 h2
    have a2 : (p₂ t).2 = (p₂ 1).2 := hs.adm₂.2.1.2 t h1 h2
    have b1 : (p₂ 2).1 = (p₂ 1).1 := hs.adm₂.1.2 2 one_le_two (le_refl 2)
    have b2 : (p₂ 2).2 = (p₂ 1).2 := hs.adm₂.2.1.2 2 one_le_two (le_refl 2)
    rw [← hend]
    exact Prod.ext (a1.trans b1.symm) (a2.trans b2.symm)

/-! ## The hidden flag is inert

(Adopted from the delta check of the separated review, probe `Q02`.) -/

/-- Flip the hidden flag. -/
def flip (x : Bool × (Bool × Nat)) : Bool × (Bool × Nat) := (x.1, (!x.2.1, x.2.2))

theorem le_one_of_ref {b : Bool} {n : Nat} (h : n = (if b then 1 else 0)) : n ≤ 1 := by
  subst h
  cases b
  · exact Nat.zero_le 1
  · exact Nat.le_refl 1

theorem flip_key (x : Bool × (Bool × Nat)) : cm.conn.key (flip x) = cm.conn.key x := rfl

theorem flip_invol (x : Bool × (Bool × Nat)) : flip (flip x) = x := by
  obtain ⟨s, f, r⟩ := x
  cases f <;> rfl

theorem flip_st (f : Bool) : flip (st f) = st (!f) := rfl

/-- The flip keeps joint formation. -/
theorem flip_formed {x : Bool × (Bool × Nat)} (h : cm.conn.dyn.Φ x) : cm.conn.dyn.Φ (flip x) := by
  have hr : x.2.2 = (if x.1 then 1 else 0) := cm.Φ_ref h
  exact ⟨trivial, Or.inl (le_one_of_ref hr), hr⟩

/-- The flip keeps the shared event. -/
theorem flip_ev {x y : Bool × (Bool × Nat)} (h : cm.conn.SEv () x y) : cm.conn.SEv () (flip x) (flip y) := by
  obtain ⟨hop, ⟨-, -, hb⟩, hcx, hcy⟩ := (cm.sev_iff () x y).1 h
  have hcx' : x.2.2 = (if x.1 then 1 else 0) := hcx
  have hcy' : y.2.2 = (if y.1 then 1 else 0) := hcy
  have hb' : y.2.1 = x.2.1 := hb
  exact (cm.sev_iff () (flip x) (flip y)).2
    ⟨hop, ⟨Or.inl (le_one_of_ref hcx'), Or.inl (le_one_of_ref hcy'), congrArg not hb'⟩, hcx', hcy'⟩

/-- The flip keeps admissible segments. -/
theorem flip_adm {a b : ℝ} {p : ℝ → Bool × (Bool × Nat)} (h : cm.conn.dyn.L.Adm a b p) :
    cm.conn.dyn.L.Adm a b (fun t => flip (p t)) := by
  obtain ⟨⟨-, c1⟩, ⟨-, c2⟩, hc⟩ := h
  refine ⟨⟨fun _ _ _ => trivial, c1⟩,
    ⟨fun t h1 h2 => Or.inl (le_one_of_ref (hc t h1 h2)),
      fun t h1 h2 => congrArg (fun z : Bool × Nat => (!z.1, z.2)) (c2 t h1 h2)⟩, hc⟩

end

end GuardRecord

end ASIMath.Dynamics.RecordBridge
