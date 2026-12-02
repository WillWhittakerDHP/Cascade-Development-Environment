import ASIDyn.Dynamics07.Math.Record

/-!
# ASIDyn.Dynamics07.Math.OneEvent — the exact boundary for one operation

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
Dynamics07 construction.  Generic.

For a fixed operation `o`:

* `succKeys Ev π o x` — the **set of retained successor keys** of `x`: the retained values of the `o`-steps from
  the actual present `x`.
* `opFeasible Ev o x` — the yes/no question: does `x` have an `o`-step at all.

## Results

* `opFitAt_iff_succKeys_determines` (**exact boundary**): `OpFitAt D Ev π o` holds exactly when the retained key
  determines the set of successor keys on the FULL family of formed starts.
  - (⇒) uses nothing but the formation of the cases: both starts of a `Determines` instance are formed, which is
    what `OpFitAt` asks of its new start.
  - (⇐) uses `hsrc`: the source of every `o`-step is formed, so the witnessed start of an `OpFitAt` instance is a
    case of the family.  `opFitAt_iff_succKeys_determines_of_events` derives `hsrc` from event inclusion and
    `Dyn.ev_valid`.
  The converse needs a family that reaches every formed present (`opFitAt_of_succKeys_determines_of_surj`).  On a
  family that does not, `Determines` can hold with `OpFitAt` false; the witness given
  (`FeasibilityGap.singleton_family_determined`) is the degenerate one-case family, on which every question is
  determined.
* `succKeys_hasAnswerKey` with the explicit key `kSucc`; `opFitAt_iff_succKeys_hasAnswerKey`.
* `succKeys_determines_iff_stepsLift`, `succKeys_determines_backAtTargets`: the inherited Cascade forms
  (`opFitAt_iff_stepsLift`, `op_backAtTargets`) restated from the determination side.
* `opFeasible_determines_of_succKeys`, `opFeasible_determines`: determination of feasibility follows.  It is
  strictly weaker: `FeasibilityGap.feasibility_weaker` has feasibility determined and successor sets conflated.
  (For a FIXED word with its readouts there is no such gap: `feasible_determines_iff_ends`.)
* `succKeys_coarse_determines`: a record at which the operation replays determines the successor keys read
  through any coarsening `f ∘ ρ` of it.  This is what allows one question to be put to two records.
* `attain_evtClass_eq`, `evtClass_determines_iff`: for the class of one-event words of `o` at a stamp, the general
  question of `Record` is the successor-key set tagged by the word, and its determination on the full family is
  again exactly `OpFitAt`.  No segment fitting enters: the words have no segment.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.RecordBridge

open ASIMath ASIMath.Dynamics

universe u v w z i r

section OneEvent
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T]

/-- **Retained successor keys** of the actual present `x` under the operation `o`. -/
def succKeys (Ev : O → V → V → Prop) (π : V → K) (o : O) (x : V) : Set K :=
  {l | ∃ y : V, Ev o x y ∧ π y = l}

/-- Retained successor keys from a key, over every witnessing present with that key. -/
def kSucc (Ev : O → V → V → Prop) (π : V → K) (o : O) (k : K) : Set K :=
  {l | ∃ x y : V, Ev o x y ∧ π x = k ∧ π y = l}

/-- The yes/no question: the operation has a step from `x`. -/
def opFeasible (Ev : O → V → V → Prop) (o : O) (x : V) : Prop := ∃ y : V, Ev o x y

variable {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K} {o : O}

theorem mem_succKeys {x : V} {l : K} : l ∈ succKeys Ev π o x ↔ ∃ y : V, Ev o x y ∧ π y = l := Iff.rfl

/-- Soundness, no premise. -/
theorem succKeys_subset_kSucc (x : V) : succKeys Ev π o x ⊆ kSucc Ev π o (π x) := by
  intro l h
  obtain ⟨y, hE, hy⟩ := h
  exact ⟨x, y, hE, rfl, hy⟩

/-- Under replay of the operation, the successor keys of a formed start are those of its key. -/
theorem succKeys_eq_kSucc (h : OpFitAt D Ev π o) {x : V} (hx : D.Φ x) :
    succKeys Ev π o x = kSucc Ev π o (π x) := by
  refine Set.Subset.antisymm (succKeys_subset_kSucc x) ?_
  intro l hl
  obtain ⟨x₀, y, hE, hk, hy⟩ := hl
  obtain ⟨y', hE', e⟩ := h x₀ y x hE hx hk.symm
  exact ⟨y', hE', e.trans hy⟩

/-- **Replay gives an answer key** for the successor keys, on any family of formed starts. -/
theorem succKeys_hasAnswerKey {I : Type i} (ι : I → V) (h : OpFitAt D Ev π o) (hι : ∀ j, D.Φ (ι j)) :
    Cascade.AnswerKey.HasAnswerKey ι π (succKeys Ev π o) :=
  ⟨kSucc Ev π o, fun j => succKeys_eq_kSucc h (hι j)⟩

/-- **Replay gives determination** of the successor keys, on any family of formed starts. -/
theorem succKeys_determines {I : Type i} (ι : I → V) (h : OpFitAt D Ev π o) (hι : ∀ j, D.Φ (ι j)) :
    Cascade.Determination.Determines ι π (succKeys Ev π o) :=
  Cascade.AnswerKey.determines_of_hasAnswerKey ι π _ (succKeys_hasAnswerKey ι h hι)

/-- **The converse, on the full family.**  If the key determines the successor keys over ALL formed starts and
the source of every `o`-step is formed, the operation replays at the key. -/
theorem opFitAt_of_succKeys_determines (hsrc : ∀ x y, Ev o x y → D.Φ x)
    (h : Cascade.Determination.Determines (formedStarts D) π (succKeys Ev π o)) :
    OpFitAt D Ev π o := by
  intro x y x' hE hx' hπ
  have e : succKeys Ev π o x' = succKeys Ev π o x := @h ⟨x', hx'⟩ ⟨x, hsrc x y hE⟩ hπ
  have hm : π y ∈ succKeys Ev π o x := ⟨y, hE, rfl⟩
  rw [← e] at hm
  exact hm

/-- The converse for any family that reaches every formed present. -/
theorem opFitAt_of_succKeys_determines_of_surj {I : Type i} (ι : I → V) (hsurj : ∀ x, D.Φ x → ∃ j, ι j = x)
    (hsrc : ∀ x y, Ev o x y → D.Φ x) (h : Cascade.Determination.Determines ι π (succKeys Ev π o)) :
    OpFitAt D Ev π o := by
  intro x y x' hE hx' hπ
  obtain ⟨j', hj'⟩ := hsurj x' hx'
  obtain ⟨j, hj⟩ := hsurj x (hsrc x y hE)
  have hπ' : π (ι j') = π (ι j) := by rw [hj', hj]; exact hπ
  have e : succKeys Ev π o (ι j') = succKeys Ev π o (ι j) := h hπ'
  rw [hj', hj] at e
  have hm : π y ∈ succKeys Ev π o x := ⟨y, hE, rfl⟩
  rw [← e] at hm
  exact hm

/-- **The exact one-operation boundary.** -/
theorem opFitAt_iff_succKeys_determines (hsrc : ∀ x y, Ev o x y → D.Φ x) :
    OpFitAt D Ev π o ↔
      Cascade.Determination.Determines (formedStarts D) π (succKeys Ev π o) :=
  ⟨fun h => succKeys_determines _ h (fun j => j.2), opFitAt_of_succKeys_determines hsrc⟩

/-- The same from event inclusion: the source is formed because the step is an event of `D`. -/
theorem opFitAt_iff_succKeys_determines_of_events (hEv : ∀ x y, Ev o x y → D.E x y) :
    OpFitAt D Ev π o ↔
      Cascade.Determination.Determines (formedStarts D) π (succKeys Ev π o) :=
  opFitAt_iff_succKeys_determines (fun x y h => (D.ev_valid (hEv x y h)).1)

/-- The boundary in answer-key form: on the full family, an answer key for the successor keys exists exactly when
the operation replays. -/
theorem opFitAt_iff_succKeys_hasAnswerKey (hsrc : ∀ x y, Ev o x y → D.Φ x) :
    OpFitAt D Ev π o ↔
      Cascade.AnswerKey.HasAnswerKey (formedStarts D) π (succKeys Ev π o) :=
  ⟨fun h => succKeys_hasAnswerKey _ h (fun j => j.2),
    fun h => opFitAt_of_succKeys_determines hsrc (Cascade.AnswerKey.determines_of_hasAnswerKey _ _ _ h)⟩

/-! ## The yes/no feasibility question -/

theorem opFeasible_iff_succKeys_nonempty {x : V} :
    opFeasible Ev o x ↔ ∃ l : K, l ∈ succKeys Ev π o x :=
  ⟨fun ⟨y, h⟩ => ⟨π y, y, h, rfl⟩, fun ⟨_, y, h, _⟩ => ⟨y, h⟩⟩

/-- **Feasibility is determined when the successor keys are.**  The converse fails (`FeasibilityGap`). -/
theorem opFeasible_determines_of_succKeys {I : Type i} (ι : I → V)
    (h : Cascade.Determination.Determines ι π (succKeys Ev π o)) :
    Cascade.Determination.Determines ι π (opFeasible Ev o) := by
  intro j j' hjj'
  have e : succKeys Ev π o (ι j) = succKeys Ev π o (ι j') := h hjj'
  show opFeasible Ev o (ι j) = opFeasible Ev o (ι j')
  rw [propext (opFeasible_iff_succKeys_nonempty (π := π)),
    propext (opFeasible_iff_succKeys_nonempty (π := π)), e]

/-- Replay of the operation determines its feasibility, on any family of formed starts. -/
theorem opFeasible_determines {I : Type i} (ι : I → V) (h : OpFitAt D Ev π o) (hι : ∀ j, D.Φ (ι j)) :
    Cascade.Determination.Determines ι π (opFeasible Ev o) :=
  opFeasible_determines_of_succKeys ι (succKeys_determines ι h hι)

/-! ## One question, a finer record -/

/-- **A record at which the operation replays determines the successor keys read through any coarsening of it.**
The question `succKeys Ev (f ∘ ρ) o` depends on `ρ` only through the coarse key `f ∘ ρ`.  (Adopted from the
separated review of v1, `REVIEW_DYN07_A` in the Dynamics07 return, probe `P07`.) -/
theorem succKeys_coarse_determines {K' : Type r} {ρ : V → K} (f : K → K') (h : OpFitAt D Ev ρ o) :
    Cascade.Determination.Determines (formedStarts D) ρ (succKeys Ev (fun x => f (ρ x)) o) := by
  refine (determines_formed_iff D ρ _).2 ?_
  have key : ∀ x x' : V, D.Φ x' → ρ x' = ρ x →
      succKeys Ev (fun x => f (ρ x)) o x ⊆ succKeys Ev (fun x => f (ρ x)) o x' := by
    rintro x x' hx' e l ⟨y, hE, hy⟩
    obtain ⟨y', hE', e'⟩ := h x y x' hE hx' e
    exact ⟨y', hE', (congrArg f e').trans hy⟩
  intro x x' hx hx' e
  exact Set.Subset.antisymm (key x x' hx' e.symm) (key x' x hx e)

end OneEvent

/-! ## The one-event class of the general question -/

section EvtClass
variable {T : Type u} {V : Type v} {K : Type w} {O : Type z} [LE T] [Std.IsLinearOrder T]
variable {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K} {o : O}

/-- **The one-event words of the operation `o` at the stamp `a`**, with any readouts. -/
def evtClass (a : T) (o : O) : List (OpPiece T K O) → Prop := fun ms => ∃ k l : K, ms = [OpPiece.evt a o k l]

/-- **The general question on the one-event class is the successor-key set, tagged by the word.**  `htgt`: the
target of an `o`-step is formed. -/
theorem attain_evtClass_eq (htgt : ∀ x y, Ev o x y → D.Φ y) (a : T) (x : V) :
    attain D Ev π a a (evtClass a o) x =
      {m | ∃ l : K, l ∈ succKeys Ev π o x ∧ m = ([OpPiece.evt a o (π x) l], l)} := by
  refine Set.ext fun m => ?_
  obtain ⟨w, l'⟩ := m
  constructor
  · rintro ⟨⟨k, l, hw⟩, hc, he⟩
    have hw' : w = [OpPiece.evt a o k l] := hw
    subst hw'
    obtain ⟨y, ⟨z, hE, hk, hl, hzy, -⟩, hy⟩ := he
    have hy' : π y = l' := hy
    subst hk
    subst hzy
    subst hl
    subst hy'
    exact ⟨π z, ⟨z, hE, rfl⟩, rfl⟩
  · rintro ⟨l, ⟨y, hE, hy⟩, hm⟩
    have hm' : (w, l') = ([OpPiece.evt a o (π x) l], l) := hm
    rw [hm']
    exact evt_mem_attain_iff.2 ⟨⟨π x, l, rfl⟩, ⟨rfl, rfl⟩, y, hE, rfl, hy, htgt x y hE, rfl⟩

/-- Equal one-event questions give included successor keys. -/
theorem succKeys_subset_of_attain_eq (htgt : ∀ x y, Ev o x y → D.Φ y) (a : T) {x x' : V}
    (h : attain D Ev π a a (evtClass a o) x = attain D Ev π a a (evtClass a o) x') :
    succKeys Ev π o x ⊆ succKeys Ev π o x' := by
  intro l hl
  have hm : ([OpPiece.evt a o (π x) l], l) ∈ attain D Ev π a a (evtClass a o) x := by
    rw [attain_evtClass_eq htgt a x]
    exact ⟨l, hl, rfl⟩
  rw [h, attain_evtClass_eq htgt a x'] at hm
  obtain ⟨l₀, hl₀, e⟩ := hm
  have e2 : l = l₀ := congrArg Prod.snd e
  rw [e2]
  exact hl₀

/-- **The one-event question is determined on the full family exactly when the operation replays.**  `hsrc`,
`htgt`: both ends of an `o`-step are formed (event validity).  No segment fitting is used. -/
theorem evtClass_determines_iff (hsrc : ∀ x y, Ev o x y → D.Φ x) (htgt : ∀ x y, Ev o x y → D.Φ y) (a : T) :
    Cascade.Determination.Determines (formedStarts D) π (attain D Ev π a a (evtClass a o)) ↔
      OpFitAt D Ev π o := by
  constructor
  · intro h
    refine opFitAt_of_succKeys_determines hsrc ((determines_formed_iff D π _).2 ?_)
    intro x x' hx hx' e
    have h1 := (determines_formed_iff D π _).1 h x x' hx hx' e
    exact Set.Subset.antisymm (succKeys_subset_of_attain_eq htgt a h1)
      (succKeys_subset_of_attain_eq htgt a h1.symm)
  · intro h
    refine (determines_formed_iff D π _).2 ?_
    intro x x' hx hx' e
    have es : succKeys Ev π o x = succKeys Ev π o x' :=
      (determines_formed_iff D π _).1 (succKeys_determines _ h (fun j => j.2)) x x' hx hx' e
    rw [attain_evtClass_eq htgt a x, attain_evtClass_eq htgt a x', es, e]

end EvtClass

/-! ## The inherited Cascade forms, from the determination side -/

section CascadeLink

open Cascade.Coarsening

/-- **Determination of the successor keys IS Cascade's `StepsLift` on formed presents**, through the inherited
`opFitAt_iff_stepsLift`. -/
theorem succKeys_determines_iff_stepsLift {T : Type w} {V K : Type u} {O : Type z} [LE T] (D : Dyn T V)
    (Ev : O → V → V → Prop) (π : V → K) (o : O) (hΦ : ∀ x y, Ev o x y → D.Φ x ∧ D.Φ y) :
    Cascade.Determination.Determines (formedStarts D) π (succKeys Ev π o) ↔
      StepsLift (fun x : {x : V // D.Φ x} => π x.1) (fun x y : {x : V // D.Φ x} => Ev o x.1 y.1) :=
  (opFitAt_iff_succKeys_determines (fun x y h => (hΦ x y h).1)).symm.trans
    (opFitAt_iff_stepsLift D Ev π o hΦ)

/-- **The one-operation dynamics at Cascade's formed-relative interface**, from determination of the successor
keys and segment fitting, through the inherited `op_backAtTargets`. -/
theorem succKeys_determines_backAtTargets {T V K : Type u} {O : Type z} [LE T] [Std.IsLinearOrder T]
    {D : Dyn T V} {Ev : O → V → V → Prop} {π : V → K} {o : O} (hΦ : ∀ x y, Ev o x y → D.Φ x ∧ D.Φ y)
    (hs : SegFit D π)
    (h : Cascade.Determination.Determines (formedStarts D) π (succKeys Ev π o)) :
    RestrictedStepsLift.StepsLiftAtTargets (timedBoundary π) (RunRel (withEv D (Ev o) hΦ)) :=
  op_backAtTargets hΦ hs (opFitAt_of_succKeys_determines (fun x y h => (hΦ x y h).1) h)

end CascadeLink

end ASIMath.Dynamics.RecordBridge
