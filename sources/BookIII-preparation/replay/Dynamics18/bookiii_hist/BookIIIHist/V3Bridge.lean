import Cascade

/-!
# Cascade.Port.V3 — actual consumers of the Cascade 3.0.0 monolith's Part IX and Part X

Checked against the unchanged historical Dynamics18 tree (`import Cascade` = the 3.0.0 monolith,
67,189 lines, sha256 2b7e2310…8fab).  No `sorry`, no new axiom.

* §1  Part X (`Cascade.Propagation`): a three-coordinate shift register.  `det_runs_bound`,
      `sync_exact`, `async_within`, `coherent_runs` are each used on it to prove a concrete fact.
* §2  Part IX applications: `Cascade.KeyLevels` (a pre/post keyed observation),
      `Cascade.ValueInUse` (a numeric kind), `Cascade.RefusedEvent` (the ledger *tracks* the
      appended input in the sense of `RecordTracks`, and still does not determine its outcome).
* §1b The two FUTURE_PLANNING "rejoining views" examples located in Part X (`Joint.Rpar`, `Joint.Rinf`).
* §3  Part IX record/update as a statement about fields: under a semiconjugacy the set of
      records (answers) after the change is the image of the set of present records; from
      `answer_after_update` / `hasAnswerKey_updatedDescription`.  Also the family-relative form
      from `RecordTracks` alone, and the `Quad` counterexample to the unconditioned form.
-/

namespace Cascade.Port.V3

open Cascade Cascade.Propagation Cascade.Determination Cascade.AnswerKey
open Cascade.ChangePreservation

/-! ## §1  Part X on a concrete three-coordinate shift register -/

/-- Dependency of the shift register: coordinate `y` reads coordinate `y - 1`
(`chainDep x y` iff `x + 1 = y`); coordinate `0` reads nothing. -/
def chainDep : Fin 3 → Fin 3 → Prop := fun x y => x.val + 1 = y.val

/-- The shift: `0 ↦ false`, `1 ↦ c 0`, `2 ↦ c 1`. -/
def shift (c : Fin 3 → Bool) : Fin 3 → Bool := ![false, c 0, c 1]

/-- The shift is local for the chain dependency (`Cascade.Propagation.LocalFn`). -/
theorem shift_local : LocalFn chainDep shift := by
  intro c c' y h
  fin_cases y
  · rfl
  · exact h (x := (0 : Fin 3)) (show chainDep 0 1 from rfl)
  · exact h (x := (1 : Fin 3)) (show chainDep 1 2 from rfl)

/-- **Consumer of `Cascade.Propagation.det_runs_bound`.**  Any two runs of the shift agree
completely after three steps, whatever their initial configurations: the iterated image
`ImgSeq (fun _ => chainDep) 3 A` is empty because the chain has no three-step path.  The proof
never evaluates the runs. -/
theorem shift_runs_agree_at_three (r r' : ℕ → Fin 3 → Bool)
    (hr : ∀ k, r (k + 1) = shift (r k)) (hr' : ∀ k, r' (k + 1) = shift (r' k)) :
    r 3 = r' 3 := by
  funext y
  by_contra hy
  have h := det_runs_bound (fun _ => chainDep) (fun _ => shift) (fun _ => shift_local)
    r r' hr hr' 3 (show y ∈ {y | r 3 y ≠ r' 3 y} from hy)
  obtain ⟨x₂, ⟨x₁, ⟨x₀, _, h01⟩, h12⟩, h2y⟩ := h
  have e1 : x₀.val + 1 = x₁.val := h01
  have e2 : x₁.val + 1 = x₂.val := h12
  have e3 : x₂.val + 1 = y.val := h2y
  have := y.isLt
  omega

/-- **Consumer of `Cascade.Propagation.sync_exact`.**  If two runs of the shift differ initially
only at coordinate `0`, then after two steps they can differ only at coordinate `2`. -/
theorem shift_difference_at_two (r r' : ℕ → Fin 3 → Bool)
    (hr : ∀ k, r (k + 1) = shift (r k)) (hr' : ∀ k, r' (k + 1) = shift (r' k))
    (h0 : ∀ x, r 0 x ≠ r' 0 x → x = 0) (y : Fin 3) (hy : r 2 y ≠ r' 2 y) : y = 2 := by
  obtain ⟨x, hx, hp⟩ := sync_exact chainDep shift shift_local r r' hr hr' 2 y hy
  obtain ⟨z, hp1, hzy⟩ := PathN.succ_iff.mp hp
  obtain ⟨w, hp0, hwz⟩ := PathN.succ_iff.mp hp1
  have hxw : x = w := hp0
  have hx0 : x = 0 := h0 x hx
  have e1 : w.val + 1 = z.val := hwz
  have e2 : z.val + 1 = y.val := hzy
  have e0 : w.val = 0 := by rw [← hxw, hx0]; rfl
  exact Fin.ext (by show y.val = 2; omega)

/-- No `chainDep`-path leaves coordinate `2`. -/
theorem chain_path_from_two :
    ∀ (k : ℕ) (x y : Fin 3), ((fun T => Relation.Comp T chainDep)^[k] Eq) x y → x = 2 → y = 2
  | 0, x, y, h, hx => by
      have e : x = y := h
      rw [← e]; exact hx
  | k + 1, x, y, h, hx => by
      obtain ⟨z, hz, hd⟩ := PathN.succ_iff.mp h
      have hz2 : z = 2 := chain_path_from_two k x z hz hx
      have e : z.val + 1 = y.val := hd
      have hz2' : z.val = 2 := by rw [hz2]; rfl
      have := y.isLt
      omega

/-- **Consumer of `Cascade.Propagation.async_within` (schedules).**  Under any one common
schedule `Us`, a difference that is initially confined to coordinate `2` stays confined to
coordinate `2` at every step: nothing reads coordinate `2`.  (Under the synchronous schedule it
vanishes after one step by `det_runs_bound`; under the empty schedule it persists — the
at-most-`n` region is the right bound, exactly as `async_exact_form_fails` says.) -/
theorem shift_scheduled_confined (Us : ℕ → Set (Fin 3)) [∀ k, DecidablePred (· ∈ Us k)]
    (r r' : ℕ → Fin 3 → Bool)
    (hr : ∀ k, r (k + 1) = (Us k).piecewise (shift (r k)) (r k))
    (hr' : ∀ k, r' (k + 1) = (Us k).piecewise (shift (r' k)) (r' k))
    (h0 : ∀ x, r 0 x ≠ r' 0 x → x = 2) (n : ℕ) (y : Fin 3) (hy : r n y ≠ r' n y) : y = 2 := by
  obtain ⟨k, _, x, hx, hp⟩ :=
    async_within chainDep shift shift_local Us r r' hr hr' n (show y ∈ {y | r n y ≠ r' n y} from hy)
  exact chain_path_from_two k x y hp (h0 x hx)

/-- The persistence half of the previous remark, concretely: under the empty schedule the
difference at coordinate `2` is still there after one step, although its one-step
`chainDep`-image is empty. -/
theorem shift_empty_schedule_persists :
    (∅ : Set (Fin 3)).piecewise (shift ![false, false, true]) ![false, false, true] 2 ≠
      (∅ : Set (Fin 3)).piecewise (shift ![false, false, false]) ![false, false, false] 2 ∧
    (2 : Fin 3) ∉ {y | ∃ x ∈ {x : Fin 3 | x = 2}, chainDep x y} := by
  refine ⟨by simp, ?_⟩
  rintro ⟨x, hx, hd⟩
  have hx' : x = 2 := hx
  have e : x.val + 1 = (2 : Fin 3).val := hd
  rw [hx'] at e
  exact absurd e (by decide)

/-- **Consumer of `Cascade.Propagation.coherent_runs` (relational runs).**  Read the shift as a
one-step relation.  For every three-step run `r` of it and every other start `c'` there is a
three-step run from `c'` that ends in the same configuration as `r`. -/
theorem shift_relational_runs_merge (r : ℕ → Fin 3 → Bool) (c' : Fin 3 → Bool)
    (hrun : IsRun (fun _ c d => d = shift c) 3 r) :
    ∃ r' : ℕ → Fin 3 → Bool, r' 0 = c' ∧ IsRun (fun _ c d => d = shift c) 3 r' ∧ r' 3 = r 3 := by
  obtain ⟨r', h0, hrun', hb⟩ :=
    coherent_runs (fun _ => chainDep) (fun _ c d => d = shift c)
      (fun _ => fn_coherent (D := chainDep) shift_local) r c' 3 hrun
  refine ⟨r', h0, hrun', ?_⟩
  funext y
  by_contra hy
  have h := hb 3 le_rfl (show y ∈ {y | r 3 y ≠ r' 3 y} from fun e => hy e.symm)
  obtain ⟨x₂, ⟨x₁, ⟨x₀, _, h01⟩, h12⟩, h2y⟩ := h
  have e1 : x₀.val + 1 = x₁.val := h01
  have e2 : x₁.val + 1 = x₂.val := h12
  have e3 : x₂.val + 1 = y.val := h2y
  have := y.isLt
  omega

/-- **The parity triple (FUTURE_PLANNING "rejoining views").**  The even-parity triples have
all three pair projections full and exclude `(0, 0, 1)`.  In Part X this is
`Cascade.Propagation.Joint.Rpar 2`: matching on every two unaffected coordinates
(`rpar_kmatch`) without coherent matching (`rpar_not_coherent`). -/
theorem parity_triple :
    ((∀ a b : Bool, ∃ c, xor (xor a b) c = false) ∧ (∀ a c : Bool, ∃ b, xor (xor a b) c = false) ∧
        (∀ b c : Bool, ∃ a, xor (xor a b) c = false) ∧ ¬ xor (xor false false) true = false) ∧
      Joint.KMatch ⊥ (Joint.Rpar 2) 2 ∧ ¬ CoherentMatch ⊥ (Joint.Rpar 2) :=
  ⟨by decide, Joint.rpar_kmatch 2, Joint.rpar_not_coherent 2⟩

/-- The eventually-false-sequence example of the same planning note is
`Cascade.Propagation.Joint.Rinf`: matching on every finite set, not coherent, and the failure
is one of closedness (`Cascade.Propagation.Compactness.closed_needed`). -/
theorem eventually_false_example :
    Joint.FinMatch (fun (_ _ : ℕ) => False) Joint.Rinf ∧
      ¬ CoherentMatch (fun (_ _ : ℕ) => False) Joint.Rinf ∧
      ¬ (∀ c, Compactness.ClosedSet {d | Joint.Rinf c d}) :=
  ⟨Joint.rinf_finMatch, Joint.rinf_not_coherent, Compactness.closed_needed.2.2.1⟩

/-! ## §2  Part IX applications on concrete instances -/

section KeyLevelsConsumer
open Cascade.KeyLevels

/-- A before/after observation: a case is a pair (value before, value after); the key `false`
reads the value before, the key `true` the value after; the question asks for the value before. -/
def prePost : KeyedObservation :=
  ⟨Bool × Bool, Bool, Bool, Bool, fun w k => if k then w.2 else w.1, fun w => w.1⟩

/-- The criterion that reads the `false` key. -/
def readPre : (Bool → Option Bool) → Bool := fun rec => (rec false).getD false

/-- **Consumer of `Cascade.KeyLevels.closes_of_correct` and `closes_somewhere_iff_full`.**
The level that reads only the "before" key carries a correct criterion, so the complete level
determines the answer. -/
theorem prePost_pre_level_correct :
    Correct prePost (id : Bool × Bool → Bool × Bool) (fun k => !k) readPre := by
  intro i
  rfl

theorem prePost_full_closes :
    Determines (id : Bool × Bool → Bool × Bool) (readAt prePost.obs ⊤) prePost.ans :=
  (closes_somewhere_iff_full prePost id).mp
    ⟨_, closes_of_correct prePost id _ readPre prePost_pre_level_correct⟩

/-- **Consumer of `Cascade.KeyLevels.every_criterion_errs`.**  At the level that reads only the
"after" key, no criterion whatever computes the value before: two cases with the same value
after and different values before have the same record. -/
theorem prePost_post_level_errs (c : (Bool → Option Bool) → Bool) :
    ¬ Correct prePost (id : Bool × Bool → Bool × Bool) (fun k => k) c := by
  refine every_criterion_errs prePost id _ ?_ c
  intro h
  have hrec : readAt prePost.obs (fun k => k) (id (true, false)) =
      readAt prePost.obs (fun k => k) (id (false, false)) := by
    funext k
    cases k <;> rfl
  exact Bool.noConfusion (h hrec)

/-- Three cases read at three keys (the recorded readings `000`, `110`, `101`), with answers
`0, 1, 1` (the FUTURE_PLANNING "necessary observations" example). -/
abbrev threeReadings : KeyedObservation :=
  ⟨Fin 3, Fin 3, Bool, Bool,
   fun w k => decide ((w = 1 ∧ (k = 0 ∨ k = 1)) ∨ (w = 2 ∧ (k = 0 ∨ k = 2))),
   fun w => decide (w ≠ 0)⟩

/-- **Consumer of `Cascade.KeyLevels` levels: inclusion-minimal is not minimum-cardinality.**
The one-key level `{0}` closes; so does the two-key level `{1, 2}`, and neither of its one-key
sublevels `{1}`, `{2}` closes.  So `{1, 2}` is an inclusion-minimal closing level with two keys
although a one-key closing level exists. -/
theorem threeReadings_minimal_not_minimum :
    Determines (id : Fin 3 → Fin 3)
        (readAt threeReadings.obs (fun k : Fin 3 => decide (k = 0))) threeReadings.ans ∧
    Determines (id : Fin 3 → Fin 3)
        (readAt threeReadings.obs (fun k : Fin 3 => decide (k ≠ 0))) threeReadings.ans ∧
    ¬ Determines (id : Fin 3 → Fin 3)
        (readAt threeReadings.obs (fun k : Fin 3 => decide (k = 1))) threeReadings.ans ∧
    ¬ Determines (id : Fin 3 → Fin 3)
        (readAt threeReadings.obs (fun k : Fin 3 => decide (k = 2))) threeReadings.ans := by
  unfold Determines Function.FactorsThrough readAt
  decide

/-- With `closes_mono`: the complete level closes because the one-key level does. -/
theorem threeReadings_full_closes :
    Determines (id : Fin 3 → Fin 3) (readAt threeReadings.obs ⊤) threeReadings.ans :=
  closes_mono threeReadings id (S := fun k : Fin 3 => decide (k = 0)) (fun _ => Bool.le_true _)
    threeReadings_minimal_not_minimum.1

end KeyLevelsConsumer

section ValueInUseConsumer
open Cascade.ValueInUse

/-- A numeric kind: values and bases are naturals, a basis supports the values not above it. -/
abbrev capKind : Kind := ⟨ℕ, ℕ, ℕ, fun b v => v ≤ b, id⟩

/-- Declared `5` on basis `3`. -/
def declaredOver : ValueUseCase capKind := ⟨some 2, 3, some 5, none⟩

/-- Silent, default `5`, on basis `3`. -/
def defaultOver : ValueUseCase capKind := ⟨some 2, 3, none, some 5⟩

/-- **Consumer of `Cascade.ValueInUse.declared_is_used` and `warrant_ignores_declaration`.**
The declared case has `WarrantLoss`; the silent case has the same verdict (transferred by
`warrant_ignores_declaration`, not recomputed) and in addition `CheckLoss`, which the declared
case lacks; neither is `NoValueInUse`. -/
theorem capKind_modes :
    WarrantLoss declaredOver ∧ WarrantLoss defaultOver ∧
      CheckLoss defaultOver ∧ ¬ CheckLoss declaredOver ∧
      ¬ NoValueInUse declaredOver ∧ ¬ NoValueInUse defaultOver := by
  have hu : used declaredOver = some 5 := declared_is_used declaredOver 5 rfl
  have hw : WarrantLoss declaredOver := ⟨5, hu, by decide⟩
  refine ⟨hw, (warrant_ignores_declaration declaredOver defaultOver rfl rfl).mp hw,
    ⟨⟨5, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨_, h⟩
    exact absurd h (by simp [inspect, declaredOver])
  · intro h
    exact absurd (hu.symm.trans h) (by simp)
  · intro h
    exact absurd h (by simp [NoValueInUse, used, defaultOver])

end ValueInUseConsumer

section SignConventionConsumer
open Cascade.SignConvention

/-- **Consumer of `Cascade.SignConvention.netMeaning`: the order of the two stages is part of
the content.**  Exchanging the stage of the transfer and the stage of the flux changes the net
meaning (the monolith states only that it is invisible to the coarse meaning,
`coarse_transformations_trivial`).  Order is carried as a datum of the case, by two stage
numbers; nothing else in Part IX orders anything. -/
theorem swapOccurrenceStages_changes_netMeaning :
    netMeaning ∘ swapOccurrenceStages ≠ netMeaning := by
  intro h
  have := congrArg (fun c => c.xferFirst) (congrFun h twoBearerCase)
  revert this
  decide

end SignConventionConsumer

section RefusedEventConsumer
open Cascade.RefusedEvent

/-- Appending the later input `evU` to the extra events is semiconjugated by the ledger to one
ledger step: the ledger is a fold. -/
theorem ledger_semiconj_append :
    Function.Semiconj RefusedEvent.S (fun extra : List Ev => extra ++ [evU])
      (fun l => RefusedEvent.step l evU) := by
  intro extra
  simp [RefusedEvent.S, List.foldl_append]

/-- **Consumer of `Cascade.RefusedEvent.F_not_determines` together with
`Cascade.ChangePreservation.recordTracks_of_semiconj`.**  On the two-case family the ledger
*tracks* the change "append the later input" (the ledger after is a function of the ledger
before), and yet the ledger does not determine the full-log outcome of that same input.  So
`RecordTracks` for a change does not make the record sufficient for a question about how the
change was admitted: Part IX's `RecordTracks` and the refused-event failure coexist on one
instance. -/
theorem ledger_tracks_append_yet_outcome_not_determined :
    RecordTracks RefusedEvent.family RefusedEvent.S (fun extra : List Ev => extra ++ [evU]) ∧
      ¬ Determines RefusedEvent.family RefusedEvent.S RefusedEvent.F :=
  ⟨recordTracks_of_semiconj _ _ _ _ ledger_semiconj_append, F_not_determines⟩

/-- The ledgers after the later input are in fact equal in the two cases (both tracked from the
equal ledgers before), while the full-log outcomes differ. -/
theorem ledger_after_equal_outcome_differs :
    RefusedEvent.S (H0 ++ [evU]) = RefusedEvent.S (H1 ++ [evU]) ∧
      RefusedEvent.F H0 ≠ RefusedEvent.F H1 := by
  refine ⟨?_, F_ne⟩
  have h := (recordTracks_of_semiconj RefusedEvent.family RefusedEvent.S
    (fun extra : List Ev => extra ++ [evU]) _ ledger_semiconj_append)
  exact @h false true S_H0_eq_S_H1

end RefusedEventConsumer

/-! ## §3  Part IX record/update as "the field after is the image of the field before" -/

section FieldBridge

universe u v w x
variable {I : Type x} {X : Type u} {C : Type v} {A : Type w}

/-- **Bridge (answers).**  With a semiconjugacy `V` and an answer map `q` (`q ∘ ρ = Q`), the set
of answers after the change is the `(q ∘ V)`-image of the set of present records.  From
`Cascade.ChangePreservation.answer_after_update`. -/
theorem answer_field_after (ι : I → X) (ρ : X → C) (Q : X → A) (U : X → X) (V : C → C)
    (q : C → A) (hV : Function.Semiconj ρ U V) (hq : q ∘ ρ = Q) :
    Set.range (fun i => Q (U (ι i))) = (q ∘ V) '' Set.range (fun i => ρ (ι i)) := by
  have key : ∀ x, q (V (ρ x)) = Q (U x) := fun x =>
    congrFun (answer_after_update ρ Q U V q hV hq) x
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨ρ (ι i), ⟨i, rfl⟩, key (ι i)⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (key (ι i)).symm⟩

/-- **Bridge (records).**  If the record semiconjugates the change `U` to `V`, then over any
family the set of records after the change is the `V`-image of the set of present records.
This is `answer_field_after` for the question "the record itself" (`Q = ρ`, `q = id`), i.e.
`Cascade.ChangePreservation.answer_after_update ρ ρ U V id`. -/
theorem record_field_after (ι : I → X) (ρ : X → C) (U : X → X) (V : C → C)
    (hV : Function.Semiconj ρ U V) :
    Set.range (fun i => ρ (U (ι i))) = V '' Set.range (fun i => ρ (ι i)) :=
  answer_field_after ι ρ ρ U V id hV rfl

/-- **Bridge from `RecordTracks` alone (family-relative).**  If the record tracks the change on
the family and the record type is inhabited, some map `V` of records carries the present record
field onto the record field after the change — but `V` is only fixed on the records that occur
in the family.  Uses `Cascade.AnswerKey.hasAnswerKey_iff_of_determines`. -/
theorem record_field_after_of_recordTracks [Nonempty C] (ι : I → X) (ρ : X → C) (U : X → X)
    (h : RecordTracks ι ρ U) :
    ∃ V : C → C, (∀ i, ρ (U (ι i)) = V (ρ (ι i))) ∧
      Set.range (fun i => ρ (U (ι i))) = V '' Set.range (fun i => ρ (ι i)) := by
  have hk : HasAnswerKey ι ρ (ρ ∘ U) :=
    (hasAnswerKey_iff_of_determines ι ρ (ρ ∘ U) h).mpr (Or.inr inferInstance)
  obtain ⟨V, hVi⟩ := hk
  refine ⟨V, hVi, ?_⟩
  ext c
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨ρ (ι i), ⟨i, rfl⟩, (hVi i).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, hVi i⟩

/-- **The premise is needed.**  For the monolith's `Quad` witness, the coarse record after the
change is the image of the present coarse record under *no* map: the tracking premise of the
bridge fails.  From `Cascade.ChangePreservation.no_function_of_record_of_pair`. -/
theorem quad_coarse_record_not_an_image :
    ¬ ∃ V : Bool × Bool → Bool × Bool, Quad.coarse ∘ Quad.update = V ∘ Quad.coarse :=
  no_function_of_record_of_pair Quad.coarse (Quad.coarse ∘ Quad.update)
    (x := Quad.recA) (y := Quad.recB) Quad.pair_same_coarse (by decide)

/-- …although the two field *sets* can still coincide with an image: equality of fields is
weaker than tracking.  On all sixteen cases the coarse record field after the change is the
identity image of the present field (both are all of `Bool × Bool`).  So a field-level
"next field = image of present field" statement does not recover `RecordTracks`. -/
theorem quad_fields_coincide_without_tracking :
    Set.range (fun x : Quad => Quad.coarse (Quad.update x)) =
        id '' Set.range (fun x : Quad => Quad.coarse x) ∧
      ¬ RecordTracks (id : Quad → Quad) Quad.coarse Quad.update := by
  refine ⟨?_, Quad.update_not_determined⟩
  have h1 : Set.range (fun x : Quad => Quad.coarse (Quad.update x)) = Set.univ := by
    ext ⟨u, w⟩
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine ⟨⟨u, w, true, true⟩, ?_⟩
    cases u <;> cases w <;> rfl
  have h2 : Set.range (fun x : Quad => Quad.coarse x) = Set.univ := by
    ext ⟨u, w⟩
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine ⟨⟨u, w, true, true⟩, ?_⟩
    cases u <;> cases w <;> rfl
  rw [h1, h2, Set.image_id]

/-! ### Repeated changes (FUTURE_PLANNING "the record needed … across finite command sequences") -/

/-- **Consumer of `recordTracks_of_semiconj` for repeated changes.**  A record that
semiconjugates one change tracks every finite repetition of it, including the empty one, on
every family; the answer after `n` changes is `q ∘ V^[n]` of the present record. -/
theorem recordTracks_iterate (ι : I → X) (ρ : X → C) (U : X → X) (V : C → C)
    (hV : Function.Semiconj ρ U V) (n : ℕ) : RecordTracks ι ρ (U^[n]) :=
  recordTracks_of_semiconj ι ρ (U^[n]) (V^[n]) (hV.iterate_right n)

theorem answer_after_iterate (ρ : X → C) (Q : X → A) (U : X → X) (V : C → C) (q : C → A)
    (hV : Function.Semiconj ρ U V) (hq : q ∘ ρ = Q) (n : ℕ) :
    q ∘ V^[n] ∘ ρ = Q ∘ U^[n] :=
  answer_after_update ρ Q (U^[n]) (V^[n]) q (hV.iterate_right n) hq

/-- **The four-state cycle.**  States `0 → 1 → 2 → 3 → 0`, record "is the state `0`".
States `1` and `2` have the same record now and after one advance, and different records after
two.  Hence the record tracks neither one advance (witness `2, 3`) nor two (witness `1, 2`):
tracking one step is not inherited from agreement "now and after one step" on a pair, and a
record that is to answer after every finite sequence must separate `1` from `2` now. -/
theorem four_cycle_separates_after_two :
    let U : Fin 4 → Fin 4 := fun x => x + 1
    let ρ : Fin 4 → Bool := fun x => decide (x = 0)
    ρ 1 = ρ 2 ∧ ρ (U 1) = ρ (U 2) ∧ ρ (U (U 1)) ≠ ρ (U (U 2)) ∧
      ¬ RecordTracks (id : Fin 4 → Fin 4) ρ U ∧ ¬ RecordTracks (id : Fin 4 → Fin 4) ρ (U ∘ U) := by
  intro U ρ
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · exact not_determined_of_pair id ρ (ρ ∘ U) (i := 2) (j := 3) (by decide) (by decide)
  · exact not_determined_of_pair id ρ (ρ ∘ (U ∘ U)) (i := 1) (j := 2) (by decide) (by decide)

end FieldBridge

end Cascade.Port.V3

section AxiomAudit
open Cascade.Port.V3
#print axioms shift_runs_agree_at_three
#print axioms shift_difference_at_two
#print axioms shift_scheduled_confined
#print axioms shift_empty_schedule_persists
#print axioms shift_relational_runs_merge
#print axioms parity_triple
#print axioms eventually_false_example
#print axioms prePost_full_closes
#print axioms threeReadings_minimal_not_minimum
#print axioms threeReadings_full_closes
#print axioms prePost_post_level_errs
#print axioms capKind_modes
#print axioms swapOccurrenceStages_changes_netMeaning
#print axioms ledger_tracks_append_yet_outcome_not_determined
#print axioms ledger_after_equal_outcome_differs
#print axioms record_field_after
#print axioms answer_field_after
#print axioms record_field_after_of_recordTracks
#print axioms recordTracks_iterate
#print axioms answer_after_iterate
#print axioms four_cycle_separates_after_two
#print axioms quad_coarse_record_not_an_image
#print axioms quad_fields_coincide_without_tracking
end AxiomAudit
