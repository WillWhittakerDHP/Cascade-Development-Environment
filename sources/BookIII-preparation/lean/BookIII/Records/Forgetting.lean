import BookIII.Furnace.Field
import BookIII.Time.Rate

/-!
# BookIII.Records.Forgetting — forgetting history, time or order: what factors, and whether completions expand

Each projection of a history is a view of Book I; the questions it answers are those that factor through it
(`Cascade.Family.field_view`), and reading an old question on the richer cases is conservative exactly when
every old completion has an expansion (`Cascade.Family.expand_field`, `expand_cover_iff`).

**Forgetting the history: endpoints.**  `endpointFamily D a c` is the old completions (pairs joined by a run).
* `endpoints_image`: when every typed step is an event and every event has a label, the endpoint pairs of
  histories are exactly the old completions; `endpoint_question_field`: every question about endpoints has the
  same field on histories.
* `histories_cover`: under label coverage every old completion expands to a history, so
  `expand_endpoints_field` — reading an endpoint question on (endpoint, history) pairs changes nothing.
* `Unlabelled.coverage_fails`: without label coverage an old completion has no expansion and a possibility
  silently disappears (the field of "did the present change" shrinks from two answers to one).
* An interior question does not factor through endpoints: `Cascade.Time.Basin.endsAndLog_underdetermined`.

**Forgetting the stamps: the untimed log.**  `untimed_log_field`: on the furnace family, the histories whose
operation sequence is "attempt, ignite" fire for every duration from `0` to `15`.

**Forgetting the order at a stamp.**  `Cascade.History.Furnace.field_at_four`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cascade.Record

open ASIMath ASIMath.Inquiry Cascade.Answer Cascade.Family

/-! ## Endpoints -/

section Endpoints
variable {T V O : Type} [LE T] [Std.IsLinearOrder T] {D : Dyn T V} {Ev : O → V → V → Prop}

/-- **The old completions**: pairs of presents joined by a run over `[a, c]`. -/
def endpointFamily (D : Dyn T V) (a c : T) : Set (V × V) := {e | Run D a c e.1 e.2}

/-- A history is a run between its endpoints, when every typed step is an event. -/
theorem run_of_hist (hEv : ∀ o x y, Ev o x y → D.E x y) :
    ∀ {a c : T} {x y : V}, Hist D Ev a c x y → Run D a c x y
  | _, _, _, _, Hist.done a _ hx => Run.unit_of_valid hx a
  | _, _, _, _, Hist.seg _ hab hp hx rest => hx ▸ Run.seq (Run.seg hab hp) (run_of_hist hEv rest)
  | _, _, _, _, Hist.evt o hE rest => Run.seq (Run.ev (hEv o _ _ hE)) (run_of_hist hEv rest)

/-- **The endpoint pairs of histories are exactly the old completions**, when every typed step is an event
and every event has a label. -/
theorem endpoints_image (hEv : ∀ o x y, Ev o x y → D.E x y) (hcov : ∀ x y, D.E x y → ∃ o, Ev o x y) (a c : T) :
    HistCase.endpoints '' (Set.univ : Set (HistCase D Ev a c)) = endpointFamily D a c := by
  ext e
  constructor
  · rintro ⟨h, -, rfl⟩
    exact run_of_hist hEv h.hist
  · intro he
    obtain ⟨h⟩ := hist_of_run hcov he
    exact ⟨⟨e.1, e.2, h⟩, trivial, rfl⟩

/-- **Every question about endpoints keeps its field on histories.** -/
theorem endpoint_question_field {A : Type} (hEv : ∀ o x y, Ev o x y → D.E x y)
    (hcov : ∀ x y, D.E x y → ∃ o, Ev o x y) (a c : T) (q : V × V → A) :
    Field (Set.univ : Set (HistCase D Ev a c)) (fun h => q h.endpoints) = Field (endpointFamily D a c) q := by
  rw [field_view (α := HistCase.endpoints) (q' := q) (fun _ _ => rfl), endpoints_image hEv hcov]

/-- The histories over an endpoint pair: its expansions. -/
def historiesOver (D : Dyn T V) (Ev : O → V → V → Prop) (a c : T) (e : V × V) : Set (HistCase D Ev a c) :=
  {h | h.endpoints = e}

/-- **Under label coverage every old completion has an expansion.** -/
theorem histories_cover (hcov : ∀ x y, D.E x y → ∃ o, Ev o x y) (a c : T) :
    ∀ e ∈ endpointFamily D a c, (historiesOver D Ev a c e).Nonempty := fun e he => by
  obtain ⟨h⟩ := hist_of_run hcov he
  exact ⟨⟨e.1, e.2, h⟩, rfl⟩

/-- So reading an endpoint question on (endpoint, history) pairs is conservative. -/
theorem expand_endpoints_field {A : Type} (hcov : ∀ x y, D.E x y → ∃ o, Ev o x y) (a c : T) (q : V × V → A) :
    Field (expand (endpointFamily D a c) (historiesOver D Ev a c)) (q ∘ Prod.fst) =
      Field (endpointFamily D a c) q :=
  expand_field (histories_cover hcov a c) q

end Endpoints

/-! ## Coverage can fail -/

namespace Unlabelled

/-- A two-present dynamics over `ℕ`-time with one event, `false → true`, and constant segments. -/
def dyn : Dyn Nat Bool :=
  Dyn.ofFormation (fun _ => True) (ConstOn fun x : Bool => x) (fun x y => x = false ∧ y = true)
    (fun a x _ => constOn_unit _ a x) (fun _ => ⟨trivial, trivial⟩)

/-- No operation labels its event. -/
def NoEv : Empty → Bool → Bool → Prop := fun o _ _ => o.elim

/-- A history with no typed step keeps the present (segments are constant). -/
theorem hist_const : ∀ {a c : Nat} {x y : Bool}, Hist dyn NoEv a c x y → x = y
  | _, _, _, _, Hist.done _ _ _ => rfl
  | _, _, _, _, Hist.seg (b := b) p hab hp hx rest =>
    (hx.symm.trans (hp.2 b hab (tle_refl b)).symm).trans (hist_const rest)
  | _, _, _, _, Hist.evt o _ _ => o.elim

/-- **Coverage fails.**  The pair `(false, true)` is an old completion over `[0, 0]` with no history; and the
field of "did the present change" is `{false, true}` on the old completions and `{false}` on the expanded
family: a possibility has disappeared without any evidence against it. -/
theorem coverage_fails :
    (false, true) ∈ endpointFamily dyn 0 0 ∧ ¬ (historiesOver dyn NoEv 0 0 (false, true)).Nonempty ∧
      true ∈ Field (endpointFamily dyn 0 0) (fun e => e.1 != e.2) ∧
      true ∉ Field (expand (endpointFamily dyn 0 0) (historiesOver dyn NoEv 0 0))
        ((fun e : Bool × Bool => e.1 != e.2) ∘ Prod.fst) := by
  have hrun : (false, true) ∈ endpointFamily dyn 0 0 := Run.ev (D := dyn) ⟨rfl, rfl⟩
  refine ⟨hrun, ?_, ⟨(false, true), hrun, rfl⟩, ?_⟩
  · rintro ⟨⟨x, y, h⟩, he⟩
    have e1 : x = false := congrArg Prod.fst he
    have e2 : y = true := congrArg Prod.snd he
    have := hist_const h
    rw [e1, e2] at this
    exact Bool.noConfusion this
  · rintro ⟨⟨e, h⟩, ⟨-, hh⟩, hq⟩
    have he : h.endpoints = e := hh
    have hc := hist_const h.hist
    have hq' : (e.1 != e.2) = true := hq
    rw [← he] at hq'
    have : h.start = h.stop := hc
    simp [HistCase.endpoints, this] at hq'

end Unlabelled

/-! ## Forgetting the stamps -/

namespace Furnace

open ASIInterp.Dynamics.Furnace ASIInterp.Dynamics14.Furnace ASIInterp.Dynamics16.Furnace
open ASIMath.Duration Cascade.History.Furnace

/-- Idle until `τ`; attempt and ignite at `τ`; firing from `τ` to `15`. -/
noncomputable def igniteAt (τ : ℝ) (h0 : 0 ≤ τ) (h15 : τ ≤ 15) : RCase :=
  ⟨s0, sR, hold s0_formed h0 (Hist.evt Op.attempt ev_attempt (Hist.evt Op.ignite ev_ignite
    (hold sR_formed h15 (Hist.done 15 sR sR_formed))))⟩

theorem igniteAt_ops (τ : ℝ) (h0 : 0 ≤ τ) (h15 : τ ≤ 15) :
    (igniteAt τ h0 h15).ops = [(τ, Op.attempt), (τ, Op.ignite)] := rfl

theorem igniteAt_firing (τ : ℝ) (h0 : 0 ≤ τ) (h15 : τ ≤ 15) : firingTime (igniteAt τ h0 h15) = 15 - τ := by
  rw [firingTime_eq_scan (show igniteAt τ h0 h15 ∈ family from rfl), igniteAt_ops]
  simp [Hist.logScan, burnerStep]

/-- The untimed log: the operations in order, without their stamps. -/
def untimedLog (h : RCase) : List Op := h.ops.map Prod.snd

/-- **Forgetting the stamps leaves the firing time completely open.**  Over the furnace histories whose
operations are "attempt, then ignite", the firing time takes every value from `0` to `15`. -/
theorem untimed_log_field :
    Field (restrict family fun h => untimedLog h = [Op.attempt, Op.ignite]) firingTime = Set.Icc 0 15 := by
  ext d
  constructor
  · rintro ⟨h, -, rfl⟩
    unfold firingTime dur
    split_ifs with hc
    · exact ⟨hc.choose_spec.nonneg, by linarith [hc.choose_spec.le_span]⟩
    · exact ⟨le_rfl, by norm_num⟩
  · rintro ⟨h0, h15⟩
    refine ⟨igniteAt (15 - d) (by linarith) (by linarith), ⟨rfl, rfl⟩, ?_⟩
    rw [igniteAt_firing]
    ring

end Furnace

end Cascade.Record
