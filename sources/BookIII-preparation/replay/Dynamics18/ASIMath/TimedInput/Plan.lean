import ASIMath.InputHistory
import ASIMath.Realization
import Mathlib.Tactic.Linarith

/-!
# ASIMath.TimedInput.Plan — finite input histories realized as timed runs through shared presents

STATUS: Candidate source of the isolated ASI extension (not accepted, not promoted; Cascade unchanged).
MathDev17 construction.  Real time (Mathlib `ℝ`, pinned `v4.35.0`); generic over an input-indexed account
`A : RMoore X Y`, a dynamics `D : Dyn ℝ V` and a retained description `π : V → K`.  No physics.

## The gap

`ASIMath.InputHistory` keeps a finite input word together with the matching intermediate states (`Hist`), but
carries no time.  `ASIMath.Run`/`Trace`/`Realization` keep timed pieces (segment profiles, event readouts) and
realize them from formed starts (`krun_lift`), but know nothing of an input word.  `hist_append_iff` and
`Run.seq` had the same *shape*; this file supplies the proved connection.

## The selected contract (`Plan`)

A `Plan A D π` is the explicit timing/realization contract for the steps of `A`:

* `enc : A.S → K` — the retained description that a discrete state *declares* at a step boundary (the value
  `π` must take on the timed present there).  It is a declared correspondence, not a derived one.
* `Ok t d s x s'` — the **timing contract**: the step `s —x→ s'` is scheduled to start at `t` and to last `d`.
  It is a separate premise from the step itself (input, permitted transition and elapsed duration have
  different jobs); a discrete step with no `Ok` schedule gets no timed realization.
* `pieces t d s x s'` — the timed retained pieces (segment profiles over intervals, events at instants) that
  the scheduled command supplies.  Events are boundary relations at one instant; durations are segments.
* `nonneg`, `chain` — a scheduled command lasts a nonnegative time and its pieces follow one another in time
  from `t` to `t + d` (`KChain`).
* `krun` — the **step-realization interface**: for an admissible step with an `Ok` schedule, the supplied
  pieces are a `KRun` of `D` from `enc s` to `enc s'` (each supplied segment profile is the trace of *some*
  `D`-segment, each event readout the projection of *some* `D`-event).  This is a hypothesis of the generic
  layer; `ASIMath.TimedInput.Feedback` *constructs* it from member data, a driver contract and admission
  (`Functional.ConnFits`, `exists_conn_seg`, `exists_conn_attach'`).  It is not a run per step from a given
  start: realization from a chosen start is derived below from `SegFit`/`EvFit` (`krun_lift`).

A schedule is a list of durations `ds`, one per step (`Sched`); the step `i` starts at `t + Σ_{j<i} d_j`.

## Results

* `TReal P t s r ds x y` — a **timed realization** of the history `r` from `s`: each step's pieces are realized
  by `D` (`Realizes`, profiles and readouts kept exactly) from the present the previous step ended in, and
  every junction present carries the declared description `enc` of the discrete state reached there.
* `treal_of_hist` (chosen-start realization): an admissible history with an `Ok` schedule is realized from
  EVERY formed present with the declared start description, under `SegFit`/`EvFit`.
* `TReal.run`: a timed realization is an actual `Run D t (t + Σ ds) x y`.
* `treal_append_iff`, `sched_append_iff`, `timed_append_iff`: composition and prefix cutting through the SAME
  intermediate state and the SAME junction present; `timed_cut_word` cuts at an input-prefix boundary.
* `treal_cut_time`, `realizes_seg_cut`: a cut *inside* one command's interval is a `Run.cut`; it keeps the
  retained profile value at the cut but splits no source word.
* `elapsed_append` (via `Rate.dur_add`), `sched_le_end`, `sched_lt_end`: the elapsed span is the declared
  total duration, durations compose additively, and a schedule with one positive duration has positive span.
* `TReal.realizes_flat`, `TReal.krun`, `TReal.tmach`, `TReal.brun`, `treal_lift`, `TReal.lift`,
  `TReal.junctions`, `TReal.continue`: the retained trace consequence (supplied profiles/readouts kept,
  trace-machine run, boundary run, chosen-start lifting of plan-generated and of arbitrary realizations, junction
  keys equal to the declared descriptions of the visited states, continuation via Cascade's `StepsLiftAtTargets`).
* `realizes_append`, `treal_unit_left_valid`, `treal_cut_in_step`: realization-level composition, the validity
  unit, and the in-command cut that keeps the retained value.

## Not claimed

That every history has a timed realization (only `Ok`-scheduled admissible ones with `krun` and fitting); that
`krun`, `SegFit`, `EvFit` hold for a given whole (the feedback layer proves them for its class); that a
realization is unique; that the input word can be recovered from an unlabelled run; anything about arbitrary
laws, asynchronous or rewired systems.  Zero-step histories still require a *formed* start (`TReal` at `[]`
asks `D.Φ x`); `Hist A s []` only says `A.adm s`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.TimedInput

open ASIMath ASIMath.RMoore

noncomputable section

/-! ## Facts about `Realizes` used below -/

section RealizesFacts

variable {V K : Type} {D : Dyn ℝ V} {π : V → K}

/-- The start of a realization is formed. -/
theorem Realizes.valid_start :
    ∀ {ms : List (KPiece ℝ K)} {x y : V}, Realizes D π ms x y → D.Φ x
  | [], _, _, h => h.2
  | KPiece.seg a b _ :: _, x, _, h => by
      obtain ⟨p, hab, hp, hpa, -, -⟩ := h
      rw [← hpa]
      exact D.formed hp a (le_refl a) hab
  | KPiece.evt _ _ _ :: _, _, _, h => by
      obtain ⟨z, hE, -, -, -⟩ := h
      exact (D.ev_valid hE).1

/-- The end of a realization is formed. -/
theorem Realizes.valid_end :
    ∀ {ms : List (KPiece ℝ K)} {x y : V}, Realizes D π ms x y → D.Φ y
  | [], x, y, h => by rw [← h.1]; exact h.2
  | KPiece.seg _ _ _ :: _, _, _, h => by
      obtain ⟨p, -, -, -, -, hR⟩ := h
      exact Realizes.valid_end hR
  | KPiece.evt _ _ _ :: _, _, _, h => by
      obtain ⟨z, -, -, -, hR⟩ := h
      exact Realizes.valid_end hR

/-- **Realizations compose through one shared present.** -/
theorem realizes_append :
    ∀ (ms₁ ms₂ : List (KPiece ℝ K)) (x y : V),
      Realizes D π (ms₁ ++ ms₂) x y ↔ ∃ z, Realizes D π ms₁ x z ∧ Realizes D π ms₂ z y
  | [], ms₂, x, y => by
      constructor
      · intro h
        exact ⟨x, ⟨rfl, Realizes.valid_start h⟩, h⟩
      · rintro ⟨z, ⟨rfl, -⟩, h⟩
        exact h
  | KPiece.seg a b q :: ms₁, ms₂, x, y => by
      constructor
      · intro h
        obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h
        obtain ⟨z, h1, h2⟩ := (realizes_append ms₁ ms₂ (p b) y).1 hR
        exact ⟨z, ⟨p, hab, hp, hpa, hag, h1⟩, h2⟩
      · rintro ⟨z, ⟨p, hab, hp, hpa, hag, h1⟩, h2⟩
        exact ⟨p, hab, hp, hpa, hag, (realizes_append ms₁ ms₂ (p b) y).2 ⟨z, h1, h2⟩⟩
  | KPiece.evt a k l :: ms₁, ms₂, x, y => by
      constructor
      · intro h
        obtain ⟨w, hE, hk, hl, hR⟩ := h
        obtain ⟨z, h1, h2⟩ := (realizes_append ms₁ ms₂ w y).1 hR
        exact ⟨z, ⟨w, hE, hk, hl, h1⟩, h2⟩
      · rintro ⟨z, ⟨w, hE, hk, hl, h1⟩, h2⟩
        exact ⟨w, hE, hk, hl, (realizes_append ms₁ ms₂ w y).2 ⟨z, h1, h2⟩⟩

/-- **A cut inside one segment piece.**  A realization whose first piece is a segment over `[a,b]` can be cut at
any `τ ∈ [a,b]`: the witness present `w` carries the supplied retained value `q τ`, the part before is a run of
`D`, and the part after realizes the *same* piece list with the first piece shortened to `[τ,b]` (same
profile).  No input word is split: this is a cut of the timed realization, not of the history. -/
theorem realizes_seg_cut {a b : ℝ} {q : ℝ → K} {ms : List (KPiece ℝ K)} {x y : V}
    (h : Realizes D π (KPiece.seg a b q :: ms) x y) {τ : ℝ} (h1 : a ≤ τ) (h2 : τ ≤ b) :
    ∃ w, π w = q τ ∧ Run D a τ x w ∧ Realizes D π (KPiece.seg τ b q :: ms) w y := by
  obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h
  refine ⟨p τ, hag τ h1 h2, ?_, ?_⟩
  · have := Run.seg h1 (D.L.mono (le_refl a) h1 h2 hp)
    rwa [hpa] at this
  · exact ⟨p, h2, D.L.mono h1 h2 (le_refl b) hp, rfl,
      fun t ht1 ht2 => hag t (le_trans h1 ht1) ht2, hR⟩

end RealizesFacts

/-! ## The contract -/

section Contract

variable {X Y V K : Type}

/-- **The selected timing and realization contract** for the steps of an input-indexed account `A`, against a
dynamics `D` over real time with retained description `π`.  See the module header for the job of each field. -/
structure Plan (A : RMoore X Y) (D : Dyn ℝ V) (π : V → K) where
  /-- the retained description declared by a discrete state at a step boundary -/
  enc : A.S → K
  /-- the timing contract: start `t`, duration `d`, pre-state, input, post-state -/
  Ok : ℝ → ℝ → A.S → X → A.S → Prop
  /-- the timed retained pieces supplied by a scheduled command -/
  pieces : ℝ → ℝ → A.S → X → A.S → List (KPiece ℝ K)
  /-- a scheduled command lasts a nonnegative time -/
  nonneg : ∀ {t d : ℝ} {s : A.S} {x : X} {s' : A.S}, Ok t d s x s' → 0 ≤ d
  /-- its pieces follow one another in time from `t` to `t + d` -/
  chain : ∀ {t d : ℝ} {s : A.S} {x : X} {s' : A.S}, Ok t d s x s' →
    KChain t (pieces t d s x s') (t + d)
  /-- the step-realization interface (base witnesses exist; discharged by the feedback layer) -/
  krun : ∀ {t d : ℝ} {s : A.S} {x : X} {s' : A.S}, A.adm s → A.step s x s' → A.adm s' →
    Ok t d s x s' → KRun D π (pieces t d s x s') (enc s) (enc s')

variable {A : RMoore X Y} {D : Dyn ℝ V} {π : V → K}

/-- **A schedule** for a history: one duration per step, each step `Ok` at its start time. -/
def Sched (P : Plan A D π) : ℝ → A.S → List (X × A.S) → List ℝ → Prop
  | _, _, [], [] => True
  | t, s, (x, s') :: r, d :: ds => P.Ok t d s x s' ∧ Sched P (t + d) s' r ds
  | _, _, [], _ :: _ => False
  | _, _, _ :: _, [] => False

/-- **A timed realization** of the history `r` from `s` on the schedule `ds` starting at `t`, from the present
`x` to the present `y`.  Every junction present carries the declared description of the state reached there,
and consecutive steps share that junction present. -/
def TReal (P : Plan A D π) : ℝ → A.S → List (X × A.S) → List ℝ → V → V → Prop
  | _, s, [], [], x, y => x = y ∧ D.Φ x ∧ π x = P.enc s
  | t, s, (u, s') :: r, d :: ds, x, y =>
      π x = P.enc s ∧ ∃ z, Realizes D π (P.pieces t d s u s') x z ∧ TReal P (t + d) s' r ds z y
  | _, _, [], _ :: _, _, _ => False
  | _, _, _ :: _, [], _, _ => False

/-- The supplied pieces of a whole schedule, concatenated. -/
def flat (P : Plan A D π) : ℝ → A.S → List (X × A.S) → List ℝ → List (KPiece ℝ K)
  | t, s, (u, s') :: r, d :: ds => P.pieces t d s u s' ++ flat P (t + d) s' r ds
  | _, _, _, _ => []

variable (P : Plan A D π)

@[simp] theorem sched_nil (t : ℝ) (s : A.S) : Sched P t s [] [] ↔ True := Iff.rfl

@[simp] theorem sched_cons (t d : ℝ) (s : A.S) (u : X) (s' : A.S) (r : List (X × A.S)) (ds : List ℝ) :
    Sched P t s ((u, s') :: r) (d :: ds) ↔ P.Ok t d s u s' ∧ Sched P (t + d) s' r ds := Iff.rfl

@[simp] theorem treal_nil (t : ℝ) (s : A.S) (x y : V) :
    TReal P t s [] [] x y ↔ x = y ∧ D.Φ x ∧ π x = P.enc s := Iff.rfl

@[simp] theorem treal_cons (t d : ℝ) (s : A.S) (u : X) (s' : A.S) (r : List (X × A.S)) (ds : List ℝ)
    (x y : V) :
    TReal P t s ((u, s') :: r) (d :: ds) x y ↔
      π x = P.enc s ∧ ∃ z, Realizes D π (P.pieces t d s u s') x z ∧ TReal P (t + d) s' r ds z y :=
  Iff.rfl

/-- A schedule has exactly one duration per step. -/
theorem sched_length : ∀ (r : List (X × A.S)) (ds : List ℝ) (t : ℝ) (s : A.S),
    Sched P t s r ds → r.length = ds.length
  | [], [], _, _, _ => rfl
  | (u, s') :: r, d :: ds, t, s, h => by
      simp only [List.length_cons, sched_length r ds (t + d) s' h.2]
  | [], _ :: _, _, _, h => h.elim
  | _ :: _, [], _, _, h => h.elim

/-- A timed realization has exactly one duration per step. -/
theorem treal_length : ∀ (r : List (X × A.S)) (ds : List ℝ) (t : ℝ) (s : A.S) (x y : V),
    TReal P t s r ds x y → r.length = ds.length
  | [], [], _, _, _, _, _ => rfl
  | (u, s') :: r, d :: ds, t, s, x, y, h => by
      obtain ⟨-, z, -, h'⟩ := h
      simp only [List.length_cons, treal_length r ds (t + d) s' z y h']
  | [], _ :: _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, h => h.elim

/-- **The ends of a timed realization are formed and carry the declared descriptions** of the start and of the
end state of the history. -/
theorem TReal.ends : ∀ {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V},
    TReal P t s r ds x y → D.Φ x ∧ D.Φ y ∧ π x = P.enc s ∧ π y = P.enc (endOf s r)
  | [], [], _, _, x, y, h => by
      obtain ⟨rfl, hx, he⟩ := h
      exact ⟨hx, hx, he, he⟩
  | (u, s') :: r, d :: ds, t, s, x, y, h => by
      obtain ⟨he, z, hR, h'⟩ := h
      obtain ⟨-, hy, -, hy'⟩ := TReal.ends h'
      exact ⟨Realizes.valid_start hR, hy, he, hy'⟩
  | [], _ :: _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, h => h.elim

end Contract

/-! ## Chosen-start realization -/

section Realize

variable {X Y V K : Type} {A : RMoore X Y} {D : Dyn ℝ V} {π : V → K} (P : Plan A D π)

/-- **One scheduled step, realized from a chosen start.**  From the step interface (`krun`) and specified-trace
fitting (`SegFit`/`EvFit`), an admissible `Ok`-scheduled step is realized from EVERY formed present carrying the
declared description of its pre-state, with every supplied segment profile and event readout kept, ending in
a present carrying the declared description of its post-state. -/
theorem step_realize (hs : SegFit D π) (he : EvFit D π) {t d : ℝ} {s : A.S} {u : X} {s' : A.S}
    (has : A.adm s) (hst : A.step s u s') (has' : A.adm s') (hok : P.Ok t d s u s')
    (x' : V) (hx' : D.Φ x') (hπ : π x' = P.enc s) :
    ∃ z, Realizes D π (P.pieces t d s u s') x' z ∧ π z = P.enc s' :=
  krun_lift hs he _ _ _ x' (P.krun has hst has' hok) hx' hπ

/-- **Chosen-start realization of a finite input history.**  An admissible history of `A` (`Hist`) with an
`Ok` schedule is realized by `D`, from EVERY formed present carrying the declared description of the start
state, step by step through shared junction presents.  The proof composes `step_realize` through the actual
end present of each realized step (not an independently possible endpoint). -/
theorem treal_of_hist (hs : SegFit D π) (he : EvFit D π) :
    ∀ (r : List (X × A.S)) (ds : List ℝ) (t : ℝ) (s : A.S), Hist A s r → Sched P t s r ds →
      ∀ x' : V, D.Φ x' → π x' = P.enc s → ∃ y, TReal P t s r ds x' y
  | [], [], _, _, _, _, x', hx', hπ => ⟨x', rfl, hx', hπ⟩
  | (u, s') :: r, d :: ds, t, s, hh, hsch, x', hx', hπ => by
      obtain ⟨has, hst, hr⟩ := (hist_cons A s u s' r).1 hh
      obtain ⟨hok, hsch'⟩ := hsch
      obtain ⟨z, hR, hz⟩ := step_realize P hs he has hst (hist_adm_start hr) hok x' hx' hπ
      obtain ⟨y, hy⟩ := treal_of_hist hs he r ds (t + d) s' hr hsch' z (Realizes.valid_end hR) hz
      exact ⟨y, hπ, z, hR, hy⟩
  | [], _ :: _, _, _, _, hsch, _, _, _ => hsch.elim
  | _ :: _, [], _, _, _, hsch, _, _, _ => hsch.elim

/-- **A timed realization is an actual run** of `D` over the declared span `[t, t + Σ ds]`. -/
theorem TReal.run : ∀ {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V},
    Sched P t s r ds → TReal P t s r ds x y → Run D t (t + ds.sum) x y
  | [], [], t, _, x, y, _, h => by
      obtain ⟨rfl, hx, -⟩ := h
      simpa using Run.unit_of_valid hx t
  | (u, s') :: r, d :: ds, t, s, x, y, hsch, h => by
      obtain ⟨hok, hsch'⟩ := hsch
      obtain ⟨-, z, hR, h'⟩ := h
      have r1 : Run D t (t + d) x z := realizes_run _ t (t + d) x z (P.chain hok) hR
      have r2 := TReal.run hsch' h'
      have e : t + (d :: ds).sum = t + d + ds.sum := by simp [add_assoc]
      rw [e]
      exact Run.seq r1 r2
  | [], _ :: _, _, _, _, _, hsch, _ => hsch.elim
  | _ :: _, [], _, _, _, _, hsch, _ => hsch.elim

/-- **The headline bridge.**  An admissible input history with an `Ok` schedule, started at a formed present
with the declared start description, is realized as an actual `Run` of `D` over its declared span, ending in a
formed present with the declared description of the history's end state; the realization `TReal` retains the
word, the junction presents and the supplied pieces. -/
theorem hist_timed_run (hs : SegFit D π) (he : EvFit D π) {r : List (X × A.S)} {ds : List ℝ} {t : ℝ}
    {s : A.S} (hh : Hist A s r) (hsch : Sched P t s r ds) (x' : V) (hx' : D.Φ x')
    (hπ : π x' = P.enc s) :
    ∃ y, TReal P t s r ds x' y ∧ Run D t (t + ds.sum) x' y ∧ D.Φ y ∧ π y = P.enc (endOf s r) := by
  obtain ⟨y, hy⟩ := treal_of_hist P hs he r ds t s hh hsch x' hx' hπ
  obtain ⟨-, hΦ, -, he'⟩ := TReal.ends P hy
  exact ⟨y, hy, TReal.run P hsch hy, hΦ, he'⟩

end Realize

/-! ## Composition and cutting through the same intermediate witnesses -/

section Compose

variable {X Y V K : Type} {A : RMoore X Y} {D : Dyn ℝ V} {π : V → K} (P : Plan A D π)

/-- **Schedules compose at the shared intermediate state and time.** -/
theorem sched_append_iff :
    ∀ (r₁ r₂ : List (X × A.S)) (ds₁ ds₂ : List ℝ) (t : ℝ) (s : A.S), r₁.length = ds₁.length →
      (Sched P t s (r₁ ++ r₂) (ds₁ ++ ds₂) ↔
        Sched P t s r₁ ds₁ ∧ Sched P (t + ds₁.sum) (endOf s r₁) r₂ ds₂)
  | [], r₂, [], ds₂, t, s, _ => by simp [endOf]
  | (u, s') :: r₁, r₂, d :: ds₁, ds₂, t, s, hl => by
      have hl' : r₁.length = ds₁.length := by simpa using hl
      have e : t + (d :: ds₁).sum = t + d + ds₁.sum := by simp [add_assoc]
      simp only [List.cons_append, sched_cons, endOf, e]
      rw [sched_append_iff r₁ r₂ ds₁ ds₂ (t + d) s' hl', and_assoc]
  | [], _, _ :: _, _, _, _, hl => by simp at hl
  | _ :: _, _, [], _, _, _, hl => by simp at hl

/-- **Timed realizations compose through ONE shared junction present** `z`, at the shared intermediate state
`endOf s r₁` and the shared time `t + Σ ds₁`. -/
theorem treal_append_iff :
    ∀ (r₁ r₂ : List (X × A.S)) (ds₁ ds₂ : List ℝ) (t : ℝ) (s : A.S) (x y : V), r₁.length = ds₁.length →
      (TReal P t s (r₁ ++ r₂) (ds₁ ++ ds₂) x y ↔
        ∃ z, TReal P t s r₁ ds₁ x z ∧ TReal P (t + ds₁.sum) (endOf s r₁) r₂ ds₂ z y)
  | [], r₂, [], ds₂, t, s, x, y, _ => by
      simp only [List.nil_append, List.sum_nil, add_zero, endOf, treal_nil]
      constructor
      · intro h
        obtain ⟨hx, -, he, -⟩ := TReal.ends P h
        exact ⟨x, ⟨rfl, hx, he⟩, h⟩
      · rintro ⟨z, ⟨rfl, -, -⟩, h⟩
        exact h
  | (u, s') :: r₁, r₂, d :: ds₁, ds₂, t, s, x, y, hl => by
      have hl' : r₁.length = ds₁.length := by simpa using hl
      have e : t + (d :: ds₁).sum = t + d + ds₁.sum := by simp [add_assoc]
      simp only [List.cons_append, treal_cons, endOf, e]
      constructor
      · rintro ⟨hx, z, hR, h⟩
        obtain ⟨w, h1, h2⟩ := (treal_append_iff r₁ r₂ ds₁ ds₂ (t + d) s' z y hl').1 h
        exact ⟨w, ⟨hx, z, hR, h1⟩, h2⟩
      · rintro ⟨w, ⟨hx, z, hR, h1⟩, h2⟩
        exact ⟨hx, z, hR, (treal_append_iff r₁ r₂ ds₁ ds₂ (t + d) s' z y hl').2 ⟨w, h1, h2⟩⟩
  | [], _, _ :: _, _, _, _, _, _, hl => by simp at hl
  | _ :: _, _, [], _, _, _, _, _, hl => by simp at hl

/-- **Joining at a genuinely shared junction.**  Two timed realizations join when the second starts at the
end state, end time and end present of the first. -/
theorem treal_join {r₁ r₂ : List (X × A.S)} {ds₁ ds₂ : List ℝ} {t t' : ℝ} {s m : A.S} {x z y : V}
    (h₁ : TReal P t s r₁ ds₁ x z) (hm : endOf s r₁ = m) (ht : t + ds₁.sum = t')
    (h₂ : TReal P t' m r₂ ds₂ z y) : TReal P t s (r₁ ++ r₂) (ds₁ ++ ds₂) x y := by
  subst hm ht
  exact (treal_append_iff P r₁ r₂ ds₁ ds₂ t s x y (treal_length P r₁ ds₁ t s x z h₁)).2 ⟨z, h₁, h₂⟩

/-- **The combined composition theorem.**  An admissible, scheduled, realized history over `r₁ ++ r₂` is exactly
an admissible, scheduled, realized history over `r₁` and one over `r₂` that share the intermediate discrete
state `endOf s r₁`, the intermediate time `t + Σ ds₁` and ONE junction present `z`. -/
theorem timed_append_iff (r₁ r₂ : List (X × A.S)) (ds₁ ds₂ : List ℝ) (t : ℝ) (s : A.S) (x y : V)
    (hl : r₁.length = ds₁.length) :
    (Hist A s (r₁ ++ r₂) ∧ Sched P t s (r₁ ++ r₂) (ds₁ ++ ds₂) ∧
        TReal P t s (r₁ ++ r₂) (ds₁ ++ ds₂) x y) ↔
      ∃ z, (Hist A s r₁ ∧ Sched P t s r₁ ds₁ ∧ TReal P t s r₁ ds₁ x z) ∧
        (Hist A (endOf s r₁) r₂ ∧ Sched P (t + ds₁.sum) (endOf s r₁) r₂ ds₂ ∧
          TReal P (t + ds₁.sum) (endOf s r₁) r₂ ds₂ z y) := by
  rw [hist_append_iff A r₁ r₂ s, sched_append_iff P r₁ r₂ ds₁ ds₂ t s hl,
    treal_append_iff P r₁ r₂ ds₁ ds₂ t s x y hl]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨s1, s2⟩, z, t1, t2⟩
    exact ⟨z, ⟨h1, s1, t1⟩, ⟨h2, s2, t2⟩⟩
  · rintro ⟨z, ⟨h1, s1, t1⟩, ⟨h2, s2, t2⟩⟩
    exact ⟨⟨h1, h2⟩, ⟨s1, s2⟩, z, t1, t2⟩

/-- **Left unit, list-data form**: `[] ++ r = r` and `[] ++ ds = ds` (a data equality, not a validity result). -/
theorem treal_unit_left (r : List (X × A.S)) (ds : List ℝ) (t : ℝ) (s : A.S) (x y : V) :
    TReal P t s ([] ++ r) ([] ++ ds) x y ↔ TReal P t s r ds x y := by simp

/-- **Left unit, validity form**: prefixing the empty realization (a formed present `z` carrying the declared start
description, joined to the rest through that same `z`) is exactly the realization of the rest. -/
theorem treal_unit_left_valid (r : List (X × A.S)) (ds : List ℝ) (t : ℝ) (s : A.S) (x y : V) :
    (∃ z, TReal P t s [] [] x z ∧ TReal P t s r ds z y) ↔ TReal P t s r ds x y := by
  have := treal_append_iff P [] r [] ds t s x y rfl
  simp only [List.nil_append, List.sum_nil, add_zero, endOf] at this
  exact this.symm

/-- **Right unit**: the end present of a timed realization carries the empty realization at the end state and
end time, and joining it changes nothing (list data `r ++ [] = r`, `ds ++ [] = ds`). -/
theorem treal_unit_right {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V}
    (h : TReal P t s r ds x y) :
    r ++ [] = r ∧ ds ++ [] = ds ∧ TReal P (t + ds.sum) (endOf s r) [] [] y y := by
  obtain ⟨-, hy, -, he⟩ := TReal.ends P h
  exact ⟨List.append_nil r, List.append_nil ds, rfl, hy, he⟩

/-- **Associativity**: the three-fold realization is valid exactly when each piece is realized from the
junction present, state and time the previous piece ended in.  (The data equality is `List.append_assoc`.) -/
theorem treal_append3_iff (r₁ r₂ r₃ : List (X × A.S)) (ds₁ ds₂ ds₃ : List ℝ) (t : ℝ) (s : A.S) (x y : V)
    (hl₁ : r₁.length = ds₁.length) (hl₂ : r₂.length = ds₂.length) :
    TReal P t s (r₁ ++ r₂ ++ r₃) (ds₁ ++ ds₂ ++ ds₃) x y ↔
      ∃ z w, TReal P t s r₁ ds₁ x z ∧ TReal P (t + ds₁.sum) (endOf s r₁) r₂ ds₂ z w ∧
        TReal P (t + ds₁.sum + ds₂.sum) (endOf (endOf s r₁) r₂) r₃ ds₃ w y := by
  have hl : (r₁ ++ r₂).length = (ds₁ ++ ds₂).length := by simp [hl₁, hl₂]
  rw [treal_append_iff P (r₁ ++ r₂) r₃ (ds₁ ++ ds₂) ds₃ t s x y hl]
  have e1 : t + (ds₁ ++ ds₂).sum = t + ds₁.sum + ds₂.sum := by simp [add_assoc]
  rw [e1, endOf_append]
  constructor
  · rintro ⟨w, h12, h3⟩
    obtain ⟨z, h1, h2⟩ := (treal_append_iff P r₁ r₂ ds₁ ds₂ t s x w hl₁).1 h12
    exact ⟨z, w, h1, h2, h3⟩
  · rintro ⟨z, w, h1, h2, h3⟩
    exact ⟨w, (treal_append_iff P r₁ r₂ ds₁ ds₂ t s x w hl₁).2 ⟨z, h1, h2⟩, h3⟩

/-- **Cut at an input-prefix boundary.**  If the declared word is `us ++ vs`, a scheduled realized history
splits, through ONE junction present `z` at the time `t + Σ (first |us| durations)`, into scheduled realized
histories whose words are exactly `us` and `vs`. -/
theorem timed_cut_word {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V} {us vs : List X}
    (hh : Hist A s r) (hsch : Sched P t s r ds) (hR : TReal P t s r ds x y) (hw : word r = us ++ vs) :
    ∃ z,
      (Hist A s (r.take us.length) ∧ word (r.take us.length) = us ∧
        Sched P t s (r.take us.length) (ds.take us.length) ∧
        TReal P t s (r.take us.length) (ds.take us.length) x z) ∧
      (Hist A (endOf s (r.take us.length)) (r.drop us.length) ∧ word (r.drop us.length) = vs ∧
        Sched P (t + (ds.take us.length).sum) (endOf s (r.take us.length)) (r.drop us.length)
          (ds.drop us.length) ∧
        TReal P (t + (ds.take us.length).sum) (endOf s (r.take us.length)) (r.drop us.length)
          (ds.drop us.length) z y) := by
  obtain ⟨h1, w1, h2, w2⟩ := hist_cut_word hh hw
  have hlen : r.length = ds.length := sched_length P r ds t s hsch
  have hl : (r.take us.length).length = (ds.take us.length).length := by simp [hlen]
  have er : r = r.take us.length ++ r.drop us.length := (List.take_append_drop _ _).symm
  have ed : ds = ds.take us.length ++ ds.drop us.length := (List.take_append_drop _ _).symm
  rw [er, ed] at hsch hR
  obtain ⟨s1, s2⟩ := (sched_append_iff P _ _ _ _ t s hl).1 hsch
  obtain ⟨z, t1, t2⟩ := (treal_append_iff P _ _ _ _ t s x y hl).1 hR
  exact ⟨z, ⟨h1, w1, s1, t1⟩, ⟨h2, w2, s2, t2⟩⟩

/-- **Cut at a time.**  A realized history can be cut at any time `τ` of its span through a formed witness
present (`Run.cut_witness`).  Unlike `timed_cut_word`, this does not split the source word: inside one command's
interval there is no discrete state at `τ`.  This form keeps only run-level information (the witness is a
cut of the derived run); `treal_cut_in_step` is the realization-level cut that keeps the retained value. -/
theorem treal_cut_time {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V}
    (hsch : Sched P t s r ds) (hR : TReal P t s r ds x y) {τ : ℝ} (h1 : t ≤ τ) (h2 : τ ≤ t + ds.sum) :
    ∃ w, D.Φ w ∧ Run D t τ x w ∧ Run D τ (t + ds.sum) w y :=
  (TReal.run P hsch hR).cut_witness h1 h2

/-- **Cut inside the first command's interval, at the realization level.**  If the first scheduled command
supplies a segment piece over `[a,b]` followed by pieces `ms`, its realization can be cut at any `τ ∈ [a,b]` through
the realization's OWN segment: the witness `w` carries the supplied retained value `q τ`, the part before is a run of
`D`, and from `w` the shortened piece list is realized up to the same junction present `z`, from which the rest of
the history is realized.  No source word is split.  (`timed_cut_word` reaches the `k`-th command first.) -/
theorem treal_cut_in_step {t d : ℝ} {s : A.S} {u : X} {s' : A.S} {r : List (X × A.S)} {ds : List ℝ}
    {x y : V} {a b : ℝ} {q : ℝ → K} {ms : List (KPiece ℝ K)}
    (hR : TReal P t s ((u, s') :: r) (d :: ds) x y) (hp : P.pieces t d s u s' = KPiece.seg a b q :: ms)
    {τ : ℝ} (h1 : a ≤ τ) (h2 : τ ≤ b) :
    ∃ w, π w = q τ ∧ Run D a τ x w ∧
      ∃ z, Realizes D π (KPiece.seg τ b q :: ms) w z ∧ TReal P (t + d) s' r ds z y := by
  obtain ⟨-, z, hz, hrest⟩ := hR
  rw [hp] at hz
  obtain ⟨w, hw, hrun, hz'⟩ := realizes_seg_cut hz h1 h2
  exact ⟨w, hw, hrun, z, hz', hrest⟩

end Compose

/-! ## Elapsed duration -/

section Duration

variable {X Y V K : Type} {A : RMoore X Y} {D : Dyn ℝ V} {π : V → K} (P : Plan A D π)

/-- The elapsed span of a schedule started at `t` is its total declared duration. -/
theorem elapsed_eq (t : ℝ) (ds : List ℝ) : (t + ds.sum) - t = ds.sum := by ring

/-- **Durations compose** along a prefix split (`Rate.dur_add` at the junction time). -/
theorem elapsed_append (t : ℝ) (ds₁ ds₂ : List ℝ) :
    (t + (ds₁ ++ ds₂).sum) - t = ((t + ds₁.sum) - t) + ((t + (ds₁ ++ ds₂).sum) - (t + ds₁.sum)) :=
  dur_add t (t + ds₁.sum) (t + (ds₁ ++ ds₂).sum)

/-- The second piece of a split lasts exactly its own declared total. -/
theorem elapsed_second (t : ℝ) (ds₁ ds₂ : List ℝ) :
    (t + (ds₁ ++ ds₂).sum) - (t + ds₁.sum) = ds₂.sum := by simp

/-- Every duration of an `Ok` schedule is nonnegative. -/
theorem sched_nonneg : ∀ {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S},
    Sched P t s r ds → ∀ d ∈ ds, 0 ≤ d
  | [], [], _, _, _, d, hd => by simp at hd
  | (u, s') :: r, e :: ds, t, s, hsch, d, hd => by
      obtain ⟨hok, hsch'⟩ := hsch
      rcases List.mem_cons.1 hd with rfl | hd
      · exact P.nonneg hok
      · exact sched_nonneg hsch' d hd
  | [], _ :: _, _, _, hsch, _, _ => hsch.elim
  | _ :: _, [], _, _, hsch, _, _ => hsch.elim

theorem sum_nonneg_of : ∀ (ds : List ℝ), (∀ d ∈ ds, 0 ≤ d) → 0 ≤ ds.sum
  | [], _ => by simp
  | d :: ds, h => by
      simp only [List.sum_cons]
      have := sum_nonneg_of ds (fun e he => h e (List.mem_cons_of_mem _ he))
      linarith [h d (List.mem_cons_self ..)]

theorem sum_pos_of : ∀ (ds : List ℝ), (∀ d ∈ ds, 0 ≤ d) → (∃ d ∈ ds, 0 < d) → 0 < ds.sum
  | [], _, ⟨d, hd, _⟩ => by simp at hd
  | d :: ds, h, ⟨e, he, hpos⟩ => by
      simp only [List.sum_cons]
      have h0 := sum_nonneg_of ds (fun e he => h e (List.mem_cons_of_mem _ he))
      rcases List.mem_cons.1 he with rfl | he
      · linarith
      · have := sum_pos_of ds (fun e he => h e (List.mem_cons_of_mem _ he)) ⟨e, he, hpos⟩
        linarith [h d (List.mem_cons_self ..)]

/-- A scheduled history ends no earlier than it starts. -/
theorem sched_le_end {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} (hsch : Sched P t s r ds) :
    t ≤ t + ds.sum := by
  have := sum_nonneg_of ds (sched_nonneg P hsch)
  linarith

/-- **Positive elapsed duration**: a schedule with one positive duration has a positive span. -/
theorem sched_lt_end {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} (hsch : Sched P t s r ds)
    (hpos : ∃ d ∈ ds, 0 < d) : t < t + ds.sum := by
  have := sum_pos_of ds (sched_nonneg P hsch) hpos
  linarith

end Duration

/-! ## The retained trace consequence -/

section Trace

variable {X Y V K : Type} {A : RMoore X Y} {D : Dyn ℝ V} {π : V → K} (P : Plan A D π)

/-- **The supplied pieces are kept exactly**: a timed realization realizes the concatenated supplied pieces of
the whole schedule (every segment profile and event readout), from `x` to `y`. -/
theorem TReal.realizes_flat : ∀ {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V},
    TReal P t s r ds x y → Realizes D π (flat P t s r ds) x y
  | [], [], _, _, x, y, h => by
      obtain ⟨rfl, hx, -⟩ := h
      exact ⟨rfl, hx⟩
  | (u, s') :: r, d :: ds, t, s, x, y, h => by
      obtain ⟨-, z, hR, h'⟩ := h
      exact (realizes_append _ _ x y).2 ⟨z, hR, TReal.realizes_flat h'⟩
  | [], _ :: _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, h => h.elim

/-- At the level of the retained description, a timed realization is a `KRun` of the supplied pieces from the
declared start description to the declared end description. -/
theorem TReal.krun {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V}
    (h : TReal P t s r ds x y) : KRun D π (flat P t s r ds) (P.enc s) (P.enc (endOf s r)) := by
  obtain ⟨-, -, hx, hy⟩ := TReal.ends P h
  have := realizes_krun _ x y (TReal.realizes_flat P h)
  rwa [hx, hy] at this

/-- The retained trace of a timed realization is a run of the **trace machine** `D.tmach π` from the declared
start description to the declared end description over the declared span. -/
theorem TReal.tmach (hs : SegFit D π) {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V}
    (hsch : Sched P t s r ds) (h : TReal P t s r ds x y) :
    Run (D.tmach π hs) t (t + ds.sum) (P.enc s) (P.enc (endOf s r)) := by
  obtain ⟨-, -, hx, hy⟩ := TReal.ends P h
  have := run_tmach hs (TReal.run P hsch h)
  rwa [hx, hy] at this

/-- The boundary-level run (`Interface.BRun`) of a timed realization, between the declared descriptions. -/
theorem TReal.brun {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V}
    (hsch : Sched P t s r ds) (h : TReal P t s r ds x y) :
    BRun D π t (t + ds.sum) (P.enc s) (P.enc (endOf s r)) := by
  obtain ⟨-, -, hx, hy⟩ := TReal.ends P h
  exact ⟨x, y, hx, hy, TReal.run P hsch h⟩

/-- **Chosen-start lifting of a realization.**  A timed realization from `x` transfers to EVERY formed present
with the same retained value, with the same history, schedule and supplied pieces (`SegFit`/`EvFit`, through
`krun_lift`), not from endpoint reachability. -/
theorem treal_lift (hs : SegFit D π) (he : EvFit D π) {r : List (X × A.S)} {ds : List ℝ} {t : ℝ}
    {s : A.S} {x y : V} (hh : Hist A s r) (hsch : Sched P t s r ds) (h : TReal P t s r ds x y)
    (x' : V) (hx' : D.Φ x') (hπ : π x' = π x) :
    ∃ y', TReal P t s r ds x' y' ∧ π y' = π y := by
  obtain ⟨-, -, hx, hy⟩ := TReal.ends P h
  obtain ⟨y', hy'⟩ := treal_of_hist P hs he r ds t s hh hsch x' hx' (hπ.trans hx)
  obtain ⟨-, -, -, hy''⟩ := TReal.ends P hy'
  exact ⟨y', hy', hy''.trans hy.symm⟩

/-- **Retained values at the junctions.**  There is a list of presents, one per visited state (start
included), from `x` to `y`, whose retained values are exactly the declared descriptions of the visited states.  The
statement records the keys only; it does not by itself link consecutive entries (the links through the realized
step pieces are `treal_cons`, `treal_append_iff`, `timed_cut_word`, which the proof follows). -/
theorem TReal.junctions : ∀ {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V},
    TReal P t s r ds x y →
      ∃ zs : List V, zs.map π = (visited s r).map P.enc ∧ zs.head? = some x ∧ zs.getLast? = some y
  | [], [], _, s, x, y, h => by
      obtain ⟨rfl, -, he⟩ := h
      exact ⟨[x], by simp [visited, he], rfl, rfl⟩
  | (u, s') :: r, d :: ds, t, s, x, y, h => by
      obtain ⟨he, z, -, h'⟩ := h
      obtain ⟨zs, hmap, hhd, hlast⟩ := TReal.junctions h'
      refine ⟨x :: zs, ?_, rfl, ?_⟩
      · have hv : visited s ((u, s') :: r) = s :: visited s' r := by simp [visited]
        rw [hv, List.map_cons, List.map_cons, hmap, he]
      · cases zs with
        | nil => simp at hhd
        | cons w ws => simpa [List.getLast?_cons_cons] using hlast
  | [], _ :: _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, h => h.elim

/-- **Continuation through Cascade's formed-relative interface.**  Under `SegFit`/`EvFit` the keyed timed trace
satisfies Cascade's `StepsLiftAtTargets` (`driven_backAtTargets`); read back through `contSufficient_iff_backAtTargets`, it
gives that the realized run from `x` is continued from EVERY formed `x'` with the same key: a run over the same
declared span ending with the same key.  Endpoint-key statement; the profile-level statement is `treal_lift`. -/
theorem TReal.continue (hs : SegFit D π) (he : EvFit D π) {r : List (X × A.S)} {ds : List ℝ}
    {t : ℝ} {s : A.S} {x y : V} (hsch : Sched P t s r ds) (h : TReal P t s r ds x y)
    (x' : V) (hx' : D.Φ x') (hπ : π x' = π x) :
    Cascade.Coarsening.RestrictedStepsLift.StepsLiftAtTargets (timedBoundary π) (RunRel D) ∧
      ∃ y', Run D t (t + ds.sum) x' y' ∧ π y' = P.enc (endOf s r) := by
  have hb := driven_backAtTargets hs he
  have hc : ContSufficient D π := (contSufficient_iff_backAtTargets D π).2 hb
  obtain ⟨-, -, -, hy⟩ := TReal.ends P h
  obtain ⟨y', hr, hy'⟩ := hc t (t + ds.sum) x x' y hx' hπ.symm (TReal.run P hsch h)
  exact ⟨hb, y', hr, hy'.trans hy⟩

/-- **Direct chosen-start lifting of ANY timed realization** (not only plan-generated ones): from its own realized
pieces (`realizes_krun`) and `SegFit`/`EvFit` (`krun_lift`), with no `Hist` or `Plan.krun` premise. -/
theorem TReal.lift (hs : SegFit D π) (he : EvFit D π) :
    ∀ {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y : V}, TReal P t s r ds x y →
      ∀ x' : V, D.Φ x' → π x' = π x → ∃ y', TReal P t s r ds x' y' ∧ π y' = π y
  | [], [], _, _, x, y, h, x', hx', hπ => by
      obtain ⟨rfl, -, he'⟩ := h
      exact ⟨x', ⟨rfl, hx', hπ.trans he'⟩, hπ⟩
  | (u, s') :: r, d :: ds, t, s, x, y, h, x', hx', hπ => by
      obtain ⟨he', z, hz, hrest⟩ := h
      obtain ⟨z', hz', hzπ⟩ := krun_lift hs he _ (π x) (π z) x' (realizes_krun _ x z hz) hx' hπ
      obtain ⟨y', hy', hyπ⟩ := TReal.lift hs he hrest z' (Realizes.valid_end hz') hzπ
      exact ⟨y', ⟨hπ.trans he', z', hz', hy'⟩, hyπ⟩
  | [], _ :: _, _, _, _, _, h, _, _, _ => h.elim
  | _ :: _, [], _, _, _, _, h, _, _, _ => h.elim

end Trace

end

end ASIMath.TimedInput
