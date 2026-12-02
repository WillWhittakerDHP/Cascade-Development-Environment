import ASIMath.TimedInput.Plan

/-!
# Cascade.Port.PlanFactor — schedule, existence of a realization, exposed profile (rows D16 / A-time)

Checked against the UNCHANGED historical tree (`current/replay/Dynamics18`); imports only the historical
`ASIMath.TimedInput.Plan`.  No `sorry`, no new axiom.

In `ASIMath.TimedInput.Plan` three things are separate objects:

* the **abstract schedule / word**: `Hist A s r` (word with its discrete states), `Sched P t s r ds`
  (one duration per step) and the pieces `flat P t s r ds` they supply — functions of `(t, s, r, ds)` only;
* the **existence of a realization**: `∃ y, TReal P t s r ds x y` (`treal_of_hist`, under `SegFit`/`EvFit`);
  the junction presents and the full segment profiles are bound existentially inside `TReal`/`Realizes`;
* the **exposed profile**: the key-level profile `q` of a supplied piece `KPiece.seg a b q`, which every
  realization reproduces on `[a, b]` (`Agree a b (π ∘ p) q`).

What is proved here, with the real declarations:

* `key_ends_factor`, `end_readout_factors`: the start key, the end key and any readout of the end key are the
  same for ALL realizations of one schedule (they are `P.enc s`, `P.enc (endOf s r)`): they factor through
  the abstract word.
* `span_factors`: the run of any realization is over `[t, t + Σ ds]`: the span factors through the schedule.
* `exposed_pieces_factor`: all realizations of one schedule realize the SAME exposed pieces.
* `exposed_value_factors`: at every instant of the first exposed segment the cut present of ANY realization
  has the exposed key value `q τ`: key-level readouts at instants factor through the exposed profile.
* `freePlan_two_ends`, `end_present_does_not_factor`: a plan with one schedule, one word, one exposed profile
  and one START PRESENT that has two realizations ending at different presents (`0` and `1`).  So a readout of
  the end present (or of the hidden profile) does not factor through schedule, word, exposed profile and
  start; existence of a realization fixes none of it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Cascade.Port.PlanFactor

open ASIMath ASIMath.RMoore ASIMath.TimedInput

noncomputable section

section Factor

variable {X Y V K : Type} {A : RMoore X Y} {D : Dyn ℝ V} {π : V → K} (P : Plan A D π)

/-- **Start and end keys factor through the word.**  Any two timed realizations of one history on one
schedule — whatever their presents — have the same start key and the same end key. -/
theorem key_ends_factor {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y x' y' : V}
    (h : TReal P t s r ds x y) (h' : TReal P t s r ds x' y') : π x = π x' ∧ π y = π y' := by
  obtain ⟨-, -, hx, hy⟩ := TReal.ends P h
  obtain ⟨-, -, hx', hy'⟩ := TReal.ends P h'
  exact ⟨hx.trans hx'.symm, hy.trans hy'.symm⟩

/-- Every readout of the end key is computed from the word alone. -/
theorem end_readout_factors {R : Type} (f : K → R) {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S}
    {x y : V} (h : TReal P t s r ds x y) : f (π y) = f (P.enc (endOf s r)) := by
  obtain ⟨-, -, -, hy⟩ := TReal.ends P h
  rw [hy]

/-- **The span factors through the schedule**: every realization is a run over `[t, t + Σ ds]`. -/
theorem span_factors {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y x' y' : V}
    (hsch : Sched P t s r ds) (h : TReal P t s r ds x y) (h' : TReal P t s r ds x' y') :
    Run D t (t + ds.sum) x y ∧ Run D t (t + ds.sum) x' y' :=
  ⟨TReal.run P hsch h, TReal.run P hsch h'⟩

/-- **All realizations of one schedule realize the same exposed pieces.** -/
theorem exposed_pieces_factor {r : List (X × A.S)} {ds : List ℝ} {t : ℝ} {s : A.S} {x y x' y' : V}
    (h : TReal P t s r ds x y) (h' : TReal P t s r ds x' y') :
    Realizes D π (flat P t s r ds) x y ∧ Realizes D π (flat P t s r ds) x' y' :=
  ⟨TReal.realizes_flat P h, TReal.realizes_flat P h'⟩

/-- **Key-level readouts at an instant factor through the exposed profile.**  If the first scheduled command
supplies the segment piece `[a, b]` with exposed profile `q`, then at every `τ ∈ [a, b]` every realization has
a cut present whose key is `q τ` — whichever hidden profile realizes it. -/
theorem exposed_value_factors {t d : ℝ} {s : A.S} {u : X} {s' : A.S} {r : List (X × A.S)} {ds : List ℝ}
    {x y : V} {a b : ℝ} {q : ℝ → K} {ms : List (KPiece ℝ K)}
    (hR : TReal P t s ((u, s') :: r) (d :: ds) x y) (hp : P.pieces t d s u s' = KPiece.seg a b q :: ms)
    {τ : ℝ} (h1 : a ≤ τ) (h2 : τ ≤ b) : ∃ w, π w = q τ ∧ Run D a τ x w := by
  obtain ⟨w, hw, hrun, -⟩ := treal_cut_in_step P hR hp h1 h2
  exact ⟨w, hw, hrun⟩

end Factor

/-! ## The end present and the hidden profile do not factor -/

/-- A dynamics on `ℝ` with every profile admissible and no event. -/
def freeDyn : Dyn ℝ ℝ where
  L := Throughout (fun _ => True)
  Φ := fun _ => True
  E := fun _ _ => False
  formed := fun _ _ _ _ => trivial
  unit := fun _ _ _ _ _ _ => trivial
  ev_valid := fun h => h.elim

/-- The one-state, one-input account. -/
def oneAcc : RMoore Unit Unit := ⟨Unit, fun _ => True, fun _ _ _ => True, fun _ => ()⟩

/-- A plan for it at the key that retains nothing: each step is one segment piece of nonnegative duration
with the (only) exposed profile. -/
def freePlan : Plan oneAcc freeDyn (fun _ : ℝ => ()) where
  enc := fun _ => ()
  Ok := fun _ d _ _ _ => 0 ≤ d
  pieces := fun t d _ _ _ => [KPiece.seg t (t + d) (fun _ => ())]
  nonneg := fun h => h
  chain := fun _ => ⟨rfl, rfl⟩
  krun := fun {t d _ _ _} _ _ _ hok =>
    ⟨by linarith, ⟨fun _ => 0, fun _ _ _ => trivial, fun _ _ _ => rfl⟩, rfl, rfl, ⟨0, trivial, rfl⟩⟩

/-- **One word, one schedule, one exposed profile, one start present — two end presents.**  The one-step
history on the schedule `[1]` from time `0` is admissible and scheduled, and is realized from the present `0`
both to the present `0` (constant hidden profile) and to the present `1` (hidden profile `τ ↦ τ`). -/
theorem freePlan_two_ends :
    Hist oneAcc () [((), ())] ∧ Sched freePlan 0 () [((), ())] [1] ∧
      TReal freePlan 0 () [((), ())] [1] 0 0 ∧ TReal freePlan 0 () [((), ())] [1] 0 1 := by
  refine ⟨⟨trivial, trivial, trivial⟩, ⟨(by norm_num : (0 : ℝ) ≤ 1), trivial⟩, ?_, ?_⟩
  · exact ⟨rfl, 0, ⟨fun _ => 0, by norm_num, fun _ _ _ => trivial, rfl, fun _ _ _ => rfl, rfl, trivial⟩,
      rfl, trivial, rfl⟩
  · exact ⟨rfl, 1, ⟨fun τ => τ, by norm_num, fun _ _ _ => trivial, rfl, fun _ _ _ => rfl,
      (by norm_num : (0 : ℝ) + 1 = 1), trivial⟩, rfl, trivial, rfl⟩

/-- **A readout of the end present does not factor** through word, schedule, exposed profile and start
present: no function of those data gives the end present of every realization. -/
theorem end_present_does_not_factor :
    ¬ ∃ e : ℝ, ∀ y : ℝ, TReal freePlan 0 () [((), ())] [1] 0 y → y = e := by
  rintro ⟨e, he⟩
  obtain ⟨-, -, h0, h1⟩ := freePlan_two_ends
  have e0 := he 0 h0
  have e1 := he 1 h1
  have : (0 : ℝ) = 1 := e0.trans e1.symm
  norm_num at this

/-- The same two realizations have the same key at both ends and realize the same exposed pieces: every
key-level readout agrees on them (the positive half, instantiated). -/
theorem freePlan_keys_agree :
    Realizes freeDyn (fun _ : ℝ => ()) (flat freePlan 0 () [((), ())] [1]) 0 0 ∧
      Realizes freeDyn (fun _ : ℝ => ()) (flat freePlan 0 () [((), ())] [1]) 0 1 :=
  exposed_pieces_factor freePlan freePlan_two_ends.2.2.1 freePlan_two_ends.2.2.2

end

end Cascade.Port.PlanFactor
