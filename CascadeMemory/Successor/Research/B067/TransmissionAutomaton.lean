import Mathlib
import Research.B067.TransmissionLedger

/-!
# B067 — the transmission rule as a two-number step automaton (future-exact)

State: the source of the last delivered report (`opn`, the identity of the open run's source) and,
per history `h`, two numbers in `WithTop ℕ`:
* `u0 h`: least fault penalty with the open run *uncharged* (`⊤` if the open run already has a
  report violated by `h`);
* `u1 h`: least fault penalty with the open run *charged*.

Update on a report `r` (`step`):
* `r` continues the open run (`opn = some s`, `s = r.src`, `s` a logger):
  `u0' h = if r.viol h then ⊤ else u0 h`, `u1' = u1`;
* otherwise `r` opens a new run; with `m h = min (u0 h) (u1 h)` (the closed runs' penalty):
  `u0' h = if r.viol h then ⊤ else m h`, `u1' h = m h + cost r.src`.
In both cases `opn' = some r.src`.

* `inv_runAuto`: after any log, `u0`, `u1` are exactly the closed-runs penalty plus
  (uncharged / charged) the open run, with respect to `runs xs` (`List.splitBy sameRun`).
* `transmission_eq_readout`: for every `d`, log and history,
  `transmission d xs h = d * changes h + min (u0 h) (u1 h)` (cast to `WithTop ℕ`).
* `future_exact`: two logs reaching the same state have the same transmission cost after every
  continuation.
-/

namespace B067.TransmissionAutomaton

open B067.Wall B067.TransmissionLedger

/-- The automaton state. -/
structure St where
  opn : Option Src
  u0 : H → WithTop ℕ
  u1 : H → WithTop ℕ

/-- Does `r` continue the open run? -/
def cont : Option Src → Report → Bool
  | none, _ => false
  | some s, r => s == r.src && s.isLogger

lemma cont_some (y r : Report) : cont (some y.src) r = sameRun y r := rfl

def init : St := ⟨none, fun _ => 0, fun _ => ⊤⟩

def step (st : St) (r : Report) : St :=
  if cont st.opn r then
    ⟨some r.src, fun h => if r.viol h then ⊤ else st.u0 h, st.u1⟩
  else
    ⟨some r.src, fun h => if r.viol h then ⊤ else min (st.u0 h) (st.u1 h),
      fun h => min (st.u0 h) (st.u1 h) + (r.src.cost : WithTop ℕ)⟩

def runAuto (xs : List Report) : St := xs.foldl step init

def readout (d : ℕ) (st : St) (h : H) : WithTop ℕ :=
  ((d * changes h : ℕ) : WithTop ℕ) + min (st.u0 h) (st.u1 h)

/-! ## Runs under appending one report -/

lemma runs_singleton (r : Report) : runs [r] = [[r]] := rfl

lemma runs_snoc_new {xs : List Report} {r : Report}
    (hc : ∀ y ∈ xs.getLast?, sameRun y r = false) : runs (xs ++ [r]) = runs xs ++ [[r]] := by
  unfold runs
  rw [List.splitBy_append_cons [] hc]
  rfl

lemma runs_snoc_cont {xs : List Report} {R : List (List Report)} {L : List Report} {r : Report}
    (hx : runs xs = R ++ [L]) (hL : L ≠ []) (hc : sameRun (L.getLast hL) r = true) :
    runs (xs ++ [r]) = R ++ [L ++ [r]] := by
  unfold runs at *
  obtain ⟨hxf, hn, hch, hb⟩ := List.splitBy_eq_iff.1 hx
  rw [List.splitBy_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hxf]; simp
  · simp only [List.mem_append, List.mem_singleton, not_or] at hn ⊢
    exact ⟨hn.1, by simp⟩
  · intro m hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact hch m (by simp [hm])
    · rw [List.isChain_append]
      refine ⟨hch L (by simp), List.isChain_singleton _, ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast hL, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx; subst hy
      exact hc
  · rw [List.isChain_append] at hb ⊢
    obtain ⟨h1, -, h3⟩ := hb
    refine ⟨h1, List.isChain_singleton _, ?_⟩
    intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    obtain ⟨ha, hb', e⟩ := h3 x hx L (by simp)
    refine ⟨ha, by simp, ?_⟩
    rwa [List.head_append_of_ne_nil hL]

lemma getLast?_of_runs {xs : List Report} {R : List (List Report)} {L : List Report}
    (hx : runs xs = R ++ [L]) (hL : L ≠ []) : xs.getLast? = L.getLast? := by
  have : xs = R.flatten ++ L := by
    have := List.flatten_splitBy sameRun xs
    unfold runs at hx
    rw [hx] at this
    simpa using this.symm
  rw [this, List.getLast?_append_of_ne_nil _ hL]

lemma snoc_inj {α : Type*} {R R' : List α} {L L' : α} (h : R ++ [L] = R' ++ [L']) :
    R = R' ∧ L = L' := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  exact ⟨h1, by simpa using h2⟩

lemma penRuns_snoc (R : List (List Report)) (L : List Report) (h : H) :
    penRuns (R ++ [L]) h = penRuns R h + (if L.any (·.viol h) then runCost L else 0) := by
  simp only [penRuns, List.filter_append, List.map_append, List.sum_append, List.filter_cons,
    List.filter_nil]
  split_ifs <;> simp

lemma runCost_snoc {L : List Report} (hL : L ≠ []) (r : Report) :
    runCost (L ++ [r]) = runCost L := by
  simp [runCost, List.head?_append_of_ne_nil _ hL]

lemma runCost_singleton (r : Report) : runCost [r] = r.src.cost := rfl

/-! ## The invariant -/

/-- What the state says about the log read so far. -/
def Inv (xs : List Report) (st : St) : Prop :=
  st.opn = xs.getLast?.map (·.src) ∧
  (xs = [] → ∀ h, st.u0 h = 0 ∧ st.u1 h = ⊤) ∧
  ∀ R L, runs xs = R ++ [L] → ∀ h,
    st.u0 h = (if L.any (·.viol h) then ⊤ else (penRuns R h : WithTop ℕ)) ∧
    st.u1 h = (penRuns R h : WithTop ℕ) + (runCost L : WithTop ℕ)

/-- The minimum of the two numbers is the transmission penalty of the log read so far. -/
lemma min_eq_penRuns {xs : List Report} {st : St} (hi : Inv xs st) (h : H) :
    min (st.u0 h) (st.u1 h) = (penRuns (runs xs) h : WithTop ℕ) := by
  obtain ⟨-, h0, h1⟩ := hi
  by_cases hx : xs = []
  · subst hx
    rw [(h0 rfl h).1, (h0 rfl h).2]
    simp [penRuns, runs]
  · have hne : runs xs ≠ [] := by
      unfold runs; rwa [Ne, List.splitBy_eq_nil]
    obtain ⟨R, L, hd⟩ : ∃ R L, runs xs = R ++ [L] :=
      ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
    obtain ⟨e0, e1⟩ := h1 _ _ hd h
    rw [e0, e1, hd, penRuns_snoc]
    split_ifs
    · simp
    · push_cast
      exact min_eq_left le_self_add

lemma inv_nil : Inv [] init := ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun R L h => by
  have := congrArg List.length h; simp [runs] at this⟩

lemma inv_step {xs : List Report} {st : St} (hi : Inv xs st) (r : Report) :
    Inv (xs ++ [r]) (step st r) := by
  have hmin := min_eq_penRuns hi
  obtain ⟨hopn, -, h1⟩ := hi
  refine ⟨?_, fun he => absurd he (by simp), ?_⟩
  · unfold step; split_ifs <;> simp
  intro R' L' hRL h
  by_cases hc : cont st.opn r = true
  · -- continuation: `xs` is nonempty and `r` joins its last run
    have hxne : xs ≠ [] := by
      rintro rfl; rw [hopn] at hc; simp [cont] at hc
    have hne : runs xs ≠ [] := by
      unfold runs; rwa [Ne, List.splitBy_eq_nil]
    set R := (runs xs).dropLast
    set L := (runs xs).getLast hne
    have hd : runs xs = R ++ [L] := (List.dropLast_append_getLast hne).symm
    have hLne : L ≠ [] := List.ne_nil_of_mem_splitBy (List.getLast_mem hne)
    have hgl := getLast?_of_runs hd hLne
    rw [hgl, List.getLast?_eq_some_getLast hLne, Option.map_some] at hopn
    rw [hopn, cont_some] at hc
    rw [runs_snoc_cont hd hLne hc] at hRL
    obtain ⟨rfl, rfl⟩ := snoc_inj hRL
    obtain ⟨e0, e1⟩ := h1 R L hd h
    have hst : step st r = ⟨some r.src, fun h => if r.viol h then ⊤ else st.u0 h, st.u1⟩ := by
      unfold step; rw [hopn, cont_some, ite_eq_left hc]
    rw [hst]
    refine ⟨?_, ?_⟩
    · show (if r.viol h then ⊤ else st.u0 h) = _
      rw [e0]
      simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
      by_cases hv : r.viol h = true <;> by_cases ha : L.any (·.viol h) = true <;> simp [hv, ha]
    · show st.u1 h = _
      rw [e1, runCost_snoc hLne]
  · -- a new run starts with `r`
    have hc' : ∀ y ∈ xs.getLast?, sameRun y r = false := by
      intro y hy
      rw [Option.mem_def] at hy
      rw [hy, Option.map_some] at hopn
      rw [hopn, cont_some] at hc
      simpa using hc
    rw [runs_snoc_new hc'] at hRL
    obtain ⟨rfl, rfl⟩ := snoc_inj hRL
    have hst : step st r = ⟨some r.src, fun h => if r.viol h then ⊤ else min (st.u0 h) (st.u1 h),
        fun h => min (st.u0 h) (st.u1 h) + (r.src.cost : WithTop ℕ)⟩ := by
      unfold step; rw [ite_eq_right hc]
    rw [hst]
    refine ⟨?_, ?_⟩
    · show (if r.viol h then ⊤ else min (st.u0 h) (st.u1 h)) = _
      rw [hmin h]
      simp
    · show min (st.u0 h) (st.u1 h) + (r.src.cost : WithTop ℕ) = _
      rw [hmin h, runCost_singleton]

lemma runAuto_snoc (xs : List Report) (r : Report) :
    runAuto (xs ++ [r]) = step (runAuto xs) r := by
  simp [runAuto, List.foldl_append]

/-- **Invariant** after any log. -/
theorem inv_runAuto (xs : List Report) : Inv xs (runAuto xs) := by
  induction xs using List.reverseRecOn with
  | nil => exact inv_nil
  | append_singleton xs r ih => rw [runAuto_snoc]; exact inv_step ih r

/-- **The automaton computes the transmission cost** after every log, for every `d`. -/
theorem transmission_eq_readout (d : ℕ) (xs : List Report) (h : H) :
    ((transmission d xs h : ℕ) : WithTop ℕ) = readout d (runAuto xs) h := by
  rw [readout, min_eq_penRuns (inv_runAuto xs) h, transmission, transPen_eq_penRuns]
  push_cast; rfl

/-- **Future exactness.** Logs that reach the same state have the same transmission cost after
every continuation. -/
theorem future_exact (d : ℕ) {xs xs' : List Report} (he : runAuto xs = runAuto xs')
    (ys : List Report) : transmission d (xs ++ ys) = transmission d (xs' ++ ys) := by
  have hst : runAuto (xs ++ ys) = runAuto (xs' ++ ys) := by
    simp only [runAuto, List.foldl_append] at he ⊢; rw [he]
  funext h
  have a := transmission_eq_readout d (xs ++ ys) h
  have b := transmission_eq_readout d (xs' ++ ys) h
  rw [hst, ← b] at a
  exact_mod_cast a

/-- The same, from agreement of the three components. -/
theorem future_exact_of_components (d : ℕ) {xs xs' : List Report}
    (ho : (runAuto xs).opn = (runAuto xs').opn) (h0 : (runAuto xs).u0 = (runAuto xs').u0)
    (h1 : (runAuto xs).u1 = (runAuto xs').u1) (ys : List Report) :
    transmission d (xs ++ ys) = transmission d (xs' ++ ys) := by
  apply future_exact d _ ys
  cases e : runAuto xs; cases e' : runAuto xs'
  rw [e, e'] at ho h0 h1
  simp_all

end B067.TransmissionAutomaton
