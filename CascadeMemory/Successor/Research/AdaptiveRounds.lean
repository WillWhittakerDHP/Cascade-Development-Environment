import Mathlib
import Research.AdaptiveChoice

/-!
# Decision counts for adaptive testing

`within n D`: the position `D` can be settled by a first block of tests, then
`n` further blocks, each block a finite list chosen from the transcript of
everything read so far. `within 0 = fixed`. Blocks are arbitrarily long.
-/

namespace AdaptiveChoice

variable {X E Y Z : Type}

/-- The empty position. -/
def emptyPairs : Pairs X := fun _ _ => False

/-- Inclusion of positions. -/
def Sub (C D : Pairs X) : Prop := ∀ u v, C u v → D u v

/-- Run a tree `t` after the list `w`, the continuation chosen from the transcript of `w`. -/
def Tree.seq : List E → (List Y → Tree E Y) → Tree E Y
  | [], k => k []
  | e :: w, k => .ask e (fun y => Tree.seq w (fun s => k (y :: s)))

namespace Model
variable (M : Model X E Y)

/-- Follow list `w` with transcript `s`. A transcript whose length differs from
that of `w` gives the empty position. -/
def branchList : Pairs X → List E → List Y → Pairs X
  | D, [], [] => D
  | D, e :: w, y :: s => branchList (M.branch D e y) w s
  | _, _, _ => emptyPairs

/-- Settled with `n` decisions after the first block. -/
def within : ℕ → Pairs X → Prop
  | 0, D => M.fixed D
  | n + 1, D => ∃ w : List E, ∀ s, within n (M.branchList D w s)

/-- State after running the list `w`. -/
def final : List E → X → X
  | [], x => x
  | e :: w, x => final w (M.effect e x)

theorem run_preset_cons (e : E) (w : List E) (x : X) :
    M.run (preset (e :: w)) x = M.read e x :: M.run (preset w) (M.effect e x) := rfl

theorem run_preset_append (w w' : List E) (x : X) :
    M.run (preset (w ++ w')) x = M.run (preset w) x ++ M.run (preset w') (M.final w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih => simp only [List.cons_append, run_preset_cons, ih, final]

theorem separates_mono {C D : Pairs X} (h : Sub C D) {r : X → Z} (hs : separates D r) :
    separates C r := fun u v hc => hs u v (h u v hc)

theorem separates_empty (r : X → Z) : separates (emptyPairs : Pairs X) r :=
  fun _ _ h => h.elim

theorem branch_mono {C D : Pairs X} (h : Sub C D) (e : E) (y : Y) :
    Sub (M.branch C e y) (M.branch D e y) := by
  rintro u v ⟨x, x', hc, h1, h2, h3, h4⟩
  exact ⟨x, x', h x x' hc, h1, h2, h3, h4⟩

theorem branchList_mono {C D : Pairs X} (h : Sub C D) (w : List E) (s : List Y) :
    Sub (M.branchList C w s) (M.branchList D w s) := by
  induction w generalizing C D s with
  | nil => cases s with
    | nil => exact h
    | cons _ _ => exact fun _ _ h => h
  | cons e w ih => cases s with
    | nil => exact fun _ _ h => h
    | cons y s => exact ih (M.branch_mono h e y) s

theorem branchList_nil_sub (D : Pairs X) (s : List Y) : Sub (M.branchList D [] s) D := by
  cases s with
  | nil => exact fun _ _ h => h
  | cons _ _ => exact fun _ _ h => h.elim

theorem branchList_singleton (D : Pairs X) (e : E) (y : Y) :
    M.branchList D [e] [y] = M.branch D e y := rfl

theorem fixed_mono {C D : Pairs X} (h : Sub C D) (hD : M.fixed D) : M.fixed C := by
  obtain ⟨w, hw⟩ := hD
  exact ⟨w, separates_mono h hw⟩

theorem fixed_empty : M.fixed (emptyPairs : Pairs X) := ⟨[], separates_empty _⟩

theorem within_mono {C D : Pairs X} (h : Sub C D) (n : ℕ) (hD : M.within n D) :
    M.within n C := by
  induction n generalizing C D with
  | zero => exact M.fixed_mono h hD
  | succ n ih =>
    obtain ⟨w, hw⟩ := hD
    exact ⟨w, fun s => ih (M.branchList_mono h w s) (hw s)⟩

theorem within_empty (n : ℕ) : M.within n (emptyPairs : Pairs X) := by
  induction n with
  | zero => exact M.fixed_empty
  | succ n ih => exact ⟨[], fun s => M.within_mono (M.branchList_nil_sub _ s) n ih⟩

/-- (a) One more decision never hurts. -/
theorem within_succ {n : ℕ} {D : Pairs X} (h : M.within n D) : M.within (n + 1) D :=
  ⟨[], fun s => M.within_mono (M.branchList_nil_sub D s) n h⟩

theorem within_le {n m : ℕ} (hnm : n ≤ m) {D : Pairs X} (h : M.within n D) :
    M.within m D := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact M.within_succ ih

/-- A tree that reads `w` and then continues by the transcript. -/
theorem seq_iff (D : Pairs X) (w : List E) (k : List Y → Tree E Y) :
    separates D (M.run (Tree.seq w k)) ↔
    ∀ s, separates (M.branchList D w s) (M.run (k s)) := by
  induction w generalizing D k with
  | nil =>
    constructor
    · intro h s
      cases s with
      | nil => exact h
      | cons _ _ => exact separates_empty _
    · intro h
      exact h []
  | cons e w ih =>
    rw [Tree.seq, M.ask_iff]
    constructor
    · intro h s
      cases s with
      | nil => exact separates_empty _
      | cons y s => exact (ih _ _).mp (h y) s
    · intro h y
      exact (ih _ _).mpr (fun s => h (y :: s))

/-- (b) A bounded number of decisions is an adaptive strategy. -/
theorem within_adaptive {n : ℕ} {D : Pairs X} (h : M.within n D) : M.adaptive D := by
  induction n generalizing D with
  | zero =>
    obtain ⟨w, hw⟩ := h
    exact ⟨preset w, hw⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := h
    have hk : ∀ s, M.adaptive (M.branchList D w s) := fun s => ih (hw s)
    exact ⟨Tree.seq w (fun s => Classical.choose (hk s)),
      (M.seq_iff _ _ _).mpr (fun s => Classical.choose_spec (hk s))⟩

/-- One test followed, after its reading, by `n` decisions. -/
theorem within_succ_of_branch {n : ℕ} {D : Pairs X} (e : E)
    (h : ∀ y, M.within n (M.branch D e y)) : M.within (n + 1) D := by
  refine ⟨[e], fun s => ?_⟩
  match s with
  | [] => exact M.within_empty n
  | [y] => exact h y
  | _ :: _ :: _ => exact M.within_empty n

/-- (c) Over finitely many readings an adaptive strategy has bounded decision count. -/
theorem adaptive_within [Finite Y] {D : Pairs X} (h : M.adaptive D) : ∃ n, M.within n D := by
  obtain ⟨t, ht⟩ := h
  induction t generalizing D with
  | stop => exact ⟨0, [], ht⟩
  | ask e k ih =>
    have hc : ∀ y, ∃ n, M.within n (M.branch D e y) :=
      fun y => ih y ((M.ask_iff _ _ _).mp ht y)
    choose f hf using hc
    obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
    exact ⟨N + 1, M.within_succ_of_branch e
      (fun y => M.within_le (hN ⟨y, rfl⟩) (hf y))⟩

theorem adaptive_iff_exists_within [Finite Y] (D : Pairs X) :
    M.adaptive D ↔ ∃ n, M.within n D :=
  ⟨M.adaptive_within, fun ⟨_, h⟩ => M.within_adaptive h⟩

/-- (d) Trap criterion, one level. -/
theorem not_within_succ_iff (n : ℕ) (D : Pairs X) :
    ¬ M.within (n + 1) D ↔ ∀ w, ∃ s, ¬ M.within n (M.branchList D w s) := by
  simp only [within, not_exists, not_forall]

/-- (d') Trap form: a family of positions that defeats every block at level `n+1`. -/
theorem not_within_succ_iff_trap (n : ℕ) (D : Pairs X) :
    ¬ M.within (n + 1) D ↔
    ∃ L : Pairs X → Prop, L D ∧ ∀ C, L C → ∀ w, ∃ s, ¬ M.within n (M.branchList C w s) := by
  constructor
  · intro h
    exact ⟨fun C => ¬ M.within (n + 1) C, h, fun C hC => (M.not_within_succ_iff n C).mp hC⟩
  · rintro ⟨L, hD, hL⟩
    exact (M.not_within_succ_iff n D).mpr (hL D hD)

/-- (e) A fork needs exactly one decision. -/
theorem fork_within {D : Pairs X} (h : M.fork D) : M.within 1 D ∧ ¬ M.within 0 D := by
  obtain ⟨hn, e, he⟩ := h
  exact ⟨M.within_succ_of_branch e he, hn⟩

/-- The position after `w` with transcript `s` contains the final states of every
pair of `D` both of whose `w`-transcripts are `s`. -/
theorem branchList_of_run {D : Pairs X} {x x' : X} (hd : D x x') (w : List E) (s : List Y)
    (hx : M.run (preset w) x = s) (hx' : M.run (preset w) x' = s) :
    M.branchList D w s (M.final w x) (M.final w x') := by
  induction w generalizing D x x' s with
  | nil =>
    subst hx
    exact hd
  | cons e w ih =>
    subst hx
    rw [run_preset_cons, run_preset_cons, List.cons.injEq] at hx'
    rw [run_preset_cons]
    exact ih ⟨x, x', hd, rfl, hx'.1, rfl, rfl⟩ _ rfl hx'.2

/-- A lower-bound tool: after `w` with transcript `s`, no second block is fixed
if every continuation `w'` leaves some pair of `D` with transcript `s` on `w`
undivided by `w ++ w'`. -/
theorem not_fixed_branchList {D : Pairs X} (w : List E) (s : List Y)
    (h : ∀ w', ∃ x x', D x x' ∧ M.run (preset w) x = s ∧ M.run (preset w) x' = s ∧
      M.run (preset (w ++ w')) x = M.run (preset (w ++ w')) x') :
    ¬ M.fixed (M.branchList D w s) := by
  rintro ⟨w', hw'⟩
  obtain ⟨x, x', hd, hx, hx', heq⟩ := h w'
  apply hw' _ _ (M.branchList_of_run hd w s hx hx')
  rw [run_preset_append, run_preset_append, hx, hx'] at heq
  exact List.append_cancel_left heq

/-- Lower-bound tool for a fixed list. -/
theorem not_fixed_of {D : Pairs X}
    (h : ∀ w, ∃ x x', D x x' ∧ M.run (preset w) x = M.run (preset w) x') :
    ¬ M.fixed D := by
  rintro ⟨w, hw⟩
  obtain ⟨x, x', hd, heq⟩ := h w
  exact hw x x' hd heq

/-- One test after which every branch is empty settles a position. -/
theorem fixed_of_branch_empty {D : Pairs X} (e : E)
    (h : ∀ y u v, ¬ M.branch D e y u v) : M.fixed D := by
  refine ⟨[e], (M.preset_cons_iff _ _ _).mpr ?_⟩
  rintro u v ⟨y, hy⟩
  exact (h y u v hy).elim

/-- A diagonal pair is a lost distinction: it is never separated. -/
theorem diagonal_trap : M.adaptiveTrap (fun C : Pairs X => ∃ x, C x x) := by
  rintro C ⟨x, hx⟩
  exact ⟨⟨x, x, hx⟩, fun e => ⟨M.read e x, M.effect e x, ⟨x, x, hx, rfl, rfl, rfl, rfl⟩⟩⟩

end Model

/-! ## Pointer chain: two decisions are needed

State: bits `a, b0, b1, c0, c1`. Tests: `A` reads `a`; `B i` reads `b_i` and
clears `b_{!i}`; `C i` reads `c_i` and clears `c_{!i}`. Target `q = c_{b_a}`.
Index `false` stands for 0 and `true` for 1. -/

namespace Pointer

structure St where
  a : Bool
  b0 : Bool
  b1 : Bool
  c0 : Bool
  c1 : Bool
  deriving DecidableEq, Repr

inductive Test where
  | A
  | B (i : Bool)
  | C (i : Bool)
  deriving DecidableEq, Repr

def getB (x : St) (i : Bool) : Bool := if i then x.b1 else x.b0
def getC (x : St) (i : Bool) : Bool := if i then x.c1 else x.c0

def model : Model St Test Bool where
  read
    | .A, x => x.a
    | .B i, x => getB x i
    | .C i, x => getC x i
  effect
    | .A, x => x
    | .B i, x => if i then { x with b0 := false } else { x with b1 := false }
    | .C i, x => if i then { x with c0 := false } else { x with c1 := false }

def q (x : St) : Bool := getC x (getB x x.a)

def D0 : Pairs St := disagreements (fun _ => True) q

/-- What a list reveals: whether `a` is read, the first `b` index read, the first `c` index read. -/
abbrev View := Bool × Option Bool × Option Bool

def stepV : Test → View → View
  | .A, V => (true, V.2.1, V.2.2)
  | .B i, V => (V.1, some i, V.2.2)
  | .C i, V => (V.1, V.2.1, some i)

def view : List Test → View
  | [] => (false, none, none)
  | e :: v => stepV e (view v)

def agreeB : Option Bool → St → St → Bool
  | none, _, _ => true
  | some i, x, x' => getB x i == getB x' i

def agreeC : Option Bool → St → St → Bool
  | none, _, _ => true
  | some i, x, x' => getC x i == getC x' i

/-- Two states agree on the coordinates a view reveals. -/
def agree (V : View) (x x' : St) : Bool :=
  (!V.1 || x.a == x'.a) && agreeB V.2.1 x x' && agreeC V.2.2 x x'

theorem agree_step (e : Test) (V : View) (x x' : St) (h : agree (stepV e V) x x' = true) :
    model.read e x = model.read e x' ∧
      agree V (model.effect e x) (model.effect e x') = true := by
  rcases x with ⟨a, b0, b1, c0, c1⟩
  rcases x' with ⟨a', b0', b1', c0', c1'⟩
  rcases V with ⟨h1, _ | i, _ | j⟩ <;>
  cases e <;>
  (try rename_i k; cases k) <;>
  (try cases i) <;> (try cases j) <;>
  simp_all [agree, stepV, agreeB, agreeC, getB, getC, model]

/-- Agreement on the revealed coordinates gives the same transcript. -/
theorem run_eq_of_agree (v : List Test) (x x' : St) (h : agree (view v) x x' = true) :
    model.run (preset v) x = model.run (preset v) x' := by
  induction v generalizing x x' with
  | nil => rfl
  | cons e v ih =>
    obtain ⟨h1, h2⟩ := agree_step e (view v) x x' h
    rw [Model.run_preset_cons, Model.run_preset_cons, h1, ih _ _ h2]

def merge (V W : View) : View := (V.1 || W.1, V.2.1 <|> W.2.1, V.2.2 <|> W.2.2)

theorem view_append (w w' : List Test) : view (w ++ w') = merge (view w) (view w') := by
  induction w with
  | nil => simp [view, merge]
  | cons e w ih =>
    cases e <;> simp [view, stepV, ih, merge]

/-- A state with prescribed `a`, `b_i`, `b_{!i}`, `c_j`, `c_{!j}`. -/
def st (a i vi vni j vj vnj : Bool) : St :=
  { a := a, b0 := if i then vni else vi, b1 := if i then vi else vni,
    c0 := if j then vnj else vj, c1 := if j then vj else vnj }

/-- The opponent's reference state, given what the first block reveals. -/
def adv (V : View) : St :=
  match V.2.1 with
  | some i => st (!i) i false false false false false
  | none => st false true false false false false false

/-- Two states agreeing on everything the two blocks reveal, with different targets. -/
def wit (V W : View) : St × St :=
  let jj := W.2.2.getD false
  let i := W.2.1.getD true
  if V.1 && V.2.1.isNone && W.2.1 == some false then
    (st false false (!jj) false jj false false, st false false (!jj) false jj false true)
  else
    (st (!i) i false jj jj false false, st (!i) i false (!jj) jj false true)

theorem core : ∀ V V' : View,
    agree V (wit V (merge V V')).1 (adv V) = true ∧
    agree V (wit V (merge V V')).2 (adv V) = true ∧
    agree (merge V V') (wit V (merge V V')).1 (wit V (merge V V')).2 = true ∧
    q (wit V (merge V V')).1 ≠ q (wit V (merge V V')).2 := by
  decide

/-- Lower bound: one decision after the first block is not enough. -/
theorem not_within_one : ¬ model.within 1 D0 := by
  rw [Model.not_within_succ_iff]
  intro w
  refine ⟨model.run (preset w) (adv (view w)), Model.not_fixed_branchList _ w _ ?_⟩
  intro w'
  obtain ⟨h1, h2, h3, h4⟩ := core (view w) (view w')
  refine ⟨_, _, ⟨trivial, trivial, h4⟩, run_eq_of_agree w _ _ h1,
    run_eq_of_agree w _ _ h2, run_eq_of_agree (w ++ w') _ _ ?_⟩
  rw [view_append]
  exact h3

theorem not_fixed : ¬ model.fixed D0 := fun h => not_within_one (model.within_succ h)

theorem getC_effectB (i j : Bool) (x : St) : getC (model.effect (.B i) x) j = getC x j := by
  cases i <;> rfl

/-- Upper bound: read `a`; then read `b_a`; then read `c_{b_a}`. -/
theorem within_two : model.within 2 D0 := by
  refine model.within_succ_of_branch .A (fun y => model.within_succ_of_branch (.B y)
    (fun y' => model.fixed_of_branch_empty (.C y') ?_))
  rintro y'' u v ⟨_, _, ⟨_, _, ⟨x, x', ⟨-, -, hq⟩, h1, h1', rfl, rfl⟩, h2, h2', rfl, rfl⟩,
    h3, h3', -, -⟩
  apply hq
  change x.a = y at h1
  change x'.a = y at h1'
  change getB x y = y' at h2
  change getB x' y = y' at h2'
  change getC (model.effect (.B y) x) y' = y'' at h3
  change getC (model.effect (.B y) x') y' = y'' at h3'
  rw [getC_effectB] at h3 h3'
  unfold q
  rw [h1, h1', h2, h2', h3, h3']

theorem exactly_two : model.within 2 D0 ∧ ¬ model.within 1 D0 ∧ ¬ model.fixed D0 :=
  ⟨within_two, not_within_one, not_fixed⟩

end Pointer

/-! ## Modes and assays

State: a mode `i : Fin n` and a bit `b`. `M` reads the mode; `T j` reads `b`
unless the mode is `j` (then it reads `false`), and clears `b`. With
`destroy = false`, `M` has no effect (instrument 1); with `destroy = true`, `M`
also clears `b` (instrument 2). Target: the original bit. -/

namespace Modes

inductive Test (n : ℕ) where
  | M
  | T (j : Fin n)
  deriving DecidableEq

def inst (n : ℕ) (destroy : Bool) : Model (Fin n × Bool) (Test n) (Fin n ⊕ Bool) where
  read
    | .M, x => .inl x.1
    | .T j, x => .inr (if x.1 = j then false else x.2)
  effect
    | .M, x => if destroy then (x.1, false) else x
    | .T _, x => (x.1, false)

def Dm (n : ℕ) : Pairs (Fin n × Bool) := disagreements (fun _ => True) (fun x => x.2)

theorem Dm_pair (n : ℕ) (i : Fin n) : Dm n (i, true) (i, false) :=
  ⟨trivial, trivial, by simp⟩

/-- In any list, some mode's two bits give the same transcript: the mode of the
first assay (or any mode, if none). -/
theorem collapse (n : ℕ) [NeZero n] (destroy : Bool) (w : List (Test n)) :
    ∃ i, (inst n destroy).run (preset w) (i, true) = (inst n destroy).run (preset w) (i, false) := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons e w ih =>
    cases e with
    | M =>
      obtain ⟨i, hi⟩ := ih
      refine ⟨i, ?_⟩
      rw [Model.run_preset_cons, Model.run_preset_cons]
      cases destroy
      · simpa [inst] using hi
      · simp [inst]
    | T j =>
      refine ⟨j, ?_⟩
      rw [Model.run_preset_cons, Model.run_preset_cons]
      simp [inst]

/-- Neither instrument has a fixed solution. -/
theorem not_fixed (n : ℕ) [NeZero n] (destroy : Bool) : ¬ (inst n destroy).fixed (Dm n) := by
  apply Model.not_fixed_of
  intro w
  obtain ⟨i, hi⟩ := collapse n destroy w
  exact ⟨_, _, Dm_pair n i, hi⟩

def other {n : ℕ} (i : Fin (n + 2)) : Fin (n + 2) := if i = 0 then 1 else 0

theorem other_ne {n : ℕ} (i : Fin (n + 2)) : other i ≠ i := by
  unfold other
  split_ifs with h
  · subst h; exact Fin.zero_ne_one.symm
  · exact Ne.symm h

/-- After reading the mode `i`, one assay `T j` with `j ≠ i` settles that branch. -/
theorem branch_solved (n : ℕ) (i j : Fin n) (h : j ≠ i) :
    separates ((inst n false).branch (Dm n) .M (.inl i)) ((inst n false).run (preset [.T j])) := by
  rintro u v ⟨⟨xi, xb⟩, ⟨xi', xb'⟩, ⟨-, -, hq⟩, h1, h1', rfl, rfl⟩ heq
  simp only [inst, Sum.inl.injEq] at h1 h1'
  subst h1 h1'
  simp [inst, Model.run, preset, Ne.symm h] at heq
  exact hq heq

/-- Instrument 1 (modes `n + 2 ≥ 2`): reading the mode first suffices. -/
theorem inst1_adaptive (n : ℕ) : (inst (n + 2) false).adaptive (Dm (n + 2)) := by
  refine ⟨.ask .M (fun y => match y with
    | .inl i => preset [.T (other i)]
    | .inr _ => .stop), ?_⟩
  rw [Model.ask_iff]
  rintro (i | b)
  · exact branch_solved (n + 2) i (other i) (other_ne i)
  · rintro u v ⟨x, x', -, h1, -⟩
    simp [inst] at h1

/-- Instrument 2: no adaptive strategy, by a trap of the initial pairs and lost distinctions. -/
theorem inst2_not_adaptive (n : ℕ) [NeZero n] : ¬ (inst n true).adaptive (Dm n) := by
  rw [Model.no_adaptive_iff]
  refine ⟨fun C => (∀ i, C (i, true) (i, false)) ∨ ∃ x, C x x, ?_, Or.inl (Dm_pair n)⟩
  rintro C (hC | hC)
  · refine ⟨⟨_, _, hC 0⟩, fun e => ?_⟩
    cases e with
    | M => exact ⟨.inl 0, Or.inr ⟨(0, false), _, _, hC 0, rfl, rfl, rfl, rfl⟩⟩
    | T j =>
      exact ⟨.inr false, Or.inr ⟨(j, false), _, _, hC j, by simp [inst], by simp [inst],
        rfl, rfl⟩⟩
  · obtain ⟨hocc, hstep⟩ := (inst n true).diagonal_trap C hC
    exact ⟨hocc, fun e => (hstep e).imp fun _ h => Or.inr h⟩

/-- Target 3, instrument 1 (three modes): adaptive but not fixed. -/
theorem three_inst1 : (inst 3 false).adaptive (Dm 3) ∧ ¬ (inst 3 false).fixed (Dm 3) :=
  ⟨inst1_adaptive 1, not_fixed 3 false⟩

/-- Target 3, instrument 2 (three modes): not adaptive. -/
theorem three_inst2 : ¬ (inst 3 true).adaptive (Dm 3) := inst2_not_adaptive 3

/-- The two instruments do not induce the same partition for every fixed list:
`[M, T 0]` separates `(1, true)` from `(1, false)` on instrument 1 only. -/
theorem partition_differs :
    (inst 3 false).run (preset [.M, .T 0]) (1, true) ≠
      (inst 3 false).run (preset [.M, .T 0]) (1, false) ∧
    (inst 3 true).run (preset [.M, .T 0]) (1, true) =
      (inst 3 true).run (preset [.M, .T 0]) (1, false) := by
  decide

/-! ### Target 4: the obstruction to a fixed list has arity `n`. -/

theorem branch_M_pair (n : ℕ) (i : Fin n) :
    (inst n false).branch (Dm n) .M (.inl i) (i, true) (i, false) :=
  ⟨_, _, Dm_pair n i, rfl, rfl, rfl, rfl⟩

/-- Any set of modes missing at least one mode has a common one-test solution
after the mode reading. -/
theorem proper_subset_solved (n : ℕ) (S : Finset (Fin n)) (hS : S ≠ Finset.univ) :
    ∃ w : List (Test n), ∀ i ∈ S,
      separates ((inst n false).branch (Dm n) .M (.inl i)) ((inst n false).run (preset w)) := by
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hS (Finset.eq_univ_iff_forall.mpr h)
  exact ⟨[.T j], fun i hi => branch_solved n i j (fun h => hj (h ▸ hi))⟩

/-- With at least three modes, every two branches share a winning list. -/
theorem pair_solved (n : ℕ) (hn : 3 ≤ n) (i i' : Fin n) :
    ∃ w : List (Test n),
      separates ((inst n false).branch (Dm n) .M (.inl i)) ((inst n false).run (preset w)) ∧
      separates ((inst n false).branch (Dm n) .M (.inl i')) ((inst n false).run (preset w)) := by
  have hS : ({i, i'} : Finset (Fin n)) ≠ Finset.univ := by
    intro h
    have h1 := Finset.card_le_two (a := i) (b := i')
    rw [h, Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨w, hw⟩ := proper_subset_solved n _ hS
  exact ⟨w, hw i (by simp), hw i' (by simp)⟩

/-- But no list, however long, solves all branches at once. -/
theorem no_common_solution (n : ℕ) [NeZero n] :
    ¬ ∃ w : List (Test n), ∀ i,
      separates ((inst n false).branch (Dm n) .M (.inl i)) ((inst n false).run (preset w)) := by
  rintro ⟨w, hw⟩
  obtain ⟨i, hi⟩ := collapse n false w
  exact hw i _ _ (branch_M_pair n i) hi

/-- Instrument 1 needs exactly one decision. -/
theorem inst1_exactly_one (n : ℕ) :
    (inst (n + 2) false).within 1 (Dm (n + 2)) ∧ ¬ (inst (n + 2) false).within 0 (Dm (n + 2)) := by
  refine ⟨(inst (n + 2) false).within_succ_of_branch .M (fun y => ?_), not_fixed (n + 2) false⟩
  rcases y with i | b
  · exact ⟨_, branch_solved (n + 2) i (other i) (other_ne i)⟩
  · refine ⟨[], ?_⟩
    rintro u v ⟨x, x', -, h1, -⟩
    simp [inst] at h1

/-! ### Target 3, partitions: the two instruments realise the same eight partitions
(as a family), though not list by list. A list's partition is fixed by whether it
reads the mode and which assay it effectively reads first. -/

abbrev V3 := Bool × Option (Fin 3)

def readT (j : Fin 3) (x : Fin 3 × Bool) : Bool := if x.1 = j then false else x.2

def agree3 (V : V3) (x x' : Fin 3 × Bool) : Bool :=
  (!V.1 || decide (x.1 = x'.1)) &&
    (match V.2 with
     | none => true
     | some j => readT j x == readT j x')

/-- How a test updates the view of the rest of the list. On instrument 1 the
first assay is the effective one; on instrument 2 an assay is effective only if
no mode reading precedes it (a mode reading clears the bit). -/
def stepd : Bool → Test 3 → V3 → V3
  | false, .M, V => (true, V.2)
  | true, .M, _ => (true, none)
  | _, .T j, V => (V.1, some j)

def viewd (d : Bool) : List (Test 3) → V3
  | [] => (false, none)
  | e :: w => stepd d e (viewd d w)

theorem step_iff_all : ∀ (d : Bool) (V : V3) (x x' : Fin 3 × Bool),
    (((inst 3 d).read .M x = (inst 3 d).read .M x' ∧
        agree3 V ((inst 3 d).effect .M x) ((inst 3 d).effect .M x') = true) ↔
      agree3 (stepd d .M V) x x' = true) ∧
    ∀ j : Fin 3, (((inst 3 d).read (.T j) x = (inst 3 d).read (.T j) x' ∧
        agree3 V ((inst 3 d).effect (.T j) x) ((inst 3 d).effect (.T j) x') = true) ↔
      agree3 (stepd d (.T j) V) x x' = true) := by
  decide

theorem kernel_iff (d : Bool) (w : List (Test 3)) (x x' : Fin 3 × Bool) :
    (inst 3 d).run (preset w) x = (inst 3 d).run (preset w) x' ↔
      agree3 (viewd d w) x x' = true := by
  induction w generalizing x x' with
  | nil => simp [Model.run, preset, viewd, agree3]
  | cons e w ih =>
    rw [Model.run_preset_cons, Model.run_preset_cons, List.cons.injEq, ih, viewd]
    cases e with
    | M => exact (step_iff_all d _ x x').1
    | T j => exact (step_iff_all d _ x x').2 j

/-- The canonical list for a view: the effective assay first, then the mode. -/
def canon (V : V3) : List (Test 3) :=
  (match V.2 with | none => [] | some j => [.T j]) ++ (if V.1 then [.M] else [])

theorem viewd_canon : ∀ (d : Bool) (V : V3), viewd d (canon V) = V := by decide

/-- Every partition instrument 1 realises by a fixed list, instrument 2 realises
by some (possibly different) fixed list, and conversely. -/
theorem same_partition_family (d : Bool) (w : List (Test 3)) :
    ∃ w' : List (Test 3), ∀ x x',
      ((inst 3 d).run (preset w) x = (inst 3 d).run (preset w) x' ↔
        (inst 3 (!d)).run (preset w') x = (inst 3 (!d)).run (preset w') x') := by
  refine ⟨canon (viewd d w), fun x x' => ?_⟩
  rw [kernel_iff, kernel_iff, viewd_canon]

/-- The family has exactly eight members: distinct views give distinct partitions. -/
theorem views_distinct : ∀ V V' : V3, V ≠ V' → ∃ x x', agree3 V x x' ≠ agree3 V' x x' := by
  decide

end Modes
end AdaptiveChoice
