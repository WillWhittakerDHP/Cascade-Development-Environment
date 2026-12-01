import Combined.Counted

/-!
# Combined.CostP — an explicit primitive-operation model with derived counts

The counted path of `Ops` writes many charges as annotations `⟨value, charge⟩`, which are
checked by inspection, not derived: nothing forces an annotation to cover the loop it annotates.
This file supplies a finite, explicit list of primitive
operations, and counted combinators that charge **one tick per primitive at the place in the code
where the primitive happens**.  A computation written only with these combinators has a *derived*
count: its `work` is the number of model-P primitives performed along the executed path, not an
annotation of it.  Its `val` is computed by the same code (the combinators compute value and count
together).

## Model P (declared; each item costs one step)

* **P1 list step** — visiting one cell of a list in a traversal, or reaching its end
  (`allP`, `Ops.Costed.anyC`, `Ops.Costed.foldlC`, `foldrP`, `Ops.Costed.filterC`,
  `Combined.Public.getP`);
* **P2 loop step** — one iteration of a counted index loop over `0 … N-1`, or its exit
  (`natAllP`, `Ops.Costed.anyNatC`, `Ops.Costed.iterC`);
* **traversal control**: a P1 or P2 step includes the control of the traversal or loop that
  takes it — the end test, and a count-down or count-up index used only to stop or to select a
  cell (the counter of `natAllP`, the index of `getP`, the fuel of `distLoopP`).  Arithmetic
  whose **result is used as data** is P5 and charged where it happens (the distance value `r + 1`
  of `distLoopP`, the quantifier depth `dep + 1` of `fmlOKP`);
* **P3 array read** — `a[i]?.getD d` (`rdP`);
* **P4 array write** — `setIfInBounds` (`wrP`);
* **P5 word operation** — one comparison (`==`, `<`, `≤`), one `+`, `-`, `min`, `max`, or one
  Boolean connective (`&&`, `||`, `!`), together with branching on its result (`opP`);
  dispatching on the constructor of an `Option` is one P5 operation;
* **P6 allocation** — creating an array of `k` cells costs `k + 1` (`allocP`, `ofFnP`); the
  primitives performed by each cell's initialiser are charged **separately** (P1–P5).

Not modelled: the Lean runtime (allocation, reference counting, sharing, garbage collection),
word size (a separate word-range assumption applies: size parameters fit in a word, see
`Combined.Public.gsatInter_le`), and **input reading** (I1): the input organization's closures
are read once per entry into tables (`Ops.tabC`, and `Combined.Public.compTabC` for component
labels); those two charges are annotations of input reading, not of computation, and are stated
as such where they are used.

## Contents

* the kit (`rdP`, `wrP`, `opP`, `allocP`, `ofFnP`, `allP`, `foldrP`, `natAllP`) with value and
  work lemmas;
* `tconeP` — the combined cone (`Combined.tconeC`) written in the kit: `tconeP_val` proves it
  returns **the same list** as `tconeC` (hence `tcone`, by `tconeC_eq`), and `tconeP_work_le`
  bounds its derived count.  Under model P the declared charges of `tconeC` are too low: `n + 1`
  for the bitmap union `bOrC` (`4n + 1` model-P primitives, `bOrP_work`), `n + 1` for
  `initDC` / `updDC` (`3n + 1` / at most `5n + 1`), and `6` for the per-edge distance test (up to
  `9`: two reads and the safe test `okDistP`, at most 7), so the bound
  `2·(n + 2 + R·(3n + 4|E| + 5)) + 7|E| + 2` of `tconeC_work_le` is **not** an upper bound of
  its own loop under model P; the derived bound is `2·(3n + 2 + R·(10n + 4|E| + 6)) + 10|E| + 3`.
* `updDP` charges the `Option` dispatch on both branches (one-cell instance:
  `updDP_work_one_cell`, count 6), and each distance round charges its increment `r + 1`, which
  is distance data; the per-round constant is `10n + 4|E| + 6`, used in
  `Combined.Public.pbTcone` / `pbTconeE`.
* The per-edge safe test `okDistP` inspects **two** `Option` arguments and charges one dispatch
  for each (`okDistP_work_none` / `_some_none` / `_some_some`: 1 / 2 / 7); the per-edge filter
  constant is `10|E|`, used in `tconeP_work_le`, `tconeP_work_le_n` and
  `Combined.Public.pbTcone` / `pbTconeE`.  On the one-vertex cone with a single self-edge the
  count is 23 and the derived envelope is tight (`tconeP_selfEdge`, `tconeP_selfEdge_envelope`).

The model-P guarantee covers organization and formula admission and the cone; the other stages
carry assigned-cost annotations (`Combined.CostAudit`).
-/

namespace Combined.CostP
open Ops Costed Prep

set_option linter.unusedSimpArgs false

universe u v

/-! ## The kit -/

/-- **P3** one array read. -/
@[inline] def rdP {α : Type u} (a : Array α) (i : Nat) (d : α) : Costed α := ⟨a[i]?.getD d, 1⟩
/-- **P4** one array write. -/
@[inline] def wrP (a : Array Bool) (i : Nat) : Costed (Array Bool) := ⟨a.setIfInBounds i true, 1⟩
/-- **P5** one word operation (the argument is its result). -/
@[inline] def opP {α : Type u} (x : α) : Costed α := ⟨x, 1⟩
/-- **P6** allocation of an array of `k` cells whose initialiser performs no primitive. -/
@[inline] def allocP {α : Type u} (x : α) (k : Nat) : Costed α := ⟨x, k + 1⟩

/-- **P6** allocation of `n` cells with costed initialisers: `n + 1` plus every initialiser. -/
def ofFnP {α : Type u} (n : Nat) (f : Nat → Costed α) : Costed (Array α) :=
  ⟨Array.ofFn (n := n) (fun i => (f i.val).val), ((List.range n).map (fun i => (f i).work)).sum + n + 1⟩

@[simp] theorem rdP_val {α : Type u} (a : Array α) (i : Nat) (d : α) : (rdP a i d).val = a[i]?.getD d := rfl
@[simp] theorem rdP_work {α : Type u} (a : Array α) (i : Nat) (d : α) : (rdP a i d).work = 1 := rfl
@[simp] theorem wrP_val (a : Array Bool) (i : Nat) : (wrP a i).val = a.setIfInBounds i true := rfl
@[simp] theorem wrP_work (a : Array Bool) (i : Nat) : (wrP a i).work = 1 := rfl
@[simp] theorem opP_val {α : Type u} (x : α) : (opP x).val = x := rfl
@[simp] theorem opP_work {α : Type u} (x : α) : (opP x).work = 1 := rfl
@[simp] theorem allocP_val {α : Type u} (x : α) (k : Nat) : (allocP x k).val = x := rfl
@[simp] theorem allocP_work {α : Type u} (x : α) (k : Nat) : (allocP x k).work = k + 1 := rfl
@[simp] theorem ofFnP_val {α : Type u} (n : Nat) (f : Nat → Costed α) :
    (ofFnP n f).val = Array.ofFn (n := n) (fun i => (f i.val).val) := rfl
theorem ofFnP_work {α : Type u} (n : Nat) (f : Nat → Costed α) :
    (ofFnP n f).work = ((List.range n).map (fun i => (f i).work)).sum + n + 1 := rfl

theorem ofFnP_work_le {α : Type u} (n c : Nat) (f : Nat → Costed α) (h : ∀ i, i < n → (f i).work ≤ c) :
    (ofFnP n f).work ≤ n * c + n + 1 := by
  rw [ofFnP_work]
  have := sum_range_le n c (fun i => (f i).work) h
  omega

/-- `all` over a list with a costed predicate, stopping at the first `false` (**P1**). -/
def allP {α : Type u} (p : α → Costed Bool) : List α → Costed Bool
  | [] => ⟨true, 1⟩
  | a :: l =>
    let y := p a
    if y.val then
      let r := allP p l
      ⟨r.val, y.work + r.work + 1⟩
    else ⟨false, y.work + 1⟩

@[simp] theorem allP_val {α : Type u} (p : α → Costed Bool) :
    ∀ l : List α, (allP p l).val = l.all (fun a => (p a).val)
  | [] => rfl
  | a :: l => by
    simp only [allP, List.all_cons]
    by_cases h : (p a).val = true
    · simp [h, allP_val p l]
    · simp only [h, Bool.false_eq_true, ite_false, Bool.false_and]

theorem allP_work_le_sum {α : Type u} (p : α → Costed Bool) :
    ∀ l : List α, (allP p l).work ≤ (l.map (fun a => (p a).work)).sum + l.length + 1
  | [] => by simp [allP]
  | a :: l => by
    have ih := allP_work_le_sum p l
    simp only [allP, List.map_cons, List.sum_cons, List.length_cons]
    split <;> simp only <;> omega

theorem allP_work_le {α : Type u} (p : α → Costed Bool) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, (p a).work ≤ c) → (allP p l).work ≤ l.length * (c + 1) + 1
  | [] => fun _ => by simp [allP]
  | a :: l => fun h => by
    have h1 := h a (by simp)
    have h2 := allP_work_le p c l (fun x hx => h x (by simp [hx]))
    simp only [allP, List.length_cons]
    rw [Nat.succ_mul]
    split <;> simp only <;> omega

/-- Right fold with a costed step (**P1**). -/
def foldrP {α : Type u} {β : Type v} (f : α → β → Costed β) (b : β) : List α → Costed β
  | [] => ⟨b, 1⟩
  | a :: l =>
    let r := foldrP f b l
    let y := f a r.val
    ⟨y.val, r.work + y.work + 1⟩

@[simp] theorem foldrP_val {α : Type u} {β : Type v} (f : α → β → Costed β) (b : β) :
    ∀ l : List α, (foldrP f b l).val = l.foldr (fun a s => (f a s).val) b
  | [] => rfl
  | a :: l => by simp [foldrP, foldrP_val f b l]

theorem foldrP_work_le {α : Type u} {β : Type v} (f : α → β → Costed β) (b : β) (c : Nat)
    (hc : ∀ a s, (f a s).work ≤ c) : ∀ l : List α, (foldrP f b l).work ≤ l.length * (c + 1) + 1
  | [] => by simp [foldrP]
  | a :: l => by
    have h1 := hc a (foldrP f b l).val
    have h2 := foldrP_work_le f b c hc l
    simp only [foldrP, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- `all` over the indices `0 … N-1` (**P2**; no list is materialised), stopping at the first
`false`. -/
def natAllP (p : Nat → Costed Bool) : Nat → Costed Bool
  | 0 => ⟨true, 1⟩
  | N + 1 =>
    let r := natAllP p N
    if r.val then
      let y := p N
      ⟨y.val, r.work + y.work + 1⟩
    else ⟨false, r.work + 1⟩

@[simp] theorem natAllP_val (p : Nat → Costed Bool) :
    ∀ N : Nat, (natAllP p N).val = (List.range N).all (fun i => (p i).val)
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.all_append]
    simp only [natAllP]
    by_cases h : (natAllP p N).val = true
    · simp only [h, ite_true]
      rw [natAllP_val p N] at h
      simp [h]
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [natAllP_val p N] at h
      simp only [Bool.not_eq_true] at h
      simp [h]

theorem natAllP_work_le_sum (p : Nat → Costed Bool) :
    ∀ N : Nat, (natAllP p N).work ≤ ((List.range N).map (fun i => (p i).work)).sum + N + 1
  | 0 => by simp [natAllP]
  | N + 1 => by
    have ih := natAllP_work_le_sum p N
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [natAllP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split <;> simp only <;> omega

theorem natAllP_work_le (p : Nat → Costed Bool) (c : Nat) (N : Nat)
    (h : ∀ i, i < N → (p i).work ≤ c) : (natAllP p N).work ≤ N * (c + 1) + 1 := by
  have h1 := natAllP_work_le_sum p N
  have h2 := sum_range_le N c (fun i => (p i).work) h
  rw [Nat.mul_succ]
  omega

/-! ## Arithmetic helpers -/

theorem sum_range_affine (n a b : Nat) (g : Nat → Nat) :
    ((List.range n).map (fun i => a * g i + b)).sum = a * ((List.range n).map g).sum + b * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

theorem sum_range_mono (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    ((List.range n).map f).sum ≤ ((List.range n).map g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- A sum of products whose second factors are bounded by `C`. -/
theorem sum_range_mul_le (n C : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → g i ≤ C) :
    ((List.range n).map (fun i => f i * g i)).sum ≤ ((List.range n).map f).sum * C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have := ih (fun i hi => h i (by omega))
    have h2 : f n * g n ≤ f n * C := Nat.mul_le_mul_left _ (h n (by omega))
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [Nat.add_mul]
    omega

/-- Each summand is at most the sum. -/
theorem le_sum_range (n : Nat) (f : Nat → Nat) (i : Nat) (hi : i < n) :
    f i ≤ ((List.range n).map f).sum :=
  List.le_sum_of_mem (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-! ## The bitmap union and the combined cone in model P -/

/-- Pointwise union: allocation `n + 1`, per cell two reads and one `||` (`4n + 1` in all). -/
def bOrP (n : Nat) (A B : BM) : Costed BM :=
  ofFnP n (fun i => rdP A i false >>= fun a => rdP B i false >>= fun b => opP (a || b))

theorem bOrP_val (n : Nat) (A B : BM) : (bOrP n A B).val = (bOrC n A B).val := rfl

theorem bOrP_work (n : Nat) (A B : BM) : (bOrP n A B).work = 4 * n + 1 := by
  simp only [bOrP, ofFnP_work, val_bind, work_bind, rdP_work, opP_work]
  have := sum_range_affine n 0 3 (fun _ => 0)
  simp only [Nat.zero_mul, Nat.zero_add] at this
  rw [this]; omega

/-- One forward step over every edge (the activity test of the cone is constant `true`):
allocation `n + 1`; per edge a read of the source, a branch, and possibly a write. -/
def stepEdgeP (src dst : GEdge → Nat) (F : BM) (acc : BM) (e : GEdge) : Costed BM :=
  rdP F (src e) false >>= fun f => opP f >>= fun g => if g then wrP acc (dst e) else pure acc

def stepP (n : Nat) (src dst : GEdge → Nat) (es : List GEdge) (F : BM) : Costed BM :=
  allocP (Array.replicate n false) n >>= fun z => foldlC (stepEdgeP src dst F) z es

theorem stepEdgeP_val (src dst : GEdge → Nat) (F acc : BM) (e : GEdge) :
    (stepEdgeP src dst F acc e).val = (stepEdge src dst onTrue F acc e).val := by
  simp only [stepEdgeP, stepEdge, onTrue, val_bind, rdP_val, opP_val, val_mk, Bool.true_and]
  cases h : F[src e]?.getD false <;> simp [h, bget]

theorem stepP_val (n : Nat) (src dst : GEdge → Nat) (es : List GEdge) (F : BM) :
    (stepP n src dst es F).val = (stepC n src dst onTrue es F).val := by
  simp only [stepP, stepC, bEmptyC, val_bind, allocP_val, foldlC_val, val_mk]
  congr 1
  funext s a
  exact stepEdgeP_val src dst F s a

theorem stepEdgeP_work_le (src dst : GEdge → Nat) (F acc : BM) (e : GEdge) :
    (stepEdgeP src dst F acc e).work ≤ 3 := by
  simp only [stepEdgeP, work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val]
  cases F[src e]?.getD false <;> simp

theorem stepP_work_le (n : Nat) (src dst : GEdge → Nat) (es : List GEdge) (F : BM) :
    (stepP n src dst es F).work ≤ n + 4 * es.length + 2 := by
  simp only [stepP, work_bind, allocP_work, allocP_val]
  have := foldlC_work_le (stepEdgeP src dst F) 3 (fun b a => stepEdgeP_work_le src dst F b a)
    (Array.replicate n false) es
  omega

/-- Initial distances: allocation `n + 1`, per cell a read and a branch. -/
def initDP (n : Nat) (A : BM) : Costed (Array (Option Nat)) :=
  ofFnP n (fun i => rdP A i false >>= fun a => opP (if a then some 0 else none))

theorem initDP_val (n : Nat) (A : BM) : (initDP n A).val = (initDC n A).val := rfl

theorem initDP_work (n : Nat) (A : BM) : (initDP n A).work = 3 * n + 1 := by
  simp only [initDP, ofFnP_work, work_bind, rdP_work, opP_work]
  have := sum_range_affine n 0 2 (fun _ => 0)
  simp only [Nat.zero_mul, Nat.zero_add] at this
  rw [this]; omega

/-- Distance update: allocation `n + 1`; per cell a read of `D`, the `Option` dispatch on it
(**P5**, charged on both branches), and on `none` a read of `A` and the Boolean branch.
On one cell with entry `none` the count is 6 (`updDP_work_one_cell`). -/
def updDP (n : Nat) (D : Array (Option Nat)) (A : BM) (r : Nat) : Costed (Array (Option Nat)) :=
  ofFnP n (fun i => rdP D i none >>= fun d => opP () >>= fun _ => match d with
    | some k => pure (some k)
    | none => rdP A i false >>= fun a => opP (if a then some r else none))

theorem updDP_val (n : Nat) (D : Array (Option Nat)) (A : BM) (r : Nat) :
    (updDP n D A r).val = (updDC n D A r).val := by
  simp only [updDP, updDC, ofFnP_val, val_mk, val_bind, rdP_val]
  congr 1
  funext i
  unfold dget
  split
  · simp_all
  · rename_i h
    rw [h]
    rfl

theorem updDP_work_le (n : Nat) (D : Array (Option Nat)) (A : BM) (r : Nat) :
    (updDP n D A r).work ≤ 5 * n + 1 := by
  have := ofFnP_work_le n 4 (fun i => rdP D i none >>= fun d => opP () >>= fun _ => match d with
    | some k => pure (some k)
    | none => rdP A i false >>= fun a => opP (if a then some r else none)) (fun i _ => by
      simp only [work_bind, rdP_work, opP_work, val_bind, rdP_val, opP_val]
      split <;> simp)
  simp only [updDP]
  omega

/-- **One cell** (entry `none`, bit `false`): allocation 2, read `D` 1, dispatch 1, read `A` 1,
Boolean branch 1. -/
theorem updDP_work_one_cell : (updDP 1 #[none] #[false] 0).work = 6 := by decide

section Generic
variable (n : Nat) (src' dst' : GEdge → Nat) (es : List GEdge)

/-- Distance rounds in model P (the loop of `Combined.distLoop`).  Per round: one loop step
(**P2**), which under the declared traversal-control rule also covers the end test and the
decrement of the round fuel; and the increment `r + 1` (**P5**).  That increment is charged
because its result is **distance data** — the value `updDP` writes into the distance table — not
because counter arithmetic in general is charged separately: an index used only to stop or select
is traversal control and is included in its P1/P2 step (module header, model P). -/
def distLoopP : Nat → Nat → BM → Array (Option Nat) → Costed (Array (Option Nat))
  | 0, _, _, D => ⟨D, 1⟩
  | fuel + 1, r, A, D =>
    let A1 := stepP n src' dst' es A
    let A2 := bOrP n A A1.val
    let D2 := updDP n D A2.val (r + 1)
    let rest := distLoopP fuel (r + 1) A2.val D2.val
    ⟨rest.val, A1.work + A2.work + D2.work + rest.work + 2⟩

theorem distLoopP_val : ∀ (fuel r : Nat) (A : BM) (D : Array (Option Nat)),
    (distLoopP n src' dst' es fuel r A D).val = (distLoop n src' dst' es fuel r A D).val
  | 0, _, _, _ => rfl
  | fuel + 1, r, A, D => by
    simp only [distLoopP, distLoop, val_mk]
    rw [stepP_val, bOrP_val, updDP_val]
    exact distLoopP_val fuel (r + 1) _ _

theorem distLoopP_work_le : ∀ (fuel r : Nat) (A : BM) (D : Array (Option Nat)),
    (distLoopP n src' dst' es fuel r A D).work ≤ fuel * (10 * n + 4 * es.length + 6) + 1
  | 0, _, _, _ => by simp [distLoopP]
  | fuel + 1, r, A, D => by
    simp only [distLoopP, work_mk]
    have h1 := stepP_work_le n src' dst' es A
    have h2 := bOrP_work n A (stepP n src' dst' es A).val
    have h3 := updDP_work_le n D (bOrP n A (stepP n src' dst' es A).val).val (r + 1)
    have h4 := distLoopP_work_le fuel (r + 1) (bOrP n A (stepP n src' dst' es A).val).val
      (updDP n D (bOrP n A (stepP n src' dst' es A).val).val (r + 1)).val
    rw [Nat.succ_mul]
    omega

def distP (A : BM) (R : Nat) : Costed (Array (Option Nat)) :=
  let D0 := initDP n A
  let L := distLoopP n src' dst' es R 0 A D0.val
  ⟨L.val, D0.work + L.work⟩

theorem distP_val (A : BM) (R : Nat) : (distP n src' dst' es A R).val = (distC n src' dst' es A R).val := by
  simp only [distP, distC, val_mk, initDP_val]
  exact distLoopP_val n src' dst' es R 0 A _

theorem distP_work_le (A : BM) (R : Nat) :
    (distP n src' dst' es A R).work ≤ 3 * n + 2 + R * (10 * n + 4 * es.length + 6) := by
  have h0 := initDP_work n A
  have := distLoopP_work_le n src' dst' es R 0 A (initDP n A).val
  simp only [distP, work_mk]
  omega

end Generic

/-- The safe distance test in model P.  **Each `Option` argument is dispatched on separately**
(one **P5** operation each, as model P declares): a `none` first argument stops after one dispatch,
`some`/`none` after two, and `some`/`some` after two dispatches and the five word operations
`a < ℓ`, `ℓ - 1`, `- a`, `≤`, `&&`. -/
def okDistP (ℓ : Nat) (x y : Option Nat) : Costed Bool :=
  opP () >>= fun _ => match x with
  | none => pure false
  | some a => opP () >>= fun _ => match y with
    | none => pure false
    | some b => opP (decide (a < ℓ)) >>= fun c1 => opP (ℓ - 1) >>= fun l1 =>
      opP (l1 - a) >>= fun d => opP (decide (b ≤ d)) >>= fun c2 => opP (c1 && c2)

theorem okDistP_val (ℓ : Nat) (x y : Option Nat) : (okDistP ℓ x y).val = okDist ℓ x y := by
  cases x <;> cases y <;> rfl

/-- The three constructor combinations against the declared kit. -/
theorem okDistP_work_none (ℓ : Nat) (y : Option Nat) : (okDistP ℓ none y).work = 1 := rfl
theorem okDistP_work_some_none (ℓ a : Nat) : (okDistP ℓ (some a) none).work = 2 := rfl
theorem okDistP_work_some_some (ℓ a b : Nat) : (okDistP ℓ (some a) (some b)).work = 7 := rfl

theorem okDistP_work_le (ℓ : Nat) (x y : Option Nat) : (okDistP ℓ x y).work ≤ 7 := by
  cases x with
  | none => rw [okDistP_work_none]; omega
  | some a => cases y with
    | none => rw [okDistP_work_some_none]; omega
    | some b => rw [okDistP_work_some_some]

/-- **The combined cone in model P.**  Same computation as `Combined.tconeC`: the round count
`R = min (ℓ - 1) n` (two operations), the two capped distance arrays, and the edge filter (two
reads and the safe test per edge). -/
def tconeP (n : Nat) (es : List GEdge) (Sb Tb : BM) (ℓ : Nat) : Costed (List GEdge) :=
  opP (ℓ - 1) >>= fun l1 => opP (min l1 n) >>= fun R =>
    let DF := distP n GEdge.src GEdge.dst es Sb R
    let DB := distP n GEdge.dst GEdge.src es Tb R
    let out := filterC (fun e => rdP DF.val e.src none >>= fun x => rdP DB.val e.dst none >>= fun y =>
      okDistP ℓ x y) es
    ⟨out.val, DF.work + DB.work + out.work⟩

/-- **Same output as the counted cone `tconeC`** (and hence the semantic `T`, `tconeC_eq`). -/
theorem tconeP_val (n : Nat) (es : List GEdge) (Sb Tb : BM) (ℓ : Nat) :
    (tconeP n es Sb Tb ℓ).val = (tconeC n es Sb Tb ℓ).val := by
  simp only [tconeP, tconeC, val_bind, opP_val, val_mk, filterC_val, distP_val]
  congr 1
  funext e
  simp only [val_bind, rdP_val, okDistP_val]
  rfl

/-- **Derived count of the combined cone** (model P). -/
theorem tconeP_work_le (n : Nat) (es : List GEdge) (Sb Tb : BM) (ℓ : Nat) :
    (tconeP n es Sb Tb ℓ).work ≤
      2 * (3 * n + 2 + min (ℓ - 1) n * (10 * n + 4 * es.length + 6)) + 10 * es.length + 3 := by
  simp only [tconeP, work_bind, opP_work, val_bind, opP_val, work_mk]
  have h1 := distP_work_le n GEdge.src GEdge.dst es Sb (min (ℓ - 1) n)
  have h2 := distP_work_le n GEdge.dst GEdge.src es Tb (min (ℓ - 1) n)
  have h3 := filterC_work_le (fun e => rdP (distP n GEdge.src GEdge.dst es Sb (min (ℓ - 1) n)).val e.src none >>=
      fun x => rdP (distP n GEdge.dst GEdge.src es Tb (min (ℓ - 1) n)).val e.dst none >>= fun y =>
      okDistP ℓ x y) 9 es (fun e _ => by
        simp only [work_bind, rdP_work]
        have := okDistP_work_le ℓ ((distP n GEdge.src GEdge.dst es Sb (min (ℓ - 1) n)).val[e.src]?.getD none)
          ((distP n GEdge.dst GEdge.src es Tb (min (ℓ - 1) n)).val[e.dst]?.getD none)
        simp only [rdP_val]
        omega)
  omega

/-- The derived cone count does not depend on `ℓ` beyond `min (ℓ - 1) n ≤ n`. -/
theorem tconeP_work_le_n (n : Nat) (es : List GEdge) (Sb Tb : BM) (ℓ : Nat) :
    (tconeP n es Sb Tb ℓ).work ≤ 2 * (3 * n + 2 + n * (10 * n + 4 * es.length + 6)) + 10 * es.length + 3 := by
  have h := tconeP_work_le n es Sb Tb ℓ
  have : min (ℓ - 1) n * (10 * n + 4 * es.length + 6) ≤ n * (10 * n + 4 * es.length + 6) :=
    Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
  omega

/-- **A one-vertex cone**: one self-edge, source and target masks `#[true]`, bound `1` (no
distance round).  Header 2; two initial distance arrays and loop exits 10; filter: two reads, the
two `Option` dispatches and five operations, one visited cell and the exit, 11.  The count is 23,
and the derived envelope is tight here (`tconeP_selfEdge_envelope`). -/
theorem tconeP_selfEdge : (tconeP 1 [⟨0, 0, .always⟩] #[true] #[true] 1).work = 23 := by decide

theorem tconeP_selfEdge_envelope :
    2 * (3 * 1 + 2 + min (1 - 1) 1 * (10 * 1 + 4 * 1 + 6)) + 10 * 1 + 3 = 23 := by decide

end Combined.CostP
