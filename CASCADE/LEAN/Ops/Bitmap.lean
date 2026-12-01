import Ops.Costed

/-!
# Ops.Bitmap — blob sets as bitmaps, and counted bounded reachability

The list-based cone of `Reduce.Walk` (`Reduce.fwdSet`, `Reduce.backSet`) represents blob sets as
lists and tests membership by scanning (`O(ℓ·n²·|E|)` list operations). Here a blob set is an `Array
Bool` of size `n` and one relaxation step costs `O(n + |E|)` counted steps. The membership theorems
are stated for an arbitrary step relation given by an edge list, a source/target projection and a
costed activity test, so that the same code serves the conservative cone (every edge active) and the
gated evaluation (an edge active when its compiled gate holds under an assignment).
-/

namespace Ops
open Costed

/-- A blob set over `0 … n-1`. -/
abbrev BM := Array Bool

@[inline] def bget (b : BM) (i : Nat) : Bool := b[i]?.getD false

theorem bget_replicate (n i : Nat) : bget (Array.replicate n false) i = false := by
  unfold bget; rw [Array.getElem?_replicate]; split <;> rfl

theorem bget_lt {b : BM} {i : Nat} (h : bget b i = true) : i < b.size := by
  unfold bget at h
  rcases Nat.lt_or_ge i b.size with hi | hi
  · exact hi
  · rw [Array.getElem?_eq_none hi] at h; cases h

theorem bget_set (b : BM) (i j : Nat) :
    bget (b.setIfInBounds i true) j = true ↔ (i = j ∧ j < b.size) ∨ bget b j = true := by
  unfold bget
  rw [Array.getElem?_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    by_cases hs : i < b.size
    · simp [hs]
    · simp only [hs, ite_true, ite_false, Option.getD_none, Bool.false_eq_true, and_false, false_or]
      rw [Array.getElem?_eq_none (by omega)]; simp
  · simp [hij]

/-- An empty bitmap of size `n` (allocation charged `n + 1`). -/
def bEmptyC (n : Nat) : Costed BM := ⟨Array.replicate n false, n + 1⟩

/-- Pointwise union (charged `n + 1`). -/
def bOrC (n : Nat) (A B : BM) : Costed BM :=
  ⟨Array.ofFn (n := n) (fun i => bget A i.val || bget B i.val), n + 1⟩

theorem bget_ofFn (n : Nat) (f : Fin n → Bool) (j : Nat) :
    bget (Array.ofFn f) j = if h : j < n then f ⟨j, h⟩ else false := by
  unfold bget
  rw [Array.getElem?_ofFn]
  split <;> simp

theorem bOrC_get (n : Nat) (A B : BM) (j : Nat) :
    bget (bOrC n A B).val j = true ↔ j < n ∧ (bget A j = true ∨ bget B j = true) := by
  simp only [bOrC, val_mk, bget_ofFn]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem bOrC_size (n : Nat) (A B : BM) : (bOrC n A B).val.size = n := by simp [bOrC]

/-- A bitmap from a predicate (charged `n + 1` plus the predicate's work at each index). -/
def bOfC (n : Nat) (p : Nat → Costed Bool) : Costed BM :=
  ⟨Array.ofFn (n := n) (fun i => (p i.val).val),
   ((List.range n).map (fun i => (p i).work)).sum + n + 1⟩

theorem bOfC_get (n : Nat) (p : Nat → Costed Bool) (j : Nat) :
    bget (bOfC n p).val j = true ↔ j < n ∧ (p j).val = true := by
  simp only [bOfC, val_mk, bget_ofFn]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem sum_range_le (n c : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i ≤ c) :
    ((List.range n).map f).sum ≤ n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [Nat.succ_mul]; omega

theorem bOfC_work_le (n c : Nat) (p : Nat → Costed Bool) (h : ∀ i, (p i).work ≤ c) :
    (bOfC n p).work ≤ n * c + n + 1 := by
  simp only [bOfC, work_mk]
  have := sum_range_le n c (fun i => (p i).work) (fun i _ => h i)
  omega

/-! ## One relaxation step -/

section Step
variable {α : Type} (n : Nat) (src dst : α → Nat) (on : α → Costed Bool)

/-- The step body for one edge (charged the activity test plus 2). -/
def stepEdge (F : BM) (acc : BM) (e : α) : Costed BM :=
  let o := on e
  ⟨if o.val && bget F (src e) then acc.setIfInBounds (dst e) true else acc, o.work + 2⟩

/-- **One forward step**: `dst e` is marked when `e` is active and `src e` is marked in `F`. -/
def stepC (es : List α) (F : BM) : Costed BM :=
  let z := bEmptyC n
  let r := foldlC (stepEdge src dst on F) z.val es
  ⟨r.val, z.work + r.work⟩

theorem stepEdge_size (F acc : BM) (e : α) : (stepEdge src dst on F acc e).val.size = acc.size := by
  simp only [stepEdge, val_mk]; split <;> simp

theorem foldl_step_get (F : BM) (j : Nat) :
    ∀ (es : List α) (acc : BM),
      bget (es.foldl (fun s a => (stepEdge src dst on F s a).val) acc) j = true ↔
        bget acc j = true ∨ (j < acc.size ∧ ∃ e ∈ es, (on e).val = true ∧ bget F (src e) = true ∧
          dst e = j)
  | [], acc => by simp
  | e :: es, acc => by
    simp only [List.foldl_cons]
    rw [foldl_step_get F j es, stepEdge_size]
    simp only [stepEdge, val_mk]
    by_cases ho : (on e).val = true ∧ bget F (src e) = true
    · have hb : ((on e).val && bget F (src e)) = true := by simp [ho.1, ho.2]
      simp only [hb, ite_true, bget_set]
      constructor
      · rintro ((⟨rfl, hj⟩ | h) | ⟨hj, e', he', h'⟩)
        · exact Or.inr ⟨hj, e, by simp, ho.1, ho.2, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨hj, e', by simp [he'], h'⟩
      · rintro (h | ⟨hj, e', he', h1, h2, h3⟩)
        · exact Or.inl (Or.inr h)
        · simp only [List.mem_cons] at he'
          rcases he' with rfl | he'
          · exact Or.inl (Or.inl ⟨h3, hj⟩)
          · exact Or.inr ⟨hj, e', he', h1, h2, h3⟩
    · have hb : ((on e).val && bget F (src e)) = false := by
        cases h1 : (on e).val <;> cases h2 : bget F (src e) <;> simp_all
      simp only [hb, Bool.false_eq_true, ite_false]
      constructor
      · rintro (h | ⟨hj, e', he', h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨hj, e', by simp [he'], h'⟩
      · rintro (h | ⟨hj, e', he', h1, h2, h3⟩)
        · exact Or.inl h
        · simp only [List.mem_cons] at he'
          rcases he' with rfl | he'
          · exact absurd ⟨h1, h2⟩ ho
          · exact Or.inr ⟨hj, e', he', h1, h2, h3⟩

/-- **Membership after one step.** -/
theorem stepC_get (es : List α) (F : BM) (j : Nat) :
    bget (stepC n src dst on es F).val j = true ↔
      j < n ∧ ∃ e ∈ es, (on e).val = true ∧ bget F (src e) = true ∧ dst e = j := by
  simp only [stepC, bEmptyC, foldlC_val, val_mk]
  rw [foldl_step_get, bget_replicate, Array.size_replicate]
  simp

theorem stepC_work_le (c : Nat) (es : List α) (hc : ∀ e ∈ es, (on e).work ≤ c) (F : BM) :
    (stepC n src dst on es F).work ≤ n + 1 + (es.length * (c + 3) + 1) := by
  simp only [stepC, bEmptyC, work_mk]
  have := foldlC_work_le_mem (stepEdge src dst on F) (c + 2) es
    (fun acc e he => by simp only [stepEdge, work_mk]; have := hc e he; omega)
    (Array.replicate n false)
  have e : es.length * (c + 2 + 1) = es.length * (c + 3) := by rw [Nat.add_assoc]
  omega

end Step

/-! ## Walks of an abstract step relation -/

/-- A walk of exactly `k` steps of a relation on natural numbers. -/
inductive CWalk (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | nil (a : Nat) : CWalk R 0 a a
  | cons {k a m b : Nat} : R a m → CWalk R k m b → CWalk R (k + 1) a b

theorem CWalk.snoc {R : Nat → Nat → Prop} {m b : Nat} (hr : R m b) :
    ∀ {k a : Nat}, CWalk R k a m → CWalk R (k + 1) a b := by
  intro k a h
  revert hr
  induction h with
  | nil a => intro hr; exact CWalk.cons hr (CWalk.nil b)
  | cons h1 _ ih => intro hr; exact CWalk.cons h1 (ih hr)

theorem CWalk.unsnoc {R : Nat → Nat → Prop} :
    ∀ (k : Nat) {a b : Nat}, CWalk R (k + 1) a b → ∃ m, CWalk R k a m ∧ R m b
  | 0, a, b, h => by
    cases h with
    | cons h1 h2 => cases h2; exact ⟨a, CWalk.nil a, h1⟩
  | k + 1, a, b, h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨m', h3, h4⟩ := CWalk.unsnoc k h2
      exact ⟨m', CWalk.cons h1 h3, h4⟩

/-- Reversing a walk reverses its relation. -/
theorem CWalk.rev {R : Nat → Nat → Prop} :
    ∀ {k a b : Nat}, CWalk R k a b → CWalk (fun x y => R y x) k b a := by
  intro k a b h
  induction h with
  | nil a => exact CWalk.nil a
  | cons h1 _ ih => exact @CWalk.snoc (fun x y => R y x) _ _ h1 _ _ ih

theorem CWalk.mono {R R' : Nat → Nat → Prop} (hR : ∀ a b, R a b → R' a b) :
    ∀ {k a b : Nat}, CWalk R k a b → CWalk R' k a b := by
  intro k a b h
  induction h with
  | nil a => exact CWalk.nil a
  | cons h1 _ ih => exact CWalk.cons (hR _ _ h1) ih

section Reach
variable {α : Type} (n : Nat) (src dst : α → Nat) (on : α → Costed Bool) (es : List α)

/-- The step relation an edge list induces. -/
def StepRel (a b : Nat) : Prop :=
  b < n ∧ ∃ e ∈ es, (on e).val = true ∧ src e = a ∧ dst e = b

/-- One step of the accumulation loop: advance the frontier, add it to the accumulator. -/
def accStep (p : BM × BM) : Costed (BM × BM) :=
  let F' := stepC n src dst on es p.1
  let A' := bOrC n p.2 F'.val
  ⟨(F'.val, A'.val), F'.work + A'.work⟩

/-- **Blobs reachable by a walk of `1 … ℓ` active edges** from a marked blob. -/
def reachWithinC (ℓ : Nat) (S : BM) : Costed BM :=
  let z := bEmptyC n
  let r := iterC (accStep n src dst on es) ℓ (S, z.val)
  ⟨r.val.2, z.work + r.work⟩

theorem iterC_val_succ {β : Type} (f : β → Costed β) (k : Nat) (b : β) :
    (iterC f (k + 1) b).val = (iterC f k (f b).val).val := rfl

theorem iterC_val_zero {β : Type} (f : β → Costed β) (b : β) : (iterC f 0 b).val = b := rfl

theorem accStep_get (p : BM × BM) (j : Nat) :
    (bget (accStep n src dst on es p).val.1 j = true ↔
      ∃ s, bget p.1 s = true ∧ StepRel n src dst on es s j) ∧
    (bget (accStep n src dst on es p).val.2 j = true ↔
      j < n ∧ (bget p.2 j = true ∨ ∃ s, bget p.1 s = true ∧ StepRel n src dst on es s j)) := by
  simp only [accStep, val_mk]
  rw [bOrC_get, stepC_get]
  constructor
  · constructor
    · rintro ⟨hj, e, he, h1, h2, h3⟩; exact ⟨src e, h2, hj, e, he, h1, rfl, h3⟩
    · rintro ⟨s, hs, hj, e, he, h1, h2, h3⟩; exact ⟨hj, e, he, h1, h2 ▸ hs, h3⟩
  · constructor
    · rintro ⟨hj, h | ⟨_, e, he, h1, h2, h3⟩⟩
      · exact ⟨hj, Or.inl h⟩
      · exact ⟨hj, Or.inr ⟨src e, h2, hj, e, he, h1, rfl, h3⟩⟩
    · rintro ⟨hj, h | ⟨s, hs, _, e, he, h1, h2, h3⟩⟩
      · exact ⟨hj, Or.inl h⟩
      · exact ⟨hj, Or.inr ⟨hj, e, he, h1, h2 ▸ hs, h3⟩⟩

/-- Invariant of the accumulation loop. -/
theorem iter_acc_get :
    ∀ (r : Nat) (p : BM × BM) (j : Nat), p.2.size = n →
      (bget (iterC (accStep n src dst on es) r p).val.2 j = true ↔
        bget p.2 j = true ∨ ∃ k, 1 ≤ k ∧ k ≤ r ∧ ∃ s, bget p.1 s = true ∧
          CWalk (StepRel n src dst on es) k s j)
  | 0, p, j, _ => by
    rw [iterC_val_zero]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨k, h1, h2, _⟩)
      · exact h
      · omega
  | r + 1, p, j, hsz => by
    rw [iterC_val_succ]
    have hsz' : (accStep n src dst on es p).val.2.size = n := by
      simp [accStep, bOrC_size]
    rw [iter_acc_get r _ j hsz']
    have hA := (accStep_get n src dst on es p j).2
    constructor
    · rintro (h | ⟨k, hk1, hk2, s, hs, hw⟩)
      · rcases hA.mp h with ⟨_, h | ⟨s, hs, hst⟩⟩
        · exact Or.inl h
        · exact Or.inr ⟨1, Nat.le_refl _, by omega, s, hs, CWalk.cons hst (CWalk.nil j)⟩
      · obtain ⟨s0, hs0, hst⟩ := ((accStep_get n src dst on es p s).1).mp hs
        exact Or.inr ⟨k + 1, by omega, by omega, s0, hs0, CWalk.cons hst hw⟩
    · rintro (h | ⟨k, hk1, hk2, s, hs, hw⟩)
      · exact Or.inl (hA.mpr ⟨by rw [← hsz]; exact bget_lt h, Or.inl h⟩)
      · cases hw with
        | nil => omega
        | @cons k' _ m _ hst hw' =>
          cases k' with
          | zero =>
            cases hw'
            exact Or.inl (hA.mpr ⟨hst.1, Or.inr ⟨s, hs, hst⟩⟩)
          | succ k'' =>
            refine Or.inr ⟨k'' + 1, by omega, by omega, m, ?_, hw'⟩
            exact ((accStep_get n src dst on es p m).1).mpr ⟨s, hs, hst⟩

/-- **Membership of the bounded reach set.** -/
theorem reachWithinC_get (ℓ : Nat) (S : BM) (j : Nat) :
    bget (reachWithinC n src dst on es ℓ S).val j = true ↔
      ∃ k, 1 ≤ k ∧ k ≤ ℓ ∧ ∃ s, bget S s = true ∧ CWalk (StepRel n src dst on es) k s j := by
  simp only [reachWithinC, bEmptyC, val_mk]
  rw [iter_acc_get n src dst on es ℓ _ j (by simp), bget_replicate]
  simp

theorem accStep_work_le (c : Nat) (hc : ∀ e ∈ es, (on e).work ≤ c) (p : BM × BM) :
    (accStep n src dst on es p).work ≤ 2 * n + 3 + es.length * (c + 3) := by
  simp only [accStep, work_mk, bOrC]
  have := stepC_work_le n src dst on c es hc p.1
  omega

theorem reachWithinC_work_le (c : Nat) (hc : ∀ e ∈ es, (on e).work ≤ c) (ℓ : Nat) (S : BM) :
    (reachWithinC n src dst on es ℓ S).work ≤
      n + 2 + ℓ * (2 * n + 4 + es.length * (c + 3)) := by
  simp only [reachWithinC, bEmptyC, work_mk]
  have := iterC_work_le (accStep n src dst on es) (2 * n + 3 + es.length * (c + 3))
    (accStep_work_le n src dst on es c hc) ℓ (S, Array.replicate n false)
  have e : 2 * n + 3 + es.length * (c + 3) + 1 = 2 * n + 4 + es.length * (c + 3) := by omega
  rw [e] at this
  omega

/-- Blobs reachable within `0 … k` steps (the start set included). -/
def closureC (k : Nat) (S : BM) : Costed BM :=
  let A := reachWithinC n src dst on es k S
  let U := bOrC n S A.val
  ⟨U.val, A.work + U.work⟩

theorem closureC_get (k : Nat) (S : BM) (hS : S.size = n) (j : Nat) :
    bget (closureC n src dst on es k S).val j = true ↔
      ∃ i, i ≤ k ∧ ∃ s, bget S s = true ∧ CWalk (StepRel n src dst on es) i s j := by
  simp only [closureC, val_mk]
  rw [bOrC_get, reachWithinC_get]
  constructor
  · rintro ⟨_, h | ⟨i, _, hi, s, hs, hw⟩⟩
    · exact ⟨0, Nat.zero_le _, j, h, CWalk.nil j⟩
    · exact ⟨i, hi, s, hs, hw⟩
  · rintro ⟨i, hi, s, hs, hw⟩
    cases i with
    | zero =>
      cases hw
      exact ⟨by rw [← hS]; exact bget_lt hs, Or.inl hs⟩
    | succ i' =>
      obtain ⟨m, _, hmj⟩ := CWalk.unsnoc i' hw
      exact ⟨hmj.1, Or.inr ⟨i' + 1, by omega, hi, s, hs, hw⟩⟩

theorem closureC_work_le (c : Nat) (hc : ∀ e ∈ es, (on e).work ≤ c) (k : Nat) (S : BM) :
    (closureC n src dst on es k S).work ≤
      2 * n + 3 + k * (2 * n + 4 + es.length * (c + 3)) := by
  simp only [closureC, work_mk, bOrC]
  have := reachWithinC_work_le n src dst on es c hc k S
  omega

end Reach

/-- Does a bitmap meet another?  Charged `2n + 1`: materializing `0 … n-1` and scanning it. -/
def bMeetC (n : Nat) (A B : BM) : Costed Bool :=
  ⟨(List.range n).any (fun i => bget A i && bget B i), 2 * n + 1⟩

theorem bMeetC_val (n : Nat) (A B : BM) :
    (bMeetC n A B).val = true ↔ ∃ i, i < n ∧ bget A i = true ∧ bget B i = true := by
  simp [bMeetC]

end Ops
