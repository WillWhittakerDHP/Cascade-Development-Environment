/-!
# Ops.Costed — an explicit counted-work model

A computation of type `Costed α` returns a value **and** the number of primitive steps it
charged.  The certified path (`Ops.Certified`) is written *once*, in this monad: the executable
runs exactly this code, and the counter it reports is the counter the theorems bound.  Nothing is
estimated after the fact.

## The work model (declared)

* Abstract machine: a RAM with unit-cost access to an array cell (`Array.getD`,
  `Array.setIfInBounds`), unit-cost comparison / addition / `testBit` on machine words, and
  unit-cost list cons-cell visits.
* Every list traversal charges one step per cell visited plus one for the end of the list
  (`mapC`, `filterC`, `anyC`, `foldlC`); every array allocation of size `n` charges `n + 1`.
* Word-size assumption: every natural number compared or added in unit time is below `2^62`.
  For counts, lengths and certificates the certified path enforces this itself: it refuses
  unless the allowance `B` is below `2^62`, its certificate arithmetic saturates at `2^62`
  (`Ops.Certified`: `satAdd`, `satMul`, `satPow2`), and every count it relies on is bounded
  by the certificate.  For *identifiers* in the input (blob, description, bearer and attribute
  numbers) it is an assumption about the input representation, stated and not checked.  *Masks*
  (numbers below `2^g` for `g` unsettled variables) are built and tested only when they fit:
  `Ops.runC_answered_wordRange` proves it for every answered run, and the extremes plan is used
  only below 62 unsettled variables.
* Primitive charges written as `⟨value, charge⟩` are annotations (the trusted base): each states
  the loop it covers and is checked by inspection, not derived from an instrumented semantics.
* What is **not** modeled: the Lean runtime's own allocation, reference counting and garbage
  collection; closures supplied *as input* (the organization's `sub`/`μ` functions) are read once
  per blob and charged by the length of the list they return (the declared input representation
  is their tabulation).
-/

namespace Ops

universe u v

/-- A value together with the number of primitive steps charged to compute it. -/
structure Costed (α : Type u) where
  val : α
  work : Nat

namespace Costed

@[inline] def ret {α : Type u} (a : α) : Costed α := ⟨a, 0⟩

@[inline] def bnd {α β : Type u} (x : Costed α) (f : α → Costed β) : Costed β :=
  let y := f x.val
  ⟨y.val, x.work + y.work⟩

instance : Monad Costed where
  pure := ret
  bind := bnd

variable {α β γ : Type u}

@[simp] theorem val_pure (a : α) : (pure a : Costed α).val = a := rfl
@[simp] theorem work_pure (a : α) : (pure a : Costed α).work = 0 := rfl
@[simp] theorem val_bind (x : Costed α) (f : α → Costed β) : (x >>= f).val = (f x.val).val := rfl
@[simp] theorem work_bind (x : Costed α) (f : α → Costed β) :
    (x >>= f).work = x.work + (f x.val).work := rfl
@[simp] theorem val_mk (a : α) (k : Nat) : (Costed.mk a k).val = a := rfl
@[simp] theorem work_mk (a : α) (k : Nat) : (Costed.mk a k).work = k := rfl

/-! ## Costed list combinators -/

/-- Map with a costed function: one step per cell plus one for the end. -/
def mapC (f : α → Costed β) : List α → Costed (List β)
  | [] => ⟨[], 1⟩
  | a :: l =>
    let y := f a
    let r := mapC f l
    ⟨y.val :: r.val, y.work + r.work + 1⟩

@[simp] theorem mapC_val (f : α → Costed β) : ∀ l : List α, (mapC f l).val = l.map (fun a => (f a).val)
  | [] => rfl
  | a :: l => by simp [mapC, mapC_val f l]

theorem mapC_work_eq (f : α → Costed β) :
    ∀ l : List α, (mapC f l).work = (l.map (fun a => (f a).work)).sum + l.length + 1
  | [] => rfl
  | a :: l => by simp only [mapC, mapC_work_eq f l, List.map_cons, List.sum_cons, List.length_cons]; omega

theorem mapC_work_le (f : α → Costed β) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, (f a).work ≤ c) → (mapC f l).work ≤ l.length * (c + 1) + 1
  | [] => fun _ => by simp [mapC]
  | a :: l => fun h => by
    have h1 := h a (by simp)
    have h2 := mapC_work_le f c l (fun x hx => h x (by simp [hx]))
    simp only [mapC, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- Filter with a costed predicate. -/
def filterC (p : α → Costed Bool) : List α → Costed (List α)
  | [] => ⟨[], 1⟩
  | a :: l =>
    let y := p a
    let r := filterC p l
    ⟨if y.val then a :: r.val else r.val, y.work + r.work + 1⟩

@[simp] theorem filterC_val (p : α → Costed Bool) :
    ∀ l : List α, (filterC p l).val = l.filter (fun a => (p a).val)
  | [] => rfl
  | a :: l => by
    simp only [filterC, filterC_val p l, List.filter_cons]

theorem filterC_work_le (p : α → Costed Bool) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, (p a).work ≤ c) → (filterC p l).work ≤ l.length * (c + 1) + 1
  | [] => fun _ => by simp [filterC]
  | a :: l => fun h => by
    have h1 := h a (by simp)
    have h2 := filterC_work_le p c l (fun x hx => h x (by simp [hx]))
    simp only [filterC, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- Existential scan with a costed predicate (stops at the first success). -/
def anyC (p : α → Costed Bool) : List α → Costed Bool
  | [] => ⟨false, 1⟩
  | a :: l =>
    let y := p a
    if y.val then ⟨true, y.work + 1⟩
    else
      let r := anyC p l
      ⟨r.val, y.work + r.work + 1⟩

@[simp] theorem anyC_val (p : α → Costed Bool) : ∀ l : List α, (anyC p l).val = l.any (fun a => (p a).val)
  | [] => rfl
  | a :: l => by
    simp only [anyC, List.any_cons]
    by_cases h : (p a).val = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ite_false, anyC_val p l, Bool.false_or]

theorem anyC_work_le (p : α → Costed Bool) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, (p a).work ≤ c) → (anyC p l).work ≤ l.length * (c + 1) + 1
  | [] => fun _ => by simp [anyC]
  | a :: l => fun h => by
    have h1 := h a (by simp)
    have h2 := anyC_work_le p c l (fun x hx => h x (by simp [hx]))
    simp only [anyC, List.length_cons]
    rw [Nat.succ_mul]
    split <;> simp only <;> omega

/-- Left fold with a costed step. -/
def foldlC (f : β → α → Costed β) : β → List α → Costed β
  | b, [] => ⟨b, 1⟩
  | b, a :: l =>
    let y := f b a
    let r := foldlC f y.val l
    ⟨r.val, y.work + r.work + 1⟩

@[simp] theorem foldlC_val (f : β → α → Costed β) :
    ∀ (b : β) (l : List α), (foldlC f b l).val = l.foldl (fun s a => (f s a).val) b
  | b, [] => rfl
  | b, a :: l => by simp [foldlC, foldlC_val f _ l]

theorem foldlC_work_le (f : β → α → Costed β) (c : Nat) (hc : ∀ b a, (f b a).work ≤ c) :
    ∀ (b : β) (l : List α), (foldlC f b l).work ≤ l.length * (c + 1) + 1
  | b, [] => by simp [foldlC]
  | b, a :: l => by
    have h1 := hc b a
    have h2 := foldlC_work_le f c hc (f b a).val l
    simp only [foldlC, List.length_cons]
    rw [Nat.succ_mul]
    omega

theorem foldlC_work_le_mem (f : β → α → Costed β) (c : Nat) :
    ∀ (l : List α), (∀ b, ∀ a ∈ l, (f b a).work ≤ c) → ∀ (b : β), (foldlC f b l).work ≤ l.length * (c + 1) + 1
  | [], _, b => by simp [foldlC]
  | a :: l, hc, b => by
    have h1 := hc b a (by simp)
    have h2 := foldlC_work_le_mem f c l (fun b' a' ha' => hc b' a' (by simp [ha'])) (f b a).val
    simp only [foldlC, List.length_cons]
    rw [Nat.succ_mul]
    omega

/-- `k`-fold iteration of a costed step. -/
def iterC (f : β → Costed β) : Nat → β → Costed β
  | 0, b => ⟨b, 1⟩
  | k + 1, b =>
    let y := f b
    let r := iterC f k y.val
    ⟨r.val, y.work + r.work + 1⟩

theorem iterC_work_le (f : β → Costed β) (c : Nat) (hc : ∀ b, (f b).work ≤ c) :
    ∀ (k : Nat) (b : β), (iterC f k b).work ≤ k * (c + 1) + 1
  | 0, b => by simp [iterC]
  | k + 1, b => by
    have h1 := hc b
    have h2 := iterC_work_le f c hc k (f b).val
    simp only [iterC]
    rw [Nat.succ_mul]
    omega

/-- Existential scan over the numbers `0 … N-1` (no list is materialized). -/
def anyNatC (p : Nat → Costed Bool) : Nat → Costed Bool
  | 0 => ⟨false, 1⟩
  | N + 1 =>
    let r := anyNatC p N
    if r.val then ⟨true, r.work + 1⟩
    else
      let y := p N
      ⟨y.val, r.work + y.work + 1⟩

theorem anyNatC_val (p : Nat → Costed Bool) :
    ∀ N : Nat, (anyNatC p N).val = true ↔ ∃ m, m < N ∧ (p m).val = true
  | 0 => by simp [anyNatC]
  | N + 1 => by
    have ih := anyNatC_val p N
    simp only [anyNatC]
    by_cases h : (anyNatC p N).val = true
    · simp only [h, ite_true, val_mk, true_iff]
      obtain ⟨m, hm, hp⟩ := ih.mp h
      exact ⟨m, by omega, hp⟩
    · simp only [h, Bool.false_eq_true, ite_false, val_mk]
      constructor
      · intro hp; exact ⟨N, by omega, hp⟩
      · rintro ⟨m, hm, hp⟩
        by_cases hmN : m < N
        · exact absurd (ih.mpr ⟨m, hmN, hp⟩) h
        · have : m = N := by omega
          subst this; exact hp

theorem anyNatC_work_le (p : Nat → Costed Bool) (c : Nat) (hc : ∀ m, (p m).work ≤ c) :
    ∀ N : Nat, (anyNatC p N).work ≤ N * (c + 1) + 1
  | 0 => by simp [anyNatC]
  | N + 1 => by
    have ih := anyNatC_work_le p c hc N
    have h1 := hc N
    simp only [anyNatC]
    rw [Nat.succ_mul]
    split <;> simp only <;> omega

end Costed

end Ops
