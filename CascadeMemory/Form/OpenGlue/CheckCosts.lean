import Combined.CostP
import Form.Pres
import Mathlib

/-!
# Primitive operations of the presentation checks

The procedures that answer a route question about a presentation first check it: `wellDeclared`, `presOK` and
`knownOK`, and later `resolved`.  Here these, the licence `lic` and the list of holders are written in the
primitive-operation model of `Combined.CostP`, so that the work of each is the number of list steps, comparisons and
connectives performed.  The ancestors of a referent are listed anew at each use, as in the definitions; the holders are
listed once in each check.  With `N` the total length of the declarations plus two (`size`), a licence takes at most
`40N⁴` operations (`licP_work_le`) and the checks together at most `80N⁷` (`checks_work_le`).
-/

set_option autoImplicit false

namespace Cascade.Form.OpenGlue.CheckCosts
open _root_.Form _root_.Form.Pres Ops Ops.Costed Combined.CostP

/-- The total length of the declarations, plus two. -/
def size (R : Pres) : ℕ := R.refs.length + R.parent.length + R.openI.length + R.closedB.length + R.unsettled.length +
  R.known.length + R.possible.length + R.excluded.length + 2

/-- Membership in a list. -/
def memP (a : ℕ) (l : List ℕ) : Costed Bool := anyC (fun b => opP (a == b)) l

/-- The declared whole of `o`, searched for in the list of declarations. -/
def parentP (o : ℕ) : List (ℕ × ℕ) → Costed (Option ℕ)
  | [] => ⟨none, 1⟩
  | p :: l =>
    let t := opP (p.1 == o)
    if t.val then ⟨some p.2, t.work + 1⟩ else let r := parentP o l; ⟨r.val, t.work + r.work + 1⟩

/-- Repetitions are absent. -/
def nodupP : List ℕ → Costed Bool
  | [] => ⟨true, 1⟩
  | a :: l => let m := memP a l; let r := nodupP l; ⟨!m.val && r.val, m.work + r.work + 3⟩

section
variable (R : Pres)

/-- `Pres.upsF`: at each level a search for the whole, a dispatch on its result and one cell of the list returned. -/
def upsFP : ℕ → ℕ → Costed (List ℕ)
  | 0, o => ⟨[o], 1⟩
  | k + 1, o =>
    let q := parentP o R.parent
    match q.val with
    | some w => let r := upsFP k w; ⟨o :: r.val, q.work + r.work + 2⟩
    | none => ⟨[o], q.work + 2⟩

/-- Whether `x` is `o` or a whole of `o`. -/
def inP (x o : ℕ) : Costed Bool := upsFP R R.refs.length o >>= memP x

/-- The same for the owner of a leaf, after a dispatch on it. -/
def inOP (x : ℕ) : Option ℕ → Costed Bool
  | none => opP false
  | some o => opP () >>= fun _ => inP R x o

/-- `Pres.lic`. -/
def licP (a c : Option ℕ) : Costed Bool := do
  let e ← anyC (fun e => do let x ← inOP R e.1 a; let y ← inOP R e.2 c; opP (x && y)) R.excluded
  let n ← opP (!e)
  let b ← allP (fun x => do
    let u ← inOP R x a
    let v ← inOP R x c
    let s ← opP (u == v)
    let d ← anyC (fun d => do
      let u ← inOP R d.1 a
      let v ← inOP R d.2 c
      let i ← opP (u && v)
      let w ← inP R x d.1
      let z ← inP R x d.2
      let t ← opP (w == z)
      let t ← opP (!t)
      opP (i && t)) R.possible
    opP (s || d)) R.closedB
  opP (n && b)

/-- `Pres.isHolder`. -/
def holderP (x : ℕ) : Costed Bool := do
  let a ← memP x R.refs
  let b ← memP x R.openI
  let c ← anyC (fun p => opP (p.2 == x)) R.parent
  let c ← opP (!c)
  let d ← opP (b || c)
  opP (a && d)

/-- `Pres.presOK`. -/
def presP : Costed Bool := do
  let H ← filterC (holderP R) R.refs
  allP (fun x => do let u ← memP x R.unsettled; let s ← anyC (inP R x) H; opP (u || s)) R.refs

/-- `Pres.knownOK`. -/
def knownP : Costed Bool := do
  let H ← filterC (holderP R) R.refs
  allP (fun e => anyC (fun h => anyC (fun h' => do
    let x ← inP R e.1 h
    let y ← inP R e.2 h'
    let z ← opP (x && y)
    let l ← licP R (some h) (some h')
    opP (z && l)) H) H) R.known

/-- `Pres.resolved`. -/
def resolvedP : Costed Bool := do
  let H ← filterC (holderP R) R.refs
  let k ← allP (fun e => do
    let a ← holderP R e.1
    let b ← holderP R e.2
    let c ← memP e.1 R.unsettled
    let d ← memP e.2 R.unsettled
    let l ← licP R (some e.1) (some e.2)
    let c ← opP (!c)
    let d ← opP (!d)
    let x ← opP (a && b)
    let x ← opP (x && c)
    let x ← opP (x && d)
    opP (x && l)) R.known
  let r ← allP (fun x => do
    let u ← memP x R.unsettled
    let s ← anyC (fun h => do
      let v ← memP h R.unsettled
      let v ← opP (!v)
      let i ← inP R x h
      opP (v && i)) H
    opP (u || s)) R.refs
  opP (k && r)

/-- `Pres.termB`. -/
def termP : ℕ → ℕ → Costed Bool
  | 0, o => let q := parentP o R.parent; ⟨q.val.isNone, q.work + 1⟩
  | k + 1, o =>
    let q := parentP o R.parent
    match q.val with
    | some w => let r := termP k w; ⟨r.val, q.work + r.work + 1⟩
    | none => ⟨true, q.work + 1⟩

/-- Both ends are declared. -/
def pairP (e : ℕ × ℕ) : Costed Bool := do
  let a ← memP e.1 R.refs
  let b ← memP e.2 R.refs
  opP (a && b)

/-- `Pres.wellDeclared`. -/
def declaredP : Costed Bool := do
  let a ← allP (pairP R) R.parent
  let b ← allP (memP · R.refs) R.openI
  let c ← allP (memP · R.refs) R.closedB
  let d ← allP (memP · R.refs) R.unsettled
  let e ← allP (pairP R) R.known
  let f ← allP (pairP R) R.possible
  let g ← allP (pairP R) R.excluded
  let s ← allP (fun o => do
    let U ← upsFP R R.refs.length o
    allP (fun x => do
      let i ← memP x R.refs
      let V ← upsFP R R.refs.length x
      let j ← allP (memP · U) V
      let k ← opP (x == o)
      let l ← anyC (fun c => do let q ← parentP c R.parent; let _ ← opP (); opP (q == some x)) U
      let m ← opP (k || l)
      let n ← opP (i && j)
      opP (n && m)) U) R.refs
  let t ← allP (termP R R.refs.length) R.refs
  let L ← mapC (fun p : ℕ × ℕ => ⟨p.1, 0⟩) R.parent
  let n ← nodupP L
  let x ← opP (a && b)
  let x ← opP (x && c)
  let x ← opP (x && d)
  let x ← opP (x && e)
  let x ← opP (x && f)
  let x ← opP (x && g)
  let x ← opP (x && s)
  let x ← opP (x && t)
  opP (x && n)

/-! ## The values -/

@[simp] theorem memP_val (a : ℕ) (l : List ℕ) : (memP a l).val = decide (a ∈ l) := by
  rw [Bool.eq_iff_iff]; simp [memP]

@[simp] theorem parentP_val (o : ℕ) : (parentP o R.parent).val = R.parentOf o := by
  unfold parentOf
  induction R.parent with
  | nil => rfl
  | cons p l ih => by_cases h : p.1 = o <;> simp [parentP, h, ih]

@[simp] theorem nodupP_val (l : List ℕ) : (nodupP l).val = decide l.Nodup := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Bool.eq_iff_iff]; simp [nodupP, ih]

@[simp] theorem upsFP_val (k o : ℕ) : (upsFP R k o).val = R.upsF k o := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => simp only [upsFP, upsF, parentP_val]; cases R.parentOf o <;> simp [ih]

@[simp] theorem inP_val (x o : ℕ) : (inP R x o).val = decide (x ∈ R.ups o) := by
  simp only [inP, ups, val_bind, memP_val, upsFP_val]
  congr

@[simp] theorem inOP_val (x : ℕ) (o : Option ℕ) : (inOP R x o).val = decide (x ∈ R.upsO o) := by
  cases o
  · simp [inOP, upsO]
  · simp only [inOP, upsO, val_bind, inP_val]
    congr

@[simp] theorem licP_val (a c : Option ℕ) : (licP R a c).val = R.lic a c := by
  simp [licP, lic, excl, sameSide, auth, sepD]

@[simp] theorem holderP_val (x : ℕ) : (holderP R x).val = R.isHolder x := by simp [holderP, isHolder, hasChild]

theorem presP_val : (presP R).val = R.presOK := by simp [presP, presOK, holders]

theorem knownP_val : (knownP R).val = R.knownOK := by simp [knownP, knownOK, holders]

theorem resolvedP_val : (resolvedP R).val = R.resolved := by simp [resolvedP, Pres.resolved, holders]

theorem termP_val (k o : ℕ) : (termP R k o).val = R.termB k o := by
  induction k generalizing o with
  | zero => simp [termP, termB]
  | succ k ih => simp only [termP, termB, parentP_val]; cases R.parentOf o <;> simp [ih]

theorem declaredP_val : (declaredP R).val = R.wellDeclared := by
  simp [declaredP, wellDeclared, mentionsOK, struct, term, pairP, termP_val, ups, List.all_append, Bool.and_assoc]
  rfl


/-! ## The work -/

/-- A polynomial inequality with nonnegative coefficients, in a size of at least two. -/
local macro "poly" h:ident : tactic =>
  `(tactic| (obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le $h; subst hm; ring_nf at *; omega))

section bounds
variable {N : ℕ}

private theorem loop {l n w c : ℕ} (h : l + 1 ≤ n) (hw : w ≤ l * (c + 1) + 1) : w ≤ n * (c + 1) := by nlinarith

private theorem any_le {α : Type} {p : α → Costed Bool} {l : List α} (c : ℕ) (hl : l.length + 1 ≤ N)
    (h : ∀ a ∈ l, (p a).work ≤ c) : (anyC p l).work ≤ N * (c + 1) := loop hl (anyC_work_le p c l h)

private theorem all_le {α : Type} {p : α → Costed Bool} {l : List α} (c : ℕ) (hl : l.length + 1 ≤ N)
    (h : ∀ a ∈ l, (p a).work ≤ c) : (allP p l).work ≤ N * (c + 1) := loop hl (allP_work_le p c l h)

private theorem mem_le (a : ℕ) {l : List ℕ} (hl : l.length + 1 ≤ N) : (memP a l).work ≤ N * 2 :=
  any_le 1 hl fun _ _ => le_rfl

private theorem parent_le (o : ℕ) (l : List (ℕ × ℕ)) : (parentP o l).work ≤ 2 * l.length + 1 := by
  induction l with
  | nil => simp [parentP]
  | cons p l ih => simp only [parentP, List.length_cons]; split <;> simp <;> omega

private theorem nodup_le (l : List ℕ) (hl : l.length + 1 ≤ N) : (nodupP l).work ≤ (l.length + 1) * (2 * N + 3) := by
  induction l with
  | nil => simp [nodupP]
  | cons a l ih =>
    have := mem_le a (N := N) (l := l) (by simp at hl; omega)
    have := ih (by simp at hl; omega)
    simp only [nodupP, List.length_cons]
    nlinarith

variable (hN : size R ≤ N)
include hN

private theorem lens : R.refs.length + 2 ≤ N ∧ R.parent.length + 1 ≤ N ∧ R.openI.length + 1 ≤ N ∧
    R.closedB.length + 1 ≤ N ∧ R.unsettled.length + 1 ≤ N ∧ R.known.length + 1 ≤ N ∧ R.possible.length + 1 ≤ N ∧
    R.excluded.length + 1 ≤ N ∧ 2 ≤ N := by simp only [size] at hN; omega

private theorem ups_le (o : ℕ) : (upsFP R R.refs.length o).work ≤ 4 * N ^ 2 ∧ (R.ups o).length + 1 ≤ N := by
  obtain ⟨h₁, h₂, -, -, -, -, -, -, h₃⟩ := lens R hN
  have key (k o : ℕ) : (upsFP R k o).work ≤ (k + 1) * (2 * N + 1) ∧ (R.upsF k o).length ≤ k + 1 := by
    induction k generalizing o with
    | zero => simp [upsFP, upsF]
    | succ k ih =>
      have := parent_le o R.parent
      simp only [upsFP, upsF, parentP_val]
      cases R.parentOf o with
      | none => exact ⟨by simp only; nlinarith, by simp⟩
      | some w => have := ih w; exact ⟨by simp only; nlinarith, by simpa using this.2⟩
  have := key R.refs.length o
  exact ⟨this.1.trans (by nlinarith), by have := this.2; simp only [ups]; omega⟩

private theorem in_le (x o : ℕ) : (inP R x o).work ≤ 6 * N ^ 2 - 1 := by
  have h := ups_le R hN o
  have h' := mem_le x h.2
  have := (lens R hN).2.2.2.2.2.2.2.2
  simp only [inP, work_bind, upsFP_val]
  change _ + (memP x (R.ups o)).work ≤ _
  have : 2 * N + 1 ≤ 2 * N ^ 2 := by nlinarith
  omega

private theorem inO_le (x : ℕ) (o : Option ℕ) : (inOP R x o).work ≤ 6 * N ^ 2 := by
  have := (lens R hN).2.2.2.2.2.2.2.2
  have h : 1 ≤ 6 * N ^ 2 := by nlinarith
  cases o with
  | none => simpa [inOP] using h
  | some o => have := in_le R hN x o; simp only [inOP, work_bind, opP_work]; omega

theorem licP_work_le (a c : Option ℕ) : (licP R a c).work ≤ 40 * N ^ 4 := by
  obtain ⟨-, -, -, h₁, -, -, h₂, h₃, h₄⟩ := lens R hN
  have e : (anyC (fun e => do let x ← inOP R e.1 a; let y ← inOP R e.2 c; opP (x && y)) R.excluded).work ≤
      N * (12 * N ^ 2 + 1 + 1) := any_le _ h₃ fun e _ => by
    have := inO_le R hN e.1 a; have := inO_le R hN e.2 c
    simp only [work_bind, opP_work]; omega
  have b : (allP (fun x => do
      let u ← inOP R x a
      let v ← inOP R x c
      let s ← opP (u == v)
      let d ← anyC (fun d => do
        let u ← inOP R d.1 a
        let v ← inOP R d.2 c
        let i ← opP (u && v)
        let w ← inP R x d.1
        let z ← inP R x d.2
        let t ← opP (w == z)
        let t ← opP (!t)
        opP (i && t)) R.possible
      opP (s || d)) R.closedB).work ≤ N * (12 * N ^ 2 + 2 + N * (24 * N ^ 2 + 4 + 1) + 1) :=
    all_le _ h₁ fun x _ => by
      have := inO_le R hN x a; have := inO_le R hN x c
      have := any_le (N := N) (p := fun d : Edge => do
        let u ← inOP R d.1 a
        let v ← inOP R d.2 c
        let i ← opP (u && v)
        let w ← inP R x d.1
        let z ← inP R x d.2
        let t ← opP (w == z)
        let t ← opP (!t)
        opP (i && t)) (24 * N ^ 2 + 4) h₂ fun d _ => by
          have := inO_le R hN d.1 a; have := inO_le R hN d.2 c
          have := in_le R hN x d.1; have := in_le R hN x d.2
          simp only [work_bind, opP_work]; omega
      simp only [work_bind, opP_work] at this ⊢; omega
  simp only [licP, work_bind, opP_work] at e b ⊢
  refine (Nat.add_le_add e (Nat.add_le_add_left (Nat.add_le_add_right b _) _)).trans ?_
  clear e b
  poly h₄

private theorem holder_le (x : ℕ) : (holderP R x).work ≤ 6 * N + 3 := by
  obtain ⟨h₁, h₂, h₃, -⟩ := lens R hN
  have := mem_le x (N := N) (l := R.refs) (by omega); have := mem_le x h₃
  have := any_le (N := N) (p := fun p : ℕ × ℕ => opP (p.2 == x)) 1 h₂ fun _ _ => le_rfl
  simp only [holderP, work_bind, opP_work] at this ⊢; omega

private theorem holders_le : (filterC (holderP R) R.refs).work ≤ N * (6 * N + 4) ∧
    (filterC (holderP R) R.refs).val.length + 1 ≤ N := by
  obtain ⟨h₁, -⟩ := lens R hN
  refine ⟨loop (by omega) (filterC_work_le _ (6 * N + 3) _ fun x _ => holder_le R hN x), ?_⟩
  have := List.length_filter_le (fun x => (holderP R x).val) R.refs
  rw [filterC_val]; omega

theorem presP_work_le : (presP R).work ≤ 14 * N ^ 4 := by
  obtain ⟨h₁, -, -, -, h₂, -, -, -, h₄⟩ := lens R hN
  have hH := holders_le R hN
  have := all_le (N := N) (l := R.refs) (p := fun x => do
      let u ← memP x R.unsettled
      let s ← anyC (inP R x) (filterC (holderP R) R.refs).val
      opP (u || s)) (N * 2 + N * (6 * N ^ 2 + 1) + 1) (by omega) fun x _ => by
    have := mem_le x h₂
    have := any_le (6 * N ^ 2) hH.2 fun h _ => (in_le R hN x h).trans (Nat.sub_le _ _)
    simp only [work_bind, opP_work]; omega
  simp only [presP, work_bind] at this ⊢
  refine (Nat.add_le_add hH.1 this).trans ?_
  clear this hH
  poly h₄

theorem knownP_work_le : (knownP R).work ≤ 50 * N ^ 7 := by
  obtain ⟨-, -, -, -, -, h₂, -, -, h₄⟩ := lens R hN
  have hH := holders_le R hN
  have := all_le (N := N) (l := R.known) (p := fun e => anyC (fun h => anyC (fun h' => do
    let x ← inP R e.1 h
    let y ← inP R e.2 h'
    let z ← opP (x && y)
    let l ← licP R (some h) (some h')
    opP (z && l)) (filterC (holderP R) R.refs).val) (filterC (holderP R) R.refs).val)
    (N * (N * (12 * N ^ 2 + 40 * N ^ 4 + 2 + 1) + 1)) h₂ fun e _ =>
      any_le _ hH.2 fun h _ => any_le _ hH.2 fun h' _ => by
      have := in_le R hN e.1 h; have := in_le R hN e.2 h'; have := licP_work_le R hN (some h) (some h')
      simp only [work_bind, opP_work]; omega
  simp only [knownP, work_bind] at this ⊢
  refine (Nat.add_le_add hH.1 this).trans ?_
  clear this hH
  poly h₄

theorem resolvedP_work_le : (resolvedP R).work ≤ 60 * N ^ 5 := by
  obtain ⟨h₁, -, -, -, h₂, h₃, -, -, h₄⟩ := lens R hN
  have hH := holders_le R hN
  have k : (allP (fun e => do
      let a ← holderP R e.1
      let b ← holderP R e.2
      let c ← memP e.1 R.unsettled
      let d ← memP e.2 R.unsettled
      let l ← licP R (some e.1) (some e.2)
      let c ← opP (!c)
      let d ← opP (!d)
      let x ← opP (a && b)
      let x ← opP (x && c)
      let x ← opP (x && d)
      opP (x && l)) R.known).work ≤ N * (40 * N ^ 4 + 16 * N + 12 + 1) := all_le _ h₃ fun e _ => by
    have := holder_le R hN e.1; have := holder_le R hN e.2; have := mem_le e.1 h₂; have := mem_le e.2 h₂
    have := licP_work_le R hN (some e.1) (some e.2)
    simp only [work_bind, opP_work]; omega
  have r : (allP (fun x => do
      let u ← memP x R.unsettled
      let s ← anyC (fun h => do
        let v ← memP h R.unsettled
        let v ← opP (!v)
        let i ← inP R x h
        opP (v && i)) (filterC (holderP R) R.refs).val
      opP (u || s)) R.refs).work ≤ N * (N * 2 + N * (N * 2 + 6 * N ^ 2 + 2 + 1) + 1 + 1) :=
    all_le _ (by omega) fun x _ => by
      have := mem_le x h₂
      have := any_le (p := fun h => do
        let v ← memP h R.unsettled
        let v ← opP (!v)
        let i ← inP R x h
        opP (v && i)) (N * 2 + 6 * N ^ 2 + 2) hH.2 fun h _ => by
          have := mem_le h h₂; have := in_le R hN x h
          simp only [work_bind, opP_work]; omega
      simp only [work_bind, opP_work] at this ⊢; omega
  simp only [resolvedP, work_bind, opP_work] at k r ⊢
  refine (Nat.add_le_add hH.1 (Nat.add_le_add k (Nat.add_le_add_right r _))).trans ?_
  clear k r hH
  poly h₄

theorem declaredP_work_le : (declaredP R).work ≤ 60 * N ^ 4 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := lens R hN
  have h₁' : R.refs.length + 1 ≤ N := by omega
  have pr (l : List (ℕ × ℕ)) (hl : l.length + 1 ≤ N) : (allP (pairP R) l).work ≤ N * (4 * N + 1 + 1) :=
    all_le _ hl fun e _ => by
      have := mem_le e.1 h₁'; have := mem_le e.2 h₁'
      simp only [pairP, work_bind, opP_work]; omega
  have mm (l m : List ℕ) (hl : l.length + 1 ≤ N) (hm : m.length + 1 ≤ N) : (allP (memP · m) l).work ≤ N * (N * 2 + 1) :=
    all_le _ hl fun x _ => mem_le x hm
  have pa (o : ℕ) : (parentP o R.parent).work + 1 ≤ 2 * N := by have := parent_le o R.parent; omega
  have tm (k o : ℕ) : (termP R k o).work ≤ (k + 1) * (2 * N) := by
    induction k generalizing o with
    | zero => simpa [termP] using pa o
    | succ k ih =>
      have := pa o
      simp only [termP]
      cases (parentP o R.parent).val with
      | none => simp only; nlinarith
      | some w => have := ih w; simp only; nlinarith
  have t : (allP (termP R R.refs.length) R.refs).work ≤ N * (N * (2 * N) + 1) :=
    all_le _ h₁' fun o _ => (tm _ o).trans (Nat.mul_le_mul_right _ h₁')
  have m : (mapC (fun p : ℕ × ℕ => (⟨p.1, 0⟩ : Costed ℕ)) R.parent).work ≤ N * (0 + 1) :=
    loop h₂ (mapC_work_le _ 0 _ fun _ _ => le_rfl)
  have n : (nodupP (mapC (fun p : ℕ × ℕ => (⟨p.1, 0⟩ : Costed ℕ)) R.parent).val).work ≤ N * (2 * N + 3) :=
    (nodup_le (N := N) _ (by simpa using h₂)).trans (Nat.mul_le_mul_right _ (by simpa using h₂))
  have s : (allP (fun o => do
      let U ← upsFP R R.refs.length o
      allP (fun x => do
        let i ← memP x R.refs
        let V ← upsFP R R.refs.length x
        let j ← allP (memP · U) V
        let k ← opP (x == o)
        let l ← anyC (fun c => do let q ← parentP c R.parent; let _ ← opP (); opP (q == some x)) U
        let m ← opP (k || l)
        let n ← opP (i && j)
        opP (n && m)) U) R.refs).work ≤ N * (4 * N ^ 2 + N * (N * 2 + 4 * N ^ 2 + N * (N * 2 + 1) +
          N * (2 * N + 1 + 1) + 4 + 1) + 1) := all_le _ h₁' fun o _ => by
    have hU := ups_le R hN o
    simp only [work_bind, upsFP_val]
    refine Nat.add_le_add hU.1 (all_le _ hU.2 fun x _ => ?_)
    have hV := ups_le R hN x
    have a := mem_le x h₁'
    have b := mm (R.ups x) (R.ups o) hV.2 hU.2
    have c := any_le (l := R.ups o) (p := fun c => do
      let q ← parentP c R.parent; let _ ← opP (); opP (q == some x)) (2 * N + 1) hU.2 fun c _ => by
        have := pa c; simp only [work_bind, opP_work]; omega
    have hV := hV.1
    simp only [work_bind, opP_work, upsFP_val, ups] at b c ⊢
    omega
  have p₁ := pr _ h₂; have p₂ := pr _ h₆; have p₃ := pr _ h₇; have p₄ := pr _ h₈
  have q₁ := mm _ _ h₃ h₁'; have q₂ := mm _ _ h₄ h₁'; have q₃ := mm _ _ h₅ h₁'
  have e : 4 * (N * (4 * N + 1 + 1)) + 3 * (N * (N * 2 + 1)) + N * (4 * N ^ 2 + N * (N * 2 + 4 * N ^ 2 +
      N * (N * 2 + 1) + N * (2 * N + 1 + 1) + 4 + 1) + 1) + N * (N * (2 * N) + 1) + N * (0 + 1) + N * (2 * N + 3) + 9 ≤
      60 * N ^ 4 := by
    clear * - h₉
    poly h₉
  simp only [declaredP, work_bind, opP_work] at s ⊢
  omega

omit hN in
theorem checks_work_le : (declaredP R).work + (presP R).work + (knownP R).work + (resolvedP R).work ≤
    80 * size R ^ 7 := by
  have h₂ : 2 ≤ size R := by simp [size]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (declaredP_work_le R le_rfl) (presP_work_le R le_rfl))
    (knownP_work_le R le_rfl)) (resolvedP_work_le R le_rfl)).trans ?_
  generalize size R = N at h₂
  poly h₂
end bounds

end
end Cascade.Form.OpenGlue.CheckCosts
