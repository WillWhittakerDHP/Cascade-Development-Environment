import Cascade.Reference

/-!
# Cascade.Reference.Ground — the ground finite-domain language of reference interpretations

The ground language talks about a *finite* set of variables (`GV`): the referent code of each
description (`ref d`: 0 = none, `b+1` = candidate bearer `b`), existence bits of candidate bearers,
attribute bits of (attribute, bearer) pairs, an output variable `ans`, and auxiliary bits.  Ground
formulas (`G`) test membership of a variable's value in a finite list and non-zero bits; their
evaluation is computed (`G.eval`) and depends only on the variables they mention (`G.eval_congr`).
Smart constructors fold constants and are proved semantics-preserving (`G.eval_mkAnd`, `G.eval_mkIn`, …).
An interpretation of descriptions (`Cascade.World`) is written as an assignment and read back
(`encode`, `decode`, `decode_encode`).

Nothing here mentions how the structural relations are supplied: the compilation of reference
formulas over a certified supplier is `Cascade.Supplied.compile`, and the frontier program that
solves ground problems is `Cascade.Frontier`.
-/

namespace Cascade
/-- Ground variables. -/
inductive GV where
  | ref (d : Nat)
  | ex (b : Nat)
  | val (a b : Nat)
  | ans
  /-- auxiliary accumulator bits introduced by `Cascade.Chain` (never by `compile`) -/
  | aux (k : Nat)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- Ground formulas. -/
inductive G where
  | tt
  | ff
  | not (g : G)
  | and (g h : G)
  | or (g h : G)
  /-- `w v ∈ ks` -/
  | inSet (v : GV) (ks : List Nat)
  /-- `w v ≠ 0` -/
  | bit (v : GV)
  deriving Repr, Inhabited

namespace G

def eval (w : GV → Nat) : G → Bool
  | .tt => true
  | .ff => false
  | .not g => !g.eval w
  | .and g h => g.eval w && h.eval w
  | .or g h => g.eval w || h.eval w
  | .inSet v ks => ks.contains (w v)
  | .bit v => w v != 0

def vars : G → List GV
  | .tt => []
  | .ff => []
  | .not g => g.vars
  | .and g h => g.vars ++ h.vars
  | .or g h => g.vars ++ h.vars
  | .inSet v _ => [v]
  | .bit v => [v]

def size : G → Nat
  | .tt => 1
  | .ff => 1
  | .not g => g.size + 1
  | .and g h => g.size + h.size + 1
  | .or g h => g.size + h.size + 1
  | .inSet _ ks => ks.length + 1
  | .bit _ => 1

/-- A ground formula depends only on its variables. -/
theorem eval_congr {w w' : GV → Nat} : ∀ (g : G), (∀ v ∈ g.vars, w v = w' v) →
    g.eval w = g.eval w'
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .not g, h => by simp only [eval]; rw [eval_congr g h]
  | .and g k, h => by
    simp only [eval, vars, List.mem_append] at h ⊢
    rw [eval_congr g (fun v hv => h v (Or.inl hv)), eval_congr k (fun v hv => h v (Or.inr hv))]
  | .or g k, h => by
    simp only [eval, vars, List.mem_append] at h ⊢
    rw [eval_congr g (fun v hv => h v (Or.inl hv)), eval_congr k (fun v hv => h v (Or.inr hv))]
  | .inSet v ks, h => by simp only [eval, h v (by simp [vars])]
  | .bit v, h => by simp only [eval, h v (by simp [vars])]

/-! ## Smart constructors (constant folding), proved semantics-preserving -/

def mkNot : G → G
  | .tt => .ff
  | .ff => .tt
  | g => .not g

def mkAnd : G → G → G
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, g => g
  | g, .tt => g
  | g, h => .and g h

def mkOr : G → G → G
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, g => g
  | g, .ff => g
  | g, h => .or g h

def andList (gs : List G) : G := gs.foldr mkAnd .tt
def orList (gs : List G) : G := gs.foldr mkOr .ff

/-- Membership test for a variable known to range over `dom`. -/
def mkIn (dom : List Nat) (v : GV) (ks : List Nat) : G :=
  let ks' := dom.filter (fun k => ks.contains k)
  if ks'.isEmpty then .ff
  else if dom.all (fun k => ks.contains k) then .tt
  else .inSet v ks'

@[simp] theorem eval_mkNot (w) (g : G) : (mkNot g).eval w = !g.eval w := by
  cases g <;> simp [mkNot, eval]

@[simp] theorem eval_mkAnd (w) (g h : G) : (mkAnd g h).eval w = (g.eval w && h.eval w) := by
  unfold mkAnd; split <;> simp_all [eval]

@[simp] theorem eval_mkOr (w) (g h : G) : (mkOr g h).eval w = (g.eval w || h.eval w) := by
  unfold mkOr; split <;> simp_all [eval]

@[simp] theorem eval_andList (w) (gs : List G) :
    (andList gs).eval w = true ↔ ∀ g ∈ gs, g.eval w = true := by
  induction gs with
  | nil => simp [andList, eval]
  | cons g gs ih => simp only [andList, List.foldr_cons] at ih ⊢; simp [ih]

@[simp] theorem eval_orList (w) (gs : List G) :
    (orList gs).eval w = true ↔ ∃ g ∈ gs, g.eval w = true := by
  induction gs with
  | nil => simp [orList, eval]
  | cons g gs ih => simp only [orList, List.foldr_cons] at ih ⊢; simp [ih]

theorem eval_mkIn (w : GV → Nat) (dom : List Nat) (v : GV) (ks : List Nat)
    (hv : w v ∈ dom) : (mkIn dom v ks).eval w = true ↔ w v ∈ ks := by
  unfold mkIn
  simp only
  split
  · rename_i he
    simp only [eval, Bool.false_eq_true, false_iff]
    intro hk
    have : w v ∈ dom.filter (fun k => ks.contains k) := by simp [hv, hk]
    rw [List.isEmpty_iff] at he; rw [he] at this; simp at this
  · split
    · rename_i _ hall
      simp only [eval, true_iff]
      have := List.all_eq_true.mp hall _ hv; simpa using this
    · simp [eval, hv]

/-! ### Variable bookkeeping for the smart constructors -/

theorem vars_mkNot (g : G) : ∀ v ∈ (mkNot g).vars, v ∈ g.vars := by
  cases g <;> simp [mkNot, vars]

theorem vars_mkAnd (g h : G) : ∀ v ∈ (mkAnd g h).vars, v ∈ g.vars ∨ v ∈ h.vars := by
  intro v hv; unfold mkAnd at hv; split at hv <;> simp_all [vars]

theorem vars_mkOr (g h : G) : ∀ v ∈ (mkOr g h).vars, v ∈ g.vars ∨ v ∈ h.vars := by
  intro v hv; unfold mkOr at hv; split at hv <;> simp_all [vars]

theorem vars_andList (gs : List G) : ∀ v ∈ (andList gs).vars, ∃ g ∈ gs, v ∈ g.vars := by
  induction gs with
  | nil => simp [andList, vars]
  | cons g gs ih =>
    intro v hv
    simp only [andList, List.foldr_cons] at hv ih
    rcases vars_mkAnd _ _ v hv with h | h
    · exact ⟨g, by simp, h⟩
    · obtain ⟨g', hg', h'⟩ := ih v h; exact ⟨g', by simp [hg'], h'⟩

theorem vars_orList (gs : List G) : ∀ v ∈ (orList gs).vars, ∃ g ∈ gs, v ∈ g.vars := by
  induction gs with
  | nil => simp [orList, vars]
  | cons g gs ih =>
    intro v hv
    simp only [orList, List.foldr_cons] at hv ih
    rcases vars_mkOr _ _ v hv with h | h
    · exact ⟨g, by simp, h⟩
    · obtain ⟨g', hg', h'⟩ := ih v h; exact ⟨g', by simp [hg'], h'⟩

theorem vars_mkIn (dom : List Nat) (v : GV) (ks : List Nat) :
    ∀ u ∈ (mkIn dom v ks).vars, u = v := by
  intro u hu; unfold mkIn at hu; simp only at hu
  split at hu
  · simp [vars] at hu
  · split at hu <;> simp_all [vars]

end G

/-! ## Encoding of interpretations as assignments -/

def codeOpt : Option Nat → Nat
  | none => 0
  | some b => b + 1

def decOpt : Nat → Option Nat
  | 0 => none
  | b + 1 => some b

@[simp] theorem decOpt_codeOpt (o : Option Nat) : decOpt (codeOpt o) = o := by
  cases o <;> rfl

theorem decOpt_eq_some_iff (k b : Nat) : decOpt k = some b ↔ k = b + 1 := by
  cases k <;> simp [decOpt]

theorem decOpt_eq_none_iff (k : Nat) : decOpt k = none ↔ k = 0 := by
  cases k <;> simp [decOpt]

/-- Read an assignment as an interpretation. -/
def decode (w : GV → Nat) : World where
  ref d := decOpt (w (.ref d))
  ex b := w (.ex b) != 0
  val a b := w (.val a b) != 0

/-- Write an interpretation as an assignment (`ans` is set to `k`). -/
def encode (W : World) (k : Nat) : GV → Nat
  | .ref d => codeOpt (W.ref d)
  | .ex b => if W.ex b then 1 else 0
  | .val a b => if W.val a b then 1 else 0
  | .ans => k
  | .aux _ => 0

theorem decode_encode (W : World) (k : Nat) : decode (encode W k) = W := by
  cases W with
  | mk r e v =>
    simp only [decode, encode, decOpt_codeOpt]
    congr 1
    · funext b; by_cases h : e b <;> simp [h]
    · funext a b; by_cases h : v a b <;> simp [h]

end Cascade
