import Cascade.Semantics
import Cascade.Org

/-!
# Cascade.Ground — compilation of Cascade formulas to a ground finite-domain language

The ground language talks about a *finite* set of variables (`GV`): the referent code of each
description (`ref d`: 0 = none, `b+1` = candidate bearer `b`), existence bits of candidate
bearers, attribute bits of (attribute, bearer) pairs, and one output variable `ans`.

`compile` does the preprocessing: it evaluates every Harel atom to an explicit bearer set using
`Cascade.Org` (each set proved equal to the declarative Harel relation), intersects it with the
description's candidates, inlines definitional laws, and expands description quantifiers over
the declared descriptions.  Smart constructors fold constants, so a qualification that no
candidate of a description can satisfy removes that description from the compiled question —
the *qualification-directed slice*, derived from supplied candidates and organisation, not from
an oracle.

**Main theorem** `compile_correct`: for every assignment `w` whose `ref` codes lie in the
declared candidate domains and every acyclic organisation,
`(compile I L env φ).eval w = true ↔ fsem I (decode w) L env φ`.
-/

namespace Cascade
open Cascade.FinHigraph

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

namespace Input
variable (I : Input)

/-- Domain of the `ref d` variable. -/
def refDom (d : Nat) : List Nat := (I.candOf d).map codeOpt

/-- Candidate bearers of `d`. -/
def bearers (d : Nat) : List Nat := (I.candOf d).filterMap id

/-- `w` respects the declared reference domains. -/
def InDom (w : GV → Nat) : Prop := ∀ d, w (.ref d) ∈ I.refDom d

theorem mem_bearers_of_ref {w : GV → Nat} (hw : I.InDom w) {d b : Nat}
    (h : decOpt (w (.ref d)) = some b) : b ∈ I.bearers d := by
  have hd := hw d
  simp only [refDom, List.mem_map] at hd
  obtain ⟨o, ho, he⟩ := hd
  rw [← he, decOpt_codeOpt] at h
  subst h
  simp only [bearers, List.mem_filterMap, id_eq]
  exact ⟨_, ho, rfl⟩

end Input

open G

/-- The compiled reference test `ref d = b+1` (domain-folded). -/
def refTest (I : Input) (d b : Nat) : G := mkIn (I.refDom d) (.ref d) [b + 1]

/-- Compile a bearer predicate `p` on `d`'s referent into a domain-folded membership test. -/
def bearerTest (I : Input) (d : Nat) (p : Nat → Bool) : G :=
  mkIn (I.refDom d) (.ref d) (((I.bearers d).filter p).map (· + 1))

/-- **Compilation.** -/
def compile (I : Input) : List Law → List Nat → Fml → G
  | _, _, .tt => .tt
  | _, _, .ff => .ff
  | L, env, .not p => mkNot (compile I L env p)
  | L, env, .and p q => mkAnd (compile I L env p) (compile I L env q)
  | L, env, .or p q => mkOr (compile I L env p) (compile I L env q)
  | _, env, .denotes t => mkNot (mkIn (I.refDom (t.eval env)) (.ref (t.eval env)) [0])
  | _, _, .exists_ b => .bit (.ex b)
  | _, env, .refIs t b => refTest I (t.eval env) b
  | _, env, .coref t u =>
      let d := t.eval env
      let e := u.eval env
      orList (((I.bearers d).filter (fun b => (I.bearers e).contains b)).map
        (fun b => mkAnd (refTest I d b) (refTest I e b)))
  | _, env, .attrIs a t v =>
      let d := t.eval env
      orList ((I.bearers d).map (fun b =>
        mkAnd (refTest I d b) (if v then .bit (.val a b) else mkNot (.bit (.val a b)))))
  | _, env, .constituent X t =>
      match I.org.blob? X with
      | some x => bearerTest I (t.eval env) (fun b => (I.org.constSet x).contains b)
      | none => .ff
  | _, env, .member X t =>
      match I.org.blob? X with
      | some x => bearerTest I (t.eval env) (fun b => I.org.memAtom x b)
      | none => .ff
  | _, env, .inComponent X c t =>
      match I.org.blob? X with
      | some x => bearerTest I (t.eval env) (fun b => I.org.compMember x c b)
      | none => .ff
  | _, env, .reaches t Y ℓ =>
      match I.org.blob? Y with
      | some y => bearerTest I (t.eval env) (fun b => (I.org.reachSet y ℓ).contains b)
      | none => .ff
  | L, env, .law i args =>
      match hL : L[i]? with
      | some lw => compile I (L.take i) (args.map (Tm.eval env)) lw.body
      | none => .ff
  | L, env, .allQ κ p =>
      andList ((List.range I.nDesc).map (fun x =>
        mkOr (mkNot (compile I L (x :: env) κ)) (compile I L (x :: env) p)))
  | L, env, .someQ κ p =>
      orList ((List.range I.nDesc).map (fun x =>
        mkAnd (compile I L (x :: env) κ) (compile I L (x :: env) p)))
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left
       have := (List.getElem?_eq_some_iff.mp hL).1
       simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

theorem refTest_iff (I : Input) {w : GV → Nat} (hw : I.InDom w) (d b : Nat) :
    (refTest I d b).eval w = true ↔ (decode w).ref d = some b := by
  rw [refTest, eval_mkIn w _ _ _ (hw d)]
  simp [decode, decOpt_eq_some_iff]

theorem bearerTest_iff (I : Input) {w : GV → Nat} (hw : I.InDom w) (d : Nat) (p : Nat → Bool) :
    (bearerTest I d p).eval w = true ↔ ∃ b, (decode w).ref d = some b ∧ p b = true := by
  rw [bearerTest, eval_mkIn w _ _ _ (hw d)]
  simp only [List.mem_map, List.mem_filter, decode]
  constructor
  · rintro ⟨b, ⟨_, hp⟩, he⟩; exact ⟨b, by rw [← he]; rfl, hp⟩
  · rintro ⟨b, hb, hp⟩
    exact ⟨b, ⟨I.mem_bearers_of_ref hw hb, hp⟩, ((decOpt_eq_some_iff _ _).mp hb).symm⟩

/-- **Compilation is exact** (for every acyclic organisation and every in-domain
assignment). -/
theorem compile_correct (I : Input) (hc : I.org.H.acyclicCheck = true) {w : GV → Nat}
    (hw : I.InDom w) : ∀ (L : List Law) (env : List Nat) (φ : Fml),
    (compile I L env φ).eval w = true ↔ fsem I (decode w) L env φ
  | L, env, .tt => by simp [compile, fsem, eval]
  | L, env, .ff => by simp [compile, fsem, eval]
  | L, env, .not p => by
    rw [compile, fsem, eval_mkNot, Bool.not_eq_true', ← compile_correct I hc hw L env p]
    simp
  | L, env, .and p q => by
    rw [compile, fsem, eval_mkAnd, Bool.and_eq_true, compile_correct I hc hw L env p,
      compile_correct I hc hw L env q]
  | L, env, .or p q => by
    rw [compile, fsem, eval_mkOr, Bool.or_eq_true, compile_correct I hc hw L env p,
      compile_correct I hc hw L env q]
  | L, env, .denotes t => by
    rw [compile, fsem, eval_mkNot]
    have := eval_mkIn w _ _ [0] (hw (t.eval env))
    cases h : (mkIn (I.refDom (t.eval env)) (.ref (t.eval env)) [0]).eval w <;>
      simp_all [decode, decOpt_eq_none_iff]
  | L, env, .exists_ b => by simp [compile, fsem, eval, decode]
  | L, env, .refIs t b => by rw [compile, fsem, refTest_iff I hw]
  | L, env, .coref t u => by
    rw [compile, fsem]
    simp only [eval_orList, List.mem_map, List.mem_filter, List.contains_iff_mem]
    constructor
    · rintro ⟨g, ⟨b, ⟨_, _⟩, rfl⟩, hg⟩
      rw [eval_mkAnd, Bool.and_eq_true, refTest_iff I hw, refTest_iff I hw] at hg
      exact ⟨b, hg⟩
    · rintro ⟨b, h1, h2⟩
      refine ⟨_, ⟨b, ⟨I.mem_bearers_of_ref hw h1, ?_⟩, rfl⟩, ?_⟩
      · simpa using I.mem_bearers_of_ref hw h2
      · rw [eval_mkAnd, Bool.and_eq_true, refTest_iff I hw, refTest_iff I hw]; exact ⟨h1, h2⟩
  | L, env, .attrIs a t v => by
    rw [compile, fsem]
    simp only [eval_orList, List.mem_map]
    constructor
    · rintro ⟨g, ⟨b, _, rfl⟩, hg⟩
      rw [eval_mkAnd, Bool.and_eq_true, refTest_iff I hw] at hg
      refine ⟨b, hg.1, ?_⟩
      cases v <;> simpa [eval, decode] using hg.2
    · rintro ⟨b, h1, h2⟩
      refine ⟨_, ⟨b, I.mem_bearers_of_ref hw h1, rfl⟩, ?_⟩
      rw [eval_mkAnd, Bool.and_eq_true, refTest_iff I hw]
      refine ⟨h1, ?_⟩
      cases v <;> simpa [eval, decode] using h2
  | L, env, .constituent X t => by
    rw [compile, fsem]
    by_cases hX : X < I.org.n
    · rw [Org.blob?, dif_pos hX]
      dsimp only
      rw [bearerTest_iff I hw]
      simp only [List.contains_iff_mem, Org.mem_constSet _ hc]
      exact ⟨fun ⟨b, h1, h2⟩ => ⟨b, h1, hX, h2⟩, fun ⟨b, h1, _, h2⟩ => ⟨b, h1, h2⟩⟩
    · rw [Org.blob?, dif_neg hX]
      dsimp only
      simp only [eval, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro b _ h; exact absurd h hX
  | L, env, .member X t => by
    rw [compile, fsem]
    by_cases hX : X < I.org.n
    · rw [Org.blob?, dif_pos hX]
      dsimp only
      rw [bearerTest_iff I hw]
      simp only [Org.memAtom_iff _ hc]
      exact ⟨fun ⟨b, h1, h2⟩ => ⟨b, h1, hX, h2⟩, fun ⟨b, h1, _, h2⟩ => ⟨b, h1, h2⟩⟩
    · rw [Org.blob?, dif_neg hX]
      dsimp only
      simp only [eval, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro b _ h; exact absurd h hX
  | L, env, .inComponent X c t => by
    rw [compile, fsem]
    by_cases hX : X < I.org.n
    · rw [Org.blob?, dif_pos hX]
      dsimp only
      rw [bearerTest_iff I hw]
      simp only [Org.compMember_iff _ hc]
      exact ⟨fun ⟨b, h1, h2⟩ => ⟨b, h1, hX, h2⟩, fun ⟨b, h1, _, h2⟩ => ⟨b, h1, h2⟩⟩
    · rw [Org.blob?, dif_neg hX]
      dsimp only
      simp only [eval, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro b _ h; exact absurd h hX
  | L, env, .reaches t Y ℓ => by
    rw [compile, fsem]
    by_cases hY : Y < I.org.n
    · rw [Org.blob?, dif_pos hY]
      dsimp only
      rw [bearerTest_iff I hw]
      simp only [List.contains_iff_mem, Org.mem_reachSet _ hc]
      exact ⟨fun ⟨b, h1, h2⟩ => ⟨b, h1, hY, h2⟩, fun ⟨b, h1, _, h2⟩ => ⟨b, h1, h2⟩⟩
    · rw [Org.blob?, dif_neg hY]
      dsimp only
      simp only [eval, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro b _ h; exact absurd h hY
  | L, env, .law i args => by
    rw [compile, fsem]
    split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      split
      · rename_i lw' hL'
        rw [hL] at hL'; cases hL'
        exact compile_correct I hc hw (L.take i) (args.map (Tm.eval env)) lw.body
      · rename_i hL'; rw [hL] at hL'; cases hL'
    · rename_i hL
      split
      · rename_i lw' hL'; rw [hL] at hL'; cases hL'
      · simp [eval]
  | L, env, .allQ κ p => by
    rw [compile, fsem]
    simp only [eval_andList, List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, eval_mkOr, eval_mkNot, Bool.or_eq_true, Bool.not_eq_true']
    refine forall_congr' (fun x => imp_congr_right (fun _ => ?_))
    rw [← compile_correct I hc hw L (x :: env) κ, ← compile_correct I hc hw L (x :: env) p]
    cases (compile I L (x :: env) κ).eval w <;> simp
  | L, env, .someQ κ p => by
    rw [compile, fsem]
    simp only [eval_orList, List.mem_map, List.mem_range, exists_exists_and_eq_and, eval_mkAnd,
      Bool.and_eq_true]
    refine exists_congr (fun x => and_congr_right (fun _ => ?_))
    rw [compile_correct I hc hw L (x :: env) κ, compile_correct I hc hw L (x :: env) p]
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

/-! ## Which variables compiled formulas mention -/

/-- Variables of a compiled formula are `ref d` of declared descriptions, or existence /
attribute bits; never the output variable. -/
def GV.Allowed (I : Input) : GV → Prop
  | .ref d => d < I.nDesc
  | .ex _ => True
  | .val _ _ => True
  | .ans => False
  | .aux _ => False

theorem mkIn_ref_allowed (I : Input) (d : Nat) (ks : List Nat) :
    ∀ u ∈ (mkIn (I.refDom d) (.ref d) ks).vars, u.Allowed I := by
  intro u hu
  have := vars_mkIn _ _ _ u hu; subst this
  show d < I.nDesc
  by_contra hd
  unfold mkIn at hu; simp only at hu
  have hdom : I.refDom d = [0] := by simp [Input.refDom, Input.candOf, hd, codeOpt]
  rw [hdom] at hu
  split at hu
  · simp [vars] at hu
  · split at hu
    · simp [vars] at hu
    · rename_i h1 h2
      simp_all

theorem compile_vars (I : Input) : ∀ (L : List Law) (env : List Nat) (φ : Fml),
    ∀ u ∈ (compile I L env φ).vars, u.Allowed I
  | L, env, .tt => by simp [compile, vars]
  | L, env, .ff => by simp [compile, vars]
  | L, env, .not p => by
    rw [compile]; intro u hu; exact compile_vars I L env p u (vars_mkNot _ u hu)
  | L, env, .and p q => by
    rw [compile]; intro u hu
    rcases vars_mkAnd _ _ u hu with h | h
    · exact compile_vars I L env p u h
    · exact compile_vars I L env q u h
  | L, env, .or p q => by
    rw [compile]; intro u hu
    rcases vars_mkOr _ _ u hu with h | h
    · exact compile_vars I L env p u h
    · exact compile_vars I L env q u h
  | L, env, .denotes t => by
    rw [compile]; intro u hu; exact mkIn_ref_allowed I _ _ u (vars_mkNot _ u hu)
  | L, env, .exists_ b => by simp [compile, vars, GV.Allowed]
  | L, env, .refIs t b => by rw [compile, refTest]; exact mkIn_ref_allowed I _ _
  | L, env, .coref t u => by
    rw [compile]; intro v hv
    obtain ⟨g, hg, hv⟩ := vars_orList _ v hv
    simp only [List.mem_map] at hg
    obtain ⟨b, _, rfl⟩ := hg
    rcases vars_mkAnd _ _ v hv with h | h
    · exact mkIn_ref_allowed I _ _ v h
    · exact mkIn_ref_allowed I _ _ v h
  | L, env, .attrIs a t vb => by
    rw [compile]; intro v hv
    obtain ⟨g, hg, hv⟩ := vars_orList _ v hv
    simp only [List.mem_map] at hg
    obtain ⟨b, _, rfl⟩ := hg
    rcases vars_mkAnd _ _ v hv with h | h
    · exact mkIn_ref_allowed I _ _ v h
    · cases vb
      · simp only [Bool.false_eq_true, ite_false] at h
        have := vars_mkNot _ v h; simp only [vars, List.mem_singleton] at this
        subst this; trivial
      · simp only [ite_true, vars, List.mem_singleton] at h; subst h; trivial
  | L, env, .constituent X t => by
    rw [compile]; split
    · exact mkIn_ref_allowed I _ _
    · simp [vars]
  | L, env, .member X t => by
    rw [compile]; split
    · exact mkIn_ref_allowed I _ _
    · simp [vars]
  | L, env, .inComponent X c t => by
    rw [compile]; split
    · exact mkIn_ref_allowed I _ _
    · simp [vars]
  | L, env, .reaches t Y ℓ => by
    rw [compile]; split
    · exact mkIn_ref_allowed I _ _
    · simp [vars]
  | L, env, .law i args => by
    rw [compile]; split
    · rename_i lw hL
      have := (List.getElem?_eq_some_iff.mp hL).1
      exact compile_vars I (L.take i) _ lw.body
    · simp [vars]
  | L, env, .allQ κ p => by
    rw [compile]; intro v hv
    obtain ⟨g, hg, hv⟩ := vars_andList _ v hv
    simp only [List.mem_map] at hg
    obtain ⟨x, _, rfl⟩ := hg
    rcases vars_mkOr _ _ v hv with h | h
    · exact compile_vars I L (x :: env) κ v (vars_mkNot _ v h)
    · exact compile_vars I L (x :: env) p v h
  | L, env, .someQ κ p => by
    rw [compile]; intro v hv
    obtain ⟨g, hg, hv⟩ := vars_orList _ v hv
    simp only [List.mem_map] at hg
    obtain ⟨x, _, rfl⟩ := hg
    rcases vars_mkAnd _ _ v hv with h | h
    · exact compile_vars I L (x :: env) κ v h
    · exact compile_vars I L (x :: env) p v h
termination_by L _ φ => (L.length, sizeOf φ)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp only [List.length_take]; omega)
    | (apply Prod.Lex.right; simp only [Fml.allQ.sizeOf_spec, Fml.someQ.sizeOf_spec,
        Fml.not.sizeOf_spec, Fml.and.sizeOf_spec, Fml.or.sizeOf_spec]; omega)

end Cascade
