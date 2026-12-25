import Std.Tactic.BVDecide.Bitblast.BoolExpr.Basic
import Cascade.EndToEndCost
import Combined.Public

/-!
# Settling every gate that is settled

A list of literals entails a gate exactly when a propositional formula computed from them is a tautology
(`entails_iff_tautology`), and a propositional formula is a tautology exactly when a gate computed from it holds in
every interpretation (`ofBool_holds_iff_tautology`).

`settle` asks the reference evaluator each gate as a question.  On a well-formed input it settles a gate about declared
descriptions exactly when some interpretation is admissible and the gate has one value in all of them
(`settle_eq_some_iff`), and settling edges by it changes no bounded route in an admissible interpretation (`exactOp`).
-/

set_option autoImplicit false

namespace Cascade.Ops.ExactSettlement

open Prep _root_.Reduce Std.Tactic.BVDecide

/-- The propositional formula of a gate: `inl d` says that description `d` refers, and `inr (a, d)` that attribute `a`
of its referent is true.  So the gate atoms for the two values of `a` at `d` are not independent variables
(`attr_not_both`). -/
def toBool : Prep.Gate → BoolExpr (ℕ ⊕ ℕ × ℕ)
  | .always => .const true
  | .attr a d v => .gate .and (.literal (.inl d)) (.gate .beq (.literal (.inr (a, d))) (.const v))
  | .not g => .not (toBool g)
  | .and g h => .gate .and (toBool g) (toBool h)
  | .or g h => .gate .or (toBool g) (toBool h)

/-- The gate that says what a literal says. -/
def litGate (l : Lit) : Prep.Gate := if l.pos then .attr l.a l.d l.v else .not (.attr l.a l.d l.v)

theorem eval_toBool {W : World} {s : ℕ ⊕ ℕ × ℕ → Bool} (h1 : ∀ d, s (.inl d) = (W.ref d).isSome)
    (h2 : ∀ a d b, W.ref d = some b → s (.inr (a, d)) = W.val a b) (g : Prep.Gate) :
    (toBool g).eval s = true ↔ g.Holds W := by
  induction g with
  | always => simp [toBool, Gate.Holds]
  | attr a d v =>
    cases h : W.ref d with
    | none => simp [toBool, Prep.Gate.Holds, Std.Tactic.BVDecide.Gate.eval, h1, h]
    | some b => simp [toBool, Prep.Gate.Holds, Std.Tactic.BVDecide.Gate.eval, h1, h, h2 a d b h]
  | not g ih => simp [toBool, Prep.Gate.Holds, ← ih]
  | and g h ihg ihh => simp [toBool, Prep.Gate.Holds, Std.Tactic.BVDecide.Gate.eval, ihg, ihh]
  | or g h ihg ihh => simp [toBool, Prep.Gate.Holds, Std.Tactic.BVDecide.Gate.eval, ihg, ihh]

theorem entails_iff_tautology {K : List Lit} {g : Prep.Gate} : (∀ W, (∀ l ∈ K, l.Holds W) → g.Holds W) ↔
    ∀ s, (toBool (K.foldr (fun l h => .or (.not (litGate l)) h) g)).eval s = true := by
  have key W : (K.foldr (fun l h => .or (.not (litGate l)) h) g).Holds W ↔ ((∀ l ∈ K, l.Holds W) → g.Holds W) := by
    induction K with
    | nil => simp
    | cons l K ih =>
      have : (litGate l).Holds W ↔ l.Holds W := by
        rcases l with ⟨a, d, v, _ | _⟩ <;> simp [litGate, Prep.Gate.Holds, Lit.Holds]
      simp only [List.foldr_cons, Prep.Gate.Holds, ih, this, List.forall_mem_cons]
      tauto
  simp only [← key]
  constructor
  · intro h s
    exact (eval_toBool (W := ⟨fun d => if s (.inl d) then some d else none, fun _ => true, fun a d => s (.inr (a, d))⟩)
      (fun d => by cases h : s (.inl d) <;> simp [h]) (fun a d b hb => by simp at hb; rw [hb.2]) _).2 (h _)
  · intro h W
    exact (eval_toBool (s := Sum.elim (fun d => (W.ref d).isSome) fun p => (W.ref p.2).elim false (W.val p.1))
      (fun _ => rfl) (fun a d b hb => by simp [hb]) _).1 (h _)

theorem attr_not_both (a d : ℕ) (W : World) :
    (Prep.Gate.not (.and (.attr a d true) (.attr a d false))).Holds W := by
  rintro ⟨⟨b, hb, h⟩, c, hc, h'⟩
  simp_all

/-- A propositional formula as a gate: variable `i` says that description `i` refers and attribute `0` of its referent
is true. -/
def ofBool : BoolExpr ℕ → Prep.Gate
  | .literal i => .attr 0 i true
  | .const b => if b then .always else .not .always
  | .not x => .not (ofBool x)
  | .gate .and x y => .and (ofBool x) (ofBool y)
  | .gate .or x y => .or (ofBool x) (ofBool y)
  | .gate .xor x y => .or (.and (ofBool x) (.not (ofBool y))) (.and (.not (ofBool x)) (ofBool y))
  | .gate .beq x y => .or (.and (ofBool x) (ofBool y)) (.and (.not (ofBool x)) (.not (ofBool y)))
  | .ite c x y => .or (.and (ofBool c) (ofBool x)) (.and (.not (ofBool c)) (ofBool y))

theorem holds_ofBool {W : World} {s : ℕ → Bool} (h : ∀ i, (Prep.Gate.attr 0 i true).Holds W ↔ s i = true)
    (x : BoolExpr ℕ) : (ofBool x).Holds W ↔ x.eval s = true := by
  induction x with
  | literal i => exact h i
  | const b => cases b <;> simp [ofBool, Prep.Gate.Holds]
  | not x ih => simp [ofBool, Prep.Gate.Holds, ih]
  | gate g x y ihx ihy =>
    cases g <;> cases hx : x.eval s <;> cases hy : y.eval s <;>
      simp [ofBool, Prep.Gate.Holds, Std.Tactic.BVDecide.Gate.eval, ihx, ihy, hx, hy]
  | ite c x y ihc ihx ihy => cases hc : c.eval s <;> simp [ofBool, Prep.Gate.Holds, ihc, ihx, ihy, hc]

theorem ofBool_holds_iff_tautology {x : BoolExpr ℕ} :
    (∀ W, (ofBool x).Holds W) ↔ ∀ s, x.eval s = true := by
  classical
  exact ⟨fun h s => (holds_ofBool (W := ⟨some, fun _ => true, fun _ i => s i⟩) (by simp [Prep.Gate.Holds]) x).1 (h _),
    fun h W => (holds_ofBool (s := fun i => decide ((Prep.Gate.attr 0 i true).Holds W))
      (fun _ => decide_eq_true_iff.symm) x).2 (h _)⟩

/-- The value the reference evaluator finds for a gate, if it finds one. -/
def settle (I : Input) (g : Prep.Gate) : Option Bool :=
  match Reference.run I (.polar ⟨.tt, g.toFml⟩) none with
  | .verdict (.determined .yes) => some true
  | .verdict (.determined .no) => some false
  | _ => none

theorem semanticAnswer_gate {I : Input} {g : Prep.Gate} {b : Bool} :
    semanticAnswer I ⟨.tt, g.toFml⟩ = .determined (if b then .yes else .no) ↔
      (∃ W, Admissible I W) ∧ ∀ W, Admissible I W → (g.Holds W ↔ b = true) := by
  rw [semanticAnswer_determined_iff]
  refine and_congr_right fun _ => forall₂_congr fun W _ => ?_
  by_cases h : g.Holds W <;> cases b <;> simp [answerOf, fsem_tt, Prep.Gate.fsem_toFml, h]

theorem settle_run {I : Input} {g : Prep.Gate} {b : Bool} : settle I g = some b ↔
    Reference.run I (.polar ⟨.tt, g.toFml⟩) none = .verdict (.determined (if b then .yes else .no)) := by
  unfold settle
  split <;> cases b <;> simp_all

theorem settle_eq_some_iff {I : Input} {g : Prep.Gate} {b : Bool} (hI : I.checkWF = true)
    (hg : ∀ d ∈ g.descs, d < I.nDesc) :
    settle I g = some b ↔ (∃ W, Admissible I W) ∧ ∀ W, Admissible I W → (g.Holds W ↔ b = true) := by
  have hq : I.checkQ ⟨.tt, g.toFml⟩ = true := by
    simpa [Input.checkQ, Input.fmlOK] using Combined.Public.fmlOK_gate I _ _ g hg
  rw [settle_run, Reference.run_eq_semanticAnswer I _ hI hq, Outcome.verdict.injEq, semanticAnswer_gate]

/-- Delete the edges whose gate `s` settles false, and ungate those it settles true. -/
def resolve (s : Prep.Gate → Option Bool) (es : List GEdge) : List GEdge :=
  es.filterMap fun e => match s e.gate with
    | some false => none
    | some true => some ⟨e.src, e.dst, .always⟩
    | none => some e

theorem gwalk_of_active {W : World} {n k : ℕ} {es es' : List GEdge} {a z : Fin n}
    (h : ∀ e ∈ es, e.gate.Holds W → ∃ e' ∈ es', e'.src = e.src ∧ e'.dst = e.dst ∧ e'.gate.Holds W)
    (hw : GWalk W n es k a z) : GWalk W n es' k a z := by
  induction hw with
  | nil a => exact .nil a
  | cons e he hs hd hg _ ih =>
    obtain ⟨e', he', h1, h2, h3⟩ := h e he hg
    exact .cons e' he' (h1.trans hs) (h2.trans hd) h3 ih

theorem gwalk_resolve_iff {s : Prep.Gate → Option Bool} {W : World} {n k : ℕ} {es : List GEdge} {a z : Fin n}
    (hs : ∀ g, Settles (s g) (g.Holds W)) : GWalk W n (resolve s es) k a z ↔ GWalk W n es k a z := by
  constructor <;> refine gwalk_of_active fun e he hg => ?_
  · obtain ⟨e', he', h⟩ := List.mem_filterMap.1 he
    refine ⟨e', he', ?_⟩
    split at h <;> cases h
    · exact ⟨rfl, rfl, (hs _ _ ‹_›).2 rfl⟩
    · exact ⟨rfl, rfl, hg⟩
  · cases h : s e.gate with
    | none => exact ⟨e, List.mem_filterMap.2 ⟨e, he, by simp [h]⟩, rfl, rfl, hg⟩
    | some b =>
      obtain rfl : b = true := (hs _ _ h).1 hg
      exact ⟨⟨e.src, e.dst, .always⟩, List.mem_filterMap.2 ⟨e, he, by simp [h]⟩, rfl, rfl, trivial⟩

/-- Settling edges by the reference evaluator. -/
def exactOp : _root_.Ops.EdgeOp where
  id := "settle by the reference evaluator"
  run I _ _ _ _ es := resolve (settle I) es
  Premise I W := Admissible I W
  preserves I W hW n ℓ S T es := by
    have hs g : Settles (settle I g) (g.Holds W) := fun _ h =>
      (semanticAnswer_gate.1 (Reference.run_sound I _ _ _ (settle_run.1 h)).symm).2 W hW
    simp only [_root_.Ops.LinkQ, gwalk_resolve_iff hs]

end Cascade.Ops.ExactSettlement
