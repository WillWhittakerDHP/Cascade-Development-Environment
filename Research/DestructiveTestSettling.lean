import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin

/-!
# Destructive tests on `Bool × Bool × Bool`: adaptive settling, fixed plans, late disclosure

Self-contained finite model (B039). Carrier `X = Bool × Bool × Bool`, `x = (a, b, c)`.
Tests: `A` reads `a`, no effect; `B` reads `b`, sets `c := false`; `C` reads `c`, sets `b := false`.
A knowledge cell is a list of pairs `(original, current)`; performing `e` with reading `y`
keeps the pairs whose current state reads `y` and applies the effect to the current state.

Settling notions are defined without any depth bound (arbitrary finite trees / plans);
depth-2 sufficiency is then proved.
-/

namespace DestructiveTestSettling

abbrev X := Bool × Bool × Bool

inductive Test | A | B | C
  deriving DecidableEq, Repr

def Test.read : Test → X → Bool
  | .A, (a, _, _) => a
  | .B, (_, b, _) => b
  | .C, (_, _, c) => c

def Test.eff : Test → X → X
  | .A, x => x
  | .B, (a, b, _) => (a, b, false)
  | .C, (a, _, c) => (a, false, c)

/-- A knowledge cell: pairs `(original, current)`. Only membership matters for every notion below. -/
abbrev Cell := List (X × X)

/-- Perform test `e`, observe reading `y`. -/
def step (e : Test) (y : Bool) (H : Cell) : Cell :=
  (H.filter fun p => e.read p.2 == y).map fun p => (p.1, e.eff p.2)

def allX : List X :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)

/-- Initial cell `{(x, x)}`. -/
def H0 : Cell := allX.map fun x => (x, x)

/-- Restrict a cell to originals with first coordinate `a` (disclosure of `a`). -/
def restrict (a : Bool) (H : Cell) : Cell := H.filter fun p => p.1.1 == a

/-- Boolean evaluator of "the cell settles `f`". -/
def settles : Cell → (X → Bool) → Bool
  | [], _ => true
  | p :: H, f => H.all fun q => f q.1 == f p.1

theorem settles_iff (H : Cell) (f : X → Bool) :
    settles H f = true ↔ ∀ p ∈ H, ∀ q ∈ H, f p.1 = f q.1 := by
  cases H with
  | nil => simp [settles]
  | cons p H =>
    simp only [settles, List.all_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h q hq r hr
      have hq' : f q.1 = f p.1 := by rcases hq with rfl | hq; rfl; exact h q hq
      have hr' : f r.1 = f p.1 := by rcases hr with rfl | hr; rfl; exact h r hr
      rw [hq', hr']
    · intro h q hq
      exact h q (Or.inr hq) p (Or.inl rfl)

theorem mem_step {e : Test} {H : Cell} {x₀ x : X} (h : (x₀, x) ∈ H) :
    (x₀, e.eff x) ∈ step e (e.read x) H := by
  unfold step
  exact List.mem_map.2 ⟨(x₀, x), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩

theorem mem_step_iff {e : Test} {y : Bool} {H : Cell} {p : X × X} :
    p ∈ step e y H ↔ ∃ q ∈ H, e.read q.2 = y ∧ p = (q.1, e.eff q.2) := by
  unfold step
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨q, ⟨hq, hy⟩, rfl⟩; exact ⟨q, hq, hy, rfl⟩
  · rintro ⟨q, hq, hy, rfl⟩; exact ⟨q, ⟨hq, hy⟩, rfl⟩

theorem mem_restrict_iff {a : Bool} {H : Cell} {p : X × X} :
    p ∈ restrict a H ↔ p ∈ H ∧ p.1.1 = a := by
  unfold restrict; simp

theorem mem_H0_iff {p : X × X} : p ∈ H0 ↔ p.2 = p.1 := by
  obtain ⟨⟨a, b, c⟩, x⟩ := p
  unfold H0
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨z, -, rfl, rfl⟩; rfl
  · rintro rfl
    exact ⟨(a, b, c), by cases a <;> cases b <;> cases c <;> decide, rfl, rfl⟩

theorem diag_mem_H0 (x : X) : (x, x) ∈ H0 := mem_H0_iff.2 rfl

/-! ## Adaptive strategies (decision trees of any depth) -/

inductive Tree
  | leaf
  | node (e : Test) (t0 t1 : Tree)

def Tree.depth : Tree → Nat
  | .leaf => 0
  | .node _ t0 t1 => max t0.depth t1.depth + 1

/-- Tree `t`, run from cell `H`, ends in cells that each settle `f`. -/
def Tree.Settles : Tree → Cell → (X → Bool) → Prop
  | .leaf, H, f => settles H f = true
  | .node e t0 t1, H, f => t0.Settles (step e false H) f ∧ t1.Settles (step e true H) f

/-- Boolean evaluator for `Tree.Settles`. -/
def Tree.ok : Tree → Cell → (X → Bool) → Bool
  | .leaf, H, f => settles H f
  | .node e t0 t1, H, f => t0.ok (step e false H) f && t1.ok (step e true H) f

theorem Tree.settles_iff_ok (t : Tree) (H : Cell) (f : X → Bool) : t.Settles H f ↔ t.ok H f = true := by
  induction t generalizing H with
  | leaf => rfl
  | node e t0 t1 ih0 ih1 => simp [Tree.Settles, Tree.ok, ih0, ih1]

def AdSettleFrom (H : Cell) (f : X → Bool) : Prop := ∃ t : Tree, t.Settles H f

/-- `f` is adaptively settleable (no depth bound in the definition). -/
def AdSettle (f : X → Bool) : Prop := AdSettleFrom H0 f

/-- Twins: two pairs with the same current state and different target values on their
originals can never be separated, so no tree settles the target from a cell containing both. -/
theorem Tree.not_settles_of_twins {f : X → Bool} {x x' : X} (hf : f x ≠ f x') :
    ∀ (t : Tree) (H : Cell) (z : X), (x, z) ∈ H → (x', z) ∈ H → ¬ t.Settles H f := by
  intro t
  induction t with
  | leaf =>
    intro H z hx hx' h
    exact hf ((settles_iff H f).1 h _ hx _ hx')
  | node e t0 t1 ih0 ih1 =>
    intro H z hx hx' h
    have h1 := mem_step (e := e) hx
    have h2 := mem_step (e := e) hx'
    cases hy : e.read z
    · rw [hy] at h1 h2; exact ih0 _ _ h1 h2 h.1
    · rw [hy] at h1 h2; exact ih1 _ _ h1 h2 h.2

theorem not_adSettleFrom_of_twins {f : X → Bool} {H : Cell} {x x' z : X}
    (hx : (x, z) ∈ H) (hx' : (x', z) ∈ H) (hf : f x ≠ f x') : ¬ AdSettleFrom H f := by
  rintro ⟨t, ht⟩; exact Tree.not_settles_of_twins hf t H _ hx hx' ht

/-! ## Structural characterization -/

/-- On the `α`-slice, `f` does not depend on `c` (depends only on `b`, or is constant). -/
def SliceB (f : X → Bool) (α : Bool) : Prop := ∀ b, f (α, b, false) = f (α, b, true)
/-- On the `α`-slice, `f` does not depend on `b` (depends only on `c`, or is constant). -/
def SliceC (f : X → Bool) (α : Bool) : Prop := ∀ c, f (α, false, c) = f (α, true, c)

instance (f : X → Bool) (α : Bool) : Decidable (SliceB f α) := by unfold SliceB; infer_instance
instance (f : X → Bool) (α : Bool) : Decidable (SliceC f α) := by unfold SliceC; infer_instance

/-- Adaptive characterization: each `a`-slice is unary in `b` or unary in `c` (6 functions per slice). -/
def CharAd (f : X → Bool) : Prop := ∀ α, SliceB f α ∨ SliceC f α
/-- Fixed-plan characterization: the same coordinate serves both slices
(`f` depends only on `(a,b)` or only on `(a,c)`). -/
def CharFix (f : X → Bool) : Prop := (∀ α, SliceB f α) ∨ (∀ α, SliceC f α)

instance (f : X → Bool) : Decidable (CharAd f) := by unfold CharAd; infer_instance
instance (f : X → Bool) : Decidable (CharFix f) := by unfold CharFix; infer_instance

theorem charFix_imp_charAd {f : X → Bool} (h : CharFix f) : CharAd f := by
  rcases h with h | h
  · exact fun α => Or.inl (h α)
  · exact fun α => Or.inr (h α)

theorem sliceB_and_sliceC_of_settles {f : X → Bool} {α : Bool} {H : Cell}
    (hH : ∀ b c, ((α, b, c), (α, b, c)) ∈ H) (h : settles H f = true) :
    SliceB f α ∧ SliceC f α := by
  rw [settles_iff] at h
  exact ⟨fun b => h _ (hH b false) _ (hH b true), fun c => h _ (hH false c) _ (hH true c)⟩

/-- Upper bound, any depth: from a cell containing the whole identity `α`-slice,
a settling tree forces `SliceB f α ∨ SliceC f α`. -/
theorem slice_of_tree {f : X → Bool} (α : Bool) :
    ∀ (t : Tree) (H : Cell), (∀ b c, ((α, b, c), (α, b, c)) ∈ H) → t.Settles H f →
      SliceB f α ∨ SliceC f α := by
  intro t
  induction t with
  | leaf => intro H hH h; exact Or.inl (sliceB_and_sliceC_of_settles hH h).1
  | node e t0 t1 ih0 ih1 =>
    intro H hH h
    cases e with
    | A =>
      have hmem : ∀ b c, ((α, b, c), (α, b, c)) ∈ step .A α H := fun b c => mem_step (e := .A) (hH b c)
      cases α
      · exact ih0 _ hmem h.1
      · exact ih1 _ hmem h.2
    | B =>
      left
      intro b
      by_contra hne
      have h1 : ((α, b, false), (α, b, false)) ∈ step .B b H := mem_step (e := .B) (hH b false)
      have h2 : ((α, b, true), (α, b, false)) ∈ step .B b H := mem_step (e := .B) (hH b true)
      cases b
      · exact Tree.not_settles_of_twins hne t0 _ _ h1 h2 h.1
      · exact Tree.not_settles_of_twins hne t1 _ _ h1 h2 h.2
    | C =>
      right
      intro c
      by_contra hne
      have h1 : ((α, false, c), (α, false, c)) ∈ step .C c H := mem_step (e := .C) (hH false c)
      have h2 : ((α, true, c), (α, false, c)) ∈ step .C c H := mem_step (e := .C) (hH true c)
      cases c
      · exact Tree.not_settles_of_twins hne t0 _ _ h1 h2 h.1
      · exact Tree.not_settles_of_twins hne t1 _ _ h1 h2 h.2

theorem charAd_of_adSettle {f : X → Bool} (h : AdSettle f) : CharAd f := by
  obtain ⟨t, ht⟩ := h
  exact fun α => slice_of_tree α t H0 (fun b c => diag_mem_H0 _) ht

/-! Encoding targets by their 8 values (used only to run finite checks over all 256 targets). -/

abbrev B8 := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

def ofB8 : B8 → X → Bool
  | (b0, _, _, _, _, _, _, _), (false, false, false) => b0
  | (_, b1, _, _, _, _, _, _), (false, false, true) => b1
  | (_, _, b2, _, _, _, _, _), (false, true, false) => b2
  | (_, _, _, b3, _, _, _, _), (false, true, true) => b3
  | (_, _, _, _, b4, _, _, _), (true, false, false) => b4
  | (_, _, _, _, _, b5, _, _), (true, false, true) => b5
  | (_, _, _, _, _, _, b6, _), (true, true, false) => b6
  | (_, _, _, _, _, _, _, b7), (true, true, true) => b7

def toB8 (f : X → Bool) : B8 :=
  (f (false, false, false), f (false, false, true), f (false, true, false), f (false, true, true),
   f (true, false, false), f (true, false, true), f (true, true, false), f (true, true, true))

theorem ofB8_toB8 (f : X → Bool) : ofB8 (toB8 f) = f := by
  funext x
  obtain ⟨a, b, c⟩ := x
  cases a <;> cases b <;> cases c <;> rfl

def b8Equiv : (X → Bool) ≃ B8 where
  toFun := toB8
  invFun := ofB8
  left_inv := ofB8_toB8
  right_inv := by rintro ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩; rfl

/-- Transfer a statement checked on all 256 encoded targets to every target. -/
theorem forall_target {P : (X → Bool) → Prop} (h : ∀ v : B8, P (ofB8 v)) (f : X → Bool) : P f := by
  have := h (toB8 f); rwa [ofB8_toB8] at this

/-- The depth-2 adaptive tree: read `a`, then `B` on a `b`-unary slice, else `C`. -/
def adTree (f : X → Bool) : Tree :=
  .node .A (if SliceB f false then .node .B .leaf .leaf else .node .C .leaf .leaf)
           (if SliceB f true then .node .B .leaf .leaf else .node .C .leaf .leaf)

theorem adTree_depth (f : X → Bool) : (adTree f).depth ≤ 2 := by
  unfold adTree; split <;> split <;> decide

theorem adTree_ok_all : ∀ v : B8, CharAd (ofB8 v) → (adTree (ofB8 v)).ok H0 (ofB8 v) = true := by
  decide +kernel

theorem adTree_settles {f : X → Bool} (h : CharAd f) : (adTree f).Settles H0 f := by
  rw [Tree.settles_iff_ok]
  exact forall_target (P := fun f => CharAd f → (adTree f).ok H0 f = true) adTree_ok_all f h

/-- **Characterization (adaptive).** -/
theorem adSettle_iff_charAd (f : X → Bool) : AdSettle f ↔ CharAd f :=
  ⟨charAd_of_adSettle, fun h => ⟨_, adTree_settles h⟩⟩

/-- **Depth 2 suffices** (stronger than the requested depth-4 bound). -/
theorem adSettle_iff_depth_le_two (f : X → Bool) :
    AdSettle f ↔ ∃ t : Tree, t.depth ≤ 2 ∧ t.Settles H0 f :=
  ⟨fun h => ⟨_, adTree_depth f, adTree_settles ((adSettle_iff_charAd f).1 h)⟩,
   fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩

theorem settles_of_sub {f : X → Bool} {H K : Cell} (hsub : ∀ p ∈ K, ∃ q ∈ H, q.1 = p.1)
    (h : settles H f = true) : settles K f = true := by
  rw [settles_iff] at h ⊢
  intro p hp q hq
  obtain ⟨p', hp', e1⟩ := hsub p hp
  obtain ⟨q', hq', e2⟩ := hsub q hq
  rw [← e1, ← e2]; exact h _ hp' _ hq'

/-! ## Fixed plans (lists of any length) -/

/-- All cells resulting from running plan `p` from `H`, one per reading sequence. -/
def runPlan : List Test → Cell → List Cell
  | [], H => [H]
  | e :: p, H => runPlan p (step e false H) ++ runPlan p (step e true H)

def PlanSettles (p : List Test) (H : Cell) (f : X → Bool) : Prop :=
  ∀ K ∈ runPlan p H, settles K f = true

/-- `f` is settled by some fixed plan (no length bound in the definition). -/
def FixSettle (f : X → Bool) : Prop := ∃ p : List Test, PlanSettles p H0 f

def planOK (p : List Test) (H : Cell) (f : X → Bool) : Bool := (runPlan p H).all fun K => settles K f

theorem planSettles_iff_ok (p : List Test) (H : Cell) (f : X → Bool) :
    PlanSettles p H f ↔ planOK p H f = true := by
  simp [PlanSettles, planOK, List.all_eq_true]

/-- A fixed plan as a decision tree using the same test at every node of a given depth. -/
def planTree : List Test → Tree
  | [] => .leaf
  | e :: p => .node e (planTree p) (planTree p)

theorem planTree_settles_iff (p : List Test) (H : Cell) (f : X → Bool) :
    (planTree p).Settles H f ↔ PlanSettles p H f := by
  induction p generalizing H with
  | nil => simp [planTree, Tree.Settles, PlanSettles, runPlan]
  | cons e p ih =>
    simp only [planTree, Tree.Settles, ih, PlanSettles, runPlan, List.mem_append, or_imp, forall_and]

theorem adSettle_of_fixSettle {f : X → Bool} (h : FixSettle f) : AdSettle f := by
  obtain ⟨p, hp⟩ := h
  exact ⟨planTree p, (planTree_settles_iff p H0 f).2 hp⟩

/-- First destructive test of a plan (`none` if the plan only uses `A`). -/
def firstDestr : List Test → Option Test
  | [] => none
  | .A :: p => firstDestr p
  | e :: _ => some e

/-- Upper bound for plans of any length: from a cell containing the identity `α`-slice,
a settling plan forces `SliceB` unless its first destructive test is `C`, and `SliceC`
unless it is `B`. -/
theorem slice_of_plan {f : X → Bool} (α : Bool) :
    ∀ (p : List Test) (H : Cell), (∀ b c, ((α, b, c), (α, b, c)) ∈ H) → PlanSettles p H f →
      (firstDestr p ≠ some .C → SliceB f α) ∧ (firstDestr p ≠ some .B → SliceC f α) := by
  intro p
  induction p with
  | nil =>
    intro H hH h
    have := sliceB_and_sliceC_of_settles hH (h H (by simp [runPlan]))
    exact ⟨fun _ => this.1, fun _ => this.2⟩
  | cons e p ih =>
    intro H hH h
    cases e with
    | A =>
      have hmem : ∀ b c, ((α, b, c), (α, b, c)) ∈ step .A α H :=
        fun b c => mem_step (e := .A) (hH b c)
      have hchild : PlanSettles p (step .A α H) f := by
        intro K hK
        cases α
        · exact h K (List.mem_append_left _ hK)
        · exact h K (List.mem_append_right _ hK)
      exact ih _ hmem hchild
    | B =>
      refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
      intro b
      by_contra hne
      have h1 : ((α, b, false), (α, b, false)) ∈ step .B b H := mem_step (e := .B) (hH b false)
      have h2 : ((α, b, true), (α, b, false)) ∈ step .B b H := mem_step (e := .B) (hH b true)
      have hchild : PlanSettles p (step .B b H) f := by
        intro K hK
        cases b
        · exact h K (List.mem_append_left _ hK)
        · exact h K (List.mem_append_right _ hK)
      exact Tree.not_settles_of_twins hne (planTree p) _ _ h1 h2
        ((planTree_settles_iff p _ f).2 hchild)
    | C =>
      refine ⟨fun hne => absurd rfl hne, fun _ => ?_⟩
      intro c
      by_contra hne
      have h1 : ((α, false, c), (α, false, c)) ∈ step .C c H := mem_step (e := .C) (hH false c)
      have h2 : ((α, true, c), (α, false, c)) ∈ step .C c H := mem_step (e := .C) (hH true c)
      have hchild : PlanSettles p (step .C c H) f := by
        intro K hK
        cases c
        · exact h K (List.mem_append_left _ hK)
        · exact h K (List.mem_append_right _ hK)
      exact Tree.not_settles_of_twins hne (planTree p) _ _ h1 h2
        ((planTree_settles_iff p _ f).2 hchild)

theorem charFix_of_fixSettle {f : X → Bool} (h : FixSettle f) : CharFix f := by
  obtain ⟨p, hp⟩ := h
  have h0 := slice_of_plan false p H0 (fun b c => diag_mem_H0 _) hp
  have h1 := slice_of_plan true p H0 (fun b c => diag_mem_H0 _) hp
  by_cases hC : firstDestr p = some .C
  · right
    have hB : firstDestr p ≠ some .B := by rw [hC]; decide
    intro α; cases α
    · exact h0.2 hB
    · exact h1.2 hB
  · left
    intro α; cases α
    · exact h0.1 hC
    · exact h1.1 hC

/-- The length-2 plan: `[B, A]` if `f` depends only on `(a,b)`, else `[C, A]`. -/
def fixPlan (f : X → Bool) : List Test := if (∀ α, SliceB f α) then [.B, .A] else [.C, .A]

theorem fixPlan_length (f : X → Bool) : (fixPlan f).length ≤ 2 := by
  unfold fixPlan; split <;> decide

theorem fixPlan_ok_all : ∀ v : B8, CharFix (ofB8 v) → planOK (fixPlan (ofB8 v)) H0 (ofB8 v) = true := by
  decide +kernel

theorem fixPlan_settles {f : X → Bool} (h : CharFix f) : PlanSettles (fixPlan f) H0 f := by
  rw [planSettles_iff_ok]
  exact forall_target (P := fun f => CharFix f → planOK (fixPlan f) H0 f = true) fixPlan_ok_all f h

/-- **Characterization (fixed plans).** -/
theorem fixSettle_iff_charFix (f : X → Bool) : FixSettle f ↔ CharFix f :=
  ⟨charFix_of_fixSettle, fun h => ⟨_, fixPlan_settles h⟩⟩

/-- **Length 2 suffices** for fixed plans. -/
theorem fixSettle_iff_length_le_two (f : X → Bool) :
    FixSettle f ↔ ∃ p : List Test, p.length ≤ 2 ∧ PlanSettles p H0 f :=
  ⟨fun h => ⟨_, fixPlan_length f, fixPlan_settles ((fixSettle_iff_charFix f).1 h)⟩,
   fun ⟨p, _, hp⟩ => ⟨p, hp⟩⟩

/-! ## Counting -/

instance : DecidablePred AdSettle := fun f => decidable_of_iff _ (adSettle_iff_charAd f).symm
instance : DecidablePred FixSettle := fun f => decidable_of_iff _ (fixSettle_iff_charFix f).symm

theorem card_subtype_via_B8 (P : (X → Bool) → Prop) [DecidablePred P] :
    Fintype.card {f : X → Bool // P f} = Fintype.card {v : B8 // P (ofB8 v)} :=
  Fintype.card_congr (b8Equiv.subtypeEquiv fun f => by
    show P f ↔ P (ofB8 (toB8 f)); rw [ofB8_toB8])

theorem card_charAd : Fintype.card {f : X → Bool // CharAd f} = 36 := by
  rw [card_subtype_via_B8]; decide

theorem card_charFix : Fintype.card {f : X → Bool // CharFix f} = 28 := by
  rw [card_subtype_via_B8]; decide

/-- The `16 + 16 - 4` decomposition of the fixed-plan set. -/
theorem card_charFix_parts :
    Fintype.card {f : X → Bool // ∀ α, SliceB f α} = 16 ∧
    Fintype.card {f : X → Bool // ∀ α, SliceC f α} = 16 ∧
    Fintype.card {f : X → Bool // (∀ α, SliceB f α) ∧ (∀ α, SliceC f α)} = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [card_subtype_via_B8] <;> decide +kernel

/-- **Item 1, counts:** exactly 36 of the 256 targets are adaptively settleable. -/
theorem card_adSettle : (Finset.univ.filter AdSettle).card = 36 := by
  rw [Finset.filter_congr (fun f _ => adSettle_iff_charAd f), ← Fintype.card_subtype]
  exact card_charAd

/-- **Item 1, counts:** exactly 28 of the 256 targets are settleable by a fixed plan. -/
theorem card_fixSettle : (Finset.univ.filter FixSettle).card = 28 := by
  rw [Finset.filter_congr (fun f _ => fixSettle_iff_charFix f), ← Fintype.card_subtype]
  exact card_charFix

theorem card_targets : Fintype.card (X → Bool) = 256 := by
  rw [Fintype.card_congr b8Equiv]; decide +kernel

/-! ## Item 2: the witness `if a then b else c` -/

def w (x : X) : Bool := if x.1 then x.2.1 else x.2.2

theorem witness_adSettle : AdSettle w :=
  ⟨.node .A (.node .C .leaf .leaf) (.node .B .leaf .leaf), by rw [Tree.settles_iff_ok]; decide⟩

theorem witness_not_fixSettle : ¬ FixSettle w := by
  rw [fixSettle_iff_charFix]; decide

/-! ## Item 3: late disclosure -/

/-- Late-disclosure strategies with `k` destructive tests before `a` is disclosed:
`A` is unavailable before disclosure (`test` requires `e ≠ A`); after the `k`-th destructive
test the true `a` is disclosed and any adaptive tree (all tests, `A` included) may follow,
chosen as a function of the disclosed `a`. `stop` ends the inquiry before disclosure. -/
inductive LateStrat : Nat → Type
  | disclose (cont : Bool → Tree) : LateStrat 0
  | stop {k : Nat} : LateStrat (k + 1)
  | test {k : Nat} (e : Test) (he : e ≠ Test.A) (t0 t1 : LateStrat k) : LateStrat (k + 1)

def LateStrat.Settles : {k : Nat} → LateStrat k → Cell → (X → Bool) → Prop
  | _, .disclose cont, H, f => ∀ a, (cont a).Settles (restrict a H) f
  | _, .stop, H, f => settles H f = true
  | _, .test e _ t0 t1, H, f => t0.Settles (step e false H) f ∧ t1.Settles (step e true H) f

/-- A guaranteed settling strategy exists, with disclosure after `k` destructive tests. -/
def LateSettle (k : Nat) (f : X → Bool) : Prop := ∃ s : LateStrat k, s.Settles H0 f

/-- `e ∈ W_a(f)`: `e ∈ {B, C}` and, for both readings, the cell restricted to originals with
first coordinate `a` is adaptively settleable. -/
def InW (a : Bool) (f : X → Bool) (e : Test) : Prop :=
  e ≠ .A ∧ ∀ y, AdSettleFrom (restrict a (step e y H0)) f

theorem LateStrat.not_settles_of_twins {f : X → Bool} {x x' : X} (ha : x.1 = x'.1)
    (hf : f x ≠ f x') : ∀ {k : Nat} (s : LateStrat k) (H : Cell) (z : X),
      (x, z) ∈ H → (x', z) ∈ H → ¬ s.Settles H f := by
  intro k s
  induction s with
  | disclose cont =>
    intro H z hx hx' h
    exact Tree.not_settles_of_twins hf (cont x.1) _ _ (mem_restrict_iff.2 ⟨hx, rfl⟩)
      (mem_restrict_iff.2 ⟨hx', ha.symm⟩) (h x.1)
  | stop =>
    intro H z hx hx' h
    exact hf ((settles_iff H f).1 h _ hx _ hx')
  | test e _ t0 t1 ih0 ih1 =>
    intro H z hx hx' h
    have h1 := mem_step (e := e) hx
    have h2 := mem_step (e := e) hx'
    cases hy : e.read z
    · rw [hy] at h1 h2; exact ih0 _ _ h1 h2 h.1
    · rw [hy] at h1 h2; exact ih1 _ _ h1 h2 h.2

theorem charFix_of_lateSettle {f : X → Bool} {k : Nat} (h : LateSettle (k + 1) f) : CharFix f := by
  obtain ⟨s, hs⟩ := h
  cases s with
  | stop =>
    left; intro α
    exact (sliceB_and_sliceC_of_settles (fun b c => diag_mem_H0 _) hs).1
  | test e he t0 t1 =>
    cases e with
    | A => exact absurd rfl he
    | B =>
      left; intro α b
      by_contra hne
      have h1 : ((α, b, false), (α, b, false)) ∈ step .B b H0 := mem_step (e := .B) (diag_mem_H0 _)
      have h2 : ((α, b, true), (α, b, false)) ∈ step .B b H0 := mem_step (e := .B) (diag_mem_H0 _)
      cases b
      · exact LateStrat.not_settles_of_twins (x := (α, false, false)) (x' := (α, false, true))
          rfl hne t0 _ _ h1 h2 hs.1
      · exact LateStrat.not_settles_of_twins (x := (α, true, false)) (x' := (α, true, true))
          rfl hne t1 _ _ h1 h2 hs.2
    | C =>
      right; intro α c
      by_contra hne
      have h1 : ((α, false, c), (α, false, c)) ∈ step .C c H0 := mem_step (e := .C) (diag_mem_H0 _)
      have h2 : ((α, true, c), (α, false, c)) ∈ step .C c H0 := mem_step (e := .C) (diag_mem_H0 _)
      cases c
      · exact LateStrat.not_settles_of_twins (x := (α, false, false)) (x' := (α, true, false))
          rfl hne t0 _ _ h1 h2 hs.1
      · exact LateStrat.not_settles_of_twins (x := (α, false, true)) (x' := (α, true, true))
          rfl hne t1 _ _ h1 h2 hs.2

/-- Repeat the destructive test `e` `k` times, then disclose and stop. -/
def eStrat (e : Test) (he : e ≠ Test.A) : (k : Nat) → LateStrat k
  | 0 => .disclose fun _ => .leaf
  | k + 1 => .test e he (eStrat e he k) (eStrat e he k)

theorem eStrat_settles {f : X → Bool} (e : Test) (he : e ≠ Test.A)
    (hidem : ∀ x, e.eff (e.eff x) = e.eff x)
    (hf : ∀ x x' : X, x.1 = x'.1 → e.read x = e.read x' → f x = f x') :
    ∀ (k : Nat) (y : Bool) (H : Cell), (∀ p ∈ H, p.2 = e.eff p.1 ∧ e.read p.1 = y) →
      (eStrat e he k).Settles H f := by
  intro k
  induction k with
  | zero =>
    intro y H hH a
    show settles (restrict a H) f = true
    rw [settles_iff]
    intro p hp q hq
    rw [mem_restrict_iff] at hp hq
    exact hf _ _ (hp.2.trans hq.2.symm) ((hH p hp.1).2.trans (hH q hq.1).2.symm)
  | succ k ih =>
    intro y H hH
    have key : ∀ y', ∀ p ∈ step e y' H, p.2 = e.eff p.1 ∧ e.read p.1 = y := by
      intro y' p hp
      obtain ⟨q, hq, -, rfl⟩ := mem_step_iff.1 hp
      obtain ⟨h1, h2⟩ := hH q hq
      show e.eff q.2 = e.eff q.1 ∧ e.read q.1 = y
      rw [h1, hidem]; exact ⟨rfl, h2⟩
    exact ⟨ih y _ (key false), ih y _ (key true)⟩

theorem eStrat_settles_H0 {f : X → Bool} (e : Test) (he : e ≠ Test.A)
    (hidem : ∀ x, e.eff (e.eff x) = e.eff x)
    (hf : ∀ x x' : X, x.1 = x'.1 → e.read x = e.read x' → f x = f x') (k : Nat) :
    (eStrat e he (k + 1)).Settles H0 f := by
  have key : ∀ y, ∀ p ∈ step e y H0, p.2 = e.eff p.1 ∧ e.read p.1 = y := by
    intro y p hp
    obtain ⟨q, hq, hy, rfl⟩ := mem_step_iff.1 hp
    have hq' : q.2 = q.1 := mem_H0_iff.1 hq
    show e.eff q.2 = e.eff q.1 ∧ e.read q.1 = y
    rw [← hq']; exact ⟨rfl, hy⟩
  exact ⟨eStrat_settles e he hidem hf k false _ (key false),
         eStrat_settles e he hidem hf k true _ (key true)⟩

theorem lateSettle_of_charFix {f : X → Bool} (h : CharFix f) (k : Nat) : LateSettle (k + 1) f := by
  rcases h with h | h
  · refine ⟨eStrat .B (by decide) (k + 1), eStrat_settles_H0 _ _ ?_ ?_ k⟩
    · rintro ⟨a, b, c⟩; rfl
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ha hb
      change a = a' at ha
      change b = b' at hb
      subst ha hb
      cases c <;> cases c' <;> first | rfl | exact h a b | exact (h a b).symm
  · refine ⟨eStrat .C (by decide) (k + 1), eStrat_settles_H0 _ _ ?_ ?_ k⟩
    · rintro ⟨a, b, c⟩; rfl
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ha hc
      change a = a' at ha
      change c = c' at hc
      subst ha hc
      cases b <;> cases b' <;> first | rfl | exact h a c | exact (h a c).symm

/-- **Item 3 (any delay):** for every `k ≥ 1`, a guaranteed late-disclosure strategy exists
iff `f` is settled by a fixed plan (same set). -/
theorem lateSettle_iff_fixSettle {k : Nat} (hk : 1 ≤ k) (f : X → Bool) :
    LateSettle k f ↔ FixSettle f := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [fixSettle_iff_charFix]
  exact ⟨charFix_of_lateSettle, fun h => lateSettle_of_charFix h j⟩

/-- **Item 3 (W criterion):** with disclosure right after the first destructive test, a
guaranteed settling strategy exists iff `W_false(f) ∩ W_true(f)` is nonempty. -/
theorem lateSettle_one_iff_W (f : X → Bool) :
    LateSettle 1 f ↔ ∃ e, InW false f e ∧ InW true f e := by
  constructor
  · rintro ⟨s, hs⟩
    cases s with
    | stop =>
      have hsub : ∀ a y, ∀ p ∈ restrict a (step .B y H0), ∃ q ∈ H0, q.1 = p.1 := by
        intro a y p hp
        obtain ⟨q, hq, -, rfl⟩ := mem_step_iff.1 (mem_restrict_iff.1 hp).1
        exact ⟨q, hq, rfl⟩
      exact ⟨.B, ⟨by decide, fun y => ⟨.leaf, settles_of_sub (hsub false y) hs⟩⟩,
                 ⟨by decide, fun y => ⟨.leaf, settles_of_sub (hsub true y) hs⟩⟩⟩
    | test e he t0 t1 =>
      cases t0 with
      | disclose c0 =>
        cases t1 with
        | disclose c1 =>
          refine ⟨e, ⟨he, fun y => ?_⟩, ⟨he, fun y => ?_⟩⟩
          · cases y
            · exact ⟨c0 false, hs.1 false⟩
            · exact ⟨c1 false, hs.2 false⟩
          · cases y
            · exact ⟨c0 true, hs.1 true⟩
            · exact ⟨c1 true, hs.2 true⟩
  · rintro ⟨e, ⟨he, h0⟩, ⟨-, h1⟩⟩
    have h : ∀ a y, ∃ t : Tree, t.Settles (restrict a (step e y H0)) f := by
      intro a y; cases a
      · exact h0 y
      · exact h1 y
    choose T hT using h
    exact ⟨.test e he (.disclose fun a => T a false) (.disclose fun a => T a true),
      fun a => hT a false, fun a => hT a true⟩

/-- The W criterion picks out exactly the fixed-plan set. -/
theorem W_iff_fixSettle (f : X → Bool) :
    (∃ e, InW false f e ∧ InW true f e) ↔ FixSettle f :=
  (lateSettle_one_iff_W f).symm.trans (lateSettle_iff_fixSettle le_rfl f)

instance (k : Nat) : DecidablePred (LateSettle (k + 1)) :=
  fun f => decidable_of_iff _ (lateSettle_iff_fixSettle (Nat.le_add_left 1 k) f).symm

/-- **Item 3, counts:** for every delay `k + 1 ≥ 1`, exactly 28 targets, and the set equals the
fixed-plan set. -/
theorem card_lateSettle (k : Nat) : (Finset.univ.filter (LateSettle (k + 1))).card = 28 ∧
    Finset.univ.filter (LateSettle (k + 1)) = Finset.univ.filter FixSettle := by
  have hset : Finset.univ.filter (LateSettle (k + 1)) = Finset.univ.filter FixSettle :=
    Finset.filter_congr (fun f _ => lateSettle_iff_fixSettle (Nat.le_add_left 1 k) f)
  exact ⟨hset ▸ card_fixSettle, hset⟩

/-! ## Item 4: correction loss -/

theorem twins_B : Test.read .B (false, false, false) = Test.read .B (false, false, true) ∧
    Test.eff .B (false, false, false) = Test.eff .B (false, false, true) := by decide

theorem witness_differs_on_twins : w (false, false, false) ≠ w (false, false, true) := by decide

/-- After `B` performed on the `a = false` cell, no continuation settles the witness, for either
reading. -/
theorem no_continuation_after_B (y : Bool) : ¬ AdSettleFrom (step .B y (restrict false H0)) w := by
  have h1 : ((false, y, false), (false, y, false)) ∈ step .B y (restrict false H0) :=
    mem_step (e := .B) (mem_restrict_iff.2 ⟨diag_mem_H0 _, rfl⟩)
  have h2 : ((false, y, true), (false, y, false)) ∈ step .B y (restrict false H0) :=
    mem_step (e := .B) (mem_restrict_iff.2 ⟨diag_mem_H0 _, rfl⟩)
  exact not_adSettleFrom_of_twins h1 h2 (by simp [w])

/-- Same when `a = false` is established only after `B` (disclosure / later restriction). -/
theorem no_continuation_after_B_then_disclosed (y : Bool) :
    ¬ AdSettleFrom (restrict false (step .B y H0)) w := by
  have h1 : ((false, y, false), (false, y, false)) ∈ restrict false (step .B y H0) :=
    mem_restrict_iff.2 ⟨mem_step (e := .B) (diag_mem_H0 _), rfl⟩
  have h2 : ((false, y, true), (false, y, false)) ∈ restrict false (step .B y H0) :=
    mem_restrict_iff.2 ⟨mem_step (e := .B) (diag_mem_H0 _), rfl⟩
  exact not_adSettleFrom_of_twins h1 h2 (by simp [w])

/-- Same when `a = false` is established later by performing `A`. -/
theorem no_continuation_after_B_then_A (y : Bool) :
    ¬ AdSettleFrom (step .A false (step .B y H0)) w := by
  have h1 : ((false, y, false), (false, y, false)) ∈ step .A false (step .B y H0) :=
    mem_step (e := .A) (x := (false, y, false)) (mem_step (e := .B) (diag_mem_H0 (false, y, false)))
  have h2 : ((false, y, true), (false, y, false)) ∈ step .A false (step .B y H0) :=
    mem_step (e := .A) (x := (false, y, false)) (mem_step (e := .B) (diag_mem_H0 (false, y, true)))
  exact not_adSettleFrom_of_twins h1 h2 (by simp [w])

/-- Before `B`, the same cell was settleable (by `C`). -/
theorem settleable_before_B : AdSettleFrom (restrict false H0) w :=
  ⟨.node .C .leaf .leaf, by rw [Tree.settles_iff_ok]; decide⟩

/-- The performed `B` reading does settle the original `b`. -/
theorem b_settled_by_B (y : Bool) :
    settles (step .B y H0) (fun x => x.2.1) = true ∧
    settles (step .B y (restrict false H0)) (fun x => x.2.1) = true := by
  cases y <;> decide

/-- The W sets of the witness: `W_false = {C}`, `W_true = {B}`, disjoint. -/
theorem witness_W :
    InW false w .C ∧ ¬ InW false w .B ∧ InW true w .B ∧ ¬ InW true w .C := by
  refine ⟨⟨by decide, fun y => ⟨.leaf, by cases y <;> rfl⟩⟩,
    fun h => no_continuation_after_B_then_disclosed false (h.2 false),
    ⟨by decide, fun y => ⟨.leaf, by cases y <;> rfl⟩⟩, ?_⟩
  rintro ⟨-, h⟩
  have h1 : ((true, false, false), (true, false, false)) ∈ restrict true (step .C false H0) :=
    mem_restrict_iff.2 ⟨mem_step (e := .C) (diag_mem_H0 _), rfl⟩
  have h2 : ((true, true, false), (true, false, false)) ∈ restrict true (step .C false H0) :=
    mem_restrict_iff.2 ⟨mem_step (e := .C) (diag_mem_H0 _), rfl⟩
  exact not_adSettleFrom_of_twins h1 h2 (by simp [w]) (h false)

end DestructiveTestSettling
