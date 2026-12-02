import Cascade.Examples.Organization
import Cascade.Listed.Extension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Setoid.Partition

/-!
# Cascade.Examples.Listed — inference patterns over explicitly listed families

Each example fixes a small listed family and evaluates questions with `Cascade.Listed.eval`.
Some patterns are also stated through the general core, as kernel-checked theorems of
`Cascade.Examples.Inference`: definite disjunction (`disjunction_run`), joint versus pairwise
(`pairwise_joint_run`) and annihilation (`annihilation_run`); a supplied response law is a core
definitional law (`response_translate`).

| pattern | example | what it shows |
|---|---|---|
| definite disjunction | `disjunction_certain_no_witness` | "Gas or Electric" is determined while neither disjunct is: no fixed witness |
| joint versus pairwise | `pairwise_same_joint_differs` | identical pairwise co-reference verdicts, opposite joint verdicts |
| supplied laws | `law_changes_response_not_participation`, `law_can_resolve`, `response_not_participation_definable` | a response law changes or settles a response question without touching participation |
| modality | `flattening_loses_modality` | within-situation possibility is not admissibility |
| annihilation | `annihilation_example` | an empty sibling component removes every configuration |
| correlation | `orth_not_independence`, `linked_loses` | recombining marginals of correlated components creates spurious situations |
| scope | `presence_scope_wrong`, `splus_exact`, `splus_not_bearer` | report presence is the wrong scope; possible support is exact for listed descriptions, not for bearers |
| hardness | `orgRef_colouring` | reference literals and organization membership together encode graph colouring |
| π versus answers | `pi_not_answer_partition`, `constituency_ignores_pi` | π is not the answer partition of a placement question |
| extension contracts | `orgContract`, `behContract` | two inhabitants of `Cascade.Listed.Contract` |
-/

namespace Cascade.Examples.Listed
open Cascade Cascade.FinHigraph Cascade.Listed Cascade.Examples.Organization

/-! ## Definite disjunction without a fixed witness -/

/-- A world: which domain element the description's bearer is (world-local; only its Harel
position is queried, never its index across worlds). -/
def underBlob (b : Fin 11) (e : Fin 8) : Bool := decide (e ∈ Hx.atomsBelow μx b)

/-- In one world the bearer is under Gas (3), in the other under Electric (4). -/
def Fd : List (Fin 8) := [0, 1]

theorem disjunction_certain_no_witness :
    eval Fd (fun e => underBlob 3 e || underBlob 4 e) = .determined true ∧
    (∃ l, eval Fd (underBlob 3) = .underdetermined l) ∧
    (∃ l, eval Fd (underBlob 4) = .underdetermined l) :=
  ⟨by decide, ⟨[true, false], by decide⟩, ⟨[false, true], by decide⟩⟩

/-! ## Pairwise co-reference does not determine joint answers -/

/-- A world: the co-reference pattern of three descriptions, given as class labels. -/
abbrev Pat := Fin 3 → Fin 3

def same (p : Pat) (i j : Fin 3) : Bool := decide (p i = p j)

/-- F1: exactly one pair co-refers (three ways). F2: all co-refer, or none do. -/
def F1 : List Pat := [![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
def F2 : List Pat := [![0, 0, 0], ![0, 1, 2]]

/-- "Exactly two of the three co-refer." -/
def exactlyTwo (p : Pat) : Bool :=
  (same p 0 1 && !same p 1 2) || (same p 1 2 && !same p 0 1) || (same p 0 2 && !same p 0 1)

theorem pairwise_same_joint_differs :
    (∀ i j : Fin 3, i ≠ j → (∃ l, eval F1 (fun p => same p i j) = .underdetermined l) ∧
                             (∃ l, eval F2 (fun p => same p i j) = .underdetermined l)) ∧
    eval F1 exactlyTwo = .determined true ∧ eval F2 exactlyTwo = .determined false := by
  refine ⟨?_, by decide, by decide⟩
  intro i j hij
  rw [eval_underdetermined_iff, eval_underdetermined_iff]
  revert i j; decide

/-! ## A supplied law changes a response answer without changing participation -/


/-- A world fixes whether the candidate participates and which (abstract) kind it has. -/
structure LW where
  participates : Bool
  kind : Kind
  deriving DecidableEq, Repr

/-- A supplied response law: does the (uninterpreted) response occur for this kind? -/
abbrev Law := Kind → Bool

def response (L : Law) (w : LW) : Bool := w.participates && L w.kind

def L1 : Law := fun k => k == .kindA
def L2 : Law := fun _ => false
def Fk : List LW := [⟨true, .kindA⟩]

theorem law_changes_response_not_participation :
    eval Fk LW.participates = .determined true ∧
    eval Fk (response L1) = .determined true ∧
    eval Fk (response L2) = .determined false := by decide

/-- With the kind unsettled, the law decides whether the response is determined: a law can
*resolve* an inquiry without touching which candidates qualify. -/
def Fk2 : List LW := [⟨true, .kindA⟩, ⟨true, .kindB⟩]
def L3 : Law := fun _ => true

theorem law_can_resolve :
    eval Fk2 LW.participates = .determined true ∧
    (∃ l, eval Fk2 (response L1) = .underdetermined l) ∧
    eval Fk2 (response L3) = .determined true :=
  ⟨by decide, ⟨[true, false], by decide⟩, by decide⟩

/-- The response is not a function of participation alone (general fact for this vocabulary):
two worlds agree on participation and disagree on the response under `L1`. -/
theorem response_not_participation_definable :
    ¬ ∃ f : Bool → Bool, ∀ w : LW, response L1 w = f w.participates := by
  rintro ⟨f, hf⟩
  have h1 := hf ⟨true, .kindA⟩
  have h2 := hf ⟨true, .kindB⟩
  have e1 : response L1 ⟨true, .kindA⟩ = true := by decide
  have e2 : response L1 ⟨true, .kindB⟩ = false := by decide
  rw [e1] at h1; rw [e2] at h2
  simp only at h1 h2
  rw [← h1] at h2; exact Bool.noConfusion h2

/-! ## Epistemic possibility versus within-world scenario possibility -/

/-- A behaviour world carries its own space of possible scenarios (here: whether the response
happens in each scenario). -/
abbrev BW := List Bool

/-- "Can the response occur?" — within-world possibility. -/
def canOccur (w : BW) : Bool := w.any id

/-- A: one world in which both scenarios are possible.  B: two worlds, each with one scenario. -/
def FA : List BW := [[true, false]]
def FB : List BW := [[true], [false]]

/-- Flattening world × scenario pairs into one admissible family. -/
def flatten (F : List BW) : List Bool := F.flatMap id

/-- **Scenario-space separation.**  The flattened families coincide, yet "can it occur?" is
determined in A and underdetermined in B: folding within-world possibility into the admissible
family cannot tell them apart. -/
theorem flattening_loses_modality :
    flatten FA = flatten FB ∧
    eval FA canOccur = .determined true ∧
    (∃ l, eval FB canOccur = .underdetermined l) :=
  ⟨rfl, by decide, ⟨[true, false], by decide⟩⟩

/-! ## Annihilation and correlated components -/

/-- Vent component emptied (Atm, Power denote nothing). -/
def μv : Fin 11 → List (Fin 8) := fun x =>
  match x.val with
  | 3 => [0] | 4 => [1] | 7 => [4] | 8 => [5] | 10 => [6, 7] | _ => []

/-- **Annihilation.**  Gas (0) is still a constituent below the Heater, but the Heater has no
configuration at all, so "0 occurs in some Heater configuration" fails: an empty sibling component
changed a membership answer. -/
theorem annihilation_example :
    ConstituentOf Hx μv 1 0 ∧ ordMeaning Hx μv 1 = [] ∧ (∀ v, ¬ OrdMeans Hx μv 1 v) := by
  refine ⟨⟨3, Relation.ReflTransGen.single (show (3 : Fin 11) ∈ Hx.sub 1 by decide), by decide,
    by decide⟩, by decide, ?_⟩
  intro v
  rw [← mem_ordMeaning Hx μv (by decide)]
  have : ordMeaning Hx μv 1 = [] := by decide
  rw [this]; simp

/-- **Orthogonal product is not independence across situations.**  "The heater" denotes a
configuration; the admissible family correlates Fuel and Vent.  "Gas ∧ Power" is certainly false
over the family; recombining the components' marginals makes it underdetermined. -/
def hasAtom (e : Fin 8) : Value (Fin 8) → Bool
  | .tup es => es.contains (.atom e)
  | .atom d => d == e

def Fheater : List (Value (Fin 8)) := [.tup [.atom 0, .atom 2], .tup [.atom 1, .atom 3]]
def recombined : List (Value (Fin 8)) :=
  [.tup [.atom 0, .atom 2], .tup [.atom 0, .atom 3], .tup [.atom 1, .atom 2], .tup [.atom 1, .atom 3]]

theorem orth_not_independence :
    (∀ v ∈ Fheater, OrdMeans Hx μx 1 v) ∧
    eval Fheater (fun v => hasAtom 0 v && hasAtom 3 v) = .determined false ∧
    (∃ l, eval recombined (fun v => hasAtom 0 v && hasAtom 3 v) = .underdetermined l) := by
  refine ⟨?_, by decide, by rw [eval_underdetermined_iff]; decide⟩
  intro v hv
  rw [← mem_ordMeaning Hx μx (by decide)]
  revert v; decide

/-! ## Scope of a qualification -/

/-- A situation: per description (a, b, c) whether it is in the organization P and whether it
leaks, plus whether an *unlisted* member of P leaks. -/
structure SW where
  inP : Fin 3 → Bool
  leak : Fin 3 → Bool
  unlisted : Bool

/-- The only qualifying record is "b is in P". -/
def reported : List (Fin 3) := [1]

def presenceScoped (w : SW) : Bool := reported.any (fun d => w.inP d && w.leak d)
def listedTruth (w : SW) : Bool := (List.finRange 3).any (fun d => w.inP d && w.leak d)
def bearerTruth (w : SW) : Bool := listedTruth w || w.unlisted

def w2 : SW := ⟨![false, true, false], ![false, false, false], false⟩
def w9 : SW := ⟨![true, true, false], ![true, false, false], false⟩
def w7 : SW := ⟨![false, true, false], ![false, false, false], true⟩
def Fs : List SW := [w2, w9, w7]

/-- **Report presence is the wrong scope.**  Using "a qualifying report exists" as the question's
scope yields a determined `false` on a nonempty, unfiltered family, while both the
listed-description and the bearer readings are underdetermined. -/
theorem presence_scope_wrong :
    eval Fs presenceScoped = .determined false ∧
    (∃ l, eval Fs listedTruth = .underdetermined l) ∧
    (∃ l, eval Fs bearerTruth = .underdetermined l) := by
  refine ⟨by decide, by rw [eval_underdetermined_iff]; decide, by rw [eval_underdetermined_iff]; decide⟩

/-- Possible support of the qualification over the family. -/
def splus (F : List SW) : List (Fin 3) := (List.finRange 3).filter (fun d => F.any (fun w => w.inP d))

/-- **Exactness of possible-support scoping** (for description-quantified existentials).
Scoping to the descriptions that *could* qualify somewhere in the family preserves the answer in
every world of the family. -/
theorem splus_exact (F : List SW) (w : SW) (hw : w ∈ F) :
    (splus F).any (fun d => w.inP d && w.leak d) = listedTruth w := by
  unfold splus listedTruth
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨d, hd, h⟩; exact ⟨d, List.mem_finRange d, h⟩
  · rintro ⟨d, -, h⟩
    refine ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, ?_⟩, h⟩
    rw [Bool.and_eq_true] at h
    exact List.any_eq_true.mpr ⟨w, hw, h.1⟩

/-- Residual failure: the bearer-scoped question is not reducible to any set of listed
descriptions without a closure law (here: S⁺-scoped answer `false`, bearer answer open). -/
theorem splus_not_bearer :
    eval [w2, w7] (fun w => (splus [w2, w7]).any (fun d => w.inP d && w.leak d)) =
      .determined false ∧
    (∃ l, eval [w2, w7] bearerTruth = .underdetermined l) :=
  ⟨by decide, by rw [eval_underdetermined_iff]; decide⟩

/-- **Linked marginals lose correlation.**  Joint situations: (co-reference?, atom of a, atom of
b).  Recombining the reference and organization marginals under the law "co-reference ⇒ same
atom" admits a situation the joint family excludes. -/
def J : List (Bool × Fin 2 × Fin 2) := [(true, 0, 0), (false, 0, 1)]
def linked : List (Bool × Fin 2 × Fin 2) :=
  ((J.map (·.1)).dedup.flatMap fun c => (J.map (·.2)).dedup.map fun p => (c, p)).filter
    (fun t => !t.1 || t.2.1 == t.2.2)

theorem linked_loses :
    eval J (fun t => !(t.2.1 == t.2.2) || t.1) = .determined true ∧
    (∃ l, eval linked (fun t => !(t.2.1 == t.2.2) || t.1) = .underdetermined l) := by
  refine ⟨by decide, by rw [eval_underdetermined_iff]; decide⟩

/-! ## Reference and organization encode colouring -/

/-- Bearer-grounded attribution "the bearer of `d_v` lies in μ(P)" with P an unpartitioned blob over three
fixed atoms {r, g, b}, plus conjunctive reference literals `den d_v` and `diff d_u d_v` for the
edges of a graph.  An admissible reference map is then a map `Fin n → Fin 3` respecting the
edges.  Families are enumerated over the carrier `Fin k` of P's atoms. -/
def admissible (n k : ℕ) (edges : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.replicate n (List.range k)).sections.filter
    (fun c => edges.all (fun e => c.getD e.1 0 != c.getD e.2 0))

/-- Admissibility is exactly proper `k`-colouring of the description graph (general). -/
theorem mem_admissible_iff (n k : ℕ) (edges : List (ℕ × ℕ)) (c : List ℕ) :
    c ∈ admissible n k edges ↔
      List.Forall₂ (fun x l => x ∈ l) c (List.replicate n (List.range k)) ∧
        ∀ e ∈ edges, c.getD e.1 0 ≠ c.getD e.2 0 := by
  simp [admissible, List.mem_filter, List.mem_sections]

def K4 : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def K3 : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2)]

/-- **Reference and organization together encode colouring.**  Each layer is cheap alone —
conjunctive reference literals; membership in a fixed unpartitioned blob over three atoms — but
jointly they encode 3-colouring: over three atoms the `K₄` family is empty, over four it is not,
and `K₃` is colourable with three.  (Hardness in general follows from the NP-completeness of
3-colourability; that argument is not formalized here.) -/
theorem orgRef_colouring :
    admissible 4 3 K4 = [] ∧ (admissible 4 4 K4).isEmpty = false ∧
      (admissible 3 3 K3).isEmpty = false := by decide

/-! ## π is not an answer partition -/


/-- The first immediate subblob of `x` satisfying a world's placement test (e.g. "the bearer of
`d` is a constituent below it"). -/
def placement {n : ℕ} (H : FinHigraph n) (x : Fin n) (memb : Fin n → Bool) : Option (Fin n) :=
  (H.sub x).find? memb

/-- "Which orthogonal component of `x` holds the placed bearer?" (component label). -/
def compQ {n : ℕ} (H : FinHigraph n) (x : Fin n) (memb : Fin n → Bool) : Option ℕ :=
  (placement H x memb).map (H.comp x)

/-- **Pullback.**  Over any family with placement tests `M w`, the answer partition of `compQ` is
the pullback, along the placement map, of the kernel of π(x)'s labelling (lifted to `Option` for
"not placed"). -/
theorem compQ_ker_comap {n : ℕ} {W : Type} (H : FinHigraph n) (x : Fin n) (M : W → Fin n → Bool) :
    Setoid.ker (fun w => compQ H x (M w)) =
      Setoid.comap (fun w => placement H x (M w)) (Setoid.ker (Option.map (H.comp x))) := by
  ext a b; rfl

/-- **Transport law.** If `H'` has the same σ as `H` and its π(x) is a coarsening of `H`'s
(labels factor through `g` on σ(x)), the answer partition can only get coarser. -/
theorem compQ_transport {n : ℕ} (H H' : FinHigraph n) (x : Fin n) (g : ℕ → ℕ)
    (hsub : H'.sub = H.sub) (hcomp : ∀ y ∈ H.sub x, H'.comp x y = g (H.comp x y))
    (memb : Fin n → Bool) : compQ H' x memb = (compQ H x memb).map g := by
  unfold compQ placement
  rw [hsub]
  cases h : (H.sub x).find? memb with
  | none => rfl
  | some y =>
    have hy : y ∈ H.sub x := List.mem_of_find?_eq_some h
    simp [hcomp y hy]

theorem compQ_transport_ker {n : ℕ} {W : Type} (H H' : FinHigraph n) (x : Fin n) (g : ℕ → ℕ)
    (hsub : H'.sub = H.sub) (hcomp : ∀ y ∈ H.sub x, H'.comp x y = g (H.comp x y))
    (M : W → Fin n → Bool) :
    Setoid.ker (fun w => compQ H x (M w)) ≤ Setoid.ker (fun w => compQ H' x (M w)) := by
  intro a b h
  change compQ H x (M a) = compQ H x (M b) at h
  change compQ H' x (M a) = compQ H' x (M b)
  rw [compQ_transport H H' x g hsub hcomp, compQ_transport H H' x g hsub hcomp, h]

/-! ## Separating models: π is not the answer partition -/

/-- Placement of "bearer element `e` is a constituent below subblob `y`" in model `μ`. -/
def placedBy (μ : Fin 11 → List (Fin 8)) (e : Fin 8) : Fin 11 → Bool :=
  fun y => decide (e ∈ Hx.atomsBelow μ y)

/-- Two situations over the **same** `H` (same π everywhere): the description's bearer is Gas (0)
in one and Atm (2) in the other.  The answer partition of "which Heater component?" separates
them while π(Heater) is unchanged; under the collapsed π both get the same answer. -/
theorem pi_not_answer_partition :
    compQ Hx 1 (placedBy μx 0) ≠ compQ Hx 1 (placedBy μx 2) ∧
    compQ Hx.collapse 1 (placedBy μx 0) = compQ Hx.collapse 1 (placedBy μx 2) := by decide

/-- A question insensitive to π has the same answers under `H` and its collapse: preserving
answers does not require preserving π (and the π-sensitive question above shows preserving
the drawn hierarchy and constituency does not preserve π-sensitive answers). -/
theorem constituency_ignores_pi (e : Fin 8) :
    decide (e ∈ Hx.atomsBelow μx 1) = decide (e ∈ Hx.collapse.atomsBelow μx 1) := by
  revert e; decide

/-! ## Two inhabitants of `Contract` -/


/-- Organizational qualification.  Base situations: which domain element the description denotes
(or none).  New vocabulary: `inHeater : Bool`, *defined* as "the bearer is a constituent below
blob 1" in `Hx, μx`. -/
def orgDef (w : Option (Fin 8)) : Bool :=
  match w with
  | some e => decide (e ∈ Hx.atomsBelow μx 1)
  | none => false

def orgContract : Contract (Option (Fin 8)) Bool where
  X := Bool
  interp w := [orgDef w]
  law _ := true
  query p := p.2
  evaluator F := .verdict (eval F orgDef)
  sound F := by
    show eval F orgDef = eval _ _
    unfold expand
    simp only [List.filter_true]
    rw [show (F.flatMap fun w => [orgDef w].map (w, ·)) = F.map (fun w => (w, orgDef w)) by
      induction F with
      | nil => rfl
      | cons w F ih => simp only [List.flatMap_cons, List.map_cons, List.map_nil,
          List.singleton_append] at ih ⊢; rw [ih]]
    rw [eval_map]; rfl
  cost F := F.length
  conservative := true
  conservative_ok _ w := by simp

/-- The organizational question asked of a family where the bearer is Gas or a Sink element. -/
theorem org_query :
    orgContract.evaluator [some 0, some 4] = .verdict (.underdetermined [true, false]) ∧
    orgContract.evaluator [some 0, some 1] = .verdict (.determined true) := by decide

/-- Response under a supplied law.  Base situations: participation of the candidate.  New
vocabulary: its kind (free).  No admissibility law; the *response* question uses the supplied
law `L1`. -/
def behContract : Contract Bool Bool where
  X := Kind
  interp _ := [.kindA, .kindB]
  law _ := true
  query p := p.1 && L1 p.2
  evaluator := enumEvaluator (fun _ => [.kindA, .kindB]) (fun _ => true) (fun p => p.1 && L1 p.2)
  sound := enumEvaluator_sound _ _ _
  cost F := 2 * F.length
  conservative := true
  conservative_ok _ w := by simp

/-- Same participation family, same query machinery; the response stays open because the kind
is free — only a further law or observation about the kind can settle it. -/
theorem beh_query :
    eval [true] id = .determined true ∧
    behContract.evaluator [true] = .verdict (.underdetermined [true, false]) := by decide

end Cascade.Examples.Listed
