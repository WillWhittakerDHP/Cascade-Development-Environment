import Cascade.Correspondence.Harel
import Cascade.Sufficiency
import Mathlib.Data.Fintype.Prod

/-!
# Harel configurations as conditions of one bearer

**Source fragment.**  Harel 1987 (*Statecharts*, Sci. Comput. Program. 8; SRC-0038), §3, Figs. 19–20, pp. 242–243, as
stated in the text: `Y` is the orthogonal product of `A` (states `B`, `C`) and `D` (states `E`, `F`, `G`); entering `Y`
by default is entering `(B, F)`; `α` at `(B, F)` gives `(C, G)` (both components move); `μ` at `(B, F)` gives `(B, E)`
(only `D` moves); the `β`-transition from `C` to `B` carries the condition "in G".  Fig. 20 is the six-state AND-free
equivalent, with the condition explicit.  Only the transitions named in the text are used.

**Carriers.**  The nodes are the blobs `Fin 8` of the presentation `Y19`: `0 Y, 1 A, 2 D, 3 B, 4 C, 5 E, 6 F, 7 G`.
A configuration of the one bearer is a pair of modes, `Cfg = AMode × DMode`.  `Cfg` is in bijection with

* the Harel–Naamad legal configurations, sets of nodes given as 8-bit masks (`legal_iff`);
* the label-ordered meaning of the root under the *tag model* `tag x = [x]` (`means_root_iff`);
* Harel's 1988 set-of-entries meaning of the root under the same model (`setMeans_root_iff`).

The last two depend on the model (`Counterexamples.gap_loses_configs`, `Counterexamples.dup_more_values`).

**The operation.**  `β` with guard `in(G)` is read as in Harel–Naamad: enabledness is evaluated on the configuration at
the start of the step, and a disabled `β` leaves the configuration unchanged.  `stepβ` presumes that the event `β`
occurs; `Configurations/Events.lean` does not.  The step `Trans.fire` on legal configurations is conjugate to `stepβ`,
labelled outcome included (`fire_commutes`).  The static higraph does not determine the operation: the same edge
carries `β` and an unguarded variant with different outcomes (`same_higraph_different_operation`).

**Sufficiency.**  The `A`-mode `viewA` answers "in `B`?" (`viewA_sufficient_now`) but not "in `B` after `β`?"
(`viewA_not_sufficient_after`), and no update of the `A`-image computes the fired cases (`no_update_from_viewA`).
`viewAG`, which adds the guard's condition `in(G)`, is sufficient (`viewAG_sufficient_after`), recognizes the firing
(`viewAG_recognizes_fired`), and is neither injective (`viewAG_not_injective`) nor a function of the answer
(`viewAG_not_answer`).  Every sufficient view separates `(C, G)` from `(C, E)` and `(C, F)`
(`sufficient_view_separates`).  On the family with `D`-mode `G`, `viewA` is sufficient (`viewA_sufficient_given_G`).

**Present and result.**  On the family `ΓA` of configurations with `A`-mode `C`, "in `C`?" is determined and "in `B`
after `β`?" is not (`present_determined_result_open`).  Two families with the same `A`-image can have different result
fields (`same_present_different_results`), and evidence on the guard settles the result (`guard_evidence_settles`).
The field of results on a family is the field of the present question "in `B`?" on its image under the step
(`results_field_is_image`).  For situations `W` with a configuration `cond : W → Cfg`, the field of "in `B` after
`β`?" on a family is computed from the image of the family under `viewAG ∘ cond` (`bearer_results_field`), and
`viewA ∘ cond` is not sufficient on a family that realizes both `(C, G)` and `(C, E)` (`bearer_viewA_insufficient`).
-/

namespace Cascade.Correspondence.Harel.Configurations

open Cascade Cascade.FinHigraph Cascade.Answer Cascade.Family Cascade.Sufficiency

/-! ## 1. The fragment as a finite higraph presentation -/

/-- Fig. 19's state hierarchy.  `Y` has two orthogonal components `A` (label 0) and `D`
(label 1); `A` and `D` are unpartitioned.  Edges are the text-stated transitions as blob pairs:
`B→C`, `F→G` (both `α`), `F→E` (`μ`), `C→B` (`β`).  A higraph edge carries no event, guard or
synchronization. -/
def Y19 : FinHigraph 8 where
  sub x := match x.val with
    | 0 => [1, 2]
    | 1 => [3, 4]
    | 2 => [5, 6, 7]
    | _ => []
  comp x y := if x.val = 0 ∧ y.val = 2 then 1 else 0
  edge := [(3, 4), (6, 7), (6, 5), (4, 3)]

theorem Y19_acyclic : Y19.acyclicCheck = true := by decide
theorem Y19_disjointStar : Y19.disjointStar = true := by decide
theorem Y19_disjointSource : Y19.disjointSource = true :=
  Y19.disjointSource_of_disjointStar Y19_disjointStar
theorem Y19_root_partitioned : Y19.partitioned 0 = true := by decide
theorem Y19_root_labels : Y19.labels 0 = [0, 1] := by decide
theorem Y19_A_unpartitioned : Y19.partitioned 1 = false := by decide
theorem Y19_D_unpartitioned : Y19.partitioned 2 = false := by decide

/-! ## 2. Configuration values -/

/-- The modes of `A` and of `D`. -/
inductive AMode | B | C
  deriving DecidableEq, Repr
inductive DMode | E | F | G
  deriving DecidableEq, Repr

instance : Fintype AMode := ⟨{.B, .C}, by intro x; cases x <;> simp⟩
instance : Fintype DMode := ⟨{.E, .F, .G}, by intro x; cases x <;> simp⟩

def AMode.blob : AMode → Fin 8 | .B => 3 | .C => 4
def DMode.blob : DMode → Fin 8 | .E => 5 | .F => 6 | .G => 7

/-- The bearer's condition as a pair of modes: the carrier of Fig. 20's six states. -/
abbrev Cfg := AMode × DMode

/-! ### 2a. Harel–Naamad legal configurations (sets of nodes, as 8-bit masks) -/

/-- A set of nodes as an 8-bit mask. -/
abbrev CSet := Fin 256

def cmem (x : Fin 8) (S : CSet) : Bool := S.val.testBit x.val

/-- Harel–Naamad's rules for a legal configuration, on this presentation, as a Boolean check:
(1) the root is in it; (2) an unpartitioned compound node in it has exactly one subnode in it;
(3) a partitioned node in it has all its subnodes in it; (4) nothing else is in it (every member
is the root or a subnode of a member). -/
def legal (S : CSet) : Bool :=
  cmem 0 S &&
  (List.finRange 8).all (fun x => !(cmem x S) || (Y19.sub x).isEmpty || Y19.partitioned x ||
    ((Y19.sub x).filter (fun y => cmem y S)).length == 1) &&
  (List.finRange 8).all (fun x => !(cmem x S) || !(Y19.partitioned x) ||
    (Y19.sub x).all (fun y => cmem y S)) &&
  (List.finRange 8).all (fun y => !(cmem y S) || y == 0 ||
    (List.finRange 8).any (fun x => cmem x S && (Y19.sub x).contains y))

def Legal (S : CSet) : Prop := legal S = true

instance (S : CSet) : Decidable (Legal S) := inferInstanceAs (Decidable (legal S = true))

/-- The legal configuration of a pair of modes: `{Y, A, D, a, d}`. -/
def ι (c : Cfg) : CSet :=
  ⟨1 + 2 + 4 + 2 ^ c.1.blob.val + 2 ^ c.2.blob.val, by
    rcases c with ⟨a, d⟩; cases a <;> cases d <;> decide⟩

set_option maxRecDepth 20000 in
theorem legal_iff (S : CSet) : Legal S ↔ ∃ c : Cfg, ι c = S := by
  revert S; decide +kernel

theorem ι_injective : Function.Injective ι := by
  intro a b h; revert a b; decide +kernel

/-- Harel's `in(x)` at a configuration. -/
def inState (x : Fin 8) (c : Cfg) : Bool := cmem x (ι c)

theorem basic_of_ι (c : Cfg) (x : Fin 8) :
    (cmem x (ι c) = true ∧ Y19.sub x = []) ↔ (x = c.1.blob ∨ x = c.2.blob) := by
  revert c x; decide

/-! ### 2b. The label-ordered meaning under the tag model -/

/-- The tag model: each atomic blob means itself. -/
def tag : Fin 8 → List (Fin 8) := fun x => [x]

theorem tag_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ tag x, d ∉ tag y := by
  intro x y _ _ hxy d hd hd'
  simp only [tag, List.mem_singleton] at hd hd'
  exact hxy (hd.symm.trans hd')

/-- A configuration as a meaning value under the tag model: the label-ordered pair of the two tags. -/
def enc (c : Cfg) : Value (Fin 8) := .tup [.atom c.1.blob, .atom c.2.blob]

theorem enc_injective : Function.Injective enc := by
  intro a b h; revert a b; decide

theorem ordMeaning_root :
    ordMeaning Y19 tag 0 = [enc (.B, .E), enc (.C, .E), enc (.B, .F),
      enc (.C, .F), enc (.B, .G), enc (.C, .G)] := by decide

theorem means_root_iff (v : Value (Fin 8)) : OrdMeans Y19 tag 0 v ↔ ∃ c : Cfg, enc c = v := by
  rw [← mem_ordMeaning Y19 tag Y19_acyclic 0 v, ordMeaning_root]
  constructor
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨a, d⟩, rfl⟩
    cases a <;> cases d <;> simp

/-! ### 2c. Harel's 1988 meaning under the tag model -/

open Cascade.Correspondence.Harel in
theorem setMeans_root_iff (w : PriorArt.Harel.SVal (Fin 8)) :
    PriorArt.Harel.SetMeans (toSource Y19) (toModel Y19 tag tag_disj) 0 w ↔
      ∃ c : Cfg, w = .tuple {c.1.blob, c.2.blob} := by
  rw [setMeans_iff_exists_ordMeans Y19 tag tag_disj]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := (means_root_iff v).mp hv
    refine ⟨c, ?_⟩
    simp only [enc, toSVal, entries, entriesList, Set.union_empty]
    rfl
  · rintro ⟨c, rfl⟩
    refine ⟨enc c, (means_root_iff _).mpr ⟨c, rfl⟩, ?_⟩
    simp only [enc, toSVal, entries, entriesList, Set.union_empty]
    rfl

theorem entries_injective (a b : Cfg)
    (h : ({a.1.blob, a.2.blob} : Set (Fin 8)) = {b.1.blob, b.2.blob}) : a = b := by
  have key : ∀ x : Fin 8, (x = a.1.blob ∨ x = a.2.blob) ↔ (x = b.1.blob ∨ x = b.2.blob) := by
    intro x
    have := congrArg (x ∈ ·) h
    simpa using this
  have fin : ∀ a b : Cfg, (∀ x : Fin 8, (x = a.1.blob ∨ x = a.2.blob) ↔
      (x = b.1.blob ∨ x = b.2.blob)) → a = b := by decide
  exact fin a b key

/-! ## 3. The labelled operation -/

/-- A simple transition between basic states: source, target, and an optional `in(g)` condition. -/
structure Trans where
  src : Fin 8
  tgt : Fin 8
  guard : Option (Fin 8)

/-- Enabledness, evaluated on the configuration at the start of the step. -/
def Trans.enabled (t : Trans) (S : CSet) : Bool :=
  cmem t.src S && (match t.guard with | none => true | some g => cmem g S)

/-- Leave `a`, enter `b` (bit operations on the mask). -/
def move (S : CSet) (a b : Fin 8) : CSet :=
  ⟨((S.val ^^^ 2 ^ a.val) ||| 2 ^ b.val) % 256, Nat.mod_lt _ (by decide)⟩

/-- The source step, with its labelled outcome (`true`: the transition fired).  A disabled
transition leaves the configuration unchanged. -/
def Trans.fire (t : Trans) (S : CSet) : CSet × Bool :=
  if t.enabled S then (move S t.src t.tgt, true) else (S, false)

/-- `β : C → B` with condition `in(G)`. -/
def β : Trans := ⟨4, 3, some 7⟩
/-- An unguarded variant on the same higraph edge `C → B`. -/
def βfree : Trans := ⟨4, 3, none⟩

/-- The step on pairs of modes, with its labelled outcome. -/
def stepβ : Cfg → Cfg × Bool
  | (.C, .G) => ((.B, .G), true)
  | c => (c, false)

theorem fire_commutes (c : Cfg) : β.fire (ι c) = (ι (stepβ c).1, (stepβ c).2) := by
  revert c; decide

theorem fire_legal (S : CSet) (h : Legal S) : Legal (β.fire S).1 := by
  obtain ⟨c, rfl⟩ := (legal_iff S).mp h
  rw [fire_commutes]
  exact (legal_iff _).mpr ⟨_, rfl⟩

theorem guard_reads_D :
    ((AMode.C, DMode.G) : Cfg).1 = ((AMode.C, DMode.E) : Cfg).1 ∧
      (β.fire (ι (.C, .G))).2 ≠ (β.fire (ι (.C, .E))).2 := by decide

theorem same_higraph_different_operation :
    ((β.src, β.tgt) ∈ Y19.edge ∧ (βfree.src, βfree.tgt) ∈ Y19.edge) ∧
      (β.fire (ι (.C, .E))).1 ≠ (βfree.fire (ι (.C, .E))).1 := by decide

/-! ## 4. Which views of the configuration are sufficient -/

/-- The `A`-mode of a configuration. -/
def viewA (c : Cfg) : AMode := c.1

/-- "Is the bearer in `B`?" -/
def inB (c : Cfg) : Bool := c.1 == .B
/-- "Is the bearer in `C`?" -/
def inC (c : Cfg) : Bool := c.1 == .C

/-- "Would the bearer be in `B` after `β`?" -/
def afterB (c : Cfg) : Bool := inB (stepβ c).1

/-- "Did `β` fire?" -/
def fired (c : Cfg) : Prop := (stepβ c).2 = true

instance : DecidablePred fired := fun c => by unfold fired; infer_instance

theorem viewA_sufficient_now : SuffOn Set.univ inB viewA (fun a => a == .B) := by
  intro c _; rfl

theorem viewA_not_sufficient_after : ¬ ∃ q' : AMode → Bool, SuffOn Set.univ afterB viewA q' := by
  rintro ⟨q', h⟩
  have h1 := h (.C, .G) trivial
  have h2 := h (.C, .E) trivial
  simp only [viewA] at h1 h2
  rw [← h1] at h2
  exact absurd h2 (by decide)

theorem no_update_from_viewA :
    ¬ ∃ Φ : Set AMode → Set AMode, ∀ Γ ⊆ (Set.univ : Set Cfg),
      Φ (viewA '' Γ) = viewA '' restrict Γ fired := by
  rw [image_update_iff]
  intro h
  have := (h (.C, .G) trivial (.C, .E) trivial rfl).mp (by decide)
  exact absurd this (by decide)

/-- `A`'s mode and the guard's own condition `in(G)`. -/
def viewAG (c : Cfg) : AMode × Bool := (c.1, inState 7 c)

def afterB' : AMode × Bool → Bool
  | (.C, true) => true
  | (a, _) => a == .B

theorem viewAG_sufficient_after : SuffOn Set.univ afterB viewAG afterB' := by
  intro c _; revert c; decide

theorem viewAG_recognizes_fired : Recognizes Set.univ viewAG fired := by
  intro m _ m' _ h; revert m m'; decide

theorem viewAG_not_injective : viewAG (.B, .E) = viewAG (.B, .F) ∧
    ((AMode.B, DMode.E) : Cfg) ≠ (.B, .F) := by decide

theorem viewAG_not_answer : afterB (.B, .E) = afterB (.B, .G) ∧
    viewAG (.B, .E) ≠ viewAG (.B, .G) := by decide

theorem sufficient_view_separates {V : Type} (α : Cfg → V) (q' : V → Bool)
    (h : SuffOn Set.univ afterB α q') :
    α (.C, .G) ≠ α (.C, .E) ∧ α (.C, .G) ≠ α (.C, .F) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h1 := h (.C, .G) trivial; have h2 := h (.C, .E) trivial
    rw [e, ← h2] at h1; exact absurd h1 (by decide)
  · have h1 := h (.C, .G) trivial; have h2 := h (.C, .F) trivial
    rw [e, ← h2] at h1; exact absurd h1 (by decide)

theorem viewA_sufficient_given_G :
    SuffOn {c : Cfg | c.2 = .G} afterB viewA (fun a => a == .B || a == .C) := by
  rintro ⟨a, d⟩ (h : d = .G); subst h; cases a <;> rfl

/-! ## 5. Present state and possible results -/

/-- Evidence about `A` only: the bearer shows `C`. -/
def obsC (c : Cfg) : Prop := c.1 = .C
/-- Evidence about the guard context: the bearer is in `G`. -/
def obsG (c : Cfg) : Prop := c.2 = .G

instance : DecidablePred obsC := fun c => by unfold obsC; infer_instance
instance : DecidablePred obsG := fun c => by unfold obsG; infer_instance

/-- The family admitted by the `A`-evidence (`restrict`). -/
def ΓA : Set Cfg := restrict Set.univ obsC

theorem present_determined_result_open :
    Answer.Field ΓA inC = {true} ∧ Answer.Field ΓA afterB = {true, false} := by
  constructor
  · ext b; simp only [Answer.Field, Set.mem_image, ΓA, restrict, obsC, Set.mem_ofPred_eq,
      Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, d⟩, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨(.C, .E), rfl, rfl⟩
  · ext b; simp only [Answer.Field, Set.mem_image, ΓA, restrict, obsC, Set.mem_ofPred_eq,
      Set.mem_univ, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, d⟩, rfl, rfl⟩; cases d <;> simp [afterB, stepβ, inB]
    · rintro (rfl | rfl)
      · exact ⟨(.C, .G), rfl, rfl⟩
      · exact ⟨(.C, .E), rfl, rfl⟩

theorem results_field_is_image (Γ : Set Cfg) :
    Answer.Field Γ afterB = Answer.Field ((fun c => (stepβ c).1) '' Γ) inB := by
  rw [← Answer.Field.comp]; rfl

theorem same_present_different_results :
    viewA '' ΓA = viewA '' restrict ΓA obsG ∧
      Answer.Field ΓA inC = Answer.Field (restrict ΓA obsG) inC ∧
      Answer.Field ΓA afterB ≠ Answer.Field (restrict ΓA obsG) afterB := by
  have hG : restrict ΓA obsG = {(.C, .G)} := by
    ext ⟨a, d⟩
    simp only [restrict, ΓA, obsC, obsG, Set.mem_ofPred_eq, Set.mem_univ, true_and,
      Set.mem_singleton_iff, Prod.mk.injEq]
  have himg : viewA '' ΓA = {.C} := by
    ext a; simp only [Set.mem_image, ΓA, restrict, obsC, Set.mem_ofPred_eq, Set.mem_univ,
      true_and, Set.mem_singleton_iff, viewA]
    constructor
    · rintro ⟨⟨a', d⟩, h, rfl⟩; exact h
    · rintro rfl; exact ⟨(.C, .E), rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [himg, hG, Set.image_singleton]; rfl
  · rw [present_determined_result_open.1, hG]; simp [Answer.Field, inC]
  · rw [present_determined_result_open.2, hG]
    simp only [Answer.Field, Set.image_singleton]
    intro h
    have : false ∈ ({afterB (.C, .G)} : Set Bool) := h ▸ (by simp)
    exact absurd this (by decide)

theorem guard_evidence_settles :
    Answer.Field.Determined (restrict ΓA obsG) afterB true ∧
      Answer.Field.Determined (restrict ΓA (fun c => ¬ obsG c)) afterB false ∧
      Answer.Field.Determined (restrict ΓA (fun c => ¬ obsG c)) inC true := by
  refine ⟨⟨⟨(.C, .G), ⟨trivial, rfl⟩, rfl⟩, ?_⟩, ⟨⟨(.C, .E), ⟨⟨trivial, rfl⟩, by decide⟩⟩, ?_⟩,
    ⟨⟨(.C, .E), ⟨⟨trivial, rfl⟩, by decide⟩⟩, ?_⟩⟩
  · rintro ⟨a, d⟩ ⟨⟨-, ha⟩, hd⟩
    simp only [obsC, obsG] at ha hd; subst ha; subst hd; rfl
  · rintro ⟨a, d⟩ ⟨⟨-, ha⟩, hd⟩
    simp only [obsC, obsG] at ha hd; subst ha; cases d <;> simp_all [afterB, stepβ, inB]
  · rintro ⟨a, d⟩ ⟨⟨-, ha⟩, -⟩
    simp only [obsC] at ha; subst ha; rfl

theorem fired_bracketed :
    lowerS Set.univ viewA fired (viewA '' ΓA) = ∅ ∧
      upperS Set.univ viewA fired (viewA '' ΓA) = {.C} := by
  have himg : viewA '' ΓA = {.C} := by
    ext a; simp only [Set.mem_image, ΓA, restrict, obsC, Set.mem_ofPred_eq, Set.mem_univ,
      true_and, Set.mem_singleton_iff, viewA]
    constructor
    · rintro ⟨⟨a', d⟩, h, rfl⟩; exact h
    · rintro rfl; exact ⟨(.C, .E), rfl, rfl⟩
  rw [himg]
  constructor
  · ext a
    simp only [lowerS, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, true_implies,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl h
    exact absurd (h (.C, .E) rfl) (by decide)
  · ext a
    simp only [upperS, imgAdmit, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and]
    constructor
    · rintro ⟨h, -⟩; exact h
    · rintro rfl; exact ⟨rfl, (.C, .G), rfl, by decide⟩

/-! ## 6. Situations of one bearer -/

section Bearer
variable {W : Type} (cond : W → Cfg)

theorem bearer_results_field (Γ : Set W) :
    Answer.Field Γ (fun w => afterB (cond w)) = Answer.Field ((viewAG ∘ cond) '' Γ) afterB' :=
  field_view (fun w _ => viewAG_sufficient_after (cond w) trivial)

theorem bearer_viewA_insufficient (Γ : Set W) {w₁ w₂ : W} (h₁ : w₁ ∈ Γ) (h₂ : w₂ ∈ Γ)
    (e₁ : cond w₁ = (.C, .G)) (e₂ : cond w₂ = (.C, .E)) :
    ¬ ∃ q' : AMode → Bool, SuffOn Γ (fun w => afterB (cond w)) (viewA ∘ cond) q' := by
  rintro ⟨q', h⟩
  have a1 := h w₁ h₁; have a2 := h w₂ h₂
  simp only [Function.comp, e₁, e₂, viewA] at a1 a2
  rw [← a1] at a2; exact absurd a2 (by decide)

end Bearer

end Cascade.Correspondence.Harel.Configurations
