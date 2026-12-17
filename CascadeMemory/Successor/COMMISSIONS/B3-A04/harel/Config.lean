import Cascade.Correspondence.Harel
import Cascade.Sufficiency
import Mathlib.Data.Fintype.Prod

/-!
# Harel configurations as conditions of one bearer (B3-A04, Phase A, on locked N-r2)

Nothing here is adopted.  Books I–II are unchanged; this file only imports them.

**Source fragment.**  Harel 1987 (*Statecharts*, Sci. Comput. Program. 8), §3, Figs. 19–20,
pp. 242–243, as stated in the text: `Y` is the orthogonal product of `A` (states `B`, `C`) and `D`
(states `E`, `F`, `G`); entering `Y` by default is entering `(B, F)`; `α` at `(B, F)` gives `(C, G)`
(both components move); `μ` at `(B, F)` gives `(B, E)` (only `D` moves); the `β`-transition from
`C` to `B` carries the condition "in G".  Fig. 20 is the six-state AND-free equivalent, with the
condition explicit.  Only the transitions named in the text are used; the remaining arrows of the
figure were not available to this investigation (see README).

**Three carriers, kept apart.**

* *State-description nodes*: the blob symbols `Fin 8` of a `Cascade.FinHigraph` presentation
  (`Y19`).  `0 Y, 1 A, 2 D, 3 B, 4 C, 5 E, 6 F, 7 G`.
* *Configuration values*: (i) Harel–Naamad legal configurations, sets of nodes (`Legal`, on
  8-bit masks `CSet`); (ii) Cascade's label-ordered meaning of the root `Y` under the **tag
  model** `tag x = [x]`, in which each atomic blob means its own occurrence tag; (iii) Harel's own
  1988 set-of-entries meaning of the root under the same model.  **For this presentation under
  the tag model** all three are in bijection with `Cfg = AMode × DMode` (`legal_iff`,
  `means_root_iff`, `setMeans_root_iff`).  The tag model is the syntactic model: its root values
  are basic configurations written in node names.  Under other disjoint models a value's
  configuration is the atoms its entries come from, not the value itself (critic,
  `gap_loses_configs`, `dup_more_values`).
* *The bearer*: one identified bearer, fixed for this experiment.  A situation `w` of an inquiry
  attributes to it one configuration value (`cond : W → Cfg`).  Alternative modes `B`, `C` are
  values of the bearer's one condition, not further bearers.  The bearer is not in Harel's
  semantics: that the two component values are simultaneous conditions of **one** bearer is supplied
  by the identification of the situation (`cond`), not by the product meaning (critic,
  `occ_mixed_value`, `occ_diagonal`).

**The failed placement.**  Putting the bearer (or a situation of it) into `μ` of each atomic blob it
is "in" violates atomic disjointness, so it is not a Harel model at all (critic,
`sit_not_disjoint`).  In every disjoint model the two entries of a root value are distinct domain
elements (`root_entries_ne`); over a one-element domain, where the bearer can be in at most one
atom, the root means nothing (`one_element_root_empty`; Harel's own `meaningSet`:
`one_element_setMeans_empty`).  This rules out that placement only, not occurrence or aspect
readings.

**The operation.**  `β` with guard `in(G)`, read as in Harel–Naamad: enabledness is evaluated on
the configuration at the start of the step; a disabled `β` leaves the configuration unchanged.
These are named semantic choices; `stepβ` also presumes that event `β` occurs (see `Event.lean`).
The guard-at-step-start choice is idle for `β` alone and consequential once a `D`-transition
fires in the same step (critic, `start_vs_sequential`).  The source step `Trans.fire` acts on legal
configurations; `opV` is a value-level step **supplied here** (N-r2 has no labelled operation on
meaning values), a guarded update of the first tuple coordinate that reads the second.  Both are
conjugate to one step on `Cfg` with its labelled outcome (`fire_commutes`, `opV_commutes`).
`Generic.lean` defines the value-level step from transition data alone and proves the bridge for
every sibling transition and guard.
The static higraph (Harel 1988 appendix, N-r2's `PriorArt.Harel`) does not determine the
operation: the same presentation and edge carry `β` and an unguarded variant with different
outcomes (`same_higraph_different_operation`).

**Sufficiency in the use.**  The `A`-subsystem description answers "is the bearer in `B`?" now
(`viewA_sufficient_now`), but not "would it be in `B` after `β`?" (`viewA_not_sufficient_after`);
Book I's `image_update_iff` shows that no update of the retained `A`-image computes the fired
cases (`no_update_from_viewA`).  The repaired view keeps `A`'s mode and the guard's own
condition `in(G)` (`viewAG`): sufficient for the use (`viewAG_sufficient_after`), recognizing the
firing (`viewAG_recognizes_fired`), strictly coarser than the configuration and not the answer
bit (`viewAG_not_injective`, `viewAG_not_answer`); every sufficient view separates what it
separates on the relevant cases (`sufficient_view_separates`).

**Inquiry consequence.**  With evidence of `A` only, the present question about `A` is determined
while the question about `β`'s possible results is not (`present_determined_result_open`);
families agreeing on every question that factors through the `A`-view have different result
fields (`same_present_different_results`); guard evidence settles it (`guard_evidence_settles`).
Because this step is a function of the configuration, every result question here is the present
question `q ∘ step` (on `ΓA`, "in `B` after `β`?" is "in `G`?": critic,
`afterB_eq_inG_on_ΓA`).  What the experiment separates is the scope of the evidence from what the
guard reads.  A result question that no present-configuration question answers needs status
beyond the configuration, such as whether the event occurs (`Event.lean`).
-/

namespace Cascade.B3A04

open Cascade Cascade.FinHigraph Cascade.Answer Cascade.Family Cascade.Sufficiency

/-! ## 1. The fragment as a finite higraph presentation -/

/-- Fig. 19's state hierarchy.  `Y` has two orthogonal components `A` (label 0) and `D`
(label 1); `A` and `D` are unpartitioned.  Edges are the text-stated transitions as blob pairs:
`B→C`, `F→G` (both `α`), `F→E` (`μ`), `C→B` (`β`).  A higraph edge carries no event, guard or
synchronization; those are supplied below. -/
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
/-- **The legal configurations are exactly Fig. 20's six states.** -/
theorem legal_iff (S : CSet) : Legal S ↔ ∃ c : Cfg, ι c = S := by
  revert S; decide +kernel

theorem ι_injective : Function.Injective ι := by
  intro a b h; revert a b; decide +kernel

/-- Harel's `in(x)` at a configuration. -/
def inState (x : Fin 8) (c : Cfg) : Bool := cmem x (ι c)

/-- The basic configuration (the atomic members) of `ι c` is `{a, d}`. -/
theorem basic_of_ι (c : Cfg) (x : Fin 8) :
    (cmem x (ι c) = true ∧ Y19.sub x = []) ↔ (x = c.1.blob ∨ x = c.2.blob) := by
  revert c x; decide

/-! ### 2b. Cascade's label-ordered meaning under the tag model -/

/-- The **tag model**: each atomic blob means its own occurrence tag. -/
def tag : Fin 8 → List (Fin 8) := fun x => [x]

theorem tag_disj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y →
    ∀ d ∈ tag x, d ∉ tag y := by
  intro x y _ _ hxy d hd hd'
  simp only [tag, List.mem_singleton] at hd hd'
  exact hxy (hd.symm.trans hd')

/-- A configuration as a Cascade meaning value under the **tag model**: the label-ordered pair of
the two tags.  Under another disjoint model the configuration is recovered from the atoms the
entries come from, not identified with the value. -/
def enc (c : Cfg) : Value (Fin 8) := .tup [.atom c.1.blob, .atom c.2.blob]

theorem enc_injective : Function.Injective enc := by
  intro a b h; revert a b; decide

theorem ordMeaning_root :
    ordMeaning Y19 tag 0 = [enc (.B, .E), enc (.C, .E), enc (.B, .F),
      enc (.C, .F), enc (.B, .G), enc (.C, .G)] := by decide

/-- **Cascade's existing meaning of the root, under the tag model, is the set of
configurations.** -/
theorem means_root_iff (v : Value (Fin 8)) : OrdMeans Y19 tag 0 v ↔ ∃ c : Cfg, enc c = v := by
  rw [← mem_ordMeaning Y19 tag Y19_acyclic 0 v, ordMeaning_root]
  constructor
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · rintro ⟨⟨a, d⟩, rfl⟩
    cases a <;> cases d <;> simp

/-! ### 2c. Harel's own 1988 meaning under the same model -/

open Cascade.Correspondence.Harel in
/-- **Harel's set-of-entries meaning of the root, under the tag model, is the set of basic
configurations**, by N-r2's general correspondence `setMeans_iff_exists_ordMeans` (direct reuse). -/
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

/-- Here the flattening loses nothing: distinct configurations have distinct entry sets
(the component unions are disjoint; cf. N-r2's `means_forget_injOn_iff`). -/
theorem entries_injective (a b : Cfg)
    (h : ({a.1.blob, a.2.blob} : Set (Fin 8)) = {b.1.blob, b.2.blob}) : a = b := by
  have key : ∀ x : Fin 8, (x = a.1.blob ∨ x = a.2.blob) ↔ (x = b.1.blob ∨ x = b.2.blob) := by
    intro x
    have := congrArg (x ∈ ·) h
    simpa using this
  have fin : ∀ a b : Cfg, (∀ x : Fin 8, (x = a.1.blob ∨ x = a.2.blob) ↔
      (x = b.1.blob ∨ x = b.2.blob)) → a = b := by decide
  exact fin a b key

/-! ## 3. The failed placement: the bearer itself in the blobs -/

/-- In **every** disjoint list model, a value of the root is a pair of atoms from different
components, hence of **distinct** domain elements. -/
theorem root_entries_ne {D : Type} (μ : Fin 8 → List D)
    (hdisj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y → ∀ d ∈ μ x, d ∉ μ y)
    {v : Value D} (hv : OrdMeans Y19 μ 0 v) :
    ∃ d₁ d₂, v = .tup [.atom d₁, .atom d₂] ∧ d₁ ≠ d₂ := by
  -- atoms below `A` and below `D`
  have atomA : ∀ w, OrdMeans Y19 μ 1 w → ∃ x : Fin 8, (x = 3 ∨ x = 4) ∧ ∃ d ∈ μ x, w = .atom d := by
    intro w hw
    rcases ordMeans_cases Y19 μ hw with ⟨h, -⟩ | ⟨-, -, y, hy, hy'⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · have hy3 : y = 3 ∨ y = 4 := by
        have : y ∈ ([3, 4] : List (Fin 8)) := hy
        simpa using this
      rcases ordMeans_cases Y19 μ hy' with ⟨_, d, hd, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨y, hy3, d, hd, rfl⟩
      · rcases hy3 with rfl | rfl <;> exact absurd h (by decide)
      · rcases hy3 with rfl | rfl <;> exact absurd h (by decide)
    · exact absurd h (by decide)
  have atomD : ∀ w, OrdMeans Y19 μ 2 w →
      ∃ x : Fin 8, (x = 5 ∨ x = 6 ∨ x = 7) ∧ ∃ d ∈ μ x, w = .atom d := by
    intro w hw
    rcases ordMeans_cases Y19 μ hw with ⟨h, -⟩ | ⟨-, -, y, hy, hy'⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · have hy3 : y = 5 ∨ y = 6 ∨ y = 7 := by
        have : y ∈ ([5, 6, 7] : List (Fin 8)) := hy
        simpa using this
      rcases ordMeans_cases Y19 μ hy' with ⟨_, d, hd, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨y, hy3, d, hd, rfl⟩
      · rcases hy3 with rfl | rfl | rfl <;> exact absurd h (by decide)
      · rcases hy3 with rfl | rfl | rfl <;> exact absurd h (by decide)
    · exact absurd h (by decide)
  have hpairs := Correspondence.Harel.means_pairs_eq_prod Y19 μ Y19_root_partitioned Y19_root_labels
  rcases ordMeans_cases Y19 μ hv with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, vs, rfl, ht⟩
  · exact absurd h (by decide)
  · rw [Y19_root_partitioned] at h; cases h
  · rw [Y19_root_labels, Correspondence.Harel.ordMeansTup_two] at ht
    obtain ⟨w₁, w₂, rfl, ⟨y₁, hy₁, h₁⟩, ⟨y₂, hy₂, h₂⟩⟩ := ht
    have c0 : ∀ y, y ∈ Y19.component 0 0 → y = 1 := by decide
    have c1 : ∀ y, y ∈ Y19.component 0 1 → y = 2 := by decide
    have e1 : y₁ = 1 := c0 y₁ hy₁
    have e2 : y₂ = 2 := c1 y₂ hy₂
    subst e1; subst e2
    obtain ⟨x₁, hx₁, d₁, hd₁, rfl⟩ := atomA w₁ h₁
    obtain ⟨x₂, hx₂, d₂, hd₂, rfl⟩ := atomD w₂ h₂
    refine ⟨d₁, d₂, rfl, fun he => ?_⟩
    subst he
    have hne : x₁ ≠ x₂ := by
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl <;> decide
    have ha1 : Y19.sub x₁ = [] := by rcases hx₁ with rfl | rfl <;> rfl
    have ha2 : Y19.sub x₂ = [] := by rcases hx₂ with rfl | rfl | rfl <;> rfl
    exact hdisj x₁ x₂ ha1 ha2 hne d₁ hd₁ hd₂

/-- **Bearer-in-blobs fails.**  Over a one-element domain (the bearer alone), every disjoint model
gives the root `Y` no value at all. -/
theorem one_element_root_empty (μ : Fin 8 → List Unit)
    (hdisj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y → ∀ d ∈ μ x, d ∉ μ y)
    (v : Value Unit) : ¬ OrdMeans Y19 μ 0 v := fun hv => by
  obtain ⟨d₁, d₂, -, hne⟩ := root_entries_ne μ hdisj hv
  exact hne (Subsingleton.elim _ _)

open Cascade.Correspondence.Harel in
/-- The same, for Harel's own set-of-entries meaning. -/
theorem one_element_setMeans_empty (μ : Fin 8 → List Unit)
    (hdisj : ∀ x y : Fin 8, Y19.sub x = [] → Y19.sub y = [] → x ≠ y → ∀ d ∈ μ x, d ∉ μ y) :
    PriorArt.Harel.meaningSet (toSource Y19) (toModel Y19 μ hdisj) 0 = ∅ := by
  ext w
  simp only [PriorArt.Harel.meaningSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hw
  obtain ⟨v, hv, -⟩ := (setMeans_iff_exists_ordMeans Y19 μ hdisj 0 w).mp hw
  exact one_element_root_empty μ hdisj v hv

/-! ## 4. The labelled operation -/

/-- A simple transition between sibling basic states, as statechart data a higraph edge lacks:
source, target, and an optional `in(g)` condition. -/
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

/-- **The source step**, with its labelled outcome (`true`: the transition fired).  A disabled
transition leaves the configuration unchanged (named choice). -/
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

/-- **Source step and mode step are conjugate under `ι`**, outcome labels included. -/
theorem fire_commutes (c : Cfg) : β.fire (ι c) = (ι (stepβ c).1, (stepβ c).2) := by
  revert c; decide

/-- The source step preserves legality. -/
theorem fire_legal (S : CSet) (h : Legal S) : Legal (β.fire S).1 := by
  obtain ⟨c, rfl⟩ := (legal_iff S).mp h
  rw [fire_commutes]
  exact (legal_iff _).mpr ⟨_, rfl⟩

/-- **A value-level step supplied here** (transcribed for `β`): a guarded update of the first
label-ordered coordinate (component `A`) that reads the second (component `D`).  The uniform
construction from transition data is `Generic.opT` (`opV_eq_opT`). -/
def opV : Value (Fin 8) → Value (Fin 8) × Bool
  | .tup [.atom a, .atom d] =>
      if a = 4 ∧ d = 7 then (.tup [.atom 3, .atom d], true) else (.tup [.atom a, .atom d], false)
  | v => (v, false)

theorem opV_commutes (c : Cfg) : opV (enc c) = (enc (stepβ c).1, (stepβ c).2) := by
  revert c; decide

/-- **Admissible cases are preserved**: `opV` maps meanings of the root to meanings of the root. -/
theorem opV_admissible {v : Value (Fin 8)} (hv : OrdMeans Y19 tag 0 v) :
    OrdMeans Y19 tag 0 (opV v).1 := by
  obtain ⟨c, rfl⟩ := (means_root_iff v).mp hv
  rw [opV_commutes]
  exact (means_root_iff _).mpr ⟨_, rfl⟩

/-- **Source and Cascade steps agree, through the meaning map**, on every admissible case:
`enc ∘ ι⁻¹` carries the source outcome to the Cascade outcome, labels included. -/
theorem source_cascade_agree (c : Cfg) :
    ∃ c', β.fire (ι c) = (ι c', (stepβ c).2) ∧ opV (enc c) = (enc c', (stepβ c).2) :=
  ⟨(stepβ c).1, fire_commutes c, opV_commutes c⟩

/-- The guard reads outside `A`: two configurations with the same `A`-mode, different outcomes. -/
theorem guard_reads_D :
    ((AMode.C, DMode.G) : Cfg).1 = ((AMode.C, DMode.E) : Cfg).1 ∧
      (β.fire (ι (.C, .G))).2 ≠ (β.fire (ι (.C, .E))).2 := by decide

/-- **The static higraph does not determine the operation.**  `β` and `βfree` are both carried
by the same presentation's edge `C → B`, yet differ at `(C, E)`. -/
theorem same_higraph_different_operation :
    ((β.src, β.tgt) ∈ Y19.edge ∧ (βfree.src, βfree.tgt) ∈ Y19.edge) ∧
      (β.fire (ι (.C, .E))).1 ≠ (βfree.fire (ι (.C, .E))).1 := by decide

/-! ## 5. Is a retained subsystem description sufficient in the use? -/

/-- The retained `A`-subsystem description. -/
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

/-- **Direct reuse of Book I (`Sufficiency.image_update_iff`).**  No function of the retained
`A`-image of a family computes the `A`-image of the cases in which `β` fires. -/
theorem no_update_from_viewA :
    ¬ ∃ Φ : Set AMode → Set AMode, ∀ Γ ⊆ (Set.univ : Set Cfg),
      Φ (viewA '' Γ) = viewA '' restrict Γ fired := by
  rw [image_update_iff]
  intro h
  have := (h (.C, .G) trivial (.C, .E) trivial rfl).mp (by decide)
  exact absurd this (by decide)

/-- The repaired view: `A`'s mode and the guard's own condition `in(G)`. -/
def viewAG (c : Cfg) : AMode × Bool := (c.1, inState 7 c)

def afterB' : AMode × Bool → Bool
  | (.C, true) => true
  | (a, _) => a == .B

theorem viewAG_sufficient_after : SuffOn Set.univ afterB viewAG afterB' := by
  intro c _; revert c; decide

theorem viewAG_recognizes_fired : Recognizes Set.univ viewAG fired := by
  intro m _ m' _ h; revert m m'; decide

/-- The repaired view is strictly coarser than the configuration (`E`, `F` are not separated). -/
theorem viewAG_not_injective : viewAG (.B, .E) = viewAG (.B, .F) ∧
    ((AMode.B, DMode.E) : Cfg) ≠ (.B, .F) := by decide

/-- …and is not the answer bit renamed: it separates cases with the same answer. -/
theorem viewAG_not_answer : afterB (.B, .E) = afterB (.B, .G) ∧
    viewAG (.B, .E) ≠ viewAG (.B, .G) := by decide

/-- **Necessary distinctions.**  Every view through which the after-`β` question factors separates
`(C, G)` from `(C, E)` and `(C, F)`: the guard context cannot be dropped. -/
theorem sufficient_view_separates {V : Type} (α : Cfg → V) (q' : V → Bool)
    (h : SuffOn Set.univ afterB α q') :
    α (.C, .G) ≠ α (.C, .E) ∧ α (.C, .G) ≠ α (.C, .F) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have h1 := h (.C, .G) trivial; have h2 := h (.C, .E) trivial
    rw [e, ← h2] at h1; exact absurd h1 (by decide)
  · have h1 := h (.C, .G) trivial; have h2 := h (.C, .F) trivial
    rw [e, ← h2] at h1; exact absurd h1 (by decide)

/-- Where the guard context is settled by the family, the `A`-view is again sufficient for the
use (hereditary sufficiency, `suffOn_mono`). -/
theorem viewA_sufficient_given_G :
    SuffOn {c : Cfg | c.2 = .G} afterB viewA (fun a => a == .B || a == .C) := by
  rintro ⟨a, d⟩ (h : d = .G); subst h; cases a <;> rfl

/-! ## 6. The inquiry consequence: present state versus possible results -/

/-- Evidence about `A` only: the bearer shows `C`. -/
def obsC (c : Cfg) : Prop := c.1 = .C
/-- Evidence about the guard context: the bearer is in `G`. -/
def obsG (c : Cfg) : Prop := c.2 = .G

instance : DecidablePred obsC := fun c => by unfold obsC; infer_instance
instance : DecidablePred obsG := fun c => by unfold obsG; infer_instance

/-- The family admitted by the `A`-evidence (Book I's `restrict`). -/
def ΓA : Set Cfg := restrict Set.univ obsC

/-- **Present answer determined; result answer open.**  On `ΓA`, "is the bearer in `C`?" is
determined, while "would it be in `B` after `β`?" has both answers. -/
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

/-- The possible-results field is the present field of the image family under the step (Book I's
trace law `Field.comp`, direct reuse).  Since the step is a function of the configuration, this is
also the field of the present question `inB ∘ step` on the same family. -/
theorem results_field_is_image (Γ : Set Cfg) :
    Answer.Field Γ afterB = Answer.Field ((fun c => (stepβ c).1) '' Γ) inB := by
  rw [← Answer.Field.comp]; rfl

/-- **Same `A`-image, different result fields.**  `ΓA` and its restriction by guard evidence agree
on every question factoring through `viewA` (here: the same `A`-image and the same field for
"in `C`?") and disagree on the result.  They do not agree on every present question: "in `G`?"
differs (critic, `present_G_fields_differ`). -/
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

/-- **Guard evidence settles the result**, in either direction; the present answer is unchanged. -/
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

/-- The `A`-image brackets the fired cases (Book I's `survivors_between`, direct reuse): from the
`A`-image `{C}` alone, `β` may fire in every case or in none. -/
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

/-! ## 7. The bearer: one identified subject with extra degrees of freedom -/

section Bearer
variable {W : Type} (cond : W → Cfg)

/-- **Transport to any inquiry about one identified bearer.**  If a situation type `W` attributes
a configuration to the bearer (`cond`), every result above transfers along `cond`: the after-`β`
field of a family of situations is computed from the repaired view of their conditions. -/
theorem bearer_results_field (Γ : Set W) :
    Answer.Field Γ (fun w => afterB (cond w)) = Answer.Field ((viewAG ∘ cond) '' Γ) afterB' :=
  field_view (fun w _ => viewAG_sufficient_after (cond w) trivial)

/-- …while the `A`-view of the bearer's condition is insufficient as soon as the family realizes
both `(C, G)` and `(C, E)`. -/
theorem bearer_viewA_insufficient (Γ : Set W) {w₁ w₂ : W} (h₁ : w₁ ∈ Γ) (h₂ : w₂ ∈ Γ)
    (e₁ : cond w₁ = (.C, .G)) (e₂ : cond w₂ = (.C, .E)) :
    ¬ ∃ q' : AMode → Bool, SuffOn Γ (fun w => afterB (cond w)) (viewA ∘ cond) q' := by
  rintro ⟨q', h⟩
  have a1 := h w₁ h₁; have a2 := h w₂ h₂
  simp only [Function.comp, e₁, e₂, viewA] at a1 a2
  rw [← a1] at a2; exact absurd a2 (by decide)

end Bearer

end Cascade.B3A04
