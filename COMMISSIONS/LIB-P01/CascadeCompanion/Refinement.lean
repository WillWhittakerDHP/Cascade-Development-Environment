import Mathlib.Order.Setoid.Partition
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Basic.Finite.Prod

/-!
# CascadeCompanion.Refinement — coarsest stable refinement and bisimilarity

Companion formalization for CascadeLibrary (commission LIB-P01). **This file never imports canonical
Cascade**; it imports only Mathlib, at the revision pinned in `COMMISSIONS/LIB-P01/lakefile.toml`
(the same Mathlib as the CascadeRuntime lock of the Cascade release the bridges pin).

It renders three external notions on a labelled transition system `T` over states `S` with labels
`L`, relative to an initial partition `p : Setoid S` (the partition "by observation"):

* **Park–Milner bisimulation** (the labelled-powerset instance of coalgebraic bisimulation):
  `IsBisim T R` — the back-and-forth condition for an arbitrary relation `R`; `IsBisimWrt T p R`
  adds `R ⊆ p`; `Bisimilar T p` is the union of all such relations.
* **Paige–Tarjan stability** (standard statement of the relational coarsest partition problem; the
  1987 paper was **not consulted**): a partition `r` is `Stable` when, for every label `a` and every
  block `C` of `r`, related states either both or neither have an `a`-successor in `C`.
  `coarsestStableRefinement T p` is the supremum of the stable partitions below `p`.
* **The splitting iteration** `approx T p n`: `p`, then repeatedly keep only those pairs whose
  `a`-successors meet the same blocks of the current partition (`split`, `split_iff_blocks`).
  This is the *semantics* of naive partition refinement, not Paige–Tarjan's `O(m log n)` algorithm.

## Results

1. `stable_iff_isBisim` — for an equivalence relation, block-form stability is the back-and-forth
   condition.
2. `isBisim_eqvGen`, `stable_sSup` — the equivalence closure of a bisimulation is one; the supremum
   of stable partitions is stable.
3. `bisimilar_iff_csr` — **for every LTS, with no finiteness hypothesis**, bisimilarity relative to
   `p` is the coarsest stable refinement of `p`.
4. `csr_le_approx`, `approx_fixed_eq_csr` — the iteration never drops below the coarsest stable
   refinement, and if it ever stops changing it has reached it.
5. `exists_approx_eq_csr` — **finite state spaces**: it is reached after finitely many rounds.
6. `omegaApprox_eq_csr` — **image-finite systems** (finitely many `a`-successors of each state for
   each `a`), any state space: the intersection of the ω-many iterates is it.
7. `Counter.omegaApprox_ne_csr` — without image-finiteness the intersection of the iterates can be
   strictly coarser: two states agree at every finite stage and are not bisimilar.
8. Deterministic systems (`Det`): the coarsest stable refinement of the kernel of the output is the
   kernel of the behaviour map `beh : S → (List L → O)` (`Det.csr_iff_beh`), and `beh` is the unique
   map satisfying the coinductive equations (`Det.beh_unique`) — the concrete content, for Moore
   automata, of "the kernel of the unique map to the final coalgebra".
-/

namespace CascadeCompanion.Refinement

universe u v w

/-- A labelled transition system: for each label `a`, a step relation on states. -/
structure LTS (S : Type u) (L : Type v) where
  step : L → S → S → Prop

section General

variable {S : Type u} {L : Type v} (T : LTS S L)

/-! ## Bisimulation -/

/-- **Park–Milner bisimulation**: every `a`-step on either side is matched by an `a`-step on the
other side into related states. `R` is an arbitrary relation. -/
def IsBisim (R : S → S → Prop) : Prop :=
  ∀ x y, R x y → ∀ a,
    (∀ x', T.step a x x' → ∃ y', T.step a y y' ∧ R x' y') ∧
    (∀ y', T.step a y y' → ∃ x', T.step a x x' ∧ R x' y')

/-- A bisimulation that respects the initial partition `p` (relates only `p`-equivalent states). -/
def IsBisimWrt (p : Setoid S) (R : S → S → Prop) : Prop :=
  IsBisim T R ∧ ∀ x y, R x y → p x y

/-- **Bisimilarity relative to `p`**: related by some bisimulation that respects `p`. -/
def Bisimilar (p : Setoid S) (x y : S) : Prop :=
  ∃ R, IsBisimWrt T p R ∧ R x y

/-- The equivalence closure of a bisimulation is a bisimulation. -/
theorem isBisim_eqvGen {R : S → S → Prop} (h : IsBisim T R) : IsBisim T (Relation.EqvGen R) := by
  intro x y hxy
  induction hxy with
  | rel x y hr =>
    intro a
    refine ⟨fun x' hx => ?_, fun y' hy => ?_⟩
    · obtain ⟨y', hy, hr'⟩ := (h x y hr a).1 x' hx
      exact ⟨y', hy, Relation.EqvGen.rel _ _ hr'⟩
    · obtain ⟨x', hx, hr'⟩ := (h x y hr a).2 y' hy
      exact ⟨x', hx, Relation.EqvGen.rel _ _ hr'⟩
  | refl x =>
    intro a
    exact ⟨fun x' hx => ⟨x', hx, Relation.EqvGen.refl _⟩,
      fun y' hy => ⟨y', hy, Relation.EqvGen.refl _⟩⟩
  | symm x y _ ih =>
    intro a
    refine ⟨fun x' hx => ?_, fun y' hy => ?_⟩
    · obtain ⟨z, hz, hr⟩ := (ih a).2 x' hx
      exact ⟨z, hz, Relation.EqvGen.symm _ _ hr⟩
    · obtain ⟨z, hz, hr⟩ := (ih a).1 y' hy
      exact ⟨z, hz, Relation.EqvGen.symm _ _ hr⟩
  | trans x y z _ _ ih1 ih2 =>
    intro a
    refine ⟨fun x' hx => ?_, fun z' hz => ?_⟩
    · obtain ⟨y', hy, h1⟩ := (ih1 a).1 x' hx
      obtain ⟨z', hz, h2⟩ := (ih2 a).1 y' hy
      exact ⟨z', hz, Relation.EqvGen.trans _ _ _ h1 h2⟩
    · obtain ⟨y', hy, h2⟩ := (ih2 a).2 z' hz
      obtain ⟨x', hx, h1⟩ := (ih1 a).2 y' hy
      exact ⟨x', hx, Relation.EqvGen.trans _ _ _ h1 h2⟩

/-! ## Paige–Tarjan stability -/

/-- **Stability** in block form: for every label `a` and every block `C` of `r`, if one of two
`r`-related states has an `a`-successor in `C`, so does the other. -/
def Stable (r : Setoid S) : Prop :=
  ∀ a, ∀ C ∈ r.classes, ∀ x y, r x y →
    (∃ x' ∈ C, T.step a x x') → ∃ y' ∈ C, T.step a y y'

/-- **For an equivalence relation, block-form stability is the back-and-forth condition.** -/
theorem stable_iff_isBisim (r : Setoid S) : Stable T r ↔ IsBisim T r := by
  constructor
  · intro h x y hxy a
    refine ⟨fun x' hx => ?_, fun y' hy => ?_⟩
    · obtain ⟨y', hy', hy⟩ := h a {z | r z x'} ⟨x', rfl⟩ x y hxy ⟨x', r.refl' x', hx⟩
      exact ⟨y', hy, r.symm' hy'⟩
    · obtain ⟨x', hx', hx⟩ := h a {z | r z y'} ⟨y', rfl⟩ y x (r.symm' hxy) ⟨y', r.refl' y', hy⟩
      exact ⟨x', hx, hx'⟩
  · rintro h a C ⟨c, rfl⟩ x y hxy ⟨x', hx'C, hx⟩
    obtain ⟨y', hy, hr⟩ := (h x y hxy a).1 x' hx
    exact ⟨y', r.trans' (r.symm' hr) hx'C, hy⟩

/-- **The coarsest stable refinement** of `p`: the supremum of the stable partitions below `p`. -/
def coarsestStableRefinement (p : Setoid S) : Setoid S :=
  sSup {r | r ≤ p ∧ Stable T r}

/-- The supremum of any set of stable partitions is stable. -/
theorem stable_sSup (X : Set (Setoid S)) (hX : ∀ r ∈ X, Stable T r) : Stable T (sSup X) := by
  rw [stable_iff_isBisim, Setoid.sSup_eq_eqvGen]
  apply isBisim_eqvGen
  rintro x y ⟨r, hr, hxy⟩ a
  obtain ⟨h1, h2⟩ := ((stable_iff_isBisim T r).1 (hX r hr)) x y hxy a
  exact ⟨fun x' hx => (h1 x' hx).imp fun y' ⟨hy, hr'⟩ => ⟨hy, r, hr, hr'⟩,
    fun y' hy => (h2 y' hy).imp fun x' ⟨hx, hr'⟩ => ⟨hx, r, hr, hr'⟩⟩

theorem csr_le (p : Setoid S) : coarsestStableRefinement T p ≤ p :=
  sSup_le fun _ hr => hr.1

theorem csr_stable (p : Setoid S) : Stable T (coarsestStableRefinement T p) :=
  stable_sSup T _ fun _ hr => hr.2

/-- **Coarsest**: every stable partition below `p` refines it. -/
theorem le_csr {p r : Setoid S} (hle : r ≤ p) (hs : Stable T r) :
    r ≤ coarsestStableRefinement T p :=
  le_sSup ⟨hle, hs⟩

/-- **Bisimilarity relative to `p` is the coarsest stable refinement of `p`** — for every LTS,
with no finiteness or image-finiteness hypothesis. -/
theorem bisimilar_iff_csr (p : Setoid S) (x y : S) :
    Bisimilar T p x y ↔ coarsestStableRefinement T p x y := by
  constructor
  · rintro ⟨R, ⟨hb, hp⟩, hxy⟩
    have hle : Relation.EqvGen.setoid R ≤ p := by
      intro a b hab
      induction hab with
      | rel a b h => exact hp a b h
      | refl a => exact p.refl' a
      | symm a b _ ih => exact p.symm' ih
      | trans a b c _ _ ih1 ih2 => exact p.trans' ih1 ih2
    have hs : Stable T (Relation.EqvGen.setoid R) :=
      (stable_iff_isBisim T _).2 (isBisim_eqvGen T hb)
    exact le_csr T hle hs (Relation.EqvGen.rel _ _ hxy)
  · intro h
    exact ⟨coarsestStableRefinement T p,
      ⟨(stable_iff_isBisim T _).1 (csr_stable T p), fun a b hab => csr_le T p hab⟩, h⟩

/-! ## The splitting iteration -/

/-- The relation kept by one splitting round. -/
def SplitRel (r : Setoid S) (x y : S) : Prop :=
  r x y ∧ ∀ a,
    (∀ x', T.step a x x' → ∃ y', T.step a y y' ∧ r x' y') ∧
    (∀ y', T.step a y y' → ∃ x', T.step a x x' ∧ r x' y')

/-- One splitting round: keep the pairs of `r` whose `a`-successors can be matched, in both
directions, by `a`-successors in the same block of `r`. -/
def split (r : Setoid S) : Setoid S where
  r := SplitRel T r
  iseqv := by
    refine ⟨fun x => ⟨r.refl' x, fun a => ⟨fun x' hx => ⟨x', hx, r.refl' x'⟩,
      fun y' hy => ⟨y', hy, r.refl' y'⟩⟩⟩, ?_, ?_⟩
    · rintro x y ⟨hxy, h⟩
      refine ⟨r.symm' hxy, fun a => ⟨fun y' hy => ?_, fun x' hx => ?_⟩⟩
      · obtain ⟨x', hx, hr⟩ := (h a).2 y' hy
        exact ⟨x', hx, r.symm' hr⟩
      · obtain ⟨y', hy, hr⟩ := (h a).1 x' hx
        exact ⟨y', hy, r.symm' hr⟩
    · rintro x y z ⟨hxy, h1⟩ ⟨hyz, h2⟩
      refine ⟨r.trans' hxy hyz, fun a => ⟨fun x' hx => ?_, fun z' hz => ?_⟩⟩
      · obtain ⟨y', hy, hr1⟩ := (h1 a).1 x' hx
        obtain ⟨z', hz, hr2⟩ := (h2 a).1 y' hy
        exact ⟨z', hz, r.trans' hr1 hr2⟩
      · obtain ⟨y', hy, hr2⟩ := (h2 a).2 z' hz
        obtain ⟨x', hx, hr1⟩ := (h1 a).2 y' hy
        exact ⟨x', hx, r.trans' hr1 hr2⟩

theorem split_apply (r : Setoid S) (x y : S) : split T r x y ↔ SplitRel T r x y := Iff.rfl

/-- The splitting round in Paige–Tarjan's block form: `x, y` stay together iff they were together
and, for every label and every block `C` of `r`, both or neither have an `a`-successor in `C`. -/
theorem split_iff_blocks (r : Setoid S) (x y : S) :
    split T r x y ↔ r x y ∧ ∀ a, ∀ C ∈ r.classes,
      ((∃ x' ∈ C, T.step a x x') ↔ (∃ y' ∈ C, T.step a y y')) := by
  rw [split_apply]
  constructor
  · rintro ⟨hxy, h⟩
    refine ⟨hxy, ?_⟩
    rintro a C ⟨c, rfl⟩
    constructor
    · rintro ⟨x', hx'C, hx⟩
      obtain ⟨y', hy, hr⟩ := (h a).1 x' hx
      exact ⟨y', r.trans' (r.symm' hr) hx'C, hy⟩
    · rintro ⟨y', hy'C, hy⟩
      obtain ⟨x', hx, hr⟩ := (h a).2 y' hy
      exact ⟨x', r.trans' hr hy'C, hx⟩
  · rintro ⟨hxy, h⟩
    refine ⟨hxy, fun a => ⟨fun x' hx => ?_, fun y' hy => ?_⟩⟩
    · obtain ⟨y', hy'C, hy⟩ := (h a {z | r z x'} ⟨x', rfl⟩).1 ⟨x', r.refl' x', hx⟩
      exact ⟨y', hy, r.symm' hy'C⟩
    · obtain ⟨x', hx'C, hx⟩ := (h a {z | r z y'} ⟨y', rfl⟩).2 ⟨y', r.refl' y', hy⟩
      exact ⟨x', hx, hx'C⟩

theorem split_le (r : Setoid S) : split T r ≤ r := fun _ _ h => ((split_apply T r _ _).1 h).1

/-- `split r = r` exactly when `r` is stable. -/
theorem split_eq_iff_stable (r : Setoid S) : split T r = r ↔ Stable T r := by
  rw [stable_iff_isBisim]
  constructor
  · intro h x y hxy
    have hs : split T r x y := by rw [h]; exact hxy
    rw [split_apply] at hs
    exact hs.2
  · intro h
    apply le_antisymm (split_le T r)
    intro x y hxy
    exact (split_apply T r x y).2 ⟨hxy, h x y hxy⟩

/-- Splitting is monotone. -/
theorem split_mono {r s : Setoid S} (h : r ≤ s) : split T r ≤ split T s := by
  intro x y hxy
  rw [split_apply] at hxy ⊢
  obtain ⟨hxy, hst⟩ := hxy
  refine ⟨h hxy, fun a => ⟨fun x' hx => ?_, fun y' hy => ?_⟩⟩
  · obtain ⟨y', hy, hr⟩ := (hst a).1 x' hx
    exact ⟨y', hy, h hr⟩
  · obtain ⟨x', hx, hr⟩ := (hst a).2 y' hy
    exact ⟨x', hx, h hr⟩

/-- The iterates: `p`, `split p`, `split (split p)`, … -/
def approx (p : Setoid S) : ℕ → Setoid S
  | 0 => p
  | n + 1 => split T (approx p n)

@[simp] theorem approx_zero (p : Setoid S) : approx T p 0 = p := rfl
@[simp] theorem approx_succ (p : Setoid S) (n : ℕ) :
    approx T p (n + 1) = split T (approx T p n) := rfl

theorem approx_succ_le (p : Setoid S) (n : ℕ) : approx T p (n + 1) ≤ approx T p n :=
  split_le T _

theorem approx_antitone (p : Setoid S) : Antitone (approx T p) :=
  antitone_nat_of_succ_le (approx_succ_le T p)

/-- A stable partition below `r` is below `split r`. -/
theorem stable_le_split {r s : Setoid S} (hs : Stable T s) (h : s ≤ r) : s ≤ split T r := by
  rw [← (split_eq_iff_stable T s).2 hs]
  exact split_mono T h

/-- **The iteration never drops below the coarsest stable refinement.** -/
theorem csr_le_approx (p : Setoid S) (n : ℕ) : coarsestStableRefinement T p ≤ approx T p n := by
  induction n with
  | zero => exact csr_le T p
  | succ n ih => exact stable_le_split T (csr_stable T p) ih

/-- **If the iteration stops changing, it has reached the coarsest stable refinement.** -/
theorem approx_fixed_eq_csr (p : Setoid S) (n : ℕ) (h : approx T p (n + 1) = approx T p n) :
    approx T p n = coarsestStableRefinement T p := by
  apply le_antisymm _ (csr_le_approx T p n)
  exact le_csr T (approx_antitone T p (Nat.zero_le n)) ((split_eq_iff_stable T _).1 h)

/-- **Finite state spaces**: the iteration reaches the coarsest stable refinement after finitely
many rounds. -/
theorem exists_approx_eq_csr [Finite S] (p : Setoid S) :
    ∃ n, approx T p n = coarsestStableRefinement T p := by
  have hfin : Finite (Setoid S) :=
    Finite.of_injective (fun r : Setoid S => fun q : S × S => r q.1 q.2) (fun r s h => by
      ext x y; exact iff_of_eq (congrFun h (x, y)))
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (approx T p)
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨i, approx_fixed_eq_csr T p i (le_antisymm (approx_succ_le T p i) ?_)⟩
    calc approx T p i = approx T p j := heq
      _ ≤ approx T p (i + 1) := approx_antitone T p h
  · refine ⟨j, approx_fixed_eq_csr T p j (le_antisymm (approx_succ_le T p j) ?_)⟩
    calc approx T p j = approx T p i := heq.symm
      _ ≤ approx T p (j + 1) := approx_antitone T p h

/-- **Image-finite**: each state has finitely many `a`-successors for each label `a`. -/
def ImageFinite : Prop := ∀ a x, Set.Finite {x' | T.step a x x'}

/-- The intersection of all iterates. -/
def omegaApprox (p : Setoid S) : Setoid S := sInf (Set.range (approx T p))

theorem omegaApprox_iff (p : Setoid S) (x y : S) :
    omegaApprox T p x y ↔ ∀ n, approx T p n x y := by
  unfold omegaApprox
  rw [Setoid.sInf_iff]
  constructor
  · intro h n; exact h _ ⟨n, rfl⟩
  · rintro h _ ⟨n, rfl⟩; exact h n

theorem csr_le_omegaApprox (p : Setoid S) : coarsestStableRefinement T p ≤ omegaApprox T p :=
  fun _ _ h => (omegaApprox_iff T p _ _).2 fun n => csr_le_approx T p n h

/-- The ω-stage forth condition: from `∀ n, approx n x y` and an `a`-step `x → x'`,
image-finiteness at `y` supplies a single successor of `y` related to `x'` at every stage. -/
theorem omega_forth (hT : ImageFinite T) (p : Setoid S) {x y : S}
    (h : ∀ n, approx T p n x y) (a : L) {x' : S} (hx : T.step a x x') :
    ∃ y', T.step a y y' ∧ ∀ n, approx T p n x' y' := by
  by_contra hne
  simp only [not_exists, not_and, not_forall] at hne
  have hY := hT a y
  choose! k hk using hne
  obtain ⟨N, hN⟩ : ∃ N, ∀ y', T.step a y y' → k y' ≤ N :=
    ⟨hY.toFinset.sup k, fun y' hy' => Finset.le_sup (f := k) (hY.mem_toFinset.2 hy')⟩
  have hN1 := (split_apply T _ x y).1 (h (N + 1))
  obtain ⟨y', hy, hr⟩ := (hN1.2 a).1 x' hx
  exact hk y' hy (approx_antitone T p (hN y' hy) hr)

/-- **Image-finite systems, any state space**: the intersection of the ω-many iterates is the
coarsest stable refinement. -/
theorem omegaApprox_eq_csr (hT : ImageFinite T) (p : Setoid S) :
    omegaApprox T p = coarsestStableRefinement T p := by
  apply le_antisymm _ (csr_le_omegaApprox T p)
  apply le_csr T
  · intro x y h; exact (omegaApprox_iff T p x y).1 h 0
  · rw [stable_iff_isBisim]
    intro x y hxy a
    rw [omegaApprox_iff] at hxy
    refine ⟨fun x' hx => ?_, fun y' hy => ?_⟩
    · obtain ⟨y', hy, h'⟩ := omega_forth T hT p hxy a hx
      exact ⟨y', hy, (omegaApprox_iff T p _ _).2 h'⟩
    · have hyx : ∀ n, approx T p n y x := fun n => (approx T p n).symm' (hxy n)
      obtain ⟨x', hx, h'⟩ := omega_forth T hT p hyx a hy
      exact ⟨x', hx, (omegaApprox_iff T p _ _).2 fun n => (approx T p n).symm' (h' n)⟩

end General

/-! ## Without image-finiteness: the ω-intersection is too coarse -/

namespace Counter

/-- States: `s`, `t`, a chain `node n` with exactly `n` steps to deadlock, and a state `inf` with an
infinite path. -/
inductive St
  | s | t | inf
  | node (n : ℕ)

/-- One label. `s` steps to every `node n`; `t` steps to every `node n` and also to `inf`;
`node (n+1)` steps to `node n`; `inf` steps to itself. -/
inductive Step : Unit → St → St → Prop
  | s_node (n : ℕ) : Step () .s (.node n)
  | t_node (n : ℕ) : Step () .t (.node n)
  | t_inf : Step () .t .inf
  | node_succ (n : ℕ) : Step () (.node (n + 1)) (.node n)
  | inf_inf : Step () .inf .inf

/-- The counterexample system. -/
def CT : LTS St Unit := ⟨Step⟩

/-- The system is not image-finite: `s` has infinitely many successors. -/
theorem not_imageFinite : ¬ ImageFinite CT := by
  intro h
  have hinj : Function.Injective St.node := fun a b h => by cases h; rfl
  apply Set.infinite_range_of_injective hinj
  apply (h () St.s).subset
  rintro _ ⟨n, rfl⟩
  exact Step.s_node n

/-- `node m` and `inf` agree up to stage `k` whenever `m ≥ k`. -/
theorem node_inf (k : ℕ) : ∀ m, k ≤ m → approx CT ⊤ k (St.node m) St.inf := by
  induction k with
  | zero => intro _ _; exact trivial
  | succ k ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [approx_succ, split_apply]
    refine ⟨ih (m + 1) (by omega), fun a => ⟨fun x' hx => ?_, fun y' hy => ?_⟩⟩
    · cases hx
      exact ⟨St.inf, Step.inf_inf, ih m (by omega)⟩
    · cases hy
      exact ⟨St.node m, Step.node_succ m, ih m (by omega)⟩

/-- `s` and `t` agree at every finite stage of the iteration (initial partition `⊤`). -/
theorem s_t_every_stage (k : ℕ) : approx CT ⊤ k St.s St.t := by
  induction k with
  | zero => exact trivial
  | succ k ih =>
    rw [approx_succ, split_apply]
    refine ⟨ih, fun a => ⟨fun x' hx => ?_, fun y' hy => ?_⟩⟩
    · cases hx with
      | s_node n => exact ⟨St.node n, Step.t_node n, (approx CT ⊤ k).refl' _⟩
    · cases hy with
      | t_node n => exact ⟨St.node n, Step.s_node n, (approx CT ⊤ k).refl' _⟩
      | t_inf => exact ⟨St.node k, Step.s_node k, node_inf k k le_rfl⟩

/-- No bisimulation relates a `node` with `inf`. -/
theorem not_bisim_node_inf {R : St → St → Prop} (hR : IsBisim CT R) :
    ∀ n, ¬ R (St.node n) St.inf := by
  intro n
  induction n with
  | zero =>
    intro h
    obtain ⟨x', hx, _⟩ := (hR _ _ h ()).2 St.inf Step.inf_inf
    cases hx
  | succ n ih =>
    intro h
    obtain ⟨x', hx, hr⟩ := (hR _ _ h ()).2 St.inf Step.inf_inf
    cases hx
    exact ih hr

/-- `s` and `t` are not bisimilar. -/
theorem s_t_not_bisimilar : ¬ Bisimilar CT ⊤ St.s St.t := by
  rintro ⟨R, ⟨hR, _⟩, h⟩
  obtain ⟨x', hx, hr⟩ := (hR _ _ h ()).2 St.inf Step.t_inf
  cases hx with
  | s_node n => exact not_bisim_node_inf hR n hr

/-- **The ω-intersection of the iterates is strictly coarser than bisimilarity here.** -/
theorem omegaApprox_ne_csr : omegaApprox CT ⊤ ≠ coarsestStableRefinement CT ⊤ := by
  intro h
  have hst : omegaApprox CT ⊤ St.s St.t := (omegaApprox_iff CT ⊤ _ _).2 s_t_every_stage
  rw [h, ← bisimilar_iff_csr] at hst
  exact s_t_not_bisimilar hst

end Counter

/-! ## Deterministic systems (Moore automata) -/

/-- A deterministic system with output: Rutten's deterministic automaton generalized from
`o : S → 2` to an arbitrary output type `O`. -/
structure Det (S : Type u) (L : Type v) (O : Type w) where
  out : S → O
  next : L → S → S

namespace Det

variable {S : Type u} {L : Type v} {O : Type w} (D : Det S L O)

/-- The deterministic system as an LTS: exactly one `a`-successor, `next a x`. -/
def toLTS : LTS S L := ⟨fun a x x' => x' = D.next a x⟩

/-- Run a word from a state. -/
def run : List L → S → S
  | [], x => x
  | a :: w, x => run w (D.next a x)

/-- The behaviour of a state: the output after each word. -/
def beh (x : S) : List L → O := fun w => D.out (D.run w x)

theorem beh_nil (x : S) : D.beh x [] = D.out x := rfl
theorem beh_cons (x : S) (a : L) (w : List L) : D.beh x (a :: w) = D.beh (D.next a x) w := rfl

/-- `beh` is the unique map satisfying the coinductive equations: it is the unique homomorphism into
the coalgebra of functions `List L → O` (with output `φ ↦ φ []` and `a`-transition
`φ ↦ fun w => φ (a :: w)`). -/
theorem beh_unique (h : S → List L → O) (h0 : ∀ x, h x [] = D.out x)
    (h1 : ∀ x a w, h x (a :: w) = h (D.next a x) w) : h = D.beh := by
  funext x w
  induction w generalizing x with
  | nil => exact h0 x
  | cons a w ih => rw [h1, ih, beh_cons]

/-- For a deterministic system, a relation is a bisimulation iff it is closed under each `next a`. -/
theorem isBisim_iff (R : S → S → Prop) :
    IsBisim D.toLTS R ↔ ∀ x y, R x y → ∀ a, R (D.next a x) (D.next a y) := by
  constructor
  · intro h x y hxy a
    obtain ⟨y', hy, hr⟩ := (h x y hxy a).1 (D.next a x) rfl
    change y' = D.next a y at hy
    rw [hy] at hr
    exact hr
  · intro h x y hxy a
    refine ⟨fun x' hx => ⟨D.next a y, rfl, ?_⟩, fun y' hy => ⟨D.next a x, rfl, ?_⟩⟩
    · change x' = D.next a x at hx; rw [hx]; exact h x y hxy a
    · change y' = D.next a y at hy; rw [hy]; exact h x y hxy a

/-- **The coarsest stable refinement of the output partition is the kernel of the behaviour map**
(any state space, any label set). -/
theorem csr_iff_beh (x y : S) :
    coarsestStableRefinement D.toLTS (Setoid.ker D.out) x y ↔ D.beh x = D.beh y := by
  constructor
  · intro h
    have hb := (D.isBisim_iff _).1
      ((stable_iff_isBisim D.toLTS _).1 (csr_stable D.toLTS (Setoid.ker D.out)))
    funext w
    induction w generalizing x y with
    | nil => exact csr_le D.toLTS (Setoid.ker D.out) h
    | cons a w ih => exact ih _ _ (hb x y h a)
  · intro h
    rw [← bisimilar_iff_csr]
    refine ⟨fun x y => D.beh x = D.beh y, ⟨(D.isBisim_iff _).2 ?_, ?_⟩, h⟩
    · intro x y hxy a
      funext w
      exact congrFun hxy (a :: w)
    · intro x y hxy
      exact congrFun hxy []

end Det

end CascadeCompanion.Refinement
