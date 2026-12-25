import Mathlib
import Cascade.Answer.Field
import CascadeMemory.Agreement.Rejoining.Reconstruction

/-!
# Gluing on overlapping coordinate windows: join dependency and running intersection

Setting: constituents `P`, value types `V p`, complete conditions `∀ p, V p`, an admissible
class `S`, windows `U i ⊆ P`.  The view of window `i` is restriction `res (U i)`; the attribution
of `G` at window `i` is the answer field `Field G (res (U i)) = res (U i) '' G`.

* `jd_of_glue`: gluing implies the join dependency, for any nonempty index of windows.
  `glue_not_jd_empty`: with no windows the implication fails (so the hypothesis is needed).
* `glue_of_jd`: on windows `Fin n` with a running-intersection ordering, the join dependency
  implies gluing; the realizing attribution is the canonical one.  `glue_iff_jd` combines the two.
  `realized_canon_univ`: the free-product case.  `Attachment.running_glue` is its form for covers given as sets of
  windows, with inhabited value types in place of local attainability.
* `glue_iff_jd_two`, `jd_iff_rectangle`: two windows always have running intersection; for a cover the join
  dependency is the rectangle condition.  On singleton windows gluing is this condition
  (`RecombinationSteps.glue_singletons_iff`); for the two of `Fin 2 → Bool` it is the right-hand side of
  `Cascade.Organization.Views.coordGlue_iff_rectangle`.
* The triangle windows `U i = {p | p ≠ i}` on `Fin 3 → Bool` have no running-intersection
  ordering (`Examples.NoRunningIntersection.not_running`); the full product satisfies the join
  dependency but does not glue (`Examples.NoRunningIntersection.full_jd_not_glue`), because no condition meets the
  three local sets `differ`, although they are nonempty and compatible
  (`Examples.NoRunningIntersection.differ_no_whole`); the diagonal glues
  (`Examples.NoRunningIntersection.diag_glue`), via the general `glue_of_overlapRigid`.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.JoinDependency

open Cascade.Answer

variable {P ι : Type} {V : P → Type}

/-- Restriction of a complete condition to a window: Mathlib's `Set.domRestrict U g`. -/
def res (U : Set P) (g : ∀ p, V p) : ∀ p : U, V p := fun p => g p.1

theorem res_eq_iff {U : Set P} {g g' : ∀ p, V p} : res U g = res U g' ↔ ∀ p ∈ U, g p = g' p := by
  simp [funext_iff, res]

/-- Restriction of a local condition on `B` to a smaller window `A ⊆ B`: Mathlib's `Set.domRestrict₂ h x`. -/
def resSub {A B : Set P} (h : A ⊆ B) (x : ∀ p : B, V p) : ∀ p : A, V p :=
  fun p => x ⟨p.1, h p.2⟩

@[simp] lemma resSub_res {A B : Set P} (h : A ⊆ B) (g : ∀ p, V p) :
    resSub h (res B g) = res A g := rfl

/-- Each local attribution is attainable by admissible conditions. -/
def LocallyAttainable (S : Set (∀ p, V p)) (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p)) :
    Prop :=
  ∀ i, e i ⊆ Field S (res (U i))

/-- Any two local attributions restrict to the same set on their overlap (for an empty overlap:
both empty or both nonempty). -/
def PairwiseCompatible (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p)) : Prop :=
  ∀ i j, Field (e i) (resSub (Set.inter_subset_left : U i ∩ U j ⊆ U i)) =
    Field (e j) (resSub (Set.inter_subset_right : U i ∩ U j ⊆ U j))

/-- `G` is admissible and its field at every window is the given local attribution, so every supplied local condition
occurs in some member of `G`.  The empty `G` realizes exactly the family whose local sets are all empty. -/
def Realized (S : Set (∀ p, V p)) (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p))
    (G : Set (∀ p, V p)) : Prop :=
  Agreement.Rejoining.Reconstruction.Realized S (fun i => res (U i)) e G

/-- Every locally attainable, pairwise compatible family is realized by an admissible attribution. -/
def Glue (S : Set (∀ p, V p)) (U : ι → Set P) : Prop :=
  ∀ e : ∀ i, Set (∀ p : U i, V p), LocallyAttainable S U e → PairwiseCompatible U e →
    ∃ G, Realized S U e G

/-- Join dependency (recombination closure): a condition whose every window reading is admissible
agrees with an admissible condition on the union of the windows. -/
def JD (S : Set (∀ p, V p)) (U : ι → Set P) : Prop :=
  ∀ g : ∀ p, V p, (∀ i, res (U i) g ∈ Field S (res (U i))) →
    ∃ s ∈ S, ∀ p, (∃ i, p ∈ U i) → s p = g p

/-! ## Necessity -/

theorem jd_of_glue [Nonempty ι] {S : Set (∀ p, V p)} {U : ι → Set P} (h : Glue S U) :
    JD S U := by
  intro g hg
  obtain ⟨G, hGS, hG⟩ := h (fun i => {res (U i) g})
    (fun i x hx => by rw [Set.mem_singleton_iff.mp hx]; exact hg i)
    (fun i j => by simp only [Cascade.Answer.Field, Set.image_singleton, resSub_res])
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨s, hs, -⟩ := (hG i).superset (Set.mem_singleton _)
  refine ⟨s, hGS hs, ?_⟩
  rintro p ⟨j, hj⟩
  exact congrFun (Set.mem_singleton_iff.mp ((hG j).subset ⟨s, hs, rfl⟩)) ⟨p, hj⟩

theorem glue_not_jd_empty :
    Glue (V := fun _ : Unit => Bool) (∅ : Set (Unit → Bool)) (fun i : Empty => i.elim) ∧
    ¬ JD (V := fun _ : Unit => Bool) (∅ : Set (Unit → Bool)) (fun i : Empty => i.elim) := by
  refine ⟨fun e _ _ => ⟨∅, le_rfl, fun i => i.elim⟩, fun h => ?_⟩
  obtain ⟨s, hs, -⟩ := h (fun _ => true) (fun i => i.elim)
  exact hs

/-! ## Sufficiency on running-intersection orderings -/

/-- Running intersection along the order of `Fin n`: each later window meets the union of the
earlier ones inside a single earlier window. -/
def RunningIntersection {n : ℕ} (U : Fin n → Set P) : Prop :=
  ∀ k : Fin n, 0 < k.val → ∃ m : Fin n, m.val < k.val ∧
    ∀ p ∈ U k, (∃ j : Fin n, j.val < k.val ∧ p ∈ U j) → p ∈ U m

lemma extend_step {n : ℕ} {U : Fin n → Set P} (k m : Fin n)
    (hm : ∀ p ∈ U k, (∃ j : Fin n, j.val < k.val ∧ p ∈ U j) → p ∈ U m) (_hmk : m.val < k.val)
    (g : ∀ p, V p) (y : ∀ p : U k, V p)
    (hyg : resSub (Set.inter_subset_right : U m ∩ U k ⊆ U k) y = res (U m ∩ U k) g) :
    ∃ g' : ∀ p, V p, (∀ j : Fin n, j.val < k.val → res (U j) g' = res (U j) g) ∧
      res (U k) g' = y := by
  classical
  refine ⟨fun p => if h : p ∈ U k then y ⟨p, h⟩ else g p, ?_, ?_⟩
  · intro j hj
    funext ⟨p, hp⟩
    simp only [res]
    split_ifs with h
    · have hpm : p ∈ U m := hm p h ⟨j, hj, hp⟩
      exact congrFun hyg ⟨p, hpm, h⟩
    · rfl
  · funext ⟨p, hp⟩
    simp [res, hp]

lemma extends_to_join {n : ℕ} {S : Set (∀ p, V p)} {U : Fin n → Set P}
    {e : ∀ i, Set (∀ p : U i, V p)} (hRI : RunningIntersection U) (hA : LocallyAttainable S U e)
    (hc : PairwiseCompatible U e) :
    ∀ k ≤ n, ∀ i : Fin n, i.val < k → ∀ x ∈ e i,
      ∃ g : ∀ p, V p, (∀ j : Fin n, j.val < k → res (U j) g ∈ e j) ∧ res (U i) g = x := by
  intro k
  induction k with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro hk i hi x hx
    set K : Fin n := ⟨k, hk⟩ with hK
    -- the step from a point good below `k` and a matching `y ∈ e K`
    have finish : ∀ (m : Fin n), m.val < k →
        (∀ p ∈ U K, (∃ j : Fin n, j.val < K.val ∧ p ∈ U j) → p ∈ U m) →
        ∀ (g : ∀ p, V p), (∀ j : Fin n, j.val < k → res (U j) g ∈ e j) →
        ∀ y ∈ e K, resSub (Set.inter_subset_right : U m ∩ U K ⊆ U K) y = res (U m ∩ U K) g →
        ∃ g' : ∀ p, V p, (∀ j : Fin n, j.val < k + 1 → res (U j) g' ∈ e j) ∧
          (∀ j : Fin n, j.val < k → res (U j) g' = res (U j) g) ∧ res (U K) g' = y := by
      intro m hmk hm g hg y hy hyg
      obtain ⟨g', h1, h2⟩ := extend_step K m hm hmk g y hyg
      refine ⟨g', fun j hj => ?_, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · rw [h1 j hj]; exact hg j hj
      · have : j = K := Fin.ext hj
        subst this; rw [h2]; exact hy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · -- `i` is earlier: extend a point good below `k` across window `K`
      have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le _) hi
      obtain ⟨g, hg, hgx⟩ := ih (Nat.le_of_succ_le hk) i hi x hx
      obtain ⟨m, hmk, hm⟩ := hRI K hk0
      have hgm : res (U m) g ∈ e m := hg m hmk
      have hmem : res (U m ∩ U K) g ∈
          Field (e K) (resSub (Set.inter_subset_right : U m ∩ U K ⊆ U K)) := by
        rw [← hc m K]; exact ⟨_, hgm, rfl⟩
      obtain ⟨y, hy, hyg⟩ := hmem
      obtain ⟨g', hg', hsame, -⟩ := finish m hmk hm g hg y hy hyg
      exact ⟨g', hg', (hsame i hi).trans hgx⟩
    · have hiK : i = K := Fin.ext hi
      subst hiK
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · -- the first window: take an admissible witness
        obtain ⟨s, -, hs⟩ := hA _ hx
        refine ⟨s, fun j hj => ?_, hs⟩
        have : j = K := Fin.ext (by simp [hK]; omega)
        subst this; rw [hs]; exact hx
      · obtain ⟨m, hmk, hm⟩ := hRI K hk0
        have hmem : resSub (Set.inter_subset_right : U m ∩ U K ⊆ U K) x ∈
            Field (e m) (resSub (Set.inter_subset_left : U m ∩ U K ⊆ U m)) := by
          rw [hc m K]; exact ⟨_, hx, rfl⟩
        obtain ⟨z, hz, hzx⟩ := hmem
        obtain ⟨g, hg, hgz⟩ := ih (Nat.le_of_succ_le hk) m hmk z hz
        have hyg : resSub (Set.inter_subset_right : U m ∩ U K ⊆ U K) x = res (U m ∩ U K) g := by
          rw [← hzx, ← hgz]; rfl
        obtain ⟨g', hg', -, h2⟩ := finish m hmk hm g hg x hx hyg
        exact ⟨g', hg', h2⟩

/-- The canonical candidate: admissible conditions all of whose window readings are allowed, the reconstruction
`Reconstruction.R` for the descriptions `res (U i)`.  Local conditions need not all occur in its members
(`CandidateNotRealized.starred_triangle`). -/
def canon (S : Set (∀ p, V p)) (U : ι → Set P) (e : ∀ i, Set (∀ p : U i, V p)) :
    Set (∀ p, V p) :=
  Agreement.Rejoining.Reconstruction.R S (fun i => res (U i)) e

theorem realized_canon_of_jd {n : ℕ} {S : Set (∀ p, V p)} {U : Fin n → Set P}
    (hRI : RunningIntersection U) (hJD : JD S U) (e : ∀ i, Set (∀ p : U i, V p))
    (hA : LocallyAttainable S U e) (hc : PairwiseCompatible U e) :
    Realized S U e (canon S U e) := by
  refine ⟨fun s hs => hs.1, fun i => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hs.2 i
  · intro x hx
    obtain ⟨g, hg, hgx⟩ := extends_to_join hRI hA hc n le_rfl i i.isLt x hx
    obtain ⟨s, hs, hsg⟩ := hJD g (fun j => hA j (hg j j.isLt))
    have hres : ∀ j, res (U j) s = res (U j) g := fun j => funext fun p => hsg p.1 ⟨j, p.2⟩
    exact ⟨s, ⟨hs, fun j => show res (U j) s ∈ e j from (hres j).symm ▸ hg j j.isLt⟩, (hres i).trans hgx⟩

theorem glue_of_jd {n : ℕ} {S : Set (∀ p, V p)} {U : Fin n → Set P}
    (hRI : RunningIntersection U) (hJD : JD S U) : Glue S U :=
  fun e hA hc => ⟨_, realized_canon_of_jd hRI hJD e hA hc⟩

theorem glue_iff_jd {n : ℕ} [NeZero n] {S : Set (∀ p, V p)} {U : Fin n → Set P}
    (hRI : RunningIntersection U) : Glue S U ↔ JD S U :=
  ⟨jd_of_glue, glue_of_jd hRI⟩

theorem realized_canon_univ {n : ℕ} {U : Fin n → Set P} (hRI : RunningIntersection U)
    (e : ∀ i, Set (∀ p : U i, V p)) (hA : LocallyAttainable Set.univ U e)
    (hc : PairwiseCompatible U e) : Realized Set.univ U e (canon Set.univ U e) :=
  realized_canon_of_jd hRI (fun g _ => ⟨g, trivial, fun _ _ => rfl⟩) e hA hc

/-! ## Two windows and the rectangle -/

theorem running_two (U : Fin 2 → Set P) : RunningIntersection U := by
  intro k hk
  refine ⟨0, hk, fun p _ ⟨j, hj, hpj⟩ => ?_⟩
  have : j = 0 := Fin.ext (by have := k.isLt; omega)
  exact this ▸ hpj

theorem glue_iff_jd_two {S : Set (∀ p, V p)} (U : Fin 2 → Set P) : Glue S U ↔ JD S U :=
  glue_iff_jd (running_two U)

theorem jd_iff_rectangle {S : Set (∀ p, V p)} {U : ι → Set P} (hcov : ∀ p, ∃ i, p ∈ U i) :
    JD S U ↔ ∀ g : ∀ p, V p, (∀ i, res (U i) g ∈ Field S (res (U i))) → g ∈ S := by
  constructor
  · intro h g hg
    obtain ⟨s, hs, hsg⟩ := h g hg
    have : s = g := funext fun p => hsg p (hcov p)
    exact this ▸ hs
  · intro h g hg
    exact ⟨g, h g hg, fun _ _ => rfl⟩

/-! ## Overlap-rigid classes glue on any cover -/

/-- Admissible conditions agreeing on any pairwise overlap are equal.  With `i = j` this says that each single window
determines the condition. -/
def OverlapRigid (S : Set (∀ p, V p)) (U : ι → Set P) : Prop :=
  ∀ i j, ∀ s ∈ S, ∀ s' ∈ S, res (U i ∩ U j) s = res (U i ∩ U j) s' → s = s'

theorem glue_of_overlapRigid {S : Set (∀ p, V p)} {U : ι → Set P} (h : OverlapRigid S U) :
    Glue S U := by
  intro e hA hc
  refine ⟨canon S U e, fun s hs => hs.1, fun i => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hs.2 i
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := hA i hx
    refine ⟨s, ⟨hs, fun j => ?_⟩, rfl⟩
    have hmem : res (U i ∩ U j) s ∈
        Field (e j) (resSub (Set.inter_subset_right : U i ∩ U j ⊆ U j)) := by
      rw [← hc i j]; exact ⟨_, hx, rfl⟩
    obtain ⟨y, hy, hys⟩ := hmem
    obtain ⟨s', hs', rfl⟩ := hA j hy
    have : s' = s := h i j s' hs' s hs hys
    subst this; exact hy

theorem realized_of_univ {S : Set (∀ p, V p)} {U : ι → Set P} {i : ι} (h : U i = Set.univ)
    {e : ∀ i, Set (∀ p : U i, V p)} (hA : e i ⊆ Field S (res (U i))) (hc : PairwiseCompatible U e) :
    Realized S U e {s ∈ S | res (U i) s ∈ e i} := by
  have hp : ∀ p, p ∈ U i := fun p => h ▸ trivial
  refine ⟨fun s hs => hs.1, fun j => Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨y, hy, hys⟩ := (hc i j).subset ⟨_, hs.2, rfl⟩
    have : y = res (U j) s := funext fun p => congrFun hys ⟨p, hp p, p.2⟩
    exact Set.mem_of_eq_of_mem this.symm hy
  · intro x hx
    obtain ⟨y, hy, hys⟩ := (hc i j).superset ⟨_, hx, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hA hy
    exact ⟨s, ⟨hs, hy⟩, funext fun p => congrFun hys ⟨p, hp p, p.2⟩⟩

theorem glue_of_univ {S : Set (∀ p, V p)} {U : ι → Set P} {i : ι} (h : U i = Set.univ) : Glue S U :=
  fun _ hA hc => ⟨_, realized_of_univ h (hA i) hc⟩

/-! ## The triangle: three Boolean constituents, windows omitting one each -/

namespace Examples.NoRunningIntersection

/-- Window `i` is everything except constituent `i`: the windows `{1,2}, {0,2}, {0,1}`. -/
def U (i : Fin 3) : Set (Fin 3) := {p | p ≠ i}

abbrev B : Fin 3 → Type := fun _ => Bool

theorem not_running (σ : Fin 3 ≃ Fin 3) : ¬ RunningIntersection (fun k => U (σ k)) := by
  intro h
  obtain ⟨m, hm, hmem⟩ := h 2 (by decide)
  have hm2 : m ≠ 2 := fun e => by subst e; simp at hm
  have hσ : σ m ∈ U (σ 2) := fun e => hm2 (σ.injective e)
  -- the other early window `j` contains `σ m`
  obtain ⟨j, hj, hjm⟩ : ∃ j : Fin 3, j.val < 2 ∧ j ≠ m := by
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
  have := hmem (σ m) hσ ⟨j, hj, fun e => hjm (σ.injective e).symm⟩
  exact this rfl

/-- On each window: the two constituents carry different values. -/
def differ (i : Fin 3) : Set (∀ p : U i, B p) := {x | ∀ p q : U i, p ≠ q → x p ≠ x q}

lemma third (i j : Fin 3) : ∃ r : Fin 3, r ≠ i ∧ r ≠ j := by
  revert i j; decide

lemma overlap_unique (i j p q : Fin 3) (hij : i ≠ j) (hpi : p ≠ i) (hpj : p ≠ j)
    (hqi : q ≠ i) (hqj : q ≠ j) : p = q := by
  revert i j p q; decide

lemma field_univ_full (i : Fin 3) :
    Field (Set.univ : Set (Fin 3 → Bool)) (res (V := B) (U i)) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun x => ⟨fun p => if h : p ∈ U i then x ⟨p, h⟩ else false,
    trivial, funext fun ⟨p, hp⟩ => by simp [res, hp]⟩

lemma differ_overlap_univ (i j : Fin 3) (hij : i ≠ j) (A : Set (Fin 3)) (hAi : A ⊆ U i)
    (hA : ∀ p, p ∈ A ↔ p ≠ i ∧ p ≠ j) :
    Field (differ i) (resSub (V := B) hAi) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨r, hri, hrj⟩ := third i j
  have hz : ∀ a : A, z a ≠ !(z ⟨r, (hA r).2 ⟨hri, hrj⟩⟩) := by
    intro a
    have ha := (hA a.1).1 a.2
    have : a = ⟨r, (hA r).2 ⟨hri, hrj⟩⟩ :=
      Subtype.ext (overlap_unique i j a.1 r hij ha.1 ha.2 hri hrj)
    rw [this]
    generalize z ⟨r, (hA r).2 ⟨hri, hrj⟩⟩ = b
    cases b <;> simp
  refine ⟨fun p => if h : p.1 ≠ j then z ⟨p.1, (hA p.1).2 ⟨p.2, h⟩⟩
    else !(z ⟨r, (hA r).2 ⟨hri, hrj⟩⟩), ?_, ?_⟩
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    have hpi : p ≠ i := hp
    have hqi : q ≠ i := hq
    by_cases hpj : p ≠ j <;> by_cases hqj : q ≠ j
    · exact absurd (Subtype.ext (overlap_unique i j p q hij hpi hpj hqi hqj)) hpq
    · simp only [dif_pos hpj, dif_neg hqj]
      exact hz _
    · simp only [dif_neg hpj, dif_pos hqj]
      exact (hz _).symm
    · exact absurd (Subtype.ext ((not_not.mp hpj).trans (not_not.mp hqj).symm)) hpq
  · funext ⟨p, hp⟩
    have := (hA p).1 hp
    simp [resSub, this.2]

lemma differ_compatible : PairwiseCompatible (V := B) U differ := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · rw [differ_overlap_univ i j hij (U i ∩ U j) Set.inter_subset_left
        (fun p => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩),
      differ_overlap_univ j i (Ne.symm hij) (U i ∩ U j) Set.inter_subset_right
        (fun p => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)]

theorem differ_nonempty (i : Fin 3) : (differ i).Nonempty := by
  have key : ∀ i p q : Fin 3, p ≠ i → q ≠ i → p ≠ q → decide (p = i + 1) ≠ decide (q = i + 1) := by decide
  exact ⟨fun p => decide (p.1 = i + 1), fun p q hpq => key i p.1 q.1 p.2 q.2 fun h => hpq (Subtype.ext h)⟩

theorem differ_no_whole : ¬ ∃ s : Fin 3 → Bool, ∀ i, res (V := B) (U i) s ∈ differ i := by
  rintro ⟨s, hd⟩
  have h12 := hd 0 ⟨1, by simp [U]⟩ ⟨2, by simp [U]⟩
    (fun e => absurd (congrArg Subtype.val e) (by decide))
  have h02 := hd 1 ⟨0, by simp [U]⟩ ⟨2, by simp [U]⟩
    (fun e => absurd (congrArg Subtype.val e) (by decide))
  have h01 := hd 2 ⟨0, by simp [U]⟩ ⟨1, by simp [U]⟩
    (fun e => absurd (congrArg Subtype.val e) (by decide))
  simp only [res] at h12 h02 h01
  revert h12 h02 h01
  cases s 0 <;> cases s 1 <;> cases s 2 <;> decide

theorem full_jd_not_glue :
    JD (V := B) Set.univ U ∧ ¬ Glue (V := B) Set.univ U := by
  refine ⟨fun g _ => ⟨g, trivial, fun _ _ => rfl⟩, fun h => ?_⟩
  obtain ⟨G, -, hG⟩ := h differ
    (fun i => by rw [field_univ_full]; exact Set.subset_univ _) differ_compatible
  obtain ⟨x, hx⟩ := differ_nonempty 0
  obtain ⟨s, hs, -⟩ := (hG 0).superset hx
  exact differ_no_whole ⟨s, fun i => (hG i).subset ⟨s, hs, rfl⟩⟩

/-- The diagonal `{000, 111}`: the constant conditions. -/
def diag : Set (Fin 3 → Bool) := Set.range fun b : Bool => fun _ => b

theorem diag_glue :
    Glue (V := B) diag U ∧ JD (V := B) diag U ∧
      ∀ σ : Fin 3 ≃ Fin 3, ¬ RunningIntersection (fun k => U (σ k)) := by
  have hg : Glue (V := B) diag U := by
    apply glue_of_overlapRigid
    rintro i j _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ he
    obtain ⟨r, hri, hrj⟩ := third i j
    have := congrFun he ⟨r, hri, hrj⟩
    simp only [res] at this
    rw [this]
  exact ⟨hg, jd_of_glue hg, not_running⟩

end Examples.NoRunningIntersection

end Cascade.Form.Glue.Windows.JoinDependency
