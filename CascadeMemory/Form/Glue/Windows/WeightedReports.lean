import CascadeMemory.Agreement.Rejoining.RealizationCriteria
import Mathlib.Data.Finsupp.Order

/-!
# Reports that weigh the local conditions

The conditions on each window carry weights, finitely many of them not zero, and marginals agree on overlaps.

**Nonnegative weights.**  The weights are nonnegative reals, natural numbers, or elements of any other linearly
ordered cancellative monoid, not trivial, in which `a ≤ b` iff `b` is `a` plus something.  If a carrier glues sets of
local conditions over finitely many windows, then it glues weights (`weightsGlue_of_glue`).  Over at least one window
gluing weights still needs the join dependency (`jd_of_weightsGlue`); on a nonempty running-intersection order the
join dependency decides both.  In general a carrier can glue all weights and not all sets
(`weightsGlue_without_glue`).

For any nonempty family of windows, finite or not, weights glue iff the join dependency holds and the same weights glue
when every combination of values is allowed (`weightsGlue_iff_jd_and_free`).  For this, and for the join dependency, it
is enough that no two weights other than zero add up to zero.

Sets of local conditions can be realized while weights on them have no common whole: on the three pairs of three bits,
with weight `m ≠ 0` on equal and `3 • m` on different values, all marginals agree and every local condition has weight
(`supports_realized_without_law`).  The weights here also cancel, that is `a + c = b + c` only for `a = b`, and need no
order.  Without cancelling the example can fail: in `{0, 1, 2}` with sums cut off at `2`, for `m = 2`, weight `2` on all
eight conditions is a common whole.

**Supports.**  In the words of SRC-0187 (arXiv 1102.0264v7), finitely many places are measurements, a window is a
context and probabilities with agreeing marginals are an empirical model `e`.  Of the sets `(w i).support`,
`canon Set.univ U` is the set `S_e` there; the model is strongly contextual when it is empty (p. 18), which says that a
constraint satisfaction problem with the supports as constraints has no solution (p. 20).  The supports extend over the
Booleans when some set is `Realized` in the full product.
`Cascade.Form.Glue.Windows.WeightedReports.supports_realized_without_law` is another example of what the Bell model
shows there (p. 14): the supports extend and the probabilities do not.

**Weights with negatives.**  If the weights form a group, agreeing marginals are enough on the full product, for any
finitely many windows (`weightsGlue_univ_of_addCommGroup`).  So it is the sign that makes a cycle of windows an
obstruction (`AcyclicWindows.weightsGlue_univ_iff`).  For real weights of total one, finitely many places and one
finite set of values, `Cascade.Form.Glue.Windows.WeightedReports.weightsGlue_univ_of_addCommGroup` is Theorem 5.5 of
SRC-0187 (arXiv 1102.0264v7, p. 16), restated there as one half of Theorem 5.9 (p. 18).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.WeightedReports

open Cascade.Answer JoinDependency
open Agreement.Rejoining.Factorization (pairwiseCompatible_of_agree)
open FiniteLocalSets (exists_agree)

variable {P ι : Type} {V : P → Type} {S : Set (∀ p, V p)} {U : ι → Set P}
variable {M : Type} [AddCommMonoid M]

/-- The weights of any two windows have the same marginal on the overlap. -/
def MarginalsAgree (U : ι → Set P) (w : ∀ i, (∀ p : U i, V p) →₀ M) : Prop :=
  ∀ i j, (w i).mapDomain (resSub (Set.inter_subset_left : U i ∩ U j ⊆ U i)) =
    (w j).mapDomain (resSub (Set.inter_subset_right : U i ∩ U j ⊆ U j))

variable (M) in
/-- Finitely supported weights on local conditions attainable in `S`, with agreeing marginals, are the marginals of
weights on `S`.  With `M = ℝ≥0` these are probabilities up to scale, with `M = ℕ` they are counts. -/
def WeightsGlue (S : Set (∀ p, V p)) (U : ι → Set P) : Prop :=
  ∀ w : ∀ i, (∀ p : U i, V p) →₀ M, LocallyAttainable S U (fun i => (w i).support) → MarginalsAgree U w →
    ∃ W : (∀ p, V p) →₀ M, ↑W.support ⊆ S ∧ ∀ i, W.mapDomain (res (U i)) = w i

theorem mapDomain_apply_of_fintype {α β : Type} [Fintype α] [DecidableEq β] (F : α →₀ M) (f : α → β) (y : β) :
    F.mapDomain f y = ∑ x, if f x = y then F x else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem weightsGlue_univ_of_addCommGroup {M : Type} [AddCommGroup M] [Finite ι] :
    WeightsGlue (V := V) M Set.univ U := by
  classical
  have := Fintype.ofFinite ι
  intro w hA hc
  by_cases h0 : ∀ i, w i = 0
  · exact ⟨0, by simp, fun i => by simp [h0 i]⟩
  -- a reading with weight gives a value at every place
  push Not at h0
  obtain ⟨i₀, h0⟩ := h0
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 h0
  obtain ⟨b, -⟩ := hA i₀ hx
  suffices h : ∀ s : Finset ι, ∃ W : (∀ p, V p) →₀ M, ∀ i ∈ s, W.mapDomain (res (U i)) = w i by
    obtain ⟨W, hW⟩ := h Finset.univ
    exact ⟨W, Set.subset_univ _, fun i => hW i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert k s hk ih =>
    obtain ⟨W, hW⟩ := ih
    -- put what is missing on `U k` on readings with fixed values elsewhere
    let ext : (∀ p : U k, V p) → ∀ p, V p := fun x p => if h : p ∈ U k then x ⟨p, h⟩ else b p
    let d := w k - W.mapDomain (res (U k))
    refine ⟨W + d.mapDomain ext, fun i hi => ?_⟩
    rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp]
    by_cases hik : i = k
    · subst hik
      rw [show res (V := V) (U i) ∘ ext = id by funext x p; simp [res, ext, p.2], Finsupp.mapDomain_id]
      simp [d]
    -- its marginal on what `U k` shares with an earlier window is zero
    · have his : i ∈ s := (Finset.mem_insert.1 hi).resolve_left hik
      let ext' : (∀ p : ↥(U i ∩ U k), V p) → ∀ p : U i, V p :=
        fun x p => if h : p.1 ∈ U k then x ⟨p, p.2, h⟩ else b p
      have h0 : d.mapDomain (resSub (Set.inter_subset_right : U i ∩ U k ⊆ U k)) = 0 := by
        have := map_sub (Finsupp.mapDomain.addMonoidHom (M := M)
          (resSub (V := V) (Set.inter_subset_right : U i ∩ U k ⊆ U k))) (w k) (W.mapDomain (res (U k)))
        refine this.trans (sub_eq_zero.2 ((hc i k).symm.trans ?_))
        rw [← hW i his, ← Finsupp.mapDomain_comp]
        exact Finsupp.mapDomain_comp (M := M) (f := res (U k)) (g := resSub Set.inter_subset_right)
      have : res (V := V) (U i) ∘ ext = ext' ∘ resSub (Set.inter_subset_right : U i ∩ U k ⊆ U k) := rfl
      rw [this, Finsupp.mapDomain_comp, h0, Finsupp.mapDomain_zero, add_zero, hW i his]

section Positive

variable [Subsingleton (AddUnits M)]

theorem compatible_support {w : ∀ i, (∀ p : U i, V p) →₀ M} (h : MarginalsAgree U w) :
    PairwiseCompatible U fun i => ((w i).support : Set (∀ p : U i, V p)) := fun i j => by
  classical
  have := congrArg (fun x : (∀ p : ↥(U i ∩ U j), V p) →₀ M => (x.support : Set (∀ p : ↥(U i ∩ U j), V p))) (h i j)
  simp only [Finsupp.mapDomain_support_of_subsingletonAddUnits, Finset.coe_image] at this
  exact this

theorem jd_of_weightsGlue [Nontrivial M] [Nonempty ι] (h : WeightsGlue M S U) : JD S U := by
  classical
  intro g hg
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have single {i x} (hx : x ∈ (Finsupp.single (res (U i) g) m).support) : x = res (U i) g := by
    simpa using Finsupp.support_single_subset hx
  obtain ⟨W, hW, hw⟩ := h (fun i => .single (res (U i) g) m) (fun i x hx => single hx ▸ hg i)
    fun i j => by simp only [Finsupp.mapDomain_single, resSub_res]
  have hr i {s} (hs : s ∈ W.support) : res (U i) s = res (U i) g :=
    single (by rw [← hw i, Finsupp.mapDomain_support_of_subsingletonAddUnits]; exact Finset.mem_image_of_mem _ hs)
  obtain ⟨s, hs⟩ : W.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hm (Finsupp.single_eq_zero.1 (hw (Classical.arbitrary ι)).symm)
  exact ⟨s, hW hs, fun p ⟨i, hi⟩ => congrFun (hr i hs) ⟨p, hi⟩⟩

theorem weightsGlue_iff_jd_and_free [Nontrivial M] [Nonempty ι] : WeightsGlue M S U ↔ JD S U ∧
    ∀ w : ∀ i, (∀ p : U i, V p) →₀ M, LocallyAttainable S U (fun i => (w i).support) → MarginalsAgree U w →
      ∃ W : (∀ p, V p) →₀ M, ∀ i, W.mapDomain (res (U i)) = w i := by
  classical
  refine ⟨fun h => ⟨jd_of_weightsGlue h, fun w hA hc => (h w hA hc).imp fun _ => And.right⟩,
    fun ⟨hj, hf⟩ w hA hc => ?_⟩
  obtain ⟨W, hW⟩ := hf w hA hc
  -- move the weight of each `g` to a member of `S` with the same readings
  have key : ∀ g, ∃ s, g ∈ W.support → s ∈ S ∧ ∀ i, res (U i) s = res (U i) g := fun g => by
    by_cases hg : g ∈ W.support
    · obtain ⟨s, hs, h⟩ := hj g fun i => hA i (show _ ∈ (w i).support by
        rw [← hW i, Finsupp.mapDomain_support_of_subsingletonAddUnits]; exact Finset.mem_image_of_mem _ hg)
      exact ⟨s, fun _ => ⟨hs, fun i => funext fun p => h p ⟨i, p.2⟩⟩⟩
    · exact ⟨g, fun h => absurd h hg⟩
  choose f hf using key
  refine ⟨W.mapDomain f, fun s hs => ?_, fun i => ?_⟩
  · rw [Finsupp.mapDomain_support_of_subsingletonAddUnits] at hs
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hs
    exact (hf g hg).1
  · rw [← Finsupp.mapDomain_comp, ← hW i]
    exact Finsupp.mapDomain_congr fun g hg => (hf g hg).2 i

local instance (i : Fin 3) : DecidablePred (· ∈ JoinDependency.Examples.NoRunningIntersection.U i) :=
  fun p => inferInstanceAs (Decidable (p ≠ i))

open JoinDependency.Examples.NoRunningIntersection (B) in
theorem supports_realized_without_law [Nontrivial M] [IsCancelAdd M] :
    let U := JoinDependency.Examples.NoRunningIntersection.U
    ∃ w : ∀ i, (∀ p : U i, B p.1) →₀ M, MarginalsAgree (V := B) U w ∧
      Realized (V := B) Set.univ U (fun i => (w i).support) Set.univ ∧
      ¬ ∃ W : (∀ p, B p) →₀ M, ∀ i, W.mapDomain (res (V := B) (U i)) = w i := by
  intro U
  -- weight `m` on equal and `3 • m` on different values: every whole has two equal values, so the `2 • m` that each of
  -- the three windows gives to equal values would add up to the total weight `8 • m` and more
  classical
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let eq i (x : ∀ p : U i, B p) : Bool := decide (∀ p q, x p = x q)
  let n i (x : ∀ p : U i, B p) : ℕ := if eq i x then 1 else 3
  let w i : (∀ p : U i, B p.1) →₀ M := Finsupp.equivFunOnFinite.symm fun x => n i x • m
  have count : ∀ i b, (∑ x, if eq i x = b then n i x else 0) = if b then 2 else 6 := by decide +kernel
  have two : ∀ s, ∃ i, eq i (res (V := B) (U i) s) = true := by decide +kernel
  have hw {β : Type} [DecidableEq β] i (f : (∀ p : U i, B p.1) → β) (y : β) :
      (w i).mapDomain f y = (∑ x, if f x = y then n i x else 0) • m := by
    simp only [mapDomain_apply_of_fintype, w, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_smul, ite_smul, zero_smul]
  refine ⟨w, fun i j => ?_, ⟨subset_rfl, fun i => ?_⟩, fun ⟨W, hW⟩ => ?_⟩
  · ext y
    rw [hw, hw]
    congr 1
    revert i j y
    decide +kernel
  · refine Set.Subset.antisymm (fun x _ => ?_) fun x _ => ?_
    · refine Finsupp.mem_support_iff.2 fun h => hm ?_
      have : n i x • m = 0 := h
      dsimp only [n] at this
      split at this <;> simpa [succ_nsmul] using this
    · exact ⟨fun p => if h : p ∈ U i then x ⟨p, h⟩ else false, trivial, funext fun p => dite_eq_left p.2⟩
  · have part i (b : Bool) : ∑ s, (if eq i (res (V := B) (U i) s) = b then W s else 0) = (if b then 2 else 6) • m := by
      have := hw i (eq i) b
      rw [← hW i, ← Finsupp.mapDomain_comp, mapDomain_apply_of_fintype] at this
      refine this.trans (congrArg (· • m) (count i b))
    have total : ∑ s, W s = 8 • m := by
      rw [show 8 • m = 2 • m + 6 • m by rw [← add_nsmul]]
      refine .trans ?_ (congrArg₂ (· + ·) (part 0 true) (part 0 false))
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by cases eq 0 (res (V := B) (U 0) s) <;> simp
    let c s := (Finset.univ.filter fun i => eq i (res (V := B) (U i) s) = true).card
    have six : 6 • m = 8 • m + ∑ s, (c s - 1) • W s := calc
      6 • m = ∑ s, ∑ i, (if eq i (res (V := B) (U i) s) = true then W s else 0) := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => part i true]
        simp [← mul_nsmul]
      _ = ∑ s, (W s + (c s - 1) • W s) := Finset.sum_congr rfl fun s _ => by
        obtain ⟨i, hi⟩ := two s
        have : 1 ≤ c s := Finset.card_pos.2 ⟨i, by simpa using hi⟩
        rw [← Finset.sum_filter, Finset.sum_const, ← succ_nsmul', Nat.sub_add_cancel this]
      _ = _ := by rw [Finset.sum_add_distrib, total]
    rw [show 8 • m = 6 • m + 2 • m by rw [← add_nsmul], add_assoc, left_eq_add] at six
    exact hm (by simpa [two_nsmul] using (add_eq_zero.1 six).1)

end Positive

variable [LinearOrder M] [CanonicallyOrderedAdd M] [IsOrderedCancelAddMonoid M]

theorem weightsGlue_of_whole [Finite ι] (h : ∀ e, LocallyAttainable S U e → PairwiseCompatible U e →
    (∃ i, (e i).Nonempty) → (canon S U e).Nonempty) : WeightsGlue M S U := by
  classical
  have := Fintype.ofFinite ι
  intro w
  induction hn : ∑ i, (w i).support.card using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  subst hn
  intro hA hc
  by_cases h0 : ∀ i, w i = 0
  · exact ⟨0, by simp, fun i => by simp [h0 i]⟩
  push Not at h0
  obtain ⟨i₀, h0⟩ := h0
  obtain ⟨g, hg, hgw⟩ := h _ hA (compatible_support hc) ⟨i₀, by simpa using h0⟩
  -- take away from every window the least weight that a reading of `g` has
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => w i (res (U i) g)) ⟨i₀, Finset.mem_univ _⟩
  set m := w k (res (U k) g)
  choose d hd using fun i => exists_add_of_le (hk i (Finset.mem_univ _))
  let w' i := (w i).update (res (U i) g) (d i)
  have hw i : w' i + .single (res (U i) g) m = w i := by
    ext x
    by_cases hx : x = res (U i) g
    · subst hx
      simpa [w', add_comm] using (hd i).symm
    · simp [w', hx]
  have hs i : (w' i).support ⊆ (w i).support := fun x hx => by
    rw [Finsupp.mem_support_iff] at hx ⊢
    intro h
    rw [← hw i, Finsupp.add_apply] at h
    exact hx (add_eq_zero.1 h).1
  obtain ⟨W, hW, hWw⟩ := ih _ (Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hs i)) ⟨k, Finset.mem_univ _,
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hs k)).2 ⟨_, hgw k, by simpa [w', m] using (hd k).symm⟩)⟩) w'
    rfl (fun i => subset_trans (hs i) (hA i)) fun i j => by
      have := hc i j
      rw [← hw i, ← hw j, Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single] at this
      exact add_right_cancel this
  refine ⟨W + .single g m, fun s hs => ?_, fun i => ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hs) with h | h
    · exact hW h
    · obtain rfl : s = g := by simpa using Finsupp.support_single_subset h
      exact hg
  · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hWw, hw]

theorem weightsGlue_of_glue [Finite ι] (h : Glue S U) : WeightsGlue M S U :=
  weightsGlue_of_whole fun e hA hc ⟨i, _, hx⟩ => by
    obtain ⟨G, hGS, hG⟩ := h e hA hc
    obtain ⟨s, hs, -⟩ := (hG i).superset hx
    exact ⟨s, hGS hs, fun j => (hG j).subset ⟨s, hs, rfl⟩⟩

open JoinDependency.Examples.NoRunningIntersection (B) in
theorem weightsGlue_without_glue :
    let U := JoinDependency.Examples.NoRunningIntersection.U
    let S : Set (Fin 3 → Bool) :=
      Set.range ![![false, false, false], ![false, true, true], ![true, false, false]]
    WeightsGlue (V := B) M S U ∧ ¬ Glue (V := B) S U := by
  intro U S
  let s : Fin 3 → Fin 3 → Bool := ![![false, false, false], ![false, true, true], ![true, false, false]]
  constructor
  · refine weightsGlue_of_whole fun e hA hc ⟨i, x, hx⟩ => ?_
    classical
    have key : ∀ A : Fin 3 → Fin 3 → Bool, (∃ i a, A i a) →
        (∀ i j a, A i a → ∃ b, A j b ∧ ∀ p, p ≠ i → p ≠ j → s b p = s a p) → ∃ a, ∀ i, ∃ b, A i b ∧
          ∀ p, p ≠ i → s b p = s a p := by decide +kernel
    obtain ⟨a, rfl⟩ : ∃ a, res (V := B) (U i) (s a) = x := by
      obtain ⟨_, ⟨a, rfl⟩, h⟩ := hA i hx
      exact ⟨a, h⟩
    obtain ⟨a, ha⟩ := key (fun i a => decide (res (V := B) (U i) (s a) ∈ e i)) ⟨i, a, by simpa⟩ fun i j a ha => by
      obtain ⟨y, hy, hya⟩ := exists_agree hc j i (of_decide_eq_true ha)
      obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hA j hy
      exact ⟨b, decide_eq_true hy, fun p hi hj => hya p hj hi⟩
    refine ⟨s a, ⟨a, rfl⟩, fun i => ?_⟩
    obtain ⟨b, hb, h⟩ := ha i
    show res (V := B) (U i) (s a) ∈ e i
    exact (funext fun p => h p p.2 : res (V := B) (U i) (s b) = res (U i) (s a)) ▸ of_decide_eq_true hb
  · -- only on the window `{0, 1}` are the values of the first point left out
    intro h
    obtain ⟨G, hGS, hG⟩ := h (fun i => {x | ∃ a, (i = 2 → a ≠ 0) ∧ res (U i) (s a) = x})
      (fun i x ⟨a, _, h⟩ => ⟨s a, ⟨a, rfl⟩, h⟩) (pairwiseCompatible_of_agree fun i j => by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨b, hb, h⟩ : ∃ b, (j = 2 → b ≠ 0) ∧ ∀ p, p ≠ i → p ≠ j → s b p = s a p := by
          revert i j a; decide
        exact ⟨_, ⟨b, hb, rfl⟩, fun p hi hj => h p hi hj⟩)
    obtain ⟨_, hg, h0⟩ := (hG 1).superset ⟨0, by decide, rfl⟩
    obtain ⟨a, rfl⟩ := hGS hg
    obtain ⟨b, hb, h1⟩ := (hG 2).subset ⟨_, hg, rfl⟩
    have key : ∀ a b, (∀ p, p ≠ 1 → s a p = s 0 p) → b ≠ 0 → ¬ ∀ p, p ≠ 2 → s b p = s a p := by decide
    exact key a b (fun p hp => congrFun h0 ⟨p, hp⟩) (hb rfl) fun p hp => congrFun h1 ⟨p, hp⟩

end Cascade.Form.Glue.Windows.WeightedReports
