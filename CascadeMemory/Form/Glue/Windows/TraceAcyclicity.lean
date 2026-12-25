import CascadeMemory.Form.Glue.Windows.AcyclicWindows
import CascadeMemory.Form.Glue.Windows.DistinctLabels

/-!
# Finite local sets on arbitrary windows

When every local set is finite, a reading that lies in no whole is excluded by finitely many windows, whether or not
the local sets are compatible; with infinite local sets no countable family of windows need suffice
(`DistinctLabels.least_sizes_injective`). For covering windows, any number and any size, every compatible family of
finite local sets is exactly realized iff on each finite set of constituents the traces of the windows can be ordered
with running intersection, iff the graph of constituents that share a window has no induced cycle of length at least 4
and any finitely many, at least two, constituents that share windows in pairs lie in one window. Boolean values are
enough for this. Directed covering windows meet the condition (`ExactRealization.exact_of_finite`).

For finitely many observers, each watching some kinds of event, the same condition on the sets of kinds decides whether
records that agree in pairs always come from one history (`possiblePairsSuffice_iff_traceAcyclic`). For infinitely
many it is not sufficient: observers watching one kind each, all different, meet it, and if each records one event, no
finite history gives all the records (`traceAcyclic_not_possiblePairsSuffice`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.TraceAcyclicity

open Filter JoinDependency ExactRealization ExposingFamilies AcyclicWindows
open Agreement.Rejoining.Factorization (pairwiseCompatible_of_agree)
open FiniteLocalSets (exists_agree exists_limit)
open Histories.JointReturns.CommonHistory (Together)
open Histories.JointReturns.PossibleRecords (exists_order_iff_cliques exists_ring)

variable {P ι : Type} {V : P → Type} {U : ι → Set P} {e : ∀ i, Set (∀ p : U i, V p)}

theorem exists_finite_exposing (hfin : ∀ i, (e i).Finite) {i : ι} {z : ∀ p : U i, V p}
    (h : Exposes U e i z Set.univ) : ∃ J : Finset ι, Exposes U e i z J := by
  by_contra hno
  have hno : ∀ J : Finset ι, ∃ g, res (U i) g = z ∧ ∀ j ∈ (J : Set ι), res (U j) g ∈ e j := by
    simpa only [Exposes, not_exists_not] using hno
  choose g hz hg using hno
  let l : Ultrafilter (Finset ι) := .of atTop
  have hl : (l : Filter (Finset ι)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨w, hw⟩ := exists_limit l hfin g fun j => ⟨fun J => res (U j) (g J), by
    filter_upwards [hl (eventually_ge_atTop {j})] with J hJ using hg J j (hJ (by simp)),
    fun p => Eventually.of_forall fun _ => rfl⟩
  refine h ⟨w, funext fun p => ?_, fun j _ => (hw j).1⟩
  obtain ⟨J, hJ⟩ := ((hw i).2 p).exists
  exact hJ.symm.trans (congrFun (hz J) p)

/-- The trace of the windows on `F` can be ordered with running intersection. -/
def TraceAcyclic (U : ι → Set P) (F : Finset P) : Prop :=
  ∃ (n : ℕ) (σ : Fin n ≃ Set.range fun i => U i ∩ F), RunningIntersection fun k => (σ k : Set P)

theorem exactlyRealized_of_traces (hv : ∀ p, ∃ i, p ∈ U i) (hU : ∀ F, TraceAcyclic U F) (hfin : ∀ i, (e i).Finite)
    (hc : PairwiseCompatible U e) : ExactlyRealized U e := by
  classical
  intro K z hz
  have hne : ∀ p, Nonempty (V p) := fun p =>
    let ⟨i, hi⟩ := hv p; let ⟨w, _⟩ := exists_agree hc i K hz; ⟨w ⟨p, hi⟩⟩
  -- on a finite set the traces carry a compatible family, which running intersection realizes
  have key : ∀ F : Finset P, ∃ g : ∀ p, V p, (∀ p : U K, p.1 ∈ F → g p = z p) ∧
      ∀ i, ∃ y ∈ e i, ∀ p : U i, p.1 ∈ F → y p = g p := fun F => by
    obtain ⟨n, σ, hσ⟩ := hU F
    let t : ∀ k, Set (∀ p : (σ k : Set P), V p) := fun k =>
      {x | ∀ i (h : (σ k : Set P) ⊆ U i), ∃ y ∈ e i, resSub h y = x}
    have ht : ∀ k i (h : (σ k : Set P) ⊆ U i), ∀ y ∈ e i, resSub h y ∈ t k := fun k i h y hy j h' =>
      let ⟨w, hw, hwy⟩ := exists_agree hc j i hy
      ⟨w, hw, funext fun p => hwy p (h' p.2) (h p.2)⟩
    have hs : ∀ k, ∃ i, (σ k : Set P) ⊆ U i := fun k =>
      let ⟨i, hi⟩ := (σ k).2; ⟨i, hi ▸ Set.inter_subset_left⟩
    have hR := realized_canon_univ hσ t
      (fun k x _ => ⟨fun p => if h : p ∈ (σ k : Set P) then x ⟨p, h⟩ else Classical.choice (hne p), trivial,
        funext fun p => by simp [res]⟩)
      (pairwiseCompatible_of_agree fun j k x hx => by
        obtain ⟨i, hi⟩ := hs j
        obtain ⟨i', hi'⟩ := hs k
        obtain ⟨y, hy, rfl⟩ := hx i hi
        obtain ⟨w, hw, hwy⟩ := exists_agree hc i' i hy
        exact ⟨_, ht k i' hi' w hw, fun p h h' => hwy p (hi' h') (hi h)⟩)
    have hσ' : ∀ i, ∃ k, (σ k : Set P) = U i ∩ F := fun i =>
      ⟨σ.symm ⟨_, i, rfl⟩, by simp⟩
    obtain ⟨k, hk⟩ := hσ' K
    have hkK : (σ k : Set P) ⊆ U K := hk ▸ Set.inter_subset_left
    obtain ⟨g, hg, hgz⟩ := (hR.2 k).superset (ht k K hkK z hz)
    refine ⟨g, fun p hp => congrFun hgz ⟨p, hk.superset ⟨p.2, hp⟩⟩, fun i => ?_⟩
    obtain ⟨m, hm⟩ := hσ' i
    obtain ⟨y, hy, h⟩ := hg.2 m i (hm ▸ Set.inter_subset_left)
    exact ⟨y, hy, fun p hp => congrFun h ⟨p, hm.superset ⟨p.2, hp⟩⟩⟩
  choose g hgz y hy hyg using key
  let l : Ultrafilter (Finset P) := .of atTop
  have hl : (l : Filter (Finset P)) ≤ atTop := Ultrafilter.of_le _
  have mem : ∀ p, ∀ᶠ F in (l : Filter (Finset P)), p ∈ F := fun p => by
    filter_upwards [hl (eventually_ge_atTop {p})] with F hF using hF (by simp)
  obtain ⟨w, hw⟩ := exists_limit l hfin g fun i => ⟨fun F => y F i, Eventually.of_forall fun F => hy F i, fun p => by
    filter_upwards [mem p] with F hF using hyg F i p hF⟩
  refine ⟨w, fun i => (hw i).1, funext fun p => ?_⟩
  obtain ⟨F, hF, hp⟩ := (((hw K).2 p).and (mem p)).exists
  exact hF.symm.trans (hgz F p hp)

theorem traceAcyclic_of_realized
    (h : ∀ e : ∀ i, Set (U i → Bool), PairwiseCompatible (V := fun _ => Bool) U e → (∀ i, (e i).Finite) →
      ExactlyRealized (V := fun _ => Bool) U e) (F : Finset P) : TraceAcyclic U F := by
  classical
  by_contra hno
  let T : (Set.range fun i => U i ∩ F) → Set P := Subtype.val
  have : Finite (Set.range fun i => U i ∩ (F : Set P)) :=
    (F.finite_toSet.finite_subsets.subset (by rintro _ ⟨i, rfl⟩; exact Set.inter_subset_right)).to_subtype
  obtain ⟨K, c, o, s, t, hr⟩ := exists_ring (A := fun i p => p ∈ T i) hno
  refine not_glue_of_ring (V := fun _ => Bool) hr fun e _ hc => ?_
  let τ : ι → Set.range fun i => U i ∩ F := fun i => ⟨_, i, rfl⟩
  -- readings that the traces allow, and `false` off `F`
  let ext : ∀ i, (T (τ i) → Bool) → U i → Bool := fun i x p => if h : p.1 ∈ F then x ⟨p, p.2, h⟩ else false
  have hext : ∀ i x, resSub (V := fun _ => Bool) (Set.inter_subset_left : U i ∩ F ⊆ U i) (ext i x) = x := fun i x =>
    funext fun p => dif_pos p.2.2
  have hreal := h (fun i => ext i '' e (τ i)) (pairwiseCompatible_of_agree fun i j => by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := exists_agree hc (τ j) (τ i) hx
    refine ⟨_, ⟨y, hy, rfl⟩, fun p hi hj => ?_⟩
    by_cases hp : p ∈ F
    · simpa [ext, hp, T, τ] using hyx p ⟨hj, hp⟩ ⟨hi, hp⟩
    · simp [ext, hp]) fun i => by
      have : Finite (T (τ i)) := (F.finite_toSet.subset Set.inter_subset_right).to_subtype
      exact (Set.toFinite _).image _
  refine Agreement.Rejoining.Factorization.realized_univ_iff_exactlyRealized.2 ?_
  rintro ⟨_, i, rfl⟩ z hz
  obtain ⟨g, hg, hgz⟩ := hreal i _ ⟨z, hz, rfl⟩
  have back : ∀ j x, ext j x = res (U j) g → res (T (τ j)) g = x := fun j x h =>
    (congrArg (resSub (V := fun _ => Bool) (Set.inter_subset_left : U j ∩ F ⊆ U j)) h).symm.trans (hext j x)
  refine ⟨g, ?_, back i z hgz.symm⟩
  rintro ⟨_, j, rfl⟩
  obtain ⟨x, hx, hxg⟩ := hg j
  exact (back j x hxg).symm ▸ hx

theorem traceAcyclic_iff_cliques : (∀ F, TraceAcyclic U F) ↔
    (∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g Together fun i p => p ∈ U i)) ∧
      ∀ K : Finset P, (K : Set P).Nontrivial → (Together fun i p => p ∈ U i).IsClique K → ∃ i, ↑K ⊆ U i := by
  classical
  let T : ∀ F : Finset P, (Set.range fun i => U i ∩ F) → P → Prop := fun F s p => p ∈ s.1
  have hT : ∀ F x y, (Together (T F)).Adj x y ↔ x ∈ F ∧ y ∈ F ∧ (Together fun i p => p ∈ U i).Adj x y := by
    intro F x y
    simp only [Together, T, Subtype.exists, Set.mem_range, exists_prop, exists_exists_eq_and, Set.mem_inter_iff,
      Finset.mem_coe]
    tauto
  have hfin : ∀ F : Finset P, Finite (Set.range fun i => U i ∩ (F : Set P)) := fun F =>
    (F.finite_toSet.finite_subsets.subset (by rintro _ ⟨i, rfl⟩; exact Set.inter_subset_right)).to_subtype
  have hF : ∀ F, TraceAcyclic U F ↔ _ := fun F => exists_order_iff_cliques (A := T F)
  simp only [hF]
  constructor
  · refine fun h => ⟨fun n hn => ⟨fun c => ?_⟩, fun K hK hcl => ?_⟩
    · refine ((h (Finset.univ.image c)).1 n hn).false ⟨c.toEmbedding, fun {a b} => ?_⟩
      rw [hT]
      simp
    · obtain ⟨⟨_, i, rfl⟩, hi⟩ := (h K).2 K hK fun x hx y hy hxy => (hT K x y).2 ⟨hx, hy, hcl hx hy hxy⟩
      exact ⟨i, fun x hx => (hi x hx).1⟩
  · refine fun h F => ⟨fun n hn => ⟨fun c => (h.1 n hn).false ⟨c.toEmbedding, fun {a b} => ?_⟩⟩, fun K hK hcl => ?_⟩
    · -- each vertex of the cycle lies on an edge, so in `F`
      have hmem : ∀ a, c a ∈ F := fun a => by
        have : NeZero n := ⟨by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        exact ((hT F _ _).1 (c.map_rel_iff.2 (show (SimpleGraph.cycleGraph (m + 2)).Adj a (a + 1) by
          simp [SimpleGraph.cycleGraph_adj]))).1
      rw [← c.map_rel_iff]
      exact ((hT F _ _).trans (by simp [hmem])).symm
    · have hKF : K ⊆ F := fun x hx => by
        obtain ⟨y, hy, hxy⟩ := hK.exists_ne x
        exact ((hT F x y).1 (hcl hx hy hxy.symm)).1
      lift K to Finset P using F.finite_toSet.subset hKF
      obtain ⟨i, hi⟩ := h.2 K hK fun x hx y hy hxy => ((hT F x y).1 (hcl hx hy hxy)).2.2
      exact ⟨⟨_, i, rfl⟩, fun x hx => ⟨hi hx, hKF hx⟩⟩

theorem finite_exact_iff_traceAcyclic (hv : ∀ p, ∃ i, p ∈ U i) :
    (∀ (V : P → Type) (e : ∀ i, Set (∀ p : U i, V p)), PairwiseCompatible U e → (∀ i, (e i).Finite) →
      ExactlyRealized U e) ↔ ∀ F, TraceAcyclic U F :=
  ⟨fun h => traceAcyclic_of_realized (h fun _ => Bool), fun h _ _ hc hfin => exactlyRealized_of_traces hv h hfin hc⟩

section Observers

open Histories.JointReturns PossibleRecords OrderedCuts

theorem possiblePairsSuffice_iff_traceAcyclic {L ι : Type} {A : ι → L → Prop} [∀ i, DecidablePred (A i)] [Finite ι] :
    PossiblePairsSuffice A ↔ ∀ F : Finset L, TraceAcyclic (fun i => {x | A i x}) F := by
  classical
  rw [possiblePairsSuffice_iff_cliques, traceAcyclic_iff_cliques]
  refine and_congr_right fun _ => ⟨fun h K hK hc => h K hK hc, fun h K hK hc => ?_⟩
  by_contra! hn
  choose x hx hxA using hn
  obtain ⟨a, ha, b, hb, hab⟩ := hK
  have hf : (insert a (insert b (Set.range x))).Finite := ((Set.finite_range x).insert b).insert a
  have hs : insert a (insert b (Set.range x)) ⊆ K := by
    rintro _ (rfl | rfl | ⟨i, rfl⟩); exacts [ha, hb, hx i]
  obtain ⟨i, hi⟩ := h hf.toFinset (by simpa using ⟨a, by simp, b, by simp, hab⟩) (by simpa using hc.subset hs)
  exact hxA i (hi (by simp))

theorem traceAcyclic_not_possiblePairsSuffice : let A : ℕ → ℕ → Prop := fun i x => x = i
    (∀ F : Finset ℕ, TraceAcyclic (fun i => {x | A i x}) F) ∧
    ((∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g Together A)) ∧
      ∀ K : Set ℕ, K.Nontrivial → (Together A).IsClique K → ∃ i, ∀ x ∈ K, A i x) ∧
    ¬ PossiblePairsSuffice A := by
  intro A
  have none (x y : ℕ) : ¬ (Together A).Adj x y := fun ⟨h, i, a, b⟩ => h (a.trans b.symm)
  have cyc : ∀ n ≥ 4, IsEmpty (SimpleGraph.cycleGraph n ↪g Together A) := fun n hn => ⟨fun f => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact none _ _ (f.map_rel_iff.2 (show (SimpleGraph.cycleGraph (m + 2)).Adj 0 1 by
      simp [SimpleGraph.cycleGraph_adj]))⟩
  refine ⟨traceAcyclic_iff_cliques.2 ⟨cyc, fun K ⟨a, ha, b, hb, h⟩ hc => (none _ _ (hc ha hb h)).elim⟩,
    ⟨cyc, fun K ⟨a, ha, b, hb, h⟩ hc => (none _ _ (hc ha hb h)).elim⟩, fun h => ?_⟩
  obtain ⟨w, -, hw⟩ := h (fun i => {[i]}) (by rintro i _ rfl x hx; simpa [A] using hx) (by
    rintro i j _ rfl
    refine ⟨[j], rfl, ?_⟩
    by_cases e : i = j
    · subst e; rfl
    · simp [proj, A, e, Ne.symm e]) 0 [0] rfl
  refine Set.infinite_univ (w.toFinset.finite_toSet.subset fun i _ => ?_)
  have : i ∈ proj (A i) w := by rw [show _ = [i] from hw i]; simp
  simpa using ((mem_proj _).1 this).1

end Observers

end Cascade.Form.Glue.Windows.TraceAcyclicity
