import CascadeMemory.Organization.ProductMeaning.NestedComparison

/-!
# A classification by perspectives as a nesting of depth one

When every class is tagged with an existing perspective, the translation `NestedComparison.toN` keeps the root's meaning
(`root_meaning_iff`), whatever the listing and the overlaps, and its `NoShare` is `OnePersp` (`noShare_iff`).  If
moreover no bearer is listed twice, it is well formed iff `Spec.prodOrg` is (`toN_wellFormed_eq`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ProductMeaning.NestedComparison
open Cascade.FinHigraph _root_.Organization.CellGen NestedClassification
variable {S : Spec}

theorem kind_eq (i : ℕ) : (toN S).kind i = if i = 0 then .asp else if i ≤ S.np then .cls else .leaf := rfl

theorem par_eq (hT : S.WellTagged) {j : ℕ} (hj : j < (toN S).m) :
    (toN S).par j = if j ≤ S.np then 0 else 1 + S.ks.getD (j - 1 - S.np) 0 := by
  have := hT (j - 1 - S.np)
  simp only [toN] at hj
  simp only [NSpec.par, toN]
  split_ifs <;> first | rfl | omega

theorem tkids_root (hT : S.WellTagged) : (toN S).tkids 0 = (List.range S.np).map (1 + ·) := by
  have h : ∀ j ∈ List.range (toN S).m, (j != 0 && (toN S).par j == 0) = (j != 0 && decide (j ≤ S.np)) := by
    intro j hj
    rw [par_eq hT (List.mem_range.1 hj)]
    split_ifs with h <;> simp [h]
  rw [NSpec.tkids, List.filter_congr h, show (toN S).m = 1 + S.np + S.K from rfl, List.range_add, List.range_add]
  have h1 : ∀ l : List ℕ, (l.map fun x => 1 + S.np + x).filter (fun j => j != 0 && decide (j ≤ S.np)) = [] := by
    intro l; simp [List.filter_eq_nil_iff]; omega
  have h2 : ((List.range S.np).map (1 + ·)).filter (fun j => j != 0 && decide (j ≤ S.np)) =
      (List.range S.np).map (1 + ·) := by
    simp [List.filter_eq_self]; omega
  simp only [List.filter_append, h1, h2]; simp

theorem mem_tkids_persp (hT : S.WellTagged) {p j : ℕ} :
    j ∈ (toN S).tkids (1 + p) ↔ ∃ k < S.K, S.ks.getD k 0 = p ∧ j = 1 + S.np + k := by
  rw [NSpec.mem_tkids]
  constructor
  · rintro ⟨hj, h0, h⟩
    rw [par_eq hT hj] at h
    simp only [toN] at hj
    split_ifs at h with hn
    · omega
    · exact ⟨j - 1 - S.np, by omega, by omega, by omega⟩
  · rintro ⟨k, hk, h, rfl⟩
    have hj : 1 + S.np + k < (toN S).m := by simp only [toN]; omega
    refine ⟨hj, by omega, ?_⟩
    rw [par_eq hT hj, if_neg (by omega), show 1 + S.np + k - 1 - S.np = k by omega, h]

theorem test_leaf (k b : ℕ) : (toN S).test (1 + S.np + k) b = S.cls k b := by
  simp only [toN]; congr 1; omega

theorem below_persp (hT : S.WellTagged) {p : ℕ} (hp : p < S.np) (b : ℕ) :
    (toN S).Below (1 + p) b ↔ S.Bearer p b := by
  have hc : (toN S).kind (1 + p) = .cls := by rw [kind_eq, if_neg (by omega), if_pos (by omega)]
  have hm : 1 + p < (toN S).m := by simp only [toN]; omega
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨l, h, hl, hk, ht⟩
    rcases h.cases_head with rfl | ⟨j, ⟨hj, -⟩, h⟩
    · simp [hc] at hk
    rw [NSpec.subN_nonleaf _ hm (by simp [hc]), mem_tkids_persp hT] at hj
    obtain ⟨k, hkK, e, rfl⟩ := hj
    rcases h.cases_head with rfl | ⟨j, ⟨hj, hj'⟩, -⟩
    · exact ⟨k, hkK, e, by rwa [test_leaf] at ht⟩
    · rw [NSpec.subN_leaf _ (by simp only [toN]; omega) (by rw [kind_eq, if_neg (by omega), if_neg (by omega)]),
        NSpec.mem_cells] at hj
      omega
  · rintro ⟨k, hk, e, h⟩
    have hj : 1 + S.np + k < (toN S).m := by simp only [toN]; omega
    refine ⟨_, .single ⟨?_, hj⟩, hj, by rw [kind_eq, if_neg (by omega), if_neg (by omega)], (test_leaf k b).trans h⟩
    rw [NSpec.subN_nonleaf _ hm (by simp [hc])]; exact (mem_tkids_persp hT).2 ⟨k, hk, e, rfl⟩

theorem noShare_iff (hT : S.WellTagged) : (toN S).NoShare ↔ S.OnePersp := by
  constructor
  · intro h b hb p hp p' hp' h1 h2
    by_contra hne
    refine h 0 (by simp only [toN]; omega) rfl (1 + p) ?_ (1 + p') ?_ (by omega) b
      ((below_persp hT hp b).2 ⟨hb, h1⟩) ((below_persp hT hp' b).2 ⟨hb, h2⟩)
    all_goals rw [tkids_root hT]; exact List.mem_map_of_mem (List.mem_range.2 ‹_›)
  · intro h x _ hk y hy z hz hyz b hb hb'
    obtain rfl : x = 0 := by rw [kind_eq] at hk; split_ifs at hk; assumption
    simp only [tkids_root hT, List.mem_map, List.mem_range] at hy hz
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨p', hp', rfl⟩ := hz
    have h1 := (below_persp hT hp b).1 hb
    exact hyz (by rw [h b h1.1 p hp p' hp' h1.2 ((below_persp hT hp' b).1 hb').2])

theorem toN_wellFormed_eq (hT : S.WellTagged) (hn : S.bs.Nodup) :
    (toN S).org.wellFormed = S.prodOrg.wellFormed := by
  rw [Bool.eq_iff_iff, NSpec.wellFormed_iff, noShare_iff hT, S.prod_wellFormed_iff]
  exact and_iff_right hn

theorem persp_node_meaning (hT : S.WellTagged) {p : ℕ} (hp : p < S.np) {y : Fin (toN S).N} (hy : y.val = 1 + p)
    (v : Value ℕ) : OrdMeans (toN S).H (toN S).μF y v ↔ ∃ b, v = .atom b ∧ S.Bearer p b := by
  rw [NSpec.cls_meaning _ (by rw [hy]; simp only [toN]; omega)
    (by rw [hy, kind_eq, if_neg (by omega), if_pos (by omega)]), hy]
  have hl : ∀ {k}, k < S.K → 1 + S.np + k < (toN S).m := fun h => by simp only [toN]; omega
  have hk : ∀ k, (toN S).kind (1 + S.np + k) = .leaf := fun k => by rw [kind_eq, if_neg (by omega), if_neg (by omega)]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨k, hkK, e, hz⟩ := (mem_tkids_persp hT).1 hz
    obtain ⟨b, rfl, hb, ht⟩ := (NSpec.leaf_meaning _ (hz ▸ hl hkK) (hz ▸ hk k) v).1 h
    exact ⟨b, rfl, hb, k, hkK, e, by rwa [hz, test_leaf] at ht⟩
  · rintro ⟨b, rfl, hb, k, hkK, e, h⟩
    refine ⟨⟨1 + S.np + k, (hl hkK).trans_le (Nat.le_add_right _ _)⟩, (mem_tkids_persp hT).2 ⟨k, hkK, e, rfl⟩, ?_⟩
    exact (NSpec.leaf_meaning _ (hl hkK) (hk k) _).2 ⟨b, rfl, hb, (test_leaf k b).trans h⟩

theorem root_meaning_iff (hT : S.WellTagged) {x : Fin (toN S).N} (hx : x.val = 0) (v : Value ℕ) :
    OrdMeans (toN S).H (toN S).μF x v ↔ OrdMeans S.prodH S.μF S.rootF v := by
  have hm : x.val < (toN S).m := by rw [hx]; simp only [toN]; omega
  have hk : (toN S).kind x.val = .asp := by rw [hx]; rfl
  have ht : (toN S).tkids x.val = (List.range S.np).map (1 + ·) := by rw [hx, tkids_root hT]
  have hN : ∀ {p}, p < S.np → 1 + p < (toN S).N := fun h => by simp only [NSpec.N, toN]; omega
  by_cases h2 : 2 ≤ S.np
  · rw [NSpec.asp_meaning _ hm hk (by simpa [ht] using h2), S.root_meaning h2, ht]
    simp only [List.forall₂_map_left_iff]
    have hc : ∀ p ∈ List.range S.np, ∀ w, (∃ y : Fin (toN S).N, y.val = 1 + p ∧ OrdMeans (toN S).H (toN S).μF y w) ↔
        ∃ b, w = .atom b ∧ S.Bearer p b := fun p hp w =>
      have hp := List.mem_range.1 hp
      ⟨fun ⟨y, hy, h⟩ => (persp_node_meaning hT hp hy w).1 h,
        fun h => ⟨⟨_, hN hp⟩, rfl, (persp_node_meaning hT hp rfl w).2 h⟩⟩
    simp only [forall₂_congr_mem hc, forall₂_range_iff]
    constructor
    · rintro ⟨vs, rfl, g, rfl, hg⟩
      choose f hf using hg
      exact ⟨f, by rw [funext fun p => (hf p).1], fun p => (hf p).2⟩
    · rintro ⟨f, rfl, hf⟩; exact ⟨_, rfl, _, rfl, fun p => ⟨f p, rfl, hf p⟩⟩
  · rw [NSpec.asp_meaning_small _ hm hk (by simp [ht]; omega), S.root_meaning_union (by omega), ht]
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨p, hp, e⟩ := List.mem_map.1 hy
      have hp := List.mem_range.1 hp
      obtain ⟨b, rfl, hb⟩ := (persp_node_meaning hT hp e.symm v).1 h
      exact ⟨b, rfl, p, hp, hb⟩
    · rintro ⟨b, rfl, p, hp, hb⟩
      exact ⟨⟨_, hN hp⟩, List.mem_map_of_mem (List.mem_range.2 hp), (persp_node_meaning hT hp rfl _).2 ⟨b, rfl, hb⟩⟩

end Cascade.Organization.ProductMeaning.NestedComparison
