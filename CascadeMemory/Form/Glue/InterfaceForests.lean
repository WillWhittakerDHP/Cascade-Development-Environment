import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.ZMod.Basic

/-!
# Interface graphs on which local choices always extend

Readings compared along the edges of a finite graph `G`: the ends `i`, `j` of an edge map their values to a common
interface.  In every such system each reading allowed by nonempty local sets that agree on every edge extends to a
matching tuple of allowed readings iff `G` has no cycle (`isAcyclic_iff_extends`).  A particular system can do so on a
graph with cycles, as when every interface has one value (`extends_of_subsingleton`).  This is the free condition of
`Agreement.Rejoining.PairwiseInterfaces.glue_iff_carrier_and_free`.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.InterfaceForests

open SimpleGraph

variable {ι : Type}

/-- Each allowed value extends to a tuple of allowed values that match along the edges of `G`. -/
def Extends (G : SimpleGraph ι) {L : ι → Type} {M : Sym2 ι → Type} (c : ∀ i e, L i → M e) (E : ∀ i, Set (L i)) :
    Prop :=
  ∀ k, ∀ x ∈ E k, ∃ g : ∀ i, L i, g k = x ∧ (∀ i, g i ∈ E i) ∧ ∀ i j, G.Adj i j → c i s(i, j) (g i) = c j s(i, j) (g j)

theorem extends_of_subsingleton (G : SimpleGraph ι) {L : ι → Type} {M : Sym2 ι → Type} [∀ e, Subsingleton (M e)]
    (c : ∀ i e, L i → M e) (E : ∀ i, Set (L i)) (hne : ∀ i, (E i).Nonempty) : Extends G c E := by
  classical
  refine fun k x hx => ⟨Function.update (fun i => (hne i).some) k x, by simp, fun i => ?_, fun _ _ _ =>
    Subsingleton.elim _ _⟩
  by_cases h : i = k
  · subst h; simpa
  · simpa [h] using (hne i).some_mem

theorem extends_of_isAcyclic [Finite ι] {G : SimpleGraph ι} (hG : G.IsAcyclic) {L : ι → Type} {M : Sym2 ι → Type}
    (c : ∀ i e, L i → M e) (E : ∀ i, Set (L i)) (hne : ∀ i, (E i).Nonempty)
    (hE : ∀ i j, G.Adj i j → c i s(i, j) '' E i = c j s(i, j) '' E j) : Extends G c E := by
  classical
  induction hn : G.edgeSet.ncard generalizing G with
  | zero =>
    have h0 : G.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).1 hn
    refine fun k x hx => ⟨Function.update (fun i => (hne i).some) k x, by simp, fun i => ?_, fun i j h => ?_⟩
    · by_cases h : i = k
      · subst h; simpa
      · simpa [h] using (hne i).some_mem
    · exact absurd (G.mem_edgeSet.2 h) (h0 ▸ Set.notMem_empty _)
  | succ n ih =>
    intro k x hx
    obtain ⟨e, he⟩ : G.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    let G' := G.deleteEdges {e}
    have hcard : G'.edgeSet.ncard = n := by
      rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he, hn]; rfl
    have ih := ih (G := G') (hG.anti (deleteEdges_le _)) (fun i j h => hE i j (deleteEdges_le _ h)) hcard
    -- the end `b` of the deleted edge lies apart from `k`
    obtain ⟨a, b, rfl, hbk⟩ : ∃ a b, e = s(a, b) ∧ ¬ G'.Reachable b k := by
      induction e with | _ a b =>
      have hb : ¬ G'.Reachable a b := isBridge_iff.1 (isAcyclic_iff_forall_isBridge.1 hG he)
      by_cases h : G'.Reachable b k
      · exact ⟨b, a, Sym2.eq_swap, fun h' => hb (h'.trans h.symm)⟩
      · exact ⟨a, b, rfl, h⟩
    have hab : ¬ G'.Reachable b a := fun h =>
      isBridge_iff.1 (isAcyclic_iff_forall_isBridge.1 hG he) h.symm
    obtain ⟨g, hgk, hg, hgG⟩ := ih k x hx
    obtain ⟨y, hy, hya⟩ := (hE a b he).subset ⟨_, hg a, rfl⟩
    obtain ⟨g', hgb, hg', hgG'⟩ := ih b y hy
    refine ⟨fun i => if G'.Reachable b i then g' i else g i, by simp [hbk, hgk], fun i => ?_, fun i j h => ?_⟩
    · dsimp only; split_ifs; exacts [hg' i, hg i]
    by_cases hij : s(i, j) = s(a, b)
    · rcases Sym2.eq_iff.1 hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hab, hgb, hya]
      · rw [Sym2.eq_swap]; simp [hab, hgb, hya]
    · have h' : G'.Adj i j := (deleteEdges_adj).2 ⟨h, hij⟩
      have : G'.Reachable b i ↔ G'.Reachable b j := ⟨fun r => r.trans h'.reachable, fun r => r.trans h'.symm.reachable⟩
      by_cases hr : G'.Reachable b j
      · simpa [this, hr] using hgG' i j h'
      · simpa [this, hr] using hgG i j h'

theorem isAcyclic_iff_extends [Finite ι] (G : SimpleGraph ι) :
    G.IsAcyclic ↔ ∀ (L : ι → Type) (M : Sym2 ι → Type) (c : ∀ i e, L i → M e) (E : ∀ i, Set (L i)),
      (∀ i, (E i).Nonempty) → (∀ i j, G.Adj i j → c i s(i, j) '' E i = c j s(i, j) '' E j) → Extends G c E := by
  classical
  refine ⟨fun hG _ _ c E => extends_of_isAcyclic hG c E, fun h => ?_⟩
  by_contra hG
  obtain ⟨v, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.1 hG
  have := Fintype.ofFinite ι
  -- the edge values at each vertex add up to 0 along the cycle, except at `v`, where they add up to 1
  let H := p.toSubgraph
  let E : ι → Set (Sym2 ι → ZMod 2) := fun i => {a | ∑ j with H.Adj i j, a s(i, j) = if i = v then 1 else 0}
  have key : ∀ j e z, ∃ b ∈ E j, b e = z := by
    intro j e z
    by_cases hj : j ∈ p.support
    · obtain ⟨x, y, hxy, hN⟩ := Set.ncard_eq_two.1 (hp.ncard_neighborSet_toSubgraph_eq_two hj)
      obtain ⟨w, hw, hwe⟩ : ∃ w, H.Adj j w ∧ e ≠ s(j, w) := by
        have hx : H.Adj j x := (hN ▸ Or.inl rfl : x ∈ H.neighborSet j)
        have hy : H.Adj j y := (hN ▸ Or.inr rfl : y ∈ H.neighborSet j)
        by_cases h : e = s(j, x)
        · exact ⟨y, hy, fun h' => hxy (Sym2.congr_right.1 (h.symm.trans h'))⟩
        · exact ⟨x, hx, h⟩
      let r := ∑ k ∈ ({k | H.Adj j k} : Finset ι).erase w, (if s(j, k) = e then z else 0)
      refine ⟨Function.update (fun e' => if e' = e then z else 0) s(j, w) ((if j = v then 1 else 0) - r), ?_,
        by simp [hwe]⟩
      change ∑ _ with _, _ = _
      rw [← Finset.add_sum_erase _ _ (show w ∈ _ by simpa using hw), Function.update_self,
        Finset.sum_congr rfl (g := fun k => if s(j, k) = e then z else 0), sub_add_cancel]
      intro k hk
      rw [Function.update_of_ne fun h => (Finset.mem_erase.1 hk).1 (Sym2.congr_right.1 h)]
    · refine ⟨fun _ => z, ?_, rfl⟩
      have h1 : ∀ k, ¬ H.Adj j k := fun k hk => hj (p.mem_verts_toSubgraph.1 hk.fst_mem)
      have h2 : j ≠ v := fun h => hj (h ▸ p.start_mem_support)
      simp [E, h1, h2]
  obtain ⟨g, -, hg, hgG⟩ := h (fun _ => Sym2 ι → ZMod 2) (fun _ => ZMod 2) (fun _ e a => a e) E
    (fun i => (key i s(i, i) 0).imp fun _ h => h.1) (fun i j _ => by
      ext z; exact ⟨fun _ => key j s(i, j) z, fun _ => key i s(i, j) z⟩)
    v _ (key v s(v, v) 0).choose_spec.1
  have hsum : ∑ i, ∑ j with H.Adj i j, g i s(i, j) = 1 := by
    rw [Finset.sum_congr rfl fun i _ => hg i]; simp
  -- each edge is counted at both its ends
  have h0 : ∑ x : ι × ι, (if H.Adj x.1 x.2 then g x.1 s(x.1, x.2) else 0) = 0 := by
    refine Finset.sum_involution (fun x _ => x.swap) (fun x _ => ?_) (fun x _ hx e => ?_) (by simp) (by simp)
    · by_cases hx : H.Adj x.1 x.2
      · have := hgG _ _ hx.adj_sub
        simp only [Prod.fst_swap, Prod.snd_swap, hx, hx.symm, if_true, Sym2.eq_swap (a := x.2), this]
        exact CharTwo.add_self_eq_zero _
      · simp [hx, H.adj_comm x.2]
    · rw [ne_eq, ite_eq_right_iff, not_forall] at hx
      exact hx.1.adj_sub.ne (congrArg Prod.snd e)
  rw [Fintype.sum_prod_type] at h0
  simp only [Finset.sum_filter] at hsum
  exact zero_ne_one (h0.symm.trans hsum)

end Cascade.Form.Glue.InterfaceForests
