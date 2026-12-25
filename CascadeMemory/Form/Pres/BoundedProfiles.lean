import CascadeMemory.Form.LeafClaim.SmallCompletions
import Form.Distance
import Form.Identity
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.ProdSigma
import Organization.Redescription

/-!
# Realizing a distance profile is a finite search

The distances between finitely many referents in a completion are the same in a part of it with boundedly many leaves
(`exists_small_profile`): one shortest walk for each pair joined by a route, a leaf for each settled referent and a
connection for each known one.  After renaming its leaves such a part is one of finitely many structures
(`realizes_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres

open _root_.Form _root_.Form.Pres
open LeafClaim.SmallCompletions (restrict mem_restrict_E)

variable {P : Pres} {G : Comp}

theorem exists_small_profile (hG : P.Completes G) (A : List ℕ) (M : ℕ)
    (hM : ∀ x ∈ A, ∀ y ∈ A, ∀ d, P.dist G x y = some d → d ≤ M) :
    ∃ G', P.Completes G' ∧ G'.leaves.length ≤ A.length ^ 2 * (M + 1) + P.refs.length + 2 * P.known.length ∧
      ∀ x ∈ A, ∀ y ∈ A, P.dist G' x y = P.dist G x y := by
  have hw (p : ℕ × ℕ) : ∃ S ⊆ G.leaves, (p ∈ A ×ˢ A → S.length ≤ M + 1) ∧ ∀ T, S ⊆ T → ∀ d,
      P.dist G p.1 p.2 = some d → P.PairRoute (restrict G T) p.1 p.2 d := by
    cases hd : P.dist G p.1 p.2 with
    | none => exact ⟨[], by simp, by simp, by simp⟩
    | some d =>
      obtain ⟨h1, ⟨a, c, ha, hc, w⟩, -⟩ := dist_spec hd
      obtain ⟨⟨m, hm⟩, -⟩ := walk_ends w h1
      obtain ⟨S, hS, hl, -, h⟩ := LeafClaim.SmallCompletions.walk_leaves hG.edges w (hG.edges _ hm).1
      refine ⟨S, hS, fun hp => hl.trans ?_, fun T hT d' e => ?_⟩
      · have := List.pair_mem_product.1 hp
        exact Nat.succ_le_succ (hM _ this.1 _ this.2 d hd)
      · cases e
        exact ⟨a, c, d, ha, hc, h1, le_rfl, h _ fun e he h1 h2 => mem_restrict_E.2 ⟨he, hT h1, hT h2⟩⟩
  choose s hs hl hr using hw
  choose! f hf using hG.pres
  choose! g hg using hG.kn
  let R := P.refs.filter fun x => decide (x ∉ P.unsettled)
  let T := (A ×ˢ A).flatMap s ++ (R.map f ++ P.known.flatMap fun e => [(g e).1, (g e).2])
  have hT : T ⊆ G.leaves := by
    intro a ha
    simp only [T, R, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ⟨p, -, ha⟩ | ⟨x, hx, rfl⟩ | ⟨e, he, rfl | rfl⟩
    · exact hs p ha
    · exact (hf x hx.1 hx.2).1
    · exact (hG.edges _ (hg e he).1).1
    · exact (hG.edges _ (hg e he).1).2
  refine ⟨restrict G T, ⟨fun e he => (mem_restrict_E.1 he).2, fun a ha => hG.own a (hT ha), fun x hx hu => ?_,
    fun e he => hG.lic e (mem_restrict_E.1 he).1, fun e he => ?_⟩, ?_, fun x hx y hy => ?_⟩
  · refine ⟨f x, List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem ?_)), (hf x hx hu).2⟩
    simp [R, hx, hu]
  · refine ⟨g e, mem_restrict_E.2 ⟨(hg e he).1, ?_, ?_⟩, (hg e he).2⟩ <;>
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, by simp⟩))
  · have h1 : ((A ×ˢ A).flatMap s).length ≤ A.length ^ 2 * (M + 1) := by
      rw [List.length_flatMap]
      refine (List.sum_le_length_nsmul _ (M + 1) ?_).trans (by simp [List.length_product, sq])
      simp only [List.mem_map]
      rintro _ ⟨p, hp, rfl⟩
      exact hl p hp
    have h2 : R.length ≤ P.refs.length := List.length_filter_le _ _
    have h3 := length_flatMap_pair (P.known.map g)
    simp only [List.flatMap_map, List.length_map] at h3
    simp only [restrict, T, List.length_append, List.length_map]
    omega
  · refine option_eq_of_bounds fun ℓ => ?_
    rw [← pairRoute_iff_dist, ← pairRoute_iff_dist]
    refine ⟨RouteP.map id (fun e he => (mem_restrict_E.1 he).1) (fun _ h => h) fun _ h => h, fun h => ?_⟩
    obtain ⟨d, hd, hle⟩ := pairRoute_iff_dist.1 h
    exact RouteP.mono_bound hle (hr (x, y) T (List.subset_append_of_subset_left _ fun a ha =>
      List.mem_flatMap.2 ⟨(x, y), List.pair_mem_product.2 ⟨hx, hy⟩, ha⟩) d hd)

/-- The structure on the leaves `0, …, N - 1` with the given owners and connections. -/
def finComp (N : ℕ) (o : Fin N → Option (Fin N)) (e : Fin N → Fin N → Bool) : Comp :=
  ⟨List.range N, fun a => if h : a < N then (o ⟨a, h⟩).map (↑) else none,
    ((List.finRange N ×ˢ List.finRange N).filter fun p => e p.1 p.2).map fun p => (↑p.1, ↑p.2)⟩

theorem exists_finComp (hG : P.Completes G) {N : ℕ} (hN : P.refs.sum + 1 + G.leaves.length ≤ N) :
    ∃ o e, P.Completes (finComp N o e) ∧ ∀ x y, P.dist (finComp N o e) x y = P.dist G x y := by
  classical
  have ref_lt {x : ℕ} (h : P.isHolder x = true) : x < P.refs.sum + 1 :=
    Nat.lt_succ_of_le (_root_.Organization.Redescription.le_sum_of_mem' (P.mem_refs_of_isHolder h))
  let nm (a : ℕ) := if (G.owner a).any P.isPoint then a else P.refs.sum + 1 + G.leaves.idxOf a
  let inv (b : ℕ) := if b < P.refs.sum + 1 then b else G.leaves.getD (b - (P.refs.sum + 1)) 0
  let V (b : ℕ) := inv b ∈ G.leaves ∧ nm (inv b) = b
  have nm_spec {a : ℕ} (ha : a ∈ G.leaves) : nm a < N ∧ inv (nm a) = a := by
    have hi := List.idxOf_lt_length_iff.2 ha
    by_cases h : (G.owner a).any P.isPoint = true
    · obtain ⟨o, ho, hp⟩ : ∃ o, G.owner a = some o ∧ P.isPoint o = true := by
        cases ho : G.owner a <;> simp_all
      have hw := hG.own a ha _ ho
      have := ref_lt hw.1
      rw [← hw.2 hp] at this
      simp only [nm, inv, h, if_true, this, and_true]
      omega
    · simp only [nm, inv, h, Bool.false_eq_true, if_false]
      refine ⟨by omega, ?_⟩
      rw [if_neg (by omega), Nat.add_sub_cancel_left, getD_idxOf ha]
  have hVn {a : ℕ} (ha : a ∈ G.leaves) : V (nm a) := by simp only [V, (nm_spec ha).2, ha, and_self]
  have hlt {b : ℕ} (h : V b) : b < N := h.2 ▸ (nm_spec h.1).1
  let o (b : Fin N) : Option (Fin N) := if V b then
    (G.owner (inv b)).bind fun o => if h : o < N then some ⟨o, h⟩ else none else none
  let e (b c : Fin N) : Bool := decide (V b ∧ V c ∧ (inv b, inv c) ∈ G.E)
  have ho (b : ℕ) : (finComp N o e).owner b = if V b then G.owner (inv b) else none := by
    by_cases h : V b
    · simp only [finComp, o, hlt h, h, dite_true, if_true]
      cases hw : G.owner (inv b) with
      | none => rfl
      | some w => simp [(ref_lt (hG.own _ h.1 w hw).1).trans_le (by omega : P.refs.sum + 1 ≤ N)]
    · simp [finComp, o, h]
  have he (f : Edge) : f ∈ (finComp N o e).E ↔ V f.1 ∧ V f.2 ∧ (inv f.1, inv f.2) ∈ G.E := by
    simp only [finComp, List.mem_map, List.mem_filter, Prod.exists, e, decide_eq_true_eq]
    exact ⟨by rintro ⟨b, c, ⟨-, h⟩, rfl⟩; exact h,
      fun h => ⟨⟨_, hlt h.1⟩, ⟨_, hlt h.2.1⟩,
        ⟨List.pair_mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, h⟩, rfl⟩⟩
  have hd {b : ℕ} (h : V b) (x : ℕ) : P.den (finComp N o e) x b ↔ P.den G x (inv b) := by simp [den, ho, h]
  have hv {x b : ℕ} (h : P.den (finComp N o e) x b) : V b := by
    by_contra hb
    obtain ⟨_, h, -⟩ := h
    simp [ho, hb] at h
  have hdn {a : ℕ} (ha : a ∈ G.leaves) (x : ℕ) : P.den (finComp N o e) x (nm a) ↔ P.den G x a := by
    rw [hd (hVn ha), (nm_spec ha).2]
  have hen {f : Edge} (h : f ∈ G.E) : (nm f.1, nm f.2) ∈ (finComp N o e).E := by
    have := hG.edges f h
    exact (he _).2 ⟨hVn this.1, hVn this.2, by simpa [(nm_spec this.1).2, (nm_spec this.2).2] using h⟩
  refine ⟨o, e, ⟨fun f hf => ?_, fun b hb w hw => ?_, fun x hx hu => ?_, fun f hf => ?_, fun k hk => ?_⟩,
    fun x y => option_eq_of_bounds fun ℓ => ?_⟩
  · have := (he f).1 hf
    exact ⟨List.mem_range.2 (hlt this.1), List.mem_range.2 (hlt this.2.1)⟩
  · by_cases h : V b
    · rw [ho, if_pos h] at hw
      have := hG.own _ h.1 w hw
      refine ⟨this.1, fun hp => ?_⟩
      rw [← h.2, ← this.2 hp]
      simp [nm, hw, hp]
    · simp [ho, h] at hw
  · obtain ⟨a, ha, h⟩ := hG.pres x hx hu
    exact ⟨nm a, List.mem_range.2 (nm_spec ha).1, (hdn ha x).2 h⟩
  · have h := (he f).1 hf
    rw [ho, ho, if_pos h.1, if_pos h.2.1]
    exact hG.lic _ h.2.2
  · obtain ⟨f, hf, h1, h2⟩ := hG.kn k hk
    have := hG.edges f hf
    exact ⟨_, hen hf, (hdn this.1 _).2 h1, (hdn this.2 _).2 h2⟩
  · rw [← pairRoute_iff_dist, ← pairRoute_iff_dist]
    refine ⟨RouteP.map inv (fun f hf => ((he f).1 hf).2.2) (fun b h => (hd (hv h) x).1 h)
      fun b h => (hd (hv h) y).1 h, fun h => ?_⟩
    obtain ⟨a, c, k, ⟨ha, hac⟩, ⟨hc, hcc⟩, h1, h2, w⟩ := (RouteP.restrict hG.edges).1 h
    exact ⟨nm a, nm c, k, (hdn ‹_› x).2 ‹_›, (hdn ‹_› y).2 ‹_›, h1, h2, w.map nm fun f hf => hen hf⟩

/-- Enough leaves, names included, for every profile on `n` referents with finite distances at most `M`. -/
def profileBound (P : Pres) (n M : ℕ) : ℕ :=
  P.refs.sum + 1 + (n ^ 2 * (M + 1) + P.refs.length + 2 * P.known.length)

theorem realizes_iff (A : List ℕ) (D : ℕ → ℕ → Option ℕ) (M : ℕ) (hM : ∀ x ∈ A, ∀ y ∈ A, ∀ d, D x y = some d → d ≤ M) :
    (∃ G, P.Completes G ∧ ∀ x ∈ A, ∀ y ∈ A, P.dist G x y = D x y) ↔
      ∃ o e, P.completesB (finComp (profileBound P A.length M) o e) = true ∧
        ∀ x ∈ A, ∀ y ∈ A, P.distB (finComp (profileBound P A.length M) o e) x y = D x y := by
  constructor
  · rintro ⟨G, hG, h⟩
    obtain ⟨G', hG', hl, h'⟩ := exists_small_profile hG A M fun x hx y hy d hd => hM x hx y hy d (h x hx y hy ▸ hd)
    obtain ⟨o, e, hc, hd⟩ := exists_finComp hG' (N := profileBound P A.length M) (Nat.add_le_add_left hl _)
    exact ⟨o, e, (P.completesB_iff _).2 hc, fun x hx y hy => by rw [distB_eq hc, hd, h' x hx y hy, h x hx y hy]⟩
  · rintro ⟨o, e, hc, h⟩
    have hc := (P.completesB_iff _).1 hc
    exact ⟨_, hc, fun x hx y hy => by rw [← distB_eq hc, h x hx y hy]⟩

end Cascade.Form.Pres
