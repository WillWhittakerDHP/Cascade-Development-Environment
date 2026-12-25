import CascadeMemory.Form.Glue.Windows.AcyclicWindows
import CascadeMemory.Withdrawal.Windows.JointField
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Join trees with sets of tuples

A finite tree `G` whose nodes carry schemas `S` with running intersection and sets `R` of tuples `K → V` that depend on
the schemas only.  `K` and `V` may be infinite.  The semijoin pass towards a node leaves there exactly the tuples that
agree on its schema with a member of the full join (`survives_iff`).

Let every window `i` read only the schema of one node `b i`, and let the relation of a node be all tuples that its
enforced windows allow.  The pass then leaves at any node the tuples that agree on its schema with a member of `J(D)`,
for every set `D` of withdrawn windows (`survives_iff_mem_J`).

Finitely many schemas, at least one, are carried by such a tree iff they can be ordered so that each shares with the
earlier ones only what a single earlier one has (`exists_tree_iff_exists_order`).
`Cascade.Withdrawal.Windows.JoinTreesOfSets.exists_tree_iff_exists_order` is the equivalence of (c) and (d) in Theorem
1 of SRC-0176 (arXiv 2012.12126v1, pp. 10-11), there cited from Beeri, Fagin, Maier and Yannakakis (1983), Theorem 3.4;
the schemas here may be infinite.

A node can be deleted by joining its other neighbours to one of them, `m` (`rehang`).  This keeps running intersection
iff `m` has every coordinate that two of the others share (`running_rehang_iff`).  Deleting a node can leave schemas
that no join tree carries (`Relaxation.Scheme.not_hereditary`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Windows.JoinTreesOfSets

open SimpleGraph

variable {N K V : Type} {G : SimpleGraph N} {S : N → Set K}

/-- Running intersection: for every coordinate, the nodes whose schemas contain it are connected in `G`. -/
def Running (G : SimpleGraph N) (S : N → Set K) : Prop := ∀ k, (G.induce {n | k ∈ S n}).Preconnected

/-- The tuples that survive at a node the semijoin pass towards `p`: those of its relation that agree, on the shared
coordinates, with a survivor at each neighbour farther from `p`. -/
inductive Survives (G : SimpleGraph N) (S : N → Set K) (R : N → Set (K → V)) (p : N) : N → (K → V) → Prop
  | mk {a : N} {t : K → V} (f : N → K → V) (ht : t ∈ R a)
      (hf : ∀ c, G.Adj a c → G.dist p a < G.dist p c → Survives G S R p c (f c))
      (h : ∀ c, G.Adj a c → G.dist p a < G.dist p c → ∀ k ∈ S a, k ∈ S c → f c k = t k) : Survives G S R p a t

theorem survives_iff [Finite N] (hG : G.IsTree) (hS : Running G S) {R : N → Set (K → V)}
    (hR : ∀ n x y, (∀ k ∈ S n, x k = y k) → x ∈ R n → y ∈ R n) {p : N} {t : K → V} :
    Survives G S R p p t ↔ ∃ u, (∀ n, u ∈ R n) ∧ ∀ k ∈ S p, u k = t k := by
  classical
  constructor
  · intro ht
    have next a t : ∃ f : N → K → V, Survives G S R p a t → ∀ c, G.Adj a c → G.dist p a < G.dist p c →
        Survives G S R p c (f c) ∧ ∀ k ∈ S a, k ∈ S c → f c k = t k := by
      by_cases h : Survives G S R p a t
      · obtain ⟨f, _, hf, h⟩ := h
        exact ⟨f, fun _ c h1 h2 => ⟨hf c h1 h2, h c h1 h2⟩⟩
      · exact ⟨fun _ => t, fun h' => absurd h' h⟩
    choose f hf using next
    choose q hq using fun c => hG.1.exists_walk_length_eq_dist p c
    let par c := (q c).penultimate
    have hpar {a c} (h : G.Adj a c) (hlt : G.dist p a < G.dist p c) : par c = a := by
      have hd := hG.dist_eq_dist_add_one_of_adj p h
      have hw : ((q a).concat h).IsPath := Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_concat, hq]; omega)
      have := (hG.2.subsingleton_path p c).elim ⟨_, Walk.isPath_of_length_eq_dist _ (hq c)⟩ ⟨_, hw⟩
      simp only [par, Subtype.mk.inj this, Walk.penultimate_concat]
    -- one tuple for each node, chosen outwards from `p`
    let s' : ℕ → N → K → V := fun m => m.rec (fun _ => t) fun _ s c => f (par c) (s (par c)) c
    let s c := s' (G.dist p c) c
    have step {a c} (h : G.Adj a c) (hlt : G.dist p a < G.dist p c) : s c = f a (s a) c := by
      have hd : G.dist p c = G.dist p a + 1 := by have := hG.dist_eq_dist_add_one_of_adj p h; omega
      simp only [s, hd, s', hpar h hlt]
    have surv : ∀ m c, G.dist p c = m → Survives G S R p c (s c) := by
      intro m
      induction m with
      | zero =>
        intro c hc
        obtain rfl := hG.1.dist_eq_zero_iff.1 hc
        simpa [s, s'] using ht
      | succ m ih =>
        intro c hc
        have hn : ¬ (q c).Nil := fun h => by have := hq c; rw [Walk.nil_iff_length_eq.1 h] at this; omega
        have h : G.Adj (par c) c := (q c).adj_penultimate hn
        have hd : G.dist p (par c) < G.dist p c := by
          have := G.dist_le (q c).dropLast
          simp only [Walk.dropLast, Walk.take_length, hq] at this
          simp only [par, Walk.penultimate] at *
          omega
        exact step h hd ▸ (hf _ _ (ih _ (by have := hG.dist_eq_dist_add_one_of_adj p h; omega)) c h hd).1
    have edge {a c} (h : G.Adj a c) {k} (ha : k ∈ S a) (hc : k ∈ S c) : s a k = s c k := by
      rcases (hG.dist_ne_of_adj p h).lt_or_gt with hd | hd
      · exact step h hd ▸ ((hf _ _ (surv _ a rfl) c h hd).2 k ha hc).symm
      · exact step h.symm hd ▸ (hf _ _ (surv _ c rfl) a h.symm hd).2 k hc ha
    have glue k (a c : {n | k ∈ S n}) : s a k = s c k := by
      obtain ⟨w⟩ := hS k a c
      induction w with
      | nil => rfl
      | @cons a c _ h _ ih => exact (edge h a.2 c.2).trans ih
    let u k := if h : ∃ n, k ∈ S n then s h.choose k else t k
    have hu n k (hk : k ∈ S n) : u k = s n k := by
      have h : ∃ n, k ∈ S n := ⟨n, hk⟩
      simp only [u, dif_pos h]
      exact glue k ⟨_, h.choose_spec⟩ ⟨n, hk⟩
    refine ⟨u, fun n => hR n (s n) u (fun k hk => (hu n k hk).symm) ?_, fun k hk => (hu p k hk).trans (by simp [s, s'])⟩
    obtain ⟨_, h, _⟩ := surv _ n rfl
    exact h
  · rintro ⟨u, hu, hut⟩
    obtain ⟨b, hb⟩ := (Set.finite_range (G.dist p)).bddAbove
    have all : ∀ m a, b ≤ G.dist p a + m → Survives G S R p a u := by
      intro m
      induction m with
      | zero =>
        exact fun a ha => ⟨fun _ => u, hu a, fun c _ h => absurd (hb ⟨c, rfl⟩) (by omega), fun _ _ _ _ _ _ => rfl⟩
      | succ m ih => exact fun a ha => ⟨fun _ => u, hu a, fun c _ h => ih c (by omega), fun _ _ _ _ _ _ => rfl⟩
    exact ⟨fun _ => u, hR p u t hut (hu p), fun c _ _ => all b c (by omega), fun c _ _ k hk _ => hut k hk⟩

theorem survives_iff_mem_J [Finite N] (hG : G.IsTree) (hS : Running G S) {ι W : Type} {π : ι → (K → V) → W} {b : ι → N}
    (hπ : ∀ i x y, (∀ k ∈ S (b i), x k = y k) → π i x = π i y) (E : ι → Set W) (D : Set ι) {p : N} {t : K → V} :
    Survives G S (fun n => {x | ∀ i ∉ D, b i = n → π i x ∈ E i}) p p t ↔
      ∃ u ∈ J Set.univ π E D, ∀ k ∈ S p, u k = t k := by
  rw [survives_iff hG hS fun n x y h hx i hi e => hπ i x y (e ▸ h) ▸ hx i hi e]
  simp only [J, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  exact exists_congr fun u => and_congr_left' ⟨fun h i hi => h _ i hi rfl, fun h _ i hi _ => h i hi⟩

open Form.Glue.Windows JoinDependency in
theorem exists_tree_iff_exists_order [Finite N] [Nonempty N] :
    (∃ G : SimpleGraph N, G.IsTree ∧ Running G S) ↔
      ∃ (n : ℕ) (σ : Fin n ≃ N), RunningIntersection fun k => S (σ k) := by
  classical
  constructor
  · rintro ⟨G, hG, hS⟩
    -- compatible local sets survive every pass, so they are realized
    refine (AcyclicWindows.glue_univ_iff (V := fun _ => Bool)).1 fun e _ hc => ?_
    let R : N → Set (K → Bool) := fun n => {x | res (S n) x ∈ e n}
    have surv p {b} (hb : ∀ c, G.dist p c ≤ b) : ∀ m a, b ≤ G.dist p a + m → ∀ t ∈ R a, Survives G S R p a t := by
      have next a (t) (ht : t ∈ R a) c : ∃ f ∈ R c, ∀ k ∈ S a, k ∈ S c → f k = t k := by
        obtain ⟨y, hy, hyt⟩ := FiniteLocalSets.exists_agree hc c a ht
        refine ⟨fun k => if h : k ∈ S c then y ⟨k, h⟩ else false, ?_, fun k ha hc => ?_⟩
        · have : res (V := fun _ => Bool) (S c) (fun k => if h : k ∈ S c then y ⟨k, h⟩ else false) = y :=
            funext fun k => dite_eq_left k.2
          exact (congrArg (· ∈ e c) this).mpr hy
        · exact (dite_eq_left hc).trans (hyt k hc ha)
      intro m
      induction m with
      | zero =>
        exact fun a ha t ht =>
          ⟨fun _ => t, ht, fun c _ h => absurd (hb c) (by omega), fun c _ h => absurd (hb c) (by omega)⟩
      | succ m ih =>
        intro a ha t ht
        choose f hf hft using next a t ht
        exact ⟨f, ht, fun c _ h => ih c (by omega) _ (hf c), fun c _ _ => hft c⟩
    refine ⟨{u | ∀ n, u ∈ R n}, Set.subset_univ _, fun p => Set.Subset.antisymm ?_ fun x hx => ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hu p
    · let t : K → Bool := fun k => if h : k ∈ S p then x ⟨k, h⟩ else false
      have ht : res (S p) t = x := funext fun k => dite_eq_left k.2
      obtain ⟨b, hb⟩ := (Set.finite_range (G.dist p)).bddAbove
      obtain ⟨u, hu, hut⟩ := (survives_iff hG hS (R := R)
        (fun n x y h (hx : res (S n) x ∈ e n) => (res_eq_iff.2 h ▸ hx : res (S n) y ∈ e n))).1
        (surv p (fun c => hb ⟨c, rfl⟩) b p (by omega) t (show res (S p) t ∈ e p from ht ▸ hx))
      exact ⟨u, hu, (res_eq_iff.2 hut).trans ht⟩
  · rintro ⟨n, σ, hσ⟩
    -- join every node after the first to the earlier one that has all it shares with earlier ones
    let r i := (σ.symm i).val
    have hr {i j} (h : r i = r j) : i = j := σ.symm.injective (Fin.ext h)
    have next i : ∃ m, 0 < r i → r m < r i ∧ ∀ k ∈ S i, (∃ j, r j < r i ∧ k ∈ S j) → k ∈ S m := by
      by_cases h : 0 < r i
      · obtain ⟨m, hm, h'⟩ := hσ (σ.symm i) h
        refine ⟨σ m, fun _ => ⟨by simpa [r] using hm, fun k hk ⟨j, hj, hjk⟩ => ?_⟩⟩
        exact h' k (by simpa using hk) ⟨σ.symm j, hj, by simpa using hjk⟩
      · exact ⟨i, fun h' => absurd h' h⟩
    choose par hpar using next
    let G : SimpleGraph N := .fromRel fun i m => 0 < r i ∧ m = par i
    have adj {i} (h : 0 < r i) : G.Adj i (par i) := by
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => ?_, .inl ⟨h, rfl⟩⟩
      have := (hpar i h).1
      rw [← e] at this
      exact this.false
    have h0 : 0 < n := Fin.pos (σ.symm (Classical.arbitrary N))
    let o : N := σ ⟨0, h0⟩
    have hor : r o = 0 := by simp [r, o]
    have joined (A : Set N) (hA : ∀ i ∈ A, ∀ j ∈ A, r j < r i → par i ∈ A) : (G.induce A).Preconnected := by
      rcases A.eq_empty_or_nonempty with rfl | hne
      · exact fun i => i.2.elim
      obtain ⟨a, ha, hmin⟩ := A.exists_min_image r A.toFinite hne
      suffices h : ∀ m, ∀ i : A, r i = m → (G.induce A).Reachable i ⟨a, ha⟩ from
        fun i j => (h _ i rfl).trans (h _ j rfl).symm
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rintro ⟨i, hi⟩ rfl
        rcases (hmin i hi).eq_or_lt with e | h
        · obtain rfl := hr e
          rfl
        · have h1 : 0 < r i := Nat.zero_lt_of_lt h
          have e : (G.induce A).Adj ⟨i, hi⟩ ⟨par i, hA i hi a ha h⟩ := adj h1
          exact e.reachable.trans (ih _ (hpar i h1).1 _ rfl)
    have hconn : G.Connected :=
      (connected_iff _).2
        ⟨(induceUnivIso G).preconnected_iff.1 (joined Set.univ fun _ _ _ _ _ => trivial), inferInstance⟩
    refine ⟨G, isTree_iff_connected_and_card.2 ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩,
      fun k => joined _ fun i hi j hj h => (hpar i (Nat.zero_lt_of_lt h)).2 k hi ⟨j, h, hj⟩⟩
    have hsub : G.edgeSet ⊆ (fun i => s(i, par i)) '' {o}ᶜ := by
      intro x
      induction x with
      | _ i j =>
        intro h
        rcases ((fromRel_adj _ _ _).1 (G.mem_edgeSet.1 h)).2 with ⟨h, e⟩ | ⟨h, e⟩
        exacts [⟨i, fun e => h.ne' (e ▸ hor), e ▸ rfl⟩, ⟨j, fun e => h.ne' (e ▸ hor), e ▸ Sym2.eq_swap⟩]
    have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    have h2 := Set.ncard_add_ncard_compl ({o} : Set N)
    rw [Set.ncard_singleton] at h2
    rw [Nat.card_coe_set_eq]
    omega

/-- The graph on the nodes other than `n` in which the other neighbours of `n` are joined to `m`. -/
def rehang (G : SimpleGraph N) (n m : N) : SimpleGraph {v // v ≠ n} :=
  .fromRel fun u v => G.Adj u v ∨ u = m ∧ G.Adj n v

theorem running_rehang_iff (hG : G.IsAcyclic) (hS : Running G S) {n m : N} (hm : G.Adj n m) :
    Running (rehang G n m) (fun v => S v) ↔
      ∀ a b, G.Adj n a → G.Adj n b → a ≠ m → b ≠ m → a ≠ b → S a ∩ S b ⊆ S m := by
  constructor
  · intro h a b ha hb ham hbm hab k ⟨hka, hkb⟩
    by_contra hk
    refine isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hG ha.symm) ?_
    have key (x y : {v : {v // v ≠ n} | k ∈ S v}) (h : ((rehang G n m).induce _).Reachable x y) :
        (G.deleteEdges {s(a, n)}).Reachable x.1 y.1 := by
      obtain ⟨w⟩ := h
      induction w with
      | nil => rfl
      | @cons x y _ h _ ih =>
        refine Adj.reachable ?_ |>.trans ih
        have hx : x.1.1 ≠ m := fun e => hk (e ▸ x.2)
        have hy : y.1.1 ≠ m := fun e => hk (e ▸ y.2)
        have h : G.Adj x.1.1 y.1.1 := by
          have : ¬ x.1 = y.1 ∧ G.Adj x.1.1 y.1.1 := by simpa [rehang, hx, hy, G.adj_comm y.1.1] using h
          exact this.2
        simp [h, x.1.2, y.1.2]
    refine (key ⟨⟨a, ha.ne'⟩, hka⟩ ⟨⟨b, hb.ne'⟩, hkb⟩ (h k _ _)).trans (Adj.reachable ?_)
    simp [hb.symm, hab.symm, ha.ne]
  · rintro h k ⟨⟨u, hu⟩, hku⟩ ⟨⟨v, hv⟩, hkv⟩
    let H := (rehang G n m).induce {v : {v // v ≠ n} | k ∈ S v}
    have near {a b} (ha : G.Adj n a) (hb : G.Adj n b) (hka : k ∈ S a) (hkb : k ∈ S b) :
        H.Reachable ⟨⟨a, ha.ne'⟩, hka⟩ ⟨⟨b, hb.ne'⟩, hkb⟩ := by
      have fan {c} (hc : G.Adj n c) (hkc : k ∈ S c) (hkm : k ∈ S m) :
          H.Reachable ⟨⟨m, hm.ne'⟩, hkm⟩ ⟨⟨c, hc.ne'⟩, hkc⟩ := by
        by_cases e : m = c
        · subst e; rfl
        · exact Adj.reachable (by simp [H, rehang, e, hc])
      by_cases hab : a = b
      · subst hab; rfl
      have hkm : k ∈ S m := by
        by_cases ham : a = m
        · exact ham ▸ hka
        by_cases hbm : b = m
        · exact hbm ▸ hkb
        exact h a b ha hb ham hbm hab ⟨hka, hkb⟩
      exact (fan ha hka hkm).symm.trans (fan hb hkb hkm)
    -- walk in the old tree, going past `n`
    have key (x y : {v | k ∈ S v}) (w : (G.induce {v | k ∈ S v}).Walk x y) (hy : y.1 ≠ n) :
        (∀ hx : x.1 ≠ n, H.Reachable ⟨⟨x, hx⟩, x.2⟩ ⟨⟨y, hy⟩, y.2⟩) ∧
          (x.1 = n → ∀ a (ha : G.Adj n a) (hka : k ∈ S a), H.Reachable ⟨⟨a, ha.ne'⟩, hka⟩ ⟨⟨y, hy⟩, y.2⟩) := by
      induction w with
      | nil => exact ⟨fun _ => .rfl, fun h => absurd h hy⟩
      | @cons x z _ e _ ih =>
        have e : G.Adj x.1 z.1 := e
        obtain ⟨i1, i2⟩ := ih hy
        refine ⟨fun hx => ?_, fun hx a ha hka => ?_⟩
        · by_cases hz : z.1 = n
          · exact i2 hz _ (hz ▸ e.symm) x.2
          · exact .trans (Adj.reachable (by simp [H, rehang, e, e.ne])) (i1 hz)
        · have hz : z.1 ≠ n := fun h => e.ne (hx.trans h.symm)
          exact (near ha (hx ▸ e) hka z.2).trans (i1 hz)
    obtain ⟨w⟩ := hS k ⟨u, hku⟩ ⟨v, hkv⟩
    exact (key _ _ w hv).1 hu

end Cascade.Withdrawal.Windows.JoinTreesOfSets
