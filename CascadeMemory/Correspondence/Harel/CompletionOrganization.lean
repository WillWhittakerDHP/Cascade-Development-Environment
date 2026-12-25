import Cascade.Org
import CascadeMemory.Correspondence.Harel.ResolvedRoutes
import CascadeMemory.Form.Pres.SufficientFuel
import Organization.Atoms

/-!
# The organization of a completion

A completion of a presentation is drawn as an organization `completionOrg`: a blob for each declared referent,
containing its declared parts and the leaves it owns, an atomic blob for each leaf, and the connections as edges between
leaves.  When containment ends, the organization is well formed (`completionOrg_wellFormed`).  When the presentation is
structurally sound, the constituents of a referent are its leaves (`constituentOf_completionOrg`),
and the route answers are the walks between leaves strictly inside the blobs (`ans_iff_blobRoute`).  No edge ends at the
blob of a referent, so the structural `reaches` atom at such a blob asks only for membership (`atoms_reaches_iff`);
`completionAtoms` supplies the routes.  Closed boundaries and exclusions act through `Form.Pres.Completes.lic`, on the
edges, and are not drawn.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres FinHigraph

/-- The declared referents (left) and the leaves (right), each once. -/
def blobs (P : Pres) (G : Comp) : List (ℕ ⊕ ℕ) := (P.refs.map Sum.inl ++ G.leaves.map Sum.inr).dedup

/-- A referent contains its declared parts and the leaves it owns. -/
def contains (P : Pres) (G : Comp) : ℕ ⊕ ℕ → ℕ ⊕ ℕ → Bool
  | .inl x, .inl c => P.parentOf c = some x
  | .inl x, .inr a => G.owner a = some x
  | .inr _, _ => false

/-- Blob `i` stands for the `i`-th entry of `blobs P G`. There are no orthogonal components. -/
def completionOrg (P : Pres) (G : Comp) : Org where
  n := (blobs P G).length
  H :=
    { sub := fun i => (List.finRange _).filter fun j => contains P G ((blobs P G).get i) ((blobs P G).get j)
      comp := fun _ _ => 0
      edge := (List.finRange _ ×ˢ List.finRange _).filter fun p =>
        ∃ e ∈ G.E, (blobs P G).get p.1 = .inr e.1 ∧ (blobs P G).get p.2 = .inr e.2 }
  μ := fun i => ((blobs P G).get i).elim (fun _ => []) fun a => [a]

/-- The atoms of a completion about its declared referents, which are the bearers: `b` belongs to its declared wholes
and to itself, and reaches `Y` when some leaf of `b` reaches some leaf of `Y`. -/
def completionAtoms (P : Pres) (G : Comp) : Reference.Atoms where
  constituent X b := X ∈ P.ups b
  member X b := X ∈ P.ups b
  inComponent _ _ _ := False
  reaches b Y ℓ := P.Ans G [b] [Y] ℓ

variable {P : Pres} {G : Comp}

/-- What blob `i` stands for. -/
def label (i : Fin (completionOrg P G).n) : ℕ ⊕ ℕ := (blobs P G).get i

theorem exists_label {z : ℕ ⊕ ℕ} : (∃ i : Fin (completionOrg P G).n, label i = z) ↔
    z.elim (· ∈ P.refs) (· ∈ G.leaves) := by
  refine List.mem_iff_get.symm.trans ?_
  cases z <;> simp [blobs]

theorem label_injective : Function.Injective (label (P := P) (G := G)) :=
  List.nodup_iff_injective_get.1 (List.nodup_dedup _)

theorem subRel_iff {i j : Fin (completionOrg P G).n} :
    (completionOrg P G).H.SubRel i j ↔ contains P G (label i) (label j) = true :=
  List.mem_filter.trans (and_iff_right (List.mem_finRange j))

theorem edge_iff {i j : Fin (completionOrg P G).n} :
    (i, j) ∈ (completionOrg P G).H.edge ↔ ∃ e ∈ G.E, label i = .inr e.1 ∧ label j = .inr e.2 :=
  (List.mem_filter.trans (and_iff_right (List.pair_mem_product.2 ⟨List.mem_finRange i, List.mem_finRange j⟩))).trans
    decide_eq_true_iff

theorem label_of_subPlus (hs : P.struct = true) {i j : Fin (completionOrg P G).n}
    (h : (completionOrg P G).H.SubPlus i j) :
    ∃ x, label i = .inl x ∧ ((∃ c, label j = .inl c ∧ x ∈ P.ups c) ∨ ∃ a, label j = .inr a ∧ P.den G x a) := by
  have step {i j} (h : (completionOrg P G).H.SubRel i j) : ∃ x, label i = .inl x ∧
      ((∃ c ∈ P.refs, label j = .inl c ∧ x ∈ P.ups c) ∨ ∃ a, label j = .inr a ∧ G.owner a = some x) := by
    have h := subRel_iff.1 h
    have hm := exists_label.1 ⟨j, rfl⟩
    revert h hm
    rcases label i with x | a <;> rcases label j with c | b <;> simp only [contains, decide_eq_true_eq] <;> intro h hm
    · exact ⟨x, rfl, .inl ⟨c, hm, rfl, P.mem_ups_parent (List.length_pos_of_mem hm) h⟩⟩
    · exact ⟨x, rfl, .inr ⟨b, rfl, h⟩⟩
    all_goals cases h
  induction h with
  | single h =>
    obtain ⟨x, hx, ⟨c, -, h⟩ | ⟨a, ha, h⟩⟩ := step h
    exacts [⟨x, hx, .inl ⟨c, h⟩⟩, ⟨x, hx, .inr ⟨a, ha, x, h, P.self_mem_ups x⟩⟩]
  | tail _ h ih =>
    obtain ⟨x, hx, ⟨c, hc, hu⟩ | ⟨a, ha, -⟩⟩ := ih <;> obtain ⟨y, hy, h⟩ := step h
    · obtain rfl := Sum.inl.inj (hc.symm.trans hy)
      obtain ⟨d, hd, hj, h⟩ | ⟨a, ha, h⟩ := h
      exacts [⟨x, hx, .inl ⟨d, hj, (P.struct_up hs hd h).2.1 x hu⟩⟩, ⟨x, hx, .inr ⟨a, ha, c, h, hu⟩⟩]
    · cases ha.symm.trans hy

theorem subStar_iff (hs : P.struct = true) {i j : Fin (completionOrg P G).n} {x c : ℕ} (hi : label i = .inl x)
    (hj : label j = .inl c) : (completionOrg P G).H.SubStar i j ↔ x ∈ P.ups c := by
  constructor
  · intro h
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with rfl | h
    · cases hi.symm.trans hj; exact P.self_mem_ups _
    · obtain ⟨y, hy, ⟨d, hd, h⟩ | ⟨a, ha, -⟩⟩ := label_of_subPlus hs h
      · cases hi.symm.trans hy; cases hj.symm.trans hd; exact h
      · cases hj.symm.trans ha
  · unfold ups
    generalize P.refs.length = k
    induction k generalizing c j with
    | zero => intro h; cases List.mem_singleton.1 h; cases label_injective (hi.trans hj.symm); exact .refl
    | succ k ih =>
      intro h
      have hc : c ∈ P.refs := exists_label.1 ⟨j, hj⟩
      cases hp : P.parentOf c with
      | none =>
        obtain rfl : x = c := by simpa [upsF, hp] using h
        cases label_injective (hi.trans hj.symm); exact .refl
      | some w =>
        have h : x = c ∨ x ∈ P.upsF k w := by simpa [upsF, hp] using h
        obtain rfl | h := h
        · cases label_injective (hi.trans hj.symm); exact .refl
        · have hw := (P.struct_up hs hc (P.mem_ups_parent (List.length_pos_of_mem hc) hp)).1
          obtain ⟨m, hm⟩ := (exists_label (P := P) (G := G) (z := .inl w)).2 hw
          exact (ih hm h).tail (subRel_iff.2 (by simp [hm, hj, contains, hp]))

theorem subPlus_leaf_iff (hs : P.struct = true) (hG : P.Completes G) {i j : Fin (completionOrg P G).n} {x a : ℕ}
    (hi : label i = .inl x) (hj : label j = .inr a) : (completionOrg P G).H.SubPlus i j ↔ P.den G x a := by
  constructor
  · intro h
    obtain ⟨y, hy, ⟨d, hd, -⟩ | ⟨b, hb, h⟩⟩ := label_of_subPlus hs h
    · cases hj.symm.trans hd
    · cases hi.symm.trans hy; cases hj.symm.trans hb; exact h
  · rintro ⟨o, ho, hx⟩
    have ho' := P.mem_refs_of_isHolder (hG.own a (exists_label.1 ⟨j, hj⟩) o ho).1
    obtain ⟨m, hm⟩ := (exists_label (P := P) (G := G) (z := .inl o)).2 ho'
    exact .tail' ((subStar_iff hs hi hm).2 hx) (subRel_iff.2 (by simp [hm, hj, contains, ho]))

theorem sub_leaf {i : Fin (completionOrg P G).n} {a : ℕ} (hi : label i = .inr a) :
    (completionOrg P G).H.sub i = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun j hj => by simpa [hi, contains] using subRel_iff.1 hj

theorem mem_mu {i : Fin (completionOrg P G).n} {b : ℕ} : b ∈ (completionOrg P G).μ i ↔ label i = .inr b := by
  change b ∈ (label i).elim _ _ ↔ _
  cases label i <;> simp [eq_comm]

theorem completionOrg_wellFormed (ht : P.term = true) : (completionOrg P G).wellFormed = true := by
  have hr : (completionOrg P G).H.RankOK fun i =>
      (label i).elim (fun x => P.refs.length + 2 - (P.ups x).length) fun _ => 0 := by
    intro i j h
    have h := subRel_iff.1 h
    have hm := exists_label.1 ⟨j, rfl⟩
    change Sum.elim _ _ (label j) < Sum.elim _ _ (label i)
    revert h hm
    rcases label i with x | a <;> rcases label j with c | b <;> simp only [contains, decide_eq_true_eq] <;> intro h hm
    · have := length_ups_child ht (mem_children.2 ⟨hm, h⟩)
      have := length_ups_le P c
      simp only [Sum.elim_inl]; omega
    · have := length_ups_le P x
      simp only [Sum.elim_inl, Sum.elim_inr]; omega
    all_goals cases h
  simp only [Org.wellFormed, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨⟨(acyclicCheck_iff _).2 (acyclic_of_rank _ hr), decide_eq_true fun _ _ _ _ _ h => (h rfl).elim⟩,
    fun i _ j _ => or_iff_not_imp_right.2 fun h => .inl (.inl ?_)⟩
  simp only [not_forall, Bool.not_eq_true', Bool.not_eq_false, List.contains_iff_mem] at h
  obtain ⟨b, hb, hb'⟩ := h
  exact label_injective ((mem_mu.1 hb).trans (mem_mu.1 hb').symm)

theorem constituentOf_completionOrg (hs : P.struct = true) (hG : P.Completes G) {i : Fin (completionOrg P G).n}
    {x : ℕ} (hi : label i = .inl x) (a : ℕ) :
    ConstituentOf (completionOrg P G).H (completionOrg P G).μ i a ↔ a ∈ G.leaves ∧ P.den G x a := by
  constructor
  · rintro ⟨j, h, -, ha⟩
    have hj := mem_mu.1 ha
    refine ⟨exists_label.1 ⟨j, hj⟩, (subPlus_leaf_iff hs hG hi hj).1 ?_⟩
    obtain rfl | h := Relation.reflTransGen_iff_eq_or_transGen.1 h
    · cases hi.symm.trans hj
    · exact h
  · rintro ⟨ha, h⟩
    obtain ⟨j, hj⟩ := (exists_label (P := P) (G := G) (z := .inr a)).2 ha
    exact ⟨j, ((subPlus_leaf_iff hs hG hi hj).2 h).to_reflTransGen, sub_leaf hj, mem_mu.2 hj⟩

theorem walk_blobs (hG : P.Completes G) {i j : Fin (completionOrg P G).n} {a b k : ℕ} (hi : label i = .inr a)
    (hj : label j = .inr b) (w : _root_.Form.Walk G.E k a b) : (completionOrg P G).H.Walk k i j := by
  induction k generalizing b j with
  | zero => cases w; cases label_injective (hi.trans hj.symm); exact .nil _
  | succ k ih =>
    obtain ⟨d, w, h⟩ := w.unsnoc
    obtain ⟨m, hm⟩ := (exists_label (P := P) (G := G) (z := .inr d)).2 (hG.edges _ h).1
    exact .snoc (ih hm w) (edge_iff.2 ⟨_, h, hm, hj⟩)

theorem completionOrg_walk_leaves {i j : Fin (completionOrg P G).n} {k : ℕ} (w : (completionOrg P G).H.Walk k i j)
    (hk : 1 ≤ k) :
    ∃ a b, label i = .inr a ∧ label j = .inr b ∧ _root_.Form.Walk G.E k a b := by
  induction w with
  | nil => omega
  | @snoc k _ _ _ w h ih =>
    obtain ⟨e, he, h1, h2⟩ := edge_iff.1 h
    obtain _ | k := k
    · cases w; exact ⟨_, _, h1, h2, .cons he (.nil _)⟩
    · obtain ⟨a, b, ha, hb, w⟩ := ih (by omega)
      cases hb.symm.trans h1
      exact ⟨a, _, ha, h2, w.snoc he⟩

theorem ans_iff_blobRoute (hs : P.struct = true) (hG : P.Completes G) (S T : List ℕ) (ℓ : ℕ) :
    P.Ans G S T ℓ ↔ ∃ i j, (∃ s ∈ S, label i = .inl s) ∧ (∃ t ∈ T, label j = .inl t) ∧
      BlobRoute (completionOrg P G).H (fun _ => True) i j ℓ := by
  constructor
  · intro h
    obtain ⟨a, b, k, ⟨⟨s, hS, ha⟩, la⟩, ⟨⟨t, hT, hb⟩, lb⟩, h1, h2, w⟩ := (P.RouteP_leaves hG).1 h
    have ref {x a} (ha : a ∈ G.leaves) : P.den G x a → x ∈ P.refs := fun ⟨o, ho, hx⟩ =>
      (P.struct_up hs (P.mem_refs_of_isHolder (hG.own a ha o ho).1) hx).1
    obtain ⟨i, hi⟩ := (exists_label (P := P) (G := G) (z := .inl s)).2 (ref la ha)
    obtain ⟨j, hj⟩ := (exists_label (P := P) (G := G) (z := .inl t)).2 (ref lb hb)
    obtain ⟨u, hu⟩ := (exists_label (P := P) (G := G) (z := .inr a)).2 la
    obtain ⟨v, hv⟩ := (exists_label (P := P) (G := G) (z := .inr b)).2 lb
    exact ⟨i, j, ⟨s, hS, hi⟩, ⟨t, hT, hj⟩, u, v, k, trivial, (subPlus_leaf_iff hs hG hi hu).2 ha,
      (subPlus_leaf_iff hs hG hj hv).2 hb, h1, h2, walk_blobs hG hu hv w⟩
  · rintro ⟨i, j, ⟨s, hS, hi⟩, ⟨t, hT, hj⟩, u, v, k, -, hu, hv, h1, h2, w⟩
    obtain ⟨a, b, ha, hb, w⟩ := completionOrg_walk_leaves w h1
    exact ⟨a, b, k, ⟨s, hS, (subPlus_leaf_iff hs hG hi ha).1 hu⟩, ⟨t, hT, (subPlus_leaf_iff hs hG hj hb).1 hv⟩, h1,
      h2, w⟩

theorem atoms_reaches_iff (hs : P.struct = true) (hG : P.Completes G) {i : Fin (completionOrg P G).n} {x : ℕ}
    (hi : label i = .inl x) (a ℓ : ℕ) :
    (completionOrg P G).atoms.reaches a i ℓ ↔ a ∈ G.leaves ∧ P.den G x a := by
  rw [← constituentOf_completionOrg hs hG hi]
  constructor
  · rintro ⟨_, y, m, hy, ha, hm, k, -, w⟩
    cases w with
    | nil => exact ⟨y, hm, hy, ha⟩
    | snoc _ h => obtain ⟨_, -, -, h⟩ := edge_iff.1 h; cases hi.symm.trans h
  · rintro ⟨y, h, hy, ha⟩
    exact ⟨i.2, y, i, hy, ha, h, 0, Nat.zero_le _, .nil _⟩

end Cascade.Form.Pres
