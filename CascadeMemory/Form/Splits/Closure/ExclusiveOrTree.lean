import CascadeMemory.Form.Splits.Closure.ExclusiveOr

/-!
# The canonical tree with exclusive-or nodes

An `XorTree` is an alternating tree with a third kind of node, the exclusive or of the children or its
complement.  The parts of an exclusive or are determined only up to complement (`XorPresents.unique`): an
even number of them may be complemented, or an odd number if the node is complemented too.  Fix one
configuration `c` and require the children of every exclusive-or node to fail at `c`.  With finitely many
coordinates, all essential, exactly one reduced tree of this form then presents the criterion
(`existsUnique_xorTree`).  Over an admitted family that splits along `r`, the groups of `r` that matter to
the criterion are the coordinates of such a tree (`existsUnique_xorTree_blocks`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure

open Cascade.DutyAssignment.Contribution (Equipped)

/-- `C` splits along `r` by the gate `g`: `some true` is AND, `some false` is OR, `none` is exclusive or. -/
def GateSplits {ι : Type} {X : ι → Type} (g : Option Bool) (r : Setoid ι) (C : Set (∀ i, X i)) : Prop :=
  g.elim (XorSplits r C) fun g => SplitsS r (side g C)

/-- An alternating tree with nodes for AND (`node true`), OR (`node false`), exclusive or (`xor true`)
and complemented exclusive or (`xor false`). -/
inductive XorTree : (ι : Type) → (ι → Type) → Type 1
  | leaf {ι : Type} {X : ι → Type} (C : Set (∀ i, X i)) : XorTree ι X
  | node {ι : Type} {X : ι → Type} (g : Bool) (r : Setoid ι)
      (child : ∀ k : Quotient r, XorTree {i // Quotient.mk r i = k} (fun i => X i.1)) : XorTree ι X
  | xor {ι : Type} {X : ι → Type} (b : Bool) (r : Setoid ι)
      (child : ∀ k : Quotient r, XorTree {i // Quotient.mk r i = k} (fun i => X i.1)) : XorTree ι X

namespace XorTree

open Classical in
/-- The criterion a tree presents. -/
noncomputable def eval : {ι : Type} → {X : ι → Type} → XorTree ι X → Set (∀ i, X i)
  | _, _, leaf C => C
  | _, _, node true _ ch => {x | ∀ k, onBlock k x ∈ (ch k).eval}
  | _, _, node false _ ch => {x | ∃ k, onBlock k x ∈ (ch k).eval}
  | _, _, xor b _ ch => side b {x | Odd (∑ᶠ k, (decide (onBlock k x ∈ (ch k).eval)).toNat)}

/-- The gate of the root, if it is not a leaf. -/
def gate : {ι : Type} → {X : ι → Type} → XorTree ι X → Option (Option Bool)
  | _, _, leaf _ => none
  | _, _, node g _ _ => some (some g)
  | _, _, xor _ _ _ => some none

/-- Leaves split by no gate, every node has at least two children, like gates are merged, and the
children of an exclusive or fail at `c`. -/
def Reduced : {ι : Type} → {X : ι → Type} → (∀ i, X i) → XorTree ι X → Prop
  | _, _, _, leaf C => ∀ g r, GateSplits g r C → r = ⊤
  | _, _, c, node g r ch => r ≠ ⊤ ∧ ∀ k, (ch k).Reduced (onBlock k c) ∧ (ch k).gate ≠ some (some g)
  | _, _, c, xor _ r ch => r ≠ ⊤ ∧ ∀ k, (ch k).Reduced (onBlock k c) ∧ (ch k).gate ≠ some none ∧
      onBlock k c ∉ (ch k).eval

end XorTree

variable {ι : Type} {X : ι → Type} {r s : Setoid ι} {C : Set (∀ i, X i)}

theorem uniformChange_side (b : Bool) (h : UniformChange r C) : UniformChange r (side b C) := by
  intro i x x' z z' h1 h2
  have := h i x x' z z' h1 h2
  cases b <;> simp only [side, Set.mem_setOf_eq] <;> grind

theorem nonempty_of_ne_top (h : r ≠ ⊤) : Nonempty ι := by
  by_contra hι
  exact h (Setoid.ext fun i => (hι ⟨i⟩).elim)

section Finite

variable [Finite ι]

theorem xorSplits_side [Nonempty ι] (b : Bool) (h : XorSplits r C) : XorSplits r (side b C) :=
  xorSplits_iff.2 (uniformChange_side b (xorSplits_iff.1 h))

theorem xorSplits_block {f} (hf : XorPresents r C f) (hs : XorSplits s C) (c : ∀ i, X i)
    (k : Quotient r) : XorSplits (s.comap Subtype.val) {e | f k e = true} := by
  obtain ⟨i₀, hi₀⟩ := Quotient.exists_rep k
  have : Nonempty ι := ⟨i₀⟩
  have : Nonempty {i // Quotient.mk r i = k} := ⟨⟨i₀, hi₀⟩⟩
  obtain ⟨b, hb⟩ := hf.patch_mem k c
  refine xorSplits_iff.2 fun i x x' z z' h h' => ?_
  have := xorSplits_iff.1 hs i.1 (patch k x c) (patch k x' c) (patch k z c) (patch k z' c)
    (fun j hj => by
      by_cases hk : Quotient.mk r j = k
      · simpa [patch, hk] using h ⟨j, hk⟩ hj
      · simp [patch, hk])
    fun j hj => by
      by_cases hk : Quotient.mk r j = k
      · simpa [patch, hk] using h' ⟨j, hk⟩ hj
      · simp [patch, hk]
  rw [hb, hb, hb, hb] at this
  simp only [Set.mem_setOf_eq]
  cases b <;> grind

theorem xor_prime_of_finest {f} (hf : XorPresents r C f) (hr : ∀ s, XorSplits s C → r ≤ s)
    (k : Quotient r) {s : Setoid {i // Quotient.mk r i = k}} (hs : XorSplits s {e | f k e = true}) :
    s = ⊤ := by
  classical
  obtain ⟨i₀, hi₀⟩ := Quotient.exists_rep k
  have : Nonempty ι := ⟨i₀⟩
  have : Nonempty {i // Quotient.mk r i = k} := ⟨⟨i₀, hi₀⟩⟩
  let b (i : ι) : Quotient r × Option (Quotient s) :=
    (Quotient.mk r i, if h : Quotient.mk r i = k then some (Quotient.mk s ⟨i, h⟩) else none)
  have hle := hr (Setoid.ker b) (xorSplits_iff.2 fun i x x' z z' h h' => by
    by_cases hi : Quotient.mk r i = k
    · have hbj j (hj : Quotient.mk r j = k) : b i = b j ↔ s ⟨i, hi⟩ ⟨j, hj⟩ := by
        simp only [b, hi, hj, dite_true, Prod.mk.injEq, true_and, Option.some.injEq]
        exact Quotient.eq
      have hx (y y' : ∀ i, X i) (hy : ∀ j, ¬ Setoid.ker b i j → y j = y' j) :
          (y ∈ C ↔ y' ∈ C) ↔ (f k (onBlock k y) = true ↔ f k (onBlock k y') = true) := by
        obtain ⟨a, ha⟩ := hf.patch_mem k y
        have h1 := ha (onBlock k y)
        have h2 := ha (onBlock k y')
        rw [patch_onBlock k fun _ _ => rfl] at h1
        rw [patch_onBlock k fun j hj => hy j fun e => hj ((congrArg Prod.fst e).symm.trans hi)] at h2
        rw [h1, h2]
        cases a <;> grind
      rw [hx x x' fun j hj => (h j hj).1, hx z z' fun j hj => (h j hj).2]
      exact xorSplits_iff.1 hs ⟨i, hi⟩ _ _ _ _ (fun j hj => h j.1 fun e => hj ((hbj _ j.2).1 e))
        fun j hj => h' j.1 ((hbj _ j.2).2 hj)
    · have hbj j : Setoid.ker b i j ↔ r i j := by
        refine ⟨fun e => Quotient.exact (congrArg Prod.fst e), fun e => ?_⟩
        have e := Quotient.sound e
        have hj : Quotient.mk r j ≠ k := fun h => hi (e.trans h)
        show b i = b j
        simp only [b, hj, dite_false, e]
      simp only [hbj] at h h'
      exact xorSplits_iff.1 ⟨f, hf⟩ i x x' z z' h h')
  refine Setoid.ext fun i j => ⟨fun _ => trivial, fun _ => Quotient.exact ?_⟩
  have h : b i.1 = b j.1 := hle (Quotient.exact (i.2.trans j.2.symm))
  simpa [b, i.2, j.2] using h

theorem gateSplits_unique (hC : ∀ i, Equipped Set.univ C i) {g g' : Option Bool}
    (h : GateSplits g r C) (h' : GateSplits g' s C) (hr : r ≠ ⊤) (hs : s ≠ ⊤) : g' = g := by
  rcases g with _ | g <;> rcases g' with _ | g'
  · rfl
  · exact ((eq_top_of_side_xor hC h' h).elim hs hr).elim
  · exact ((eq_top_of_side_xor hC h h').elim hr hs).elim
  · exact congrArg some (gate_eq hC h h' hr hs)

theorem exists_xor_normal (h : XorSplits r C) (c : ∀ i, X i) :
    ∃ b f, XorPresents r (side b C) f ∧ ∀ k, f k (onBlock k c) = false := by
  classical
  have := Fintype.ofFinite (Quotient r)
  obtain ⟨f, hf⟩ := h
  have key (S : Finset (Quotient r)) (u v : Quotient r → Bool) :
      Odd (∑ k ∈ S, (u k ^^ v k).toNat) ↔ (Odd (∑ k ∈ S, (u k).toNat) ↔ ¬ Odd (∑ k ∈ S, (v k).toNat)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      simp only [Nat.odd_add, ← Nat.not_odd_iff_even, ih]
      by_cases h1 : Odd (∑ k ∈ S, (u k).toNat) <;> by_cases h2 : Odd (∑ k ∈ S, (v k).toNat) <;>
        cases u a <;> cases v a <;> simp [h1, h2, -Nat.not_odd_iff_even]
  refine ⟨decide (c ∉ C), fun k e => (f k e ^^ f k (onBlock k c)), fun x => ?_, fun k => by simp⟩
  rw [finsum_eq_sum_of_fintype, key]
  have h1 := hf x
  have h2 := hf c
  rw [finsum_eq_sum_of_fintype] at h1 h2
  rw [← h1, ← h2]
  simp only [side, Set.mem_setOf_eq, decide_eq_true_iff]

end Finite

namespace XorTree

theorem mem_side_node {g : Bool} {ch : ∀ k : Quotient r, XorTree {i // Quotient.mk r i = k} (fun i => X i.1)}
    {x : ∀ i, X i} : x ∈ side g (node g r ch).eval ↔ ∀ k, onBlock k x ∈ side g (ch k).eval := by
  cases g <;> simp [side, eval]

open Classical in
theorem xor_presents (b : Bool) (ch : ∀ k : Quotient r, XorTree {i // Quotient.mk r i = k} (fun i => X i.1)) :
    XorPresents r (side b (xor b r ch).eval) fun k e => decide (e ∈ (ch k).eval) := by
  intro x; rw [eval, side_side]; rfl

variable [Finite ι]

theorem xor_splits {b : Bool} {ch} (hr : r ≠ ⊤) : XorSplits r (xor (X := X) b r ch).eval := by
  have := nonempty_of_ne_top hr
  have := xorSplits_side b ⟨_, xor_presents b ch⟩
  rwa [side_side] at this

theorem Reduced.eq_top {t : XorTree ι X} {c : ∀ i, X i} (ht : t.Reduced c)
    (hC : ∀ i, Equipped Set.univ t.eval i) {g : Option Bool} (hs : GateSplits g s t.eval)
    (hg : t.gate ≠ some g) : s = ⊤ := by
  by_contra hs'
  cases t with
  | leaf C => exact hs' (ht g s hs)
  | node g' r ch =>
    exact hg (congrArg some (gateSplits_unique hC hs (g' := some g')
      (splitsS_of_blocks fun x => mem_side_node) hs' ht.1))
  | xor b r ch => exact hg (congrArg some (gateSplits_unique hC hs (g' := none) (xor_splits ht.1) hs' ht.1))

omit [Finite ι] in
theorem le_of_blocks (h : ∀ k : Quotient r, s.comap (Subtype.val : {i // Quotient.mk r i = k} → ι) = ⊤) :
    r ≤ s := fun i j hij =>
  (h (Quotient.mk r j) ▸ trivial : s.comap Subtype.val
    (⟨i, Quotient.sound hij⟩ : {i // Quotient.mk r i = Quotient.mk r j}) ⟨j, rfl⟩)

omit [Finite ι] in
theorem node_equipped {g : Bool} {ch} (hC : ∀ i, Equipped Set.univ (node (X := X) g r ch).eval i) (k) (i) :
    Equipped Set.univ (ch k).eval i := by
  rw [← side_side g (ch k).eval]
  exact equipped_side g (equipped_block (E := fun k => side g (ch k).eval)
    (fun x => mem_side_node) (fun i => equipped_side g (hC i)) k i)

theorem xor_equipped {b : Bool} {ch} (hC : ∀ i, Equipped Set.univ (xor (X := X) b r ch).eval i) (k) (i) :
    Equipped Set.univ (ch k).eval i := by
  simpa using (xor_presents b ch).equipped i (equipped_side b (hC i.1))

theorem node_finest {g : Bool} {ch} {c : ∀ i, X i} (ht : (node g r ch).Reduced c)
    (hC : ∀ i, Equipped Set.univ (node g r ch).eval i) (hne : (side g (node g r ch).eval).Nonempty)
    (hs : SplitsS s (side g (node g r ch).eval)) : r ≤ s :=
  le_of_blocks fun k => (ht.2 k).1.eq_top (g := some g) (node_equipped hC k)
    (splitsS_block (fun _ => mem_side_node) hne hs k) (ht.2 k).2

theorem xor_finest {b : Bool} {ch} {c : ∀ i, X i} (ht : (xor b r ch).Reduced c)
    (hC : ∀ i, Equipped Set.univ (xor b r ch).eval i) (hs : XorSplits s (xor b r ch).eval) : r ≤ s :=
  have := nonempty_of_ne_top ht.1
  le_of_blocks fun k => (ht.2 k).1.eq_top (g := none) (xor_equipped hC k)
    (by simpa using! xorSplits_block (xor_presents b ch) (xorSplits_side b hs) c k) (ht.2 k).2.1

omit [Finite ι] in
theorem xor_base {b : Bool} {ch} {c : ∀ i, X i} (ht : (xor b r ch).Reduced c) :
    c ∈ (xor b r ch).eval ↔ b = false := by
  have h : ¬ c ∈ side b (xor b r ch).eval := by
    rw [xor_presents b ch c]
    simp [fun k => (ht.2 k).2.2]
  cases b <;> simp_all [side]

theorem unique {t t' : XorTree ι X} {c : ∀ i, X i} (hC : ∀ i, Equipped Set.univ t.eval i)
    (ht : t.Reduced c) (ht' : t'.Reduced c) (h : t'.eval = t.eval) : t' = t := by
  revert ‹Finite ι›
  induction t with
  | leaf C => intro _; cases t' with
    | leaf C' => exact congrArg leaf (by simpa only [eval] using h)
    | node g r ch => exact absurd (ht (some g) r (show GateSplits _ _ (leaf C).eval from
        h ▸ splitsS_of_blocks (C := side g (node g r ch).eval) fun x => mem_side_node)) ht'.1
    | xor b r ch => exact absurd (ht none r (show GateSplits _ _ (leaf C).eval from
        h ▸ xor_splits (b := b) (ch := ch) ht'.1)) ht'.1
  | @node ι X g r ch ih =>
    intro _
    have hr : GateSplits (some g) r (node g r ch).eval := splitsS_of_blocks fun x => mem_side_node
    cases t' with
    | leaf C' => exact absurd (ht' _ r (show GateSplits _ _ (leaf C').eval from h ▸ hr)) ht.1
    | xor b r' ch' =>
      cases gateSplits_unique hC hr (g' := none) (h ▸ xor_splits (b := b) (ch := ch') ht'.1) ht.1 ht'.1
    | node g' r' ch' =>
      have hr' : GateSplits (some g') r' (node g r ch).eval :=
        h ▸ splitsS_of_blocks (C := side g' (node g' r' ch').eval) fun x => mem_side_node
      cases gateSplits_unique hC hr hr' ht.1 ht'.1
      have hne : (side g (node g r ch).eval).Nonempty :=
        let ⟨i⟩ := nonempty_of_ne_top ht.1
        (equipped_side g (hC i)).imp fun _ h => h.2.1
      obtain rfl : r' = r := le_antisymm (node_finest ht' (h ▸ hC) (h ▸ hne) (h ▸ hr)) (node_finest ht hC hne hr')
      congr 1
      funext k
      have hk : side g (ch' k).eval = side g (ch k).eval := by
        rw [block_eq_image (E := fun k => side g (ch' k).eval) (fun x => mem_side_node) (h ▸ hne) k,
          block_eq_image (E := fun k => side g (ch k).eval) (fun x => mem_side_node) hne k, h]
      exact ih k (node_equipped hC k) (ht.2 k).1 (ht'.2 k).1 (by rw [← side_side g (ch' k).eval, hk, side_side])
  | @xor ι X b r ch ih =>
    intro _
    have hr : GateSplits none r (xor b r ch).eval := xor_splits ht.1
    cases t' with
    | leaf C' => exact absurd (ht' _ r (show GateSplits _ _ (leaf C').eval from h ▸ hr)) ht.1
    | node g' r' ch' =>
      cases gateSplits_unique hC hr (g' := some g')
        (h ▸ splitsS_of_blocks (C := side g' (node g' r' ch').eval) fun x => mem_side_node) ht.1 ht'.1
    | xor b' r' ch' =>
      have hr' : XorSplits r' (xor b r ch).eval := h ▸ xor_splits (b := b') (ch := ch') ht'.1
      obtain rfl : r' = r := le_antisymm (xor_finest ht' (h ▸ hC) (h ▸ hr)) (xor_finest ht hC hr')
      have hb := xor_base ht'
      rw [h, xor_base ht] at hb
      obtain rfl : b' = b := by cases b <;> cases b' <;> simp_all
      congr 1
      funext k
      refine ih k (xor_equipped hC k) (ht.2 k).1 (ht'.2 k).1 (Set.ext fun e => ?_)
      rcases (h ▸ xor_presents b' ch').unique (xor_presents b' ch) c k with hk | hk
      · exact decide_eq_decide.1 (congrFun hk e)
      · have := congrFun hk (onBlock k c)
        simp [(ht.2 k).2.2, (ht'.2 k).2.2] at this

theorem exists_reduced {C : Set (∀ i, X i)} (hC : ∀ i, Equipped Set.univ C i) (c : ∀ i, X i) :
    ∃ t : XorTree ι X, t.Reduced c ∧ t.eval = C := by
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
  have small {r : Setoid ι} (hr : r ≠ ⊤) (k : Quotient r) : Nat.card {i // Quotient.mk r i = k} < n := by
    rw [← hn]
    obtain ⟨i, hi⟩ : ∃ i, Quotient.mk r i ≠ k := by
      by_contra! h
      exact hr (Setoid.ext fun a b => ⟨fun _ => trivial, fun _ => Quotient.exact ((h a).trans (h b).symm)⟩)
    exact Finite.card_subtype_lt hi
  by_cases hp : ∀ g r, GateSplits g r C → r = ⊤
  · exact ⟨leaf C, hp, rfl⟩
  push Not at hp
  obtain ⟨_ | g, s, hs, hs'⟩ := hp
  · have := nonempty_of_ne_top hs'
    obtain ⟨r, hr, hmin⟩ := exists_finest_xor C
    have hr' : r ≠ ⊤ := fun e => hs' (top_le_iff.1 (e ▸ hmin s hs))
    obtain ⟨b, f, hf, hc⟩ := exists_xor_normal hr c
    choose t ht htC using fun k => ih _ (small hr' k) (C := {e | f k e = true})
      (fun i => hf.equipped i (equipped_side b (hC i.1))) (onBlock k c) rfl
    refine ⟨xor b r t, ⟨hr', fun k => ⟨ht k, fun hg => ?_, by simp [htC, hc]⟩⟩, ?_⟩
    · have hp := fun s => xor_prime_of_finest hf
        (fun s hs => hmin s (by have := xorSplits_side b hs; rwa [side_side] at this)) k (s := s)
      rw [← htC] at hp
      have h1 := ht k
      generalize t k = u at hp hg h1
      cases u with
      | leaf => simp [gate] at hg
      | node => simp [gate] at hg
      | xor => exact h1.1 (hp _ (xor_splits h1.1))
    · rw [← side_side b C, eval]
      congr 1
      ext x
      simp only [htC, Set.mem_setOf_eq, Bool.decide_eq_true]
      exact (hf x).symm
  · obtain ⟨i⟩ := nonempty_of_ne_top hs'
    obtain ⟨d, -, hd, -⟩ := equipped_side g (hC i)
    obtain ⟨r, hr⟩ := exists_finest _ ⟨d, hd⟩
    have hr' : r ≠ ⊤ := fun e => hs' (top_le_iff.1 (e ▸ hr.2 s hs))
    have hE := mem_iff_blocks hr.1
    choose t ht htC using fun k => ih _ (small hr' k) (C := side g (onBlock k '' side g C))
      (fun i => equipped_side g (equipped_block hE (fun i => equipped_side g (hC i)) k i)) (onBlock k c) rfl
    refine ⟨node g r t, ⟨hr', fun k => ⟨ht k, fun hg => ?_⟩⟩, ?_⟩
    · have h1 := ht k
      have h2 := htC k
      generalize t k = u at h1 h2 hg
      cases u with
      | leaf => simp [gate] at hg
      | xor => simp [gate] at hg
      | node g' r' ch' =>
        obtain rfl : g' = g := by simpa [gate] using hg
        exact h1.1 (prime_of_isFinest hE ⟨d, hd⟩ hr k (by
          rw [← side_side g' (onBlock k '' side g' C), ← h2]
          exact splitsS_of_blocks fun x => mem_side_node))
    · rw [← side_side g C, ← side_side g (eval _)]
      congr 1
      ext x
      rw [mem_side_node, hE]
      simp only [htC, side_side]

end XorTree

theorem existsUnique_xorTree [Finite ι] (hC : ∀ i, Equipped Set.univ C i) (c : ∀ i, X i) :
    ∃! t : XorTree ι X, t.Reduced c ∧ t.eval = C := by
  obtain ⟨t, ht, rfl⟩ := XorTree.exists_reduced hC c
  exact ⟨t, ⟨ht, rfl⟩, fun _ h => XorTree.unique hC ht h.1 h.2⟩

theorem existsUnique_xorTree_blocks [Finite ι] {Γ : Set (∀ i, X i)} (hΓ : SplitsS r Γ) (C : Set (∀ i, X i))
    {c : ∀ i, X i} (hc : c ∈ Γ) :
    ∃! t : XorTree {k // Equipped Set.univ (unblock (r := r) (Γ := Γ) ⁻¹' C) k} (fun k => BlockState r Γ k.1),
      t.Reduced (fun k => ⟨onBlock k.1 c, c, hc, rfl⟩) ∧
        ∀ x (hx : x ∈ Γ), x ∈ C ↔ (fun k => ⟨onBlock k.1 x, x, hx, rfl⟩) ∈ t.eval := by
  classical
  obtain ⟨D, hD, h⟩ := exists_on_equipped (finiteExclusion_of_finite (unblock (r := r) (Γ := Γ) ⁻¹' C))
  have key (E) : (∀ x (hx : x ∈ Γ), x ∈ C ↔ (fun k => ⟨onBlock k.1 x, x, hx, rfl⟩) ∈ E) ↔ E = D := by
    refine ⟨fun hE => Set.ext fun y => ?_, fun e x hx => e ▸ h fun k => ⟨onBlock k x, x, hx, rfl⟩⟩
    let z (k : Quotient r) : BlockState r Γ k :=
      if hk : Equipped Set.univ (unblock (r := r) (Γ := Γ) ⁻¹' C) k then y ⟨k, hk⟩
      else ⟨onBlock k c, c, hc, rfl⟩
    have hz (k) : z k.1 = y k := dif_pos k.2
    have h1 := (hE (unblock z) ((unblock_bijOn hΓ).mapsTo trivial)).symm.trans (h z)
    simp only [hz] at h1
    convert h1 using 2
    funext k
    refine Subtype.ext (funext ?_)
    rw [← hz]
    rintro ⟨i, hi⟩
    simp only [onBlock, unblock]
    generalize k.1 = q at hi
    subst hi
    rfl
  simp only [key]
  exact existsUnique_xorTree hD _

end Cascade.Form.Splits.Closure
