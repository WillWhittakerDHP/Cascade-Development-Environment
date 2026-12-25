import CascadeMemory.Form.Splits.Closure.OneGate
import CascadeMemory.Form.Splits.Closure.AdmissionBlocks

/-!
# Alternating trees of a criterion on a free product

A `GateTree` presents a criterion by alternating conjunctions and disjunctions over disjoint groups of
coordinates.  If every coordinate is essential, a criterion has at most one reduced tree
(`GateTree.unique`): its groups, its gates and the predicates of all its blocks are determined, for any
number of coordinates and any value types.  The root is the finest splitting of the passing family (AND)
or of the failing family (OR), and each child is the projection of that family to a group
(`block_eq_image`).
`GateTreeExistence` gives the tree.  There are no exclusive-or nodes here, so parity is a leaf;
`ExclusiveOrTree` adds them, for finitely many coordinates.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure

open Cascade.DutyAssignment.Contribution (Equipped)

/-- `C` for the conjunctive gate (`true`), its complement for the disjunctive gate (`false`): `C` is
a `g`-combination of `r`-local conditions iff `side g C` splits along `r`. -/
def side {α : Type} (g : Bool) (C : Set α) : Set α := {x | x ∈ C ↔ g = true}

/-- An alternating tree over the coordinates `ι`: a leaf is a criterion, a node a gate (`true` for AND,
`false` for OR), a partition of the coordinates and a tree on each group.  Siblings are indexed by
their groups, so they carry no order. -/
inductive GateTree : (ι : Type) → (ι → Type) → Type 1
  | leaf {ι : Type} {X : ι → Type} (C : Set (∀ i, X i)) : GateTree ι X
  | node {ι : Type} {X : ι → Type} (g : Bool) (r : Setoid ι)
      (child : ∀ k : Quotient r, GateTree {i // Quotient.mk r i = k} (fun i => X i.1)) : GateTree ι X

/-- No conjunction or disjunction of conditions on two or more groups expresses `C`: a single
coordinate, or a whole condition that does not distribute to its parts.  This is relative to the
gates AND and OR and to the given coordinates; parity of two bits is prime, and unary after a
recoding. -/
def Prime {ι : Type} {X : ι → Type} (C : Set (∀ i, X i)) : Prop :=
  ∀ g r, SplitsS r (side g C) → r = ⊤

namespace GateTree

/-- The criterion a tree presents. -/
def eval : {ι : Type} → {X : ι → Type} → GateTree ι X → Set (∀ i, X i)
  | _, _, leaf C => C
  | _, _, node true _ ch => {x | ∀ k, onBlock k x ∈ (ch k).eval}
  | _, _, node false _ ch => {x | ∃ k, onBlock k x ∈ (ch k).eval}

/-- The gate of the root, if it is not a leaf. -/
def gate : {ι : Type} → {X : ι → Type} → GateTree ι X → Option Bool
  | _, _, leaf _ => none
  | _, _, node g _ _ => some g

/-- Leaves are prime, every node has at least two children, and like gates are merged. -/
def Reduced : {ι : Type} → {X : ι → Type} → GateTree ι X → Prop
  | _, _, leaf C => Prime C
  | _, _, node g r ch => r ≠ ⊤ ∧ ∀ k, (ch k).Reduced ∧ (ch k).gate ≠ some g

end GateTree

variable {ι : Type} {X : ι → Type}

theorem side_true (C : Set (∀ i, X i)) : side true C = C := by ext; simp [side]

theorem side_false (C : Set (∀ i, X i)) : side false C = Cᶜ := by ext; simp [side]

theorem side_side (g : Bool) (C : Set (∀ i, X i)) : side g (side g C) = C := by
  cases g <;> simp [side_true, side_false]

theorem side_not (g : Bool) (C : Set (∀ i, X i)) : side (!g) C = (side g C)ᶜ := by
  cases g <;> simp [side_true, side_false]

theorem mem_side_eval {g : Bool} {r : Setoid ι}
    {ch : ∀ k : Quotient r, GateTree {i // Quotient.mk r i = k} (fun i => X i.1)} {x : ∀ i, X i} :
    x ∈ side g (GateTree.node g r ch).eval ↔ ∀ k, onBlock k x ∈ side g (ch k).eval := by
  cases g <;> simp [side, GateTree.eval]

/-! ### One block of a product -/

section Block

variable {r : Setoid ι} {C : Set (∀ i, X i)}
  {E : ∀ k : Quotient r, Set (∀ i : {i // Quotient.mk r i = k}, X i.1)}

open Classical in
/-- `e` on the group `k` and `c` elsewhere. -/
noncomputable def patch (k : Quotient r) (e : ∀ i : {i // Quotient.mk r i = k}, X i.1)
    (c : ∀ i, X i) : ∀ i, X i := fun i => if h : Quotient.mk r i = k then e ⟨i, h⟩ else c i

theorem patch_self (k : Quotient r) (e : ∀ i : {i // Quotient.mk r i = k}, X i.1) (c : ∀ i, X i) :
    onBlock k (patch k e c) = e := funext fun i => dif_pos i.2

theorem patch_of_ne {k : Quotient r} (e : ∀ i : {i // Quotient.mk r i = k}, X i.1) (c : ∀ i, X i)
    {i : ι} (h : Quotient.mk r i ≠ k) : patch k e c i = c i := dif_neg h

theorem patch_mem (hE : ∀ x, x ∈ C ↔ ∀ k, onBlock k x ∈ E k) {c : ∀ i, X i} (hc : c ∈ C)
    (k : Quotient r) (e : ∀ i : {i // Quotient.mk r i = k}, X i.1) :
    patch k e c ∈ C ↔ e ∈ E k := by
  rw [hE]
  refine ⟨fun h => patch_self k e c ▸ h k, fun h k' => ?_⟩
  by_cases hk : k' = k
  · subst hk; rwa [patch_self]
  · rw [show onBlock k' (patch k e c) = onBlock k' c from
      funext fun i => patch_of_ne _ _ (by rw [i.2]; exact hk)]
    exact (hE c).1 hc k'

theorem block_eq_image (hE : ∀ x, x ∈ C ↔ ∀ k, onBlock k x ∈ E k) (hne : C.Nonempty) (k : Quotient r) :
    E k = onBlock k '' C := by
  obtain ⟨c, hc⟩ := hne
  refine Set.ext fun e => ⟨fun he => ⟨_, (patch_mem hE hc k e).2 he, patch_self k e c⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact (hE x).1 hx k

theorem splitsS_of_blocks (hE : ∀ x, x ∈ C ↔ ∀ k, onBlock k x ∈ E k) : SplitsS r C :=
  fun y hy => (hE _).2 fun k => by
    convert (hE _).1 (hy k) k using 1
    funext i
    simp [onBlock, glue, i.2]

theorem equipped_block (hE : ∀ x, x ∈ C ↔ ∀ k, onBlock k x ∈ E k)
    (hC : ∀ i, Equipped Set.univ C i) (k : Quotient r) (i : {i // Quotient.mk r i = k}) :
    Equipped Set.univ (E k) i := by
  obtain ⟨x, -, hx, y, -, hxy, hy⟩ := hC i.1
  refine ⟨_, trivial, (hE x).1 hx k, onBlock k y, trivial,
    fun j hj => hxy j.1 fun e => hj (Subtype.ext e), fun h => hy ((hE y).2 fun k' => ?_)⟩
  by_cases hk : k' = k
  · exact hk ▸ h
  · convert (hE x).1 hx k' using 1
    funext j
    exact (hxy j.1 fun e => hk (by rw [← j.2, e, i.2])).symm

theorem splitsS_block (hE : ∀ x, x ∈ C ↔ ∀ k, onBlock k x ∈ E k) (hne : C.Nonempty)
    {s : Setoid ι} (hs : SplitsS s C) (k : Quotient r) :
    SplitsS (s.comap Subtype.val) (E k) := by
  obtain ⟨c, hc⟩ := hne
  intro y hy
  rw [← patch_mem hE hc]
  refine mem_of_agree hs fun q => ?_
  by_cases hq : ∃ i : {i // Quotient.mk r i = k}, Quotient.mk s i.1 = q
  · obtain ⟨i, rfl⟩ := hq
    refine ⟨_, (patch_mem hE hc k _).2 (hy (Quotient.mk _ i)), fun j hj => ?_⟩
    by_cases h : Quotient.mk r j = k
    · simp only [patch, dif_pos h, glue]
      rw [show Quotient.mk (s.comap Subtype.val) (⟨j, h⟩ : {i // Quotient.mk r i = k}) = Quotient.mk _ i
        from Quotient.sound (Quotient.exact hj : s j i.1)]
    · rw [patch_of_ne _ _ h, patch_of_ne _ _ h]
  · exact ⟨c, hc, fun j hj => patch_of_ne _ _ fun h => hq ⟨⟨j, h⟩, hj⟩⟩

theorem prime_of_isFinest (hE : ∀ x, x ∈ C ↔ ∀ k, onBlock k x ∈ E k) (hne : C.Nonempty)
    (hr : IsFinest r C) (k : Quotient r) {s : Setoid {i // Quotient.mk r i = k}}
    (hs : SplitsS s (E k)) : s = ⊤ := by
  classical
  let b (i : ι) : Quotient r × Option (Quotient s) :=
    (Quotient.mk r i, if h : Quotient.mk r i = k then some (Quotient.mk s ⟨i, h⟩) else none)
  have hb : Splits b C := fun y hy => (hE _).2 fun k' => by
    by_cases hk : k' = k
    · subst hk
      convert hs (fun q i => y (k', some q) i.1) (fun q => (hE _).1 (hy _) k') using 1
      funext i
      simp [onBlock, glue, b, i.2]
    · convert (hE _).1 (hy (k', none)) k' using 1
      funext i
      have : b i.1 = (k', none) := by simp [b, i.2, hk]
      simp [onBlock, glue, this]
  have hle := hr.2 (Setoid.ker b) (splits_of_ker b _ hne (fun _ _ e => Quotient.sound e) hb)
  refine Setoid.ext fun i j => ⟨fun _ => trivial, fun _ => Quotient.exact ?_⟩
  have h : b i.1 = b j.1 := hle (Quotient.exact (i.2.trans j.2.symm))
  simpa [b, i.2, j.2] using h

end Block

theorem equipped_side {C : Set (∀ i, X i)} {i : ι} (g : Bool) (h : Equipped Set.univ C i) :
    Equipped Set.univ (side g C) i := by
  cases g
  · rw [side_false]; exact equipped_compl h
  · rwa [side_true]

theorem gate_eq {C : Set (∀ i, X i)} (hC : ∀ i, Equipped Set.univ C i) {g g' : Bool} {r s : Setoid ι}
    (hr : SplitsS r (side g C)) (hs : SplitsS s (side g' C)) (hr' : r ≠ ⊤) (hs' : s ≠ ⊤) :
    g' = g := by
  by_contra h
  obtain rfl : g' = !g := by cases g <;> cases g' <;> simp_all
  rw [side_not] at hs
  exact (eq_top_of_and_or (Γ := Set.univ) (fun _ _ => trivial) ((relSplits_univ_iff _ _).2 hr)
    ((relSplits_univ_iff _ _).2 hs) fun i => equipped_side g (hC i)).elim hr' hs'

namespace GateTree

theorem isFinest {g : Bool} {r : Setoid ι} {ch}
    (ht : (node (X := X) g r ch).Reduced) (hC : ∀ i, Equipped Set.univ (node g r ch).eval i)
    (hne : (side g (node g r ch).eval).Nonempty) : IsFinest r (side g (node g r ch).eval) := by
  refine ⟨splitsS_of_blocks fun x => mem_side_eval, fun s hs i j hij => ?_⟩
  have hk := splitsS_block (fun x => mem_side_eval) hne hs (Quotient.mk r j)
  have hEk := equipped_block (fun x => mem_side_eval) (fun i => equipped_side g (hC i)) (Quotient.mk r j)
  suffices s.comap Subtype.val = (⊤ : Setoid {i // Quotient.mk r i = Quotient.mk r j}) from
    (this ▸ trivial : s.comap Subtype.val (⟨i, Quotient.sound hij⟩ : {i // Quotient.mk r i = Quotient.mk r j}) ⟨j, rfl⟩)
  obtain ⟨hred, hg⟩ := ht.2 (Quotient.mk r j)
  generalize ch (Quotient.mk r j) = t at hk hEk hred hg
  cases t with
  | leaf D => exact hred g _ hk
  | node g' r' ch' =>
    by_contra htop
    refine hg (congrArg some (gate_eq (fun i => ?_) hk
      (splitsS_of_blocks fun x => mem_side_eval) htop hred.1))
    simpa [side_side] using equipped_side g (hEk i)

theorem unique {t t' : GateTree ι X} (hC : ∀ i, Equipped Set.univ t.eval i) (ht : t.Reduced)
    (ht' : t'.Reduced) (h : t'.eval = t.eval) : t' = t := by
  induction t with
  | leaf C => cases t' with
    | leaf C' => exact congrArg leaf (by simpa only [eval] using h)
    | node g r ch =>
      exact absurd (ht g r (show SplitsS r (side g (leaf C).eval) from
        h ▸ splitsS_of_blocks fun x => mem_side_eval)) ht'.1
  | @node ι X g r ch ih => cases t' with
    | leaf C' =>
      exact absurd (ht' g r (show SplitsS r (side g (leaf C').eval) from
        h ▸ splitsS_of_blocks fun x => mem_side_eval)) ht.1
    | node g' r' ch' =>
      obtain rfl : g' = g := gate_eq hC (splitsS_of_blocks fun x => mem_side_eval)
        (h ▸ splitsS_of_blocks fun x => mem_side_eval) ht.1 ht'.1
      have hne : (side g' (node g' r ch).eval).Nonempty := by
        obtain ⟨i⟩ : Nonempty ι := by
          by_contra hι
          exact ht.1 (Setoid.ext fun i => (hι ⟨i⟩).elim)
        exact (equipped_side g' (hC i)).imp fun _ h => h.2.1
      have f := isFinest ht hC hne
      have f' := isFinest ht' (h ▸ hC) (h ▸ hne)
      obtain rfl : r' = r := le_antisymm (f'.2 _ (h ▸ f.1)) (f.2 _ (h ▸ f'.1))
      congr 1
      funext k
      have hk : side g' (ch' k).eval = side g' (ch k).eval := by
        rw [block_eq_image (E := fun k => side g' (ch' k).eval) (fun x => mem_side_eval) (h ▸ hne) k,
          block_eq_image (E := fun k => side g' (ch k).eval) (fun x => mem_side_eval) hne k, h]
      refine ih k (fun i => ?_) (ht.2 k).1 (ht'.2 k).1 (by rw [← side_side g' (ch' k).eval, hk, side_side])
      rw [← side_side g' (ch k).eval]
      exact equipped_side g' (equipped_block (E := fun k => side g' (ch k).eval)
        (fun x => mem_side_eval) (fun i => equipped_side g' (hC i)) k i)

end GateTree

end Cascade.Form.Splits.Closure
