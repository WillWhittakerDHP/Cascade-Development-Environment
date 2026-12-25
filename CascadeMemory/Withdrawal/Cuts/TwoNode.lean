import CascadeMemory.Withdrawal.Windows.JointField
import Cascade.Assembly.JoinTree
import Mathlib.Basic.Rel
import Mathlib.Data.Stream.Defs

/-!
# The two-node cut theorem for joint fields

On a free product `K → V` (carrier `Γ = univ`), with windows local to their scopes and a cut `K = KL ⊔ Sep ⊔ KR` given
by a three-valued side function, take one reading on `KL ∪ Sep` and one on `KR ∪ Sep`.  Their joint field is the
matched-pairs field (`Cascade.Withdrawal.Windows.field`) of the left-only and right-only solution sets over the
separator, hence the relational composition (`Cascade.Withdrawal.Windows.comp`) of the two interface relations
(`two_node_cut`).  For the matched-pairs field it is enough that the carrier is closed under gluing (`GlueClosed`), that
each surviving window is kept by a half on whose closed side it lies, and that the separator reading distinguishes
configurations that differ on the separator (`cut_eq_of_surviving`).  Without the condition on the carrier the equality
can fail (`constrained_carrier_breaks`).

Along a path the field on the two ends is the iterated composition of the windows, a withdrawn window counting as the
full relation (`path_field`). At the root cut of a tree family the composition follows from
`Cascade.TreeFamily.Tree.cut_image` (`tree_cut_field`).
-/

namespace Cascade.Withdrawal.Cuts.TwoNode

open Windows

/-- The three sides of a cut: left part `KL`, separator `Sep`, right part `KR`. -/
inductive Side | L | S | R
  deriving DecidableEq

section Cut

variable {K V ι W T U U' : Type}

/-- Glue a left and a right assignment: right values on `KR`, left values elsewhere. -/
def glue (side : K → Side) (xL xR : K → V) : K → V :=
  fun k => if side k = Side.R then xR k else xL k

/-- A carrier closed under gluing assignments that agree on the separator. -/
def GlueClosed (side : K → Side) (Γ : Set (K → V)) : Prop :=
  ∀ xL ∈ Γ, ∀ xR ∈ Γ, (∀ k, side k = Side.S → xL k = xR k) → glue side xL xR ∈ Γ

theorem glueClosed_univ (side : K → Side) : GlueClosed side (Set.univ : Set (K → V)) :=
  fun _ _ _ _ _ => trivial

theorem glue_left (side : K → Side) (xL xR : K → V) (k : K) (hk : side k ≠ Side.R) :
    glue side xL xR k = xL k := by
  simp [glue, hk]

theorem glue_right (side : K → Side) (xL xR : K → V)
    (hS : ∀ k, side k = Side.S → xL k = xR k) (k : K) (hk : side k ≠ Side.L) :
    glue side xL xR k = xR k := by
  unfold glue
  split_ifs with h
  · rfl
  · cases hs : side k
    · exact absurd hs hk
    · exact hS k hs
    · exact absurd hs h

theorem cut_eq_of_surviving (side : K → Side) {Γ : Set (K → V)} (hΓ : GlueClosed side Γ) (π : ι → (K → V) → W)
    (E : ι → Set W) (L R D : Set ι) (hLR : ∀ i ∉ D, i ∉ L ∨ i ∉ R)
    (hL : ∀ i ∉ D, i ∉ L → ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → π i y ∈ E i → π i x ∈ E i)
    (hR : ∀ i ∉ D, i ∉ R → ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → π i y ∈ E i → π i x ∈ E i)
    (σ : (K → V) → T) (hσ : ∀ x y, σ x = σ y → ∀ k, side k = Side.S → x k = y k)
    (a : (K → V) → U) (ha : ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → a x = a y)
    (b : (K → V) → U') (hb : ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → b x = b y) :
    (fun x => (a x, b x)) '' J Γ π E D = field σ σ a b (J Γ π E (D ∪ L)) (J Γ π E (D ∪ R)) := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨(x, x), ⟨J_mono Γ π E Set.subset_union_left hx, J_mono Γ π E Set.subset_union_left hx, rfl⟩, e⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy, hs⟩, e⟩
    have gl := glue_left side x y
    have gr := glue_right side x y (hσ x y hs)
    refine ⟨glue side x y, ⟨hΓ x hx.1 y hy.1 (hσ x y hs), fun i hi => ?_⟩, ?_⟩
    · obtain h | h := hLR i hi
      · exact hL i hi h _ _ gl (hx.2 i (by simp [hi, h]))
      · exact hR i hi h _ _ gr (hy.2 i (by simp [hi, h]))
    · exact (Prod.ext (ha _ _ gl) (hb _ _ gr)).trans e

/-- Restriction to the separator coordinates. -/
def restrictSep (side : K → Side) (x : K → V) : {k // side k = Side.S} → V :=
  fun k => x k.1

theorem restrictSep_eq_iff (side : K → Side) (x y : K → V) :
    restrictSep side x = restrictSep side y ↔ ∀ k, side k = Side.S → x k = y k := by
  constructor
  · intro h k hk
    exact congrFun h ⟨k, hk⟩
  · intro h
    funext k
    exact h k.1 k.2

theorem two_node_cut (side : K → Side)
    (π : ι → (K → V) → W) (E : ι → Set W) (left : ι → Prop)
    (hL : ∀ i, left i → ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → π i x = π i y)
    (hR : ∀ i, ¬ left i → ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → π i x = π i y)
    (σ : (K → V) → T) (hσ : ∀ x y, σ x = σ y ↔ ∀ k, side k = Side.S → x k = y k)
    (a : (K → V) → U) (ha : ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → a x = a y)
    (b : (K → V) → U') (hb : ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → b x = b y)
    (D : Set ι) :
    (fun x => (a x, b x)) '' J Set.univ π E D =
      comp (rel σ a (J Set.univ π E (D ∪ {i | ¬ left i})))
        (rel σ b (J Set.univ π E (D ∪ {i | left i}))) := by
  rw [← field_eq_comp]
  exact cut_eq_of_surviving side (glueClosed_univ side) π E _ _ D (fun i _ => by simp [em])
    (fun i _ h x y e => by rw [hL i (not_not.1 h) x y e]; exact id)
    (fun i _ h x y e => by rw [hR i h x y e]; exact id) σ (fun x y => (hσ x y).1) a ha b hb

end Cut

/-! ### The carrier hypothesis cannot be dropped -/

/-- Side function of the witness: coordinate `false` on the left, `true` on the right, empty
separator. -/
def bside : Bool → Side := fun k => if k then Side.R else Side.L

theorem constrained_carrier_breaks :
    let Γ : Set (Bool → Bool) := {x | x false = x true}
    let π : Empty → (Bool → Bool) → Unit := nofun
    let E : Empty → Set Unit := nofun
    (∀ x y : Bool → Bool, (fun _ => ()) x = (fun _ => ()) y ↔
        ∀ k, bside k = Side.S → x k = y k) ∧
    ((false, true) ∉ (fun x : Bool → Bool => (x false, x true)) '' J Γ π E ∅) ∧
    ((false, true) ∈ field (fun _ : Bool → Bool => ()) (fun _ : Bool → Bool => ())
        (fun x : Bool → Bool => x false) (fun x : Bool → Bool => x true)
        (J Γ π E (∅ ∪ {_i | ¬ False})) (J Γ π E (∅ ∪ {_i | False}))) := by
  intro Γ π E
  refine ⟨fun x y => ⟨fun _ k hk => by cases k <;> simp [bside] at hk, fun _ => rfl⟩, ?_, ?_⟩
  · rintro ⟨x, ⟨hx, -⟩, he⟩
    simp only [Prod.mk.injEq] at he
    have : x false = x «true» := hx
    rw [he.1, he.2] at this
    exact Bool.false_ne_true this
  · refine ⟨(fun _ => false, fun _ => true), ⟨⟨rfl, nofun⟩, ⟨rfl, nofun⟩,
      rfl⟩, rfl⟩

/-! ## Paths -/

section Path

variable {V : Type}

/-- Path windows on coordinates `ℕ`: window `k` reads `(x k, x (k+1))`. -/
def pathπ : ℕ → (ℕ → V) → V × V := fun k x => (x k, x (k + 1))

theorem setRel_comp_eq_comp (R S : Set (V × V)) : SetRel.comp R S = comp (Prod.swap ⁻¹' R) S := by
  ext ⟨u, w⟩
  rfl

/-- Iterated composition `R 0 ; R 1 ; … ; R (n-1)` (the diagonal for `n = 0`). -/
def chain : ℕ → (ℕ → Set (V × V)) → Set (V × V)
  | 0, _ => {p | p.1 = p.2}
  | n + 1, R => SetRel.comp (R 0) (chain n (fun k => R (k + 1)))

/-- Relaxing withdrawn windows: window `k ∈ D` becomes the full relation. -/
def relax (E : ℕ → Set (V × V)) (D : Set ℕ) : ℕ → Set (V × V) :=
  fun k => {p | k ∉ D → p ∈ E k}

theorem J_union_eq_relax {X ι W : Type} (Γ : Set X) (π : ι → X → W) (E : ι → Set W)
    (D D' : Set ι) :
    J Γ π E (D ∪ D') = J Γ π (fun i => {w | i ∉ D → w ∈ E i}) D' := by
  ext x
  simp only [J, Set.mem_ofPred_eq, Set.mem_union, not_or]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun i hi hD => h i ⟨hD, hi⟩⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun i ⟨hD, hi⟩ => h i hi hD⟩

/-- Side function for the cut at coordinate `1`: `0` left, `1` separator, the rest right. -/
def pside : ℕ → Side
  | 0 => Side.L
  | 1 => Side.S
  | _ + 2 => Side.R

theorem pside_S (k : ℕ) : pside k = Side.S ↔ k = 1 := by
  rcases k with _ | _ | k <;> simp [pside]

theorem pside_ne_R (k : ℕ) : pside k ≠ Side.R ↔ k ≤ 1 := by
  rcases k with _ | _ | k <;> simp [pside]

theorem pside_ne_L (k : ℕ) : pside k ≠ Side.L ↔ 1 ≤ k := by
  rcases k with _ | _ | k <;> simp [pside]

theorem rel_left_path (n : ℕ) (R : ℕ → Set (V × V)) :
    rel (fun x : ℕ → V => x 1) (fun x => x 0)
        (J Set.univ pathπ R ({k | n + 1 ≤ k} ∪ {i | ¬ i = 0})) =
      {p | (p.2, p.1) ∈ R 0} := by
  ext ⟨t, u⟩
  constructor
  · rintro ⟨x, ⟨-, hx⟩, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hx 0 (by simp)
  · intro h
    refine ⟨Stream'.cons u (fun _ => t), ⟨trivial, fun i hi => ?_⟩, rfl⟩
    have : i = 0 := by
      by_contra h0
      exact hi (Or.inr h0)
    subst this
    exact h

theorem rel_right_path (n : ℕ) (R : ℕ → Set (V × V)) :
    rel (fun x : ℕ → V => x 1) (fun x => x (n + 1))
        (J Set.univ pathπ R ({k | n + 1 ≤ k} ∪ {i | i = 0})) =
      (fun y : ℕ → V => (y 0, y n)) '' J Set.univ pathπ (fun k => R (k + 1)) {k | n ≤ k} := by
  ext ⟨t, w⟩
  constructor
  · rintro ⟨x, ⟨-, hx⟩, he⟩
    refine ⟨fun k => x (k + 1), ⟨trivial, fun i hi => ?_⟩, he⟩
    have := hx (i + 1) (by simp only [Set.mem_union, Set.mem_ofPred_eq] at hi ⊢; omega)
    exact this
  · rintro ⟨y, ⟨-, hy⟩, he⟩
    refine ⟨Stream'.cons (y 0) y, ⟨trivial, fun i hi => ?_⟩, he⟩
    rcases i with _ | i
    · exact absurd (Or.inr rfl) hi
    · exact hy i (by simp only [Set.mem_union, Set.mem_ofPred_eq] at hi ⊢; omega)

theorem path_field_all (n : ℕ) (R : ℕ → Set (V × V)) :
    (fun x : ℕ → V => (x 0, x n)) '' J Set.univ pathπ R {k | n ≤ k} = chain n R := by
  induction n generalizing R with
  | zero =>
    ext ⟨u, w⟩
    constructor
    · rintro ⟨x, -, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rfl
    · intro h
      change u = w at h
      subst h
      exact ⟨fun _ => u, ⟨trivial, fun i hi => absurd (Nat.zero_le i) hi⟩, rfl⟩
  | succ n ih =>
    have hcut := two_node_cut (K := ℕ) (V := V) pside pathπ R (fun i => i = 0)
      (fun i hi x y h => by
        subst hi
        simp only [pathπ]
        rw [h 0 ((pside_ne_R 0).2 (by omega)), h 1 ((pside_ne_R 1).2 le_rfl)])
      (fun i hi x y h => by
        simp only [pathπ]
        rw [h i ((pside_ne_L i).2 (by omega)), h (i + 1) ((pside_ne_L _).2 (by omega))])
      (fun x => x 1)
      (fun x y => ⟨fun h k hk => by rw [(pside_S k).1 hk]; exact h,
        fun h => h 1 ((pside_S 1).2 rfl)⟩)
      (fun x => x 0) (fun x y h => h 0 ((pside_ne_R 0).2 (by omega)))
      (fun x => x (n + 1)) (fun x y h => h (n + 1) ((pside_ne_L _).2 (by omega)))
      {k | n + 1 ≤ k}
    rw [hcut, rel_left_path, rel_right_path, ih]
    ext ⟨u, w⟩
    rfl

theorem path_field (n : ℕ) (E : ℕ → Set (V × V)) (D : Set ℕ) :
    (fun x : ℕ → V => (x 0, x n)) '' J Set.univ pathπ E (D ∪ {k | n ≤ k}) =
      chain n (relax E D) := by
  rw [J_union_eq_relax]
  exact path_field_all n (relax E D)

end Path

/-! ## Tree families -/

section Tree

open Cascade.TreeFamily

variable {α U U' : Type}

theorem tree_cut_field (vals : List α) (F G : Forest α)
    (p : α × Labels α → U) (q : α × Labels α → U') :
    (fun s => (p ((Tree.cut ⟨vals, F.append G⟩ F.len).ins s),
        q ((Tree.cut ⟨vals, F.append G⟩ F.len).out s))) ''
        {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      comp (rel Prod.fst p {x | (⟨vals, F⟩ : Tree α).Fits x})
        (rel Prod.fst q {y | (⟨vals, G⟩ : Tree α).Fits y}) := by
  rw [← field_eq_comp, field, matched, ← Tree.cut_image, Set.image_image]

end Tree

end Cascade.Withdrawal.Cuts.TwoNode
