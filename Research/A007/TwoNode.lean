import Research.A007.Joint
import Cascade.Assembly.JoinTree

/-!
# A007: the two-node cut theorem for joint fields

Research Lean, commission A007 (formalizer-3). Not part of any release.

On a free product `K → V` (carrier `Γ = univ`), with windows local to their scopes and a cut
`K = KL ⊔ Sep ⊔ KR` given by a three-valued side function, the joint field of two readings, one
on `KL ∪ Sep` and one on `KR ∪ Sep`, is the matched-pairs field (`Research.A007.field`) of the
left-only and right-only solution sets over the separator, hence the relational composition
(`Research.A007.comp`) of the two interface relations. The carrier hypothesis is isolated as
gluing-closure (`GlueClosed`); `constrained_carrier_breaks` shows it cannot be dropped.
-/

namespace Research.A007.TwoNode

open Research.A007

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

/-- **Cut decomposition (general carrier closed under gluing).** -/
theorem cut_field_of_glueClosed (side : K → Side) (Γ : Set (K → V)) (hΓ : GlueClosed side Γ)
    (π : ι → (K → V) → W) (E : ι → Set W) (left : ι → Prop)
    (hL : ∀ i, left i → ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → π i x = π i y)
    (hR : ∀ i, ¬ left i → ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → π i x = π i y)
    (σ : (K → V) → T) (hσ : ∀ x y, σ x = σ y ↔ ∀ k, side k = Side.S → x k = y k)
    (a : (K → V) → U) (ha : ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → a x = a y)
    (b : (K → V) → U') (hb : ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → b x = b y)
    (D : Set ι) :
    (fun x => (a x, b x)) '' J Γ π E D =
      field σ σ a b (J Γ π E (D ∪ {i | ¬ left i})) (J Γ π E (D ∪ {i | left i})) := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨x, hx, hxe⟩
    refine ⟨(x, x), ⟨J_mono Γ π E Set.subset_union_left hx,
      J_mono Γ π E Set.subset_union_left hx, rfl⟩, hxe⟩
  · rintro ⟨⟨xL, xR⟩, ⟨⟨hxL, hEL⟩, ⟨hxR, hER⟩, hsep⟩, he⟩
    have hS : ∀ k, side k = Side.S → xL k = xR k := (hσ xL xR).1 hsep
    have gl : ∀ k, side k ≠ Side.R → glue side xL xR k = xL k := glue_left side xL xR
    have gr : ∀ k, side k ≠ Side.L → glue side xL xR k = xR k := glue_right side xL xR hS
    refine ⟨glue side xL xR, ⟨hΓ xL hxL xR hxR hS, fun i hi => ?_⟩, ?_⟩
    · by_cases hli : left i
      · rw [hL i hli _ _ gl]
        exact hEL i (by simp [hi, hli])
      · rw [hR i hli _ _ gr]
        exact hER i (by simp [hi, hli])
    · simp only at he ⊢
      rw [ha _ _ gl, hb _ _ gr]
      exact he

/-- **Cut decomposition on the free product (item 1).** For the free carrier `Γ = univ`, the joint
field of a left reading `a` and a right reading `b` on `J(D)` equals the matched-pairs field, over
the separator reading `σ`, of the left-only solutions `J(D ∪ right windows)` and the right-only
solutions `J(D ∪ left windows)`. -/
theorem cut_field (side : K → Side)
    (π : ι → (K → V) → W) (E : ι → Set W) (left : ι → Prop)
    (hL : ∀ i, left i → ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → π i x = π i y)
    (hR : ∀ i, ¬ left i → ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → π i x = π i y)
    (σ : (K → V) → T) (hσ : ∀ x y, σ x = σ y ↔ ∀ k, side k = Side.S → x k = y k)
    (a : (K → V) → U) (ha : ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → a x = a y)
    (b : (K → V) → U') (hb : ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → b x = b y)
    (D : Set ι) :
    (fun x => (a x, b x)) '' J Set.univ π E D =
      field σ σ a b (J Set.univ π E (D ∪ {i | ¬ left i})) (J Set.univ π E (D ∪ {i | left i})) :=
  cut_field_of_glueClosed side Set.univ (glueClosed_univ side) π E left hL hR σ hσ a ha b hb D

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

/-- **Item 1 with explicit scopes and separator restriction.** Windows are local to their scope
sets; left windows have scope in `KL ∪ Sep`, the others in `KR ∪ Sep`. -/
theorem cut_field_scoped (side : K → Side) (scope : ι → Set K)
    (π : ι → (K → V) → W) (E : ι → Set W) (left : ι → Prop)
    (hloc : ∀ i x y, (∀ k ∈ scope i, x k = y k) → π i x = π i y)
    (hsL : ∀ i, left i → ∀ k ∈ scope i, side k ≠ Side.R)
    (hsR : ∀ i, ¬ left i → ∀ k ∈ scope i, side k ≠ Side.L)
    (a : (K → V) → U) (ha : ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → a x = a y)
    (b : (K → V) → U') (hb : ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → b x = b y)
    (D : Set ι) :
    (fun x => (a x, b x)) '' J Set.univ π E D =
      field (restrictSep side) (restrictSep side) a b
        (J Set.univ π E (D ∪ {i | ¬ left i})) (J Set.univ π E (D ∪ {i | left i})) :=
  cut_field side π E left
    (fun i hi x y h => hloc i x y (fun k hk => h k (hsL i hi k hk)))
    (fun i hi x y h => hloc i x y (fun k hk => h k (hsR i hi k hk)))
    (restrictSep side) (restrictSep_eq_iff side) a ha b hb D

/-- **Two-node cut (item 2).** The joint field is the relational composition of the left and
right interface relations. -/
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
  rw [cut_field side π E left hL hR σ hσ a ha b hb D, field_eq_comp]

/-- Item 2 with explicit scopes and the separator restriction. -/
theorem two_node_cut_scoped (side : K → Side) (scope : ι → Set K)
    (π : ι → (K → V) → W) (E : ι → Set W) (left : ι → Prop)
    (hloc : ∀ i x y, (∀ k ∈ scope i, x k = y k) → π i x = π i y)
    (hsL : ∀ i, left i → ∀ k ∈ scope i, side k ≠ Side.R)
    (hsR : ∀ i, ¬ left i → ∀ k ∈ scope i, side k ≠ Side.L)
    (a : (K → V) → U) (ha : ∀ x y, (∀ k, side k ≠ Side.R → x k = y k) → a x = a y)
    (b : (K → V) → U') (hb : ∀ x y, (∀ k, side k ≠ Side.L → x k = y k) → b x = b y)
    (D : Set ι) :
    (fun x => (a x, b x)) '' J Set.univ π E D =
      comp (rel (restrictSep side) a (J Set.univ π E (D ∪ {i | ¬ left i})))
        (rel (restrictSep side) b (J Set.univ π E (D ∪ {i | left i}))) := by
  rw [cut_field_scoped side scope π E left hloc hsL hsR a ha b hb D, field_eq_comp]

end Cut

/-! ### The carrier hypothesis cannot be dropped -/

/-- Side function of the witness: coordinate `false` on the left, `true` on the right, empty
separator. -/
def bside : Bool → Side := fun k => if k then Side.R else Side.L

/-- **A constrained carrier breaks item 1.** Two coordinates `false` (left) and `true` (right),
empty separator, no windows, carrier `Γ = {x | x false = x true}` (the diagonal). The joint field
of `(x false, x true)` is the diagonal, but the matched-pairs field over the (trivial) separator
is all of `Bool × Bool`; e.g. `(false, true)` is in the second, not the first. -/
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
    have : x false = x true := hx
    rw [he.1, he.2] at this
    exact Bool.false_ne_true this
  · refine ⟨(fun _ => false, fun _ => true), ⟨⟨rfl, nofun⟩, ⟨rfl, nofun⟩,
      rfl⟩, rfl⟩

/-! ## Item 3: paths -/

section Path

variable {V : Type}

/-- Path windows on coordinates `ℕ`: window `k` reads `(x k, x (k+1))`. -/
def pathπ : ℕ → (ℕ → V) → V × V := fun k x => (x k, x (k + 1))

/-- Composition of binary relations, `R ; S`. -/
def rcomp (R S : Set (V × V)) : Set (V × V) := {p | ∃ v, (p.1, v) ∈ R ∧ (v, p.2) ∈ S}

theorem rcomp_eq_comp (R S : Set (V × V)) : rcomp R S = comp (Prod.swap ⁻¹' R) S := by
  ext ⟨u, w⟩
  rfl

/-- Iterated composition `R 0 ; R 1 ; … ; R (n-1)` (the diagonal for `n = 0`). -/
def chain : ℕ → (ℕ → Set (V × V)) → Set (V × V)
  | 0, _ => {p | p.1 = p.2}
  | n + 1, R => rcomp (R 0) (chain n (fun k => R (k + 1)))

/-- Relaxing withdrawn windows: window `k ∈ D` becomes the full relation. -/
def relax (E : ℕ → Set (V × V)) (D : Set ℕ) : ℕ → Set (V × V) :=
  fun k => {p | k ∉ D → p ∈ E k}

/-- Withdrawing `D` is the same as relaxing `D` to the full relation (generic). -/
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

/-- Prepend a value to a sequence. -/
def cons0 (v : V) (y : ℕ → V) : ℕ → V
  | 0 => v
  | k + 1 => y k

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
    refine ⟨cons0 u (fun _ => t), ⟨trivial, fun i hi => ?_⟩, rfl⟩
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
    refine ⟨cons0 (y 0) y, ⟨trivial, fun i hi => ?_⟩, he⟩
    rcases i with _ | i
    · exact absurd (Or.inr rfl) hi
    · exact hy i (by simp only [Set.mem_union, Set.mem_ofPred_eq] at hi ⊢; omega)

/-- **Path field, all windows enforced (item 3, core).** On the free product `ℕ → V` with path
windows `0, …, n-1` (windows `k ≥ n` withdrawn, i.e. absent), the field on `(x 0, x n)` is the
iterated composition `R 0 ; … ; R (n-1)`. Proved by induction through `two_node_cut`. -/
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

/-- **Path field with withdrawal (item 3).** Withdrawing a set `D` of windows gives the iterated
composition of the relaxed windows (withdrawn windows replaced by the full relation). -/
theorem path_field (n : ℕ) (E : ℕ → Set (V × V)) (D : Set ℕ) :
    (fun x : ℕ → V => (x 0, x n)) '' J Set.univ pathπ E (D ∪ {k | n ≤ k}) =
      chain n (relax E D) := by
  rw [J_union_eq_relax]
  exact path_field_all n (relax E D)

end Path

/-! ## Item 5: tree families, with the release's `Tree.cut_image` -/

section Tree

open Cascade.TreeFamily

variable {α U U' : Type}

/-- **Two-node cut for a tree family.** For readings `p` of the inside (`F`) part and `q` of the
outside (`G`) part of the root cut of `⟨vals, F.append G⟩`, the joint field of `(p, q)` equals the
relational composition of the two halves' (root value, reading) relations. -/
theorem tree_cut_field (vals : List α) (F G : Forest α)
    (p : α × Labels α → U) (q : α × Labels α → U') :
    (fun s => (p ((Tree.cut ⟨vals, F.append G⟩ F.len).ins s),
        q ((Tree.cut ⟨vals, F.append G⟩ F.len).out s))) ''
        {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      comp (rel Prod.fst p {x | (⟨vals, F⟩ : Tree α).Fits x})
        (rel Prod.fst q {y | (⟨vals, G⟩ : Tree α).Fits y}) := by
  rw [← field_eq_comp, field, matched, ← Tree.cut_image, Set.image_image]

end Tree

end Research.A007.TwoNode
