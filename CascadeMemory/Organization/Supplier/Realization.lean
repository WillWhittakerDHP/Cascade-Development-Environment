import Organization.Supplier
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.DeriveFintype

/-!
# Which suppliers are organizations, at finitely many keys and bearers

A supplier of the four structural relations (`Cascade.Reference.Atoms`) obeys no law.  The supplier of a
well-formed organization obeys the five of `Organizational`, and at finitely many keys and bearers it obeys
nothing else (`exists_org_agree`): every supplier with the five laws is, there, a well-formed organization
with as many blobs as one likes.  The organization satisfies the reflexive disjointness clause
(`FinHigraph.disjointStar`) when moreover no bearer is in two components of a whole, which that clause forces
(`componentsDisjoint_atoms`); the printed clause of `Org.wellFormed` only excludes three, since a bearer's
blob may stand in one component itself and in another below a subblob.

The construction (`Blob.org`) puts one atomic blob per bearer below the wholes; a blob with two components
around it makes the bearer a constituent that is no member, and places it in a second component; a chain of
blobs leads to each whole, the `j`-th holding the bearers that reach it within `j` steps.

When the supplier holds of finitely many bearers and gains nothing beyond some length, the agreement is at
every key of the first `N` wholes and every bearer, with a known number of blobs (`exists_org_eq`).

Two things the laws do not see.  Each is about one whole, and containment between wholes is no key, so nothing
here says which whole lies in which.  And blobs that no key names are free: with their number bounded there are
further laws.  With fewer than three blobs no bearer is in a component (`three_le_of_inComponent`) and every constituent
is a member (`three_le_of_constituent_not_member`).  Three blobs suffice for both to fail (`three_blobs`).
-/

namespace Cascade.Organization.Supplier.Realization
open Cascade Cascade.Reference Cascade.FinHigraph

/-- The laws that being the supplier of a well-formed organization puts on the four structural relations. -/
structure Organizational (A : Atoms) : Prop where
  reaches_zero : ∀ X b, A.reaches b X 0 ↔ A.constituent X b
  reaches_succ : ∀ X b ℓ, A.reaches b X ℓ → A.reaches b X (ℓ + 1)
  constituent_of_member : ∀ X b, A.member X b → A.constituent X b
  /-- A whole with a bearer in some component has no member, and its constituents are those of its components. -/
  components : ∀ X, (∃ c b, A.inComponent X c b) →
    ∀ b, ¬ A.member X b ∧ (A.constituent X b ↔ ∃ c, A.inComponent X c b)
  /-- No bearer is in three components of a whole. -/
  overlap : ∀ X b c₁ c₂ c₃, A.inComponent X c₁ b → A.inComponent X c₂ b → A.inComponent X c₃ b →
    c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃

/-- No bearer is in two components of a whole. -/
def ComponentsDisjoint (A : Atoms) : Prop :=
  ∀ X b c₁ c₂, A.inComponent X c₁ b → A.inComponent X c₂ b → c₁ = c₂

theorem reaches_mono {A : Atoms} (h : Organizational A) {X b j k : ℕ} (hjk : j ≤ k)
    (hr : A.reaches b X j) : A.reaches b X k := by
  induction hjk with
  | refl => exact hr
  | step _ ih => exact h.reaches_succ _ _ _ ih

section General
variable {n : ℕ} (H : FinHigraph n) (μ : Fin n → List ℕ)

theorem constituentOf_iff (x : Fin n) (b : ℕ) :
    ConstituentOf H μ x b ↔ (H.sub x = [] ∧ b ∈ μ x) ∨ ∃ y ∈ H.sub x, ConstituentOf H μ y b := by
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    rcases Relation.ReflTransGen.cases_head ha with rfl | ⟨y, hy, hya⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨y, hy, a, hya, h1, h2⟩
  · rintro (⟨h1, h2⟩ | ⟨y, hy, a, hya, h1, h2⟩)
    · exact ⟨x, .refl, h1, h2⟩
    · exact ⟨a, .head hy hya, h1, h2⟩

theorem ordMeans_atom_iff (x : Fin n) (b : ℕ) :
    OrdMeans H μ x (.atom b) ↔ (H.sub x = [] ∧ b ∈ μ x) ∨
      (H.partitioned x = false ∧ ∃ y ∈ H.sub x, OrdMeans H μ y (.atom b)) := by
  constructor
  · intro h
    rcases ordMeans_cases H μ h with ⟨h1, d, hd, e⟩ | ⟨-, hp, y, hy, h⟩ | ⟨-, vs, e, -⟩
    · cases e; exact .inl ⟨h1, hd⟩
    · exact .inr ⟨hp, y, hy, h⟩
    · cases e
  · rintro (⟨h1, h2⟩ | ⟨hp, y, hy, h⟩)
    · exact .atom h1 h2
    · exact .union (List.ne_nil_of_mem hy) hp hy h

theorem partitioned_iff (x : Fin n) :
    H.partitioned x = true ↔ ∃ y ∈ H.sub x, ∃ z ∈ H.sub x, H.comp x y ≠ H.comp x z := by
  have : (H.labels x).length = ((H.sub x).map (H.comp x)).toFinset.card := by
    rw [List.card_toFinset]; rfl
  rw [partitioned, decide_eq_true_iff, this, ← Nat.lt_iff_add_one_le, Finset.one_lt_card]
  simp

theorem three_le_of_partitioned (hc : H.acyclicCheck = true) {x : Fin n} (h : H.partitioned x = true) : 3 ≤ n := by
  obtain ⟨y, hy, z, hz, hne⟩ := (partitioned_iff H x).1 h
  have ne {w} (hw : w ∈ H.sub x) : x ≠ w := by
    rintro rfl
    exact H.acyclic_of_check hc _ (.single hw)
  have hyz : y ≠ z := fun e => hne (by rw [e])
  have := Finset.card_le_univ {x, y, z}
  rwa [Finset.card_eq_three.2 ⟨_, _, _, ne hy, ne hz, hyz, rfl⟩, Fintype.card_fin] at this

theorem ordMeans_of_constituentOf (hp : ∀ x, H.partitioned x = false) {x : Fin n} {b : ℕ}
    (h : ConstituentOf H μ x b) : OrdMeans H μ x (.atom b) := by
  obtain ⟨a, ha, h1, h2⟩ := h
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl => exact .atom h1 h2
  | head hy _ ih => exact (ordMeans_atom_iff H μ _ _).2 (.inr ⟨hp _, _, hy, ih⟩)

theorem subPlus_iff (x a : Fin n) :
    H.SubPlus x a ↔ ∃ y ∈ H.sub x, y = a ∨ H.SubPlus y a := by
  rw [SubPlus, Relation.TransGen.head'_iff]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [Relation.reflTransGen_iff_eq_or_transGen]
  exact or_congr_left eq_comm

theorem walk_zero {x y : Fin n} (h : H.Walk 0 x y) : x = y := by cases h; rfl

theorem organizational_atoms {O : Org} (h : O.wellFormed = true) : Organizational O.atoms where
  reaches_zero X b := by
    constructor
    · rintro ⟨hX, y, a, hy, hb, hs, k, hk, hw⟩
      obtain rfl : k = 0 := by omega
      cases hw
      exact ⟨hX, y, hs, hy, hb⟩
    · rintro ⟨hX, y, hs, hy, hb⟩
      exact ⟨hX, y, _, hy, hb, hs, 0, le_rfl, .nil _⟩
  reaches_succ X b ℓ := by
    rintro ⟨hX, y, a, hy, hb, hs, k, hk, hw⟩
    exact ⟨hX, y, a, hy, hb, hs, k, by omega, hw⟩
  constituent_of_member X b := by
    rintro ⟨hX, hm⟩
    refine ⟨hX, ?_⟩
    suffices key : ∀ x (v : Value ℕ), OrdMeans O.H O.μ x v → ∀ b', v = .atom b' →
        ConstituentOf O.H O.μ x b' from key _ _ hm b rfl
    intro x v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h1 h2 => intro b' e; cases e; exact ⟨_, .refl, h1, h2⟩
    | union _ _ hy _ ih =>
      intro b' e
      exact (constituentOf_iff _ _ _ _).2 (.inr ⟨_, hy, ih b' e⟩)
    | prod _ _ _ => intro b' e; cases e
    | nil => trivial
    | cons _ _ _ _ _ => trivial
  components X := by
    rintro ⟨c, b₀, hX, hp, -⟩ b
    refine ⟨fun ⟨_, hm⟩ => not_means_atom_of_partitioned O.H O.μ hp b hm, ?_⟩
    constructor
    · rintro ⟨_, hc⟩
      rcases (constituentOf_iff _ _ _ _).1 hc with ⟨h0, -⟩ | ⟨y, hy, hyb⟩
      · rw [O.H.partitioned_false_of_sub_nil h0] at hp; cases hp
      · exact ⟨O.H.comp ⟨X, hX⟩ y, hX, hp, y, (O.H.mem_component_iff _ _ _).2 ⟨hy, rfl⟩, hyb⟩
    · rintro ⟨c, _, _, y, hy, hyb⟩
      exact ⟨hX, (constituentOf_iff _ _ _ _).2 (.inr ⟨y, O.H.mem_sub_of_mem_component hy, hyb⟩)⟩
  overlap X b c₁ c₂ c₃ := by
    rintro ⟨hX, -, y₁, h₁, a₁, s₁, t₁, b₁⟩ ⟨_, -, y₂, h₂, a₂, s₂, t₂, b₂⟩ ⟨_, -, y₃, h₃, a₃, s₃, t₃, b₃⟩
    have hc := O.acyclic_of_wellFormed h
    have uniq : ∀ {x y : Fin O.n}, O.H.sub x = [] → O.H.sub y = [] → b ∈ O.μ x → b ∈ O.μ y → x = y :=
      fun hx hy hbx hby => by_contra fun hne => O.atomic_disjoint h hne hx hy hbx hby
    obtain rfl := uniq t₁ t₂ b₁ b₂
    obtain rfl := uniq t₁ t₃ b₁ b₃
    have hd : O.H.disjointSource = true := by
      simp only [Org.wellFormed, Bool.and_eq_true] at h; exact h.1.2
    simp only [disjointSource, decide_eq_true_eq] at hd
    rw [mem_component_iff] at h₁ h₂ h₃
    obtain ⟨m₁, rfl⟩ := h₁
    obtain ⟨m₂, rfl⟩ := h₂
    obtain ⟨m₃, rfl⟩ := h₃
    have key : ∀ {y z}, y ∈ O.H.sub ⟨X, hX⟩ → z ∈ O.H.sub ⟨X, hX⟩ → O.H.SubPlus y a₁ → O.H.SubPlus z a₁ →
        O.H.comp ⟨X, hX⟩ y = O.H.comp ⟨X, hX⟩ z := fun hy hz p q => by_contra fun hne =>
      hd _ _ hy _ hz hne a₁ ((O.H.mem_desc_iff hc _ _).2 p) ((O.H.mem_desc_iff hc _ _).2 q)
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 s₁ with e₁ | p₁ <;>
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 s₂ with e₂ | p₂ <;>
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 s₃ with e₃ | p₃
    · exact .inl (by rw [← e₁, ← e₂])
    · exact .inl (by rw [← e₁, ← e₂])
    · exact .inr (.inl (by rw [← e₁, ← e₃]))
    · exact .inr (.inr (key m₂ m₃ p₂ p₃))
    · exact .inr (.inr (by rw [← e₂, ← e₃]))
    · exact .inr (.inl (key m₁ m₃ p₁ p₃))
    · exact .inl (key m₁ m₂ p₁ p₂)
    · exact .inl (key m₁ m₂ p₁ p₂)

theorem exists_mem_of_holds {O : Org} (h : O.wellFormed = true) {k : Key} {b : ℕ} (hk : O.atoms.holds k b) :
    ∃ y, b ∈ O.μ y := by
  cases k with
  | constituent X => obtain ⟨_, a, _, _, hb⟩ := hk; exact ⟨a, hb⟩
  | member X =>
    obtain ⟨_, a, _, _, hb⟩ := (organizational_atoms h).constituent_of_member X b hk; exact ⟨a, hb⟩
  | inComponent X c => obtain ⟨_, _, _, _, a, _, _, hb⟩ := hk; exact ⟨a, hb⟩
  | reaches X ℓ => obtain ⟨_, y, _, _, hb, _⟩ := hk; exact ⟨y, hb⟩

theorem componentsDisjoint_atoms {O : Org} (h : O.wellFormed = true) (hs : O.H.disjointStar = true) :
    ComponentsDisjoint O.atoms := by
  rintro X b c₁ c₂ ⟨hX, -, y₁, h₁, a₁, s₁, t₁, b₁⟩ ⟨_, -, y₂, h₂, a₂, s₂, t₂, b₂⟩
  have hc := O.acyclic_of_wellFormed h
  obtain rfl : a₁ = a₂ := by_contra fun hne => O.atomic_disjoint h hne t₁ t₂ b₁ b₂
  simp only [disjointStar, decide_eq_true_eq] at hs
  rw [mem_component_iff] at h₁ h₂
  obtain ⟨m₁, rfl⟩ := h₁
  obtain ⟨m₂, rfl⟩ := h₂
  by_contra hne
  exact hs _ _ m₁ _ m₂ hne a₁ ((O.H.subStar_iff_mem_desc hc _ _).1 s₁)
    ((O.H.subStar_iff_mem_desc hc _ _).1 s₂)

theorem three_le_of_inComponent {O : Org} (hc : O.H.acyclicCheck = true) {X c b : ℕ}
    (h : O.atoms.inComponent X c b) : 3 ≤ O.n :=
  three_le_of_partitioned _ hc h.2.1

theorem three_le_of_constituent_not_member {O : Org} (hc : O.H.acyclicCheck = true) {X b : ℕ}
    (h : O.atoms.constituent X b) (h' : ¬ O.atoms.member X b) : 3 ≤ O.n := by
  by_contra hn
  exact h' ⟨h.1, ordMeans_of_constituentOf _ _ (fun x => by
    by_contra hp
    exact hn (three_le_of_partitioned _ hc (by simpa using hp))) h.2⟩

theorem three_blobs : ∃ O : Org, O.wellFormed = true ∧ O.n = 3 ∧ O.atoms.inComponent 0 0 0 ∧
    O.atoms.constituent 0 0 ∧ ¬ O.atoms.member 0 0 := by
  let O : Org := ⟨3, ⟨fun x => if x = 0 then [1, 2] else [], fun _ y => if y = 1 then 0 else 1, []⟩,
    fun x => if x = 1 then [0] else []⟩
  have w : O.wellFormed = true := by decide
  have hc : O.atoms.inComponent 0 0 0 :=
    ⟨by decide, by decide, (1 : Fin 3), by decide, (1 : Fin 3), .refl, by decide, by decide⟩
  have := (organizational_atoms w).components 0 ⟨_, _, hc⟩ 0
  exact ⟨O, w, rfl, hc, this.2.2 ⟨_, hc⟩, this.1⟩

end General

/-! ## The construction -/

/-- Blobs of the construction that no question names. -/
inductive Inner (M L R : ℕ)
  /-- the blob `j + 1` edges before the whole `X` -/
  | node (X : Fin M) (j : Fin L)
  | atom (b : Fin R)
  /-- a partitioned blob with `atom b` in one component and an empty blob in the other -/
  | wrap (b : Fin R)
  | pad (b : Fin R)
  | fill (t : Bool)
  deriving DecidableEq, Fintype

theorem card_inner (M L R : ℕ) : Fintype.card (Inner M L R) = M * L + 3 * R + 2 := by
  let e : Inner M L R ≃ (Fin M × Fin L) ⊕ (Fin R ⊕ (Fin R ⊕ (Fin R ⊕ Bool))) :=
    { toFun := fun
        | .node X j => .inl (X, j)
        | .atom b => .inr (.inl b)
        | .wrap b => .inr (.inr (.inl b))
        | .pad b => .inr (.inr (.inr (.inl b)))
        | .fill t => .inr (.inr (.inr (.inr t)))
      invFun := fun
        | .inl p => .node p.1 p.2
        | .inr (.inl b) => .atom b
        | .inr (.inr (.inl b)) => .wrap b
        | .inr (.inr (.inr (.inl b))) => .pad b
        | .inr (.inr (.inr (.inr t))) => .fill t
      left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
      right_inv := by rintro (⟨_, _⟩ | _ | _ | _ | _) <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

abbrev Blob (M L R : ℕ) := Fin M ⊕ Inner M L R

namespace Blob
open Inner
variable {M L R : ℕ} (A : Atoms) (c₁ c₂ : ℕ → ℕ → ℕ)

def P (X : ℕ) : Prop := ∃ c b, A.inComponent X c b

def child : Blob M L R → Blob M L R → Prop
  | .inl X, .inr (atom b) => (P A X ∧ A.inComponent X (c₁ X b) b) ∨ (¬ P A X ∧ A.member X b)
  | .inl X, .inr (wrap b) => (P A X ∧ A.inComponent X (c₂ X b) b ∧ c₂ X b ≠ c₁ X b) ∨
      (¬ P A X ∧ A.constituent X b ∧ ¬ A.member X b)
  | .inl X, .inr (fill _) => P A X
  | .inr (node X j), .inr (atom b) => A.reaches b X (j + 1)
  | .inr (wrap b), .inr (atom b') => b = b'
  | .inr (wrap b), .inr (pad b') => b = b'
  | _, _ => False

open Classical in
noncomputable def lab : Blob M L R → Blob M L R → ℕ
  | .inl X, .inr (atom b) => if P A X then c₁ X b else 0
  | .inl X, .inr (wrap b) => if P A X then c₂ X b else 0
  | .inl X, .inr (fill t) => if P A X then t.toNat else 0
  | .inr (wrap _), .inr (pad _) => 1
  | _, _ => 0

def lvl : Blob M L R → Option (Fin M × ℕ)
  | .inl X => some (X, 0)
  | .inr (node X j) => some (X, j + 1)
  | _ => none

def step (x y : Blob M L R) : Prop := ∃ X j, lvl x = some (X, j + 1) ∧ lvl y = some (X, j)

def mu : Blob M L R → List ℕ
  | .inr (atom b) => [b]
  | _ => []

variable (M L R) in
noncomputable def ix : Blob M L R ≃ Fin (M + Fintype.card (Inner M L R)) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

theorem ix_inl (X : Fin M) : (ix M L R (.inl X)).val = X := by simp [ix]

open Classical in
variable (M L R) in
noncomputable def org : Org where
  n := M + Fintype.card (Inner M L R)
  H :=
    { sub := fun x => (Finset.univ.filter fun y => child A c₁ c₂ ((ix M L R).symm x) ((ix M L R).symm y)).toList
      comp := fun x y => lab A c₁ c₂ ((ix M L R).symm x) ((ix M L R).symm y)
      edge := (Finset.univ.filter fun p : _ × _ => step ((ix M L R).symm p.1) ((ix M L R).symm p.2)).toList }
  μ := fun x => mu ((ix M L R).symm x)

/-- `ix`, into the blobs of the organization. -/
noncomputable def ox : Blob M L R ≃ Fin (org M L R A c₁ c₂).n := ix M L R

local notation "O" => org M L R A c₁ c₂
local notation "ι" => ox (M := M) (L := L) (R := R) A c₁ c₂

theorem ox_symm (x : Blob M L R) : (ix M L R).symm (ι x) = x := (ix M L R).symm_apply_apply x

theorem mem_sub (x y : Blob M L R) : ι y ∈ (O).H.sub (ι x) ↔ child A c₁ c₂ x y := by
  classical
  exact Finset.mem_toList.trans <| Finset.mem_filter.trans <| (and_iff_right (Finset.mem_univ _)).trans <|
    iff_of_eq (congrArg₂ (child A c₁ c₂) (ox_symm ..) (ox_symm ..))

theorem ex_sub (x : Blob M L R) (p : Fin (O).n → Prop) :
    (∃ y ∈ (O).H.sub (ι x), p y) ↔ ∃ y, child A c₁ c₂ x y ∧ p (ι y) := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨y, rfl⟩ := (ι).surjective y
    exact ⟨y, (mem_sub ..).1 hy, h⟩
  · rintro ⟨y, hy, h⟩; exact ⟨_, (mem_sub ..).2 hy, h⟩

theorem sub_nil (x : Blob M L R) : (O).H.sub (ι x) = [] ↔ ∀ y, ¬ child A c₁ c₂ x y := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h y hy; exact h _ ((mem_sub ..).2 hy)
  · intro h y hy
    obtain ⟨y, rfl⟩ := (ι).surjective y
    exact h y ((mem_sub ..).1 hy)

theorem comp_eq (x y : Blob M L R) : (O).H.comp (ι x) (ι y) = lab A c₁ c₂ x y :=
  congrArg₂ (lab A c₁ c₂) (ox_symm ..) (ox_symm ..)

theorem mu_eq (x : Blob M L R) : (O).μ (ι x) = mu x := congrArg mu (ox_symm ..)

theorem mem_edge (x y : Blob M L R) : (ι x, ι y) ∈ (O).H.edge ↔ step x y := by
  classical
  exact Finset.mem_toList.trans <| Finset.mem_filter.trans <| (and_iff_right (Finset.mem_univ _)).trans <|
    iff_of_eq (congrArg₂ step (ox_symm ..) (ox_symm ..))

theorem const_iff (x : Blob M L R) (b : ℕ) : ConstituentOf (O).H (O).μ (ι x) b ↔
    ((∀ y, ¬ child A c₁ c₂ x y) ∧ b ∈ mu x) ∨ ∃ y, child A c₁ c₂ x y ∧ ConstituentOf (O).H (O).μ (ι y) b := by
  rw [constituentOf_iff, sub_nil, mu_eq, ex_sub]

theorem const_atom (b' : Fin R) (b : ℕ) :
    ConstituentOf (O).H (O).μ (ι (.inr (atom b'))) b ↔ b = b' := by
  rw [const_iff]; simp [child, mu]

theorem const_pad (b' : Fin R) (b : ℕ) : ¬ ConstituentOf (O).H (O).μ (ι (.inr (pad b'))) b := by
  rw [const_iff]; simp [child, mu]

theorem const_fill (t : Bool) (b : ℕ) : ¬ ConstituentOf (O).H (O).μ (ι (.inr (fill t))) b := by
  rw [const_iff]; simp [child, mu]

theorem const_wrap (b' : Fin R) (b : ℕ) :
    ConstituentOf (O).H (O).μ (ι (.inr (wrap b'))) b ↔ b = b' := by
  rw [const_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨y, hy, h⟩)
    · exact absurd rfl (h (.inr (atom b')))
    · rcases y with y | (_ | y | _ | y | _) <;> simp only [child] at hy
      · subst hy; exact (const_atom ..).1 h
      · exact absurd h (const_pad _ _ _ _ _)
  · rintro rfl; exact .inr ⟨.inr (atom b'), rfl, (const_atom ..).2 rfl⟩

theorem const_of (x : Blob M L R) (hx : mu x = []) (b : Fin R) : ConstituentOf (O).H (O).μ (ι x) b ↔
    ∃ y, child A c₁ c₂ x y ∧ ConstituentOf (O).H (O).μ (ι y) b := by
  rw [const_iff, hx]; simp

theorem const_port (h : Organizational A) (hc : ∀ X b, (∃ c, A.inComponent X c b) →
      ∀ c, A.inComponent X c b ↔ c = c₁ X b ∨ c = c₂ X b) (X : Fin M) (b : Fin R) :
    ConstituentOf (O).H (O).μ (ι (.inl X)) b ↔ A.constituent X b := by
  rw [const_of _ _ _ _ rfl]
  constructor
  · rintro ⟨y, hy, hb⟩
    rcases y with y | (_ | y | y | _ | _) <;> simp only [child] at hy
    · obtain rfl := Fin.ext ((const_atom ..).1 hb)
      rcases hy with ⟨hp, hy⟩ | ⟨-, hy⟩
      · exact ((h.components X hp b).2).2 ⟨_, hy⟩
      · exact h.constituent_of_member _ _ hy
    · obtain rfl := Fin.ext ((const_wrap ..).1 hb)
      rcases hy with ⟨hp, hy, -⟩ | ⟨-, hy, -⟩
      · exact ((h.components X hp b).2).2 ⟨_, hy⟩
      · exact hy
    · exact absurd hb (const_fill _ _ _ _ _)
  · intro hb
    by_cases hp : P A X
    · obtain ⟨c, hcb⟩ := ((h.components X hp b).2).1 hb
      exact ⟨.inr (atom b), .inl ⟨hp, (hc X b ⟨c, hcb⟩ _).2 (.inl rfl)⟩, (const_atom ..).2 rfl⟩
    · by_cases hm : A.member X b
      · exact ⟨.inr (atom b), .inr ⟨hp, hm⟩, (const_atom ..).2 rfl⟩
      · exact ⟨.inr (wrap b), .inr ⟨hp, hb, hm⟩, (const_wrap ..).2 rfl⟩

theorem const_node (X : Fin M) (j : Fin L) (b : Fin R) :
    ConstituentOf (O).H (O).μ (ι (.inr (node X j))) b ↔ A.reaches b X (j + 1) := by
  rw [const_of _ _ _ _ rfl]
  constructor
  · rintro ⟨y, hy, hb⟩
    rcases y with y | (_ | y | y | _ | _) <;> simp only [child] at hy
    obtain rfl := Fin.ext ((const_atom ..).1 hb); exact hy
  · intro hb; exact ⟨.inr (atom b), hb, (const_atom ..).2 rfl⟩

theorem part_iff (x : Blob M L R) : (O).H.partitioned (ι x) = true ↔
    ∃ y, child A c₁ c₂ x y ∧ ∃ z, child A c₁ c₂ x z ∧ lab A c₁ c₂ x y ≠ lab A c₁ c₂ x z := by
  rw [partitioned_iff, ex_sub]
  refine exists_congr fun y => and_congr_right fun _ => ?_
  rw [ex_sub]; simp only [comp_eq]

theorem part_port (X : Fin M) : (O).H.partitioned (ι (.inl X)) = true ↔ P A X := by
  rw [part_iff]
  constructor
  · rintro ⟨y, hy, z, hz, hne⟩
    by_contra hp
    apply hne
    rcases y with y | (_ | y | y | _ | y) <;> rcases z with z | (_ | z | z | _ | z) <;>
      simp only [child] at hy hz <;> simp [lab, hp]
  · intro hp
    exact ⟨.inr (fill false), hp, .inr (fill true), hp, by simp [lab, hp]⟩

theorem part_wrap (b : Fin R) : (O).H.partitioned (ι (.inr (wrap b))) = true := by
  rw [part_iff]
  exact ⟨.inr (atom b), rfl, .inr (pad b), rfl, by simp [lab]⟩

theorem member_port (X : Fin M) (h : Organizational A) (b : Fin R) :
    OrdMeans (O).H (O).μ (ι (.inl X)) (.atom b) ↔ A.member X b := by
  rw [ordMeans_atom_iff, mu_eq, ex_sub]
  simp only [mu, List.not_mem_nil, and_false, false_or]
  rw [← Bool.not_eq_true, part_port]
  constructor
  · rintro ⟨hp, y, hy, hb⟩
    rcases y with y | (_ | y | y | _ | _) <;> simp only [child] at hy
    · rw [ordMeans_atom_iff, mu_eq, ex_sub] at hb
      rcases hb with ⟨-, hb⟩ | ⟨-, z, hz, -⟩
      · obtain rfl : b = y := Fin.ext (by simpa [mu] using hb)
        exact (hy.resolve_left fun h => hp h.1).2
      · simp [child] at hz
    · exact absurd hb (not_means_atom_of_partitioned _ _ (part_wrap ..) _)
    · exact absurd hy hp
  · intro hm
    have hp : ¬ P A X := fun hp => (h.components X hp b).1 hm
    refine ⟨hp, .inr (atom b), .inr ⟨hp, hm⟩, .atom ((sub_nil ..).2 fun y => ?_) ?_⟩
    · simp [child]
    · rw [mu_eq]; simp [mu]

theorem comp_port (hc : ∀ X b, (∃ c, A.inComponent X c b) →
      ∀ c, A.inComponent X c b ↔ c = c₁ X b ∨ c = c₂ X b) (X : Fin M) (c : ℕ) (b : Fin R) :
    ((O).H.partitioned (ι (.inl X)) = true ∧
      ∃ y ∈ (O).H.component (ι (.inl X)) c, ConstituentOf (O).H (O).μ y b) ↔ A.inComponent X c b := by
  have e : (∃ y ∈ (O).H.component (ι (.inl X)) c, ConstituentOf (O).H (O).μ y b) ↔
      ∃ y, child A c₁ c₂ (.inl X) y ∧ lab A c₁ c₂ (.inl X) y = c ∧ ConstituentOf (O).H (O).μ (ι y) b := by
    simp only [mem_component_iff, and_assoc]
    rw [ex_sub A c₁ c₂ (.inl X) fun y => (O).H.comp (ι (.inl X)) y = c ∧ ConstituentOf (O).H (O).μ y b]
    simp only [comp_eq]
  rw [part_port, e]
  constructor
  · rintro ⟨hp, y, hy, rfl, hb⟩
    rcases y with y | (_ | y | y | _ | _) <;> simp only [child, hp, true_and, not_true, false_and, or_false] at hy
    · obtain rfl := Fin.ext ((const_atom ..).1 hb)
      simpa [lab, hp] using hy
    · obtain rfl := Fin.ext ((const_wrap ..).1 hb)
      simpa [lab, hp] using hy.1
    · exact absurd hb (const_fill _ _ _ _ _)
  · intro hcb
    have hp : P A X := ⟨c, b, hcb⟩
    have hall := hc X b ⟨c, hcb⟩
    refine ⟨hp, ?_⟩
    by_cases he : c = c₁ X b
    · exact ⟨.inr (atom b), .inl ⟨hp, he ▸ hcb⟩, by simp [lab, hp, he], (const_atom ..).2 rfl⟩
    · have he' : c = c₂ X b := ((hall c).1 hcb).resolve_left he
      exact ⟨.inr (wrap b), .inl ⟨hp, he' ▸ hcb, he' ▸ he⟩, by simp [lab, hp, he'], (const_wrap ..).2 rfl⟩

theorem lvl_inj {x y : Blob M L R} {v} (hx : lvl x = some v) (hy : lvl y = some v) : x = y := by
  rcases x with x | (⟨x, i⟩ | x | x | x | x) <;> rcases y with y | (⟨y, j⟩ | y | y | y | y) <;>
    simp only [lvl, reduceCtorEq, Option.some.injEq] at hx hy <;> subst hx <;>
    simp_all [Fin.ext_iff]

theorem lvl_of_walk {k : ℕ} {x z : Blob M L R} (hw : (O).H.Walk k (ι x) (ι z)) :
    ∀ {X m}, lvl z = some (X, m) → lvl x = some (X, m + k) := by
  induction k generalizing z with
  | zero => intro X m hz; rw [(ι).injective (walk_zero _ hw)]; simpa using hz
  | succ k ih =>
    intro X m hz
    generalize hz' : ι z = z' at hw
    cases hw with
    | @snoc _ _ y _ hw he =>
      subst hz'
      obtain ⟨y, rfl⟩ := (ι).surjective y
      obtain ⟨X', j, h1, h2⟩ := (mem_edge ..).1 he
      rw [hz] at h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [ih hw h1]; congr 2; omega

theorem exists_lvl (X : Fin M) {j : ℕ} (hj : j ≤ L) : ∃ x : Blob M L R, lvl x = some (X, j) := by
  rcases j with _ | j
  · exact ⟨.inl X, rfl⟩
  · exact ⟨.inr (node X ⟨j, hj⟩), rfl⟩

theorem lvl_le {x : Blob M L R} {X j} (h : lvl x = some (X, j)) : j ≤ L := by
  rcases x with x | (⟨x, i⟩ | x | x | x | x) <;> simp [lvl] at h <;> omega

theorem walk_of_lvl {k : ℕ} {x : Blob M L R} : ∀ {z : Blob M L R} {X m}, lvl z = some (X, m) →
    lvl x = some (X, m + k) → (O).H.Walk k (ι x) (ι z) := by
  induction k with
  | zero => intro z X m hz hx; rw [lvl_inj hx hz]; exact .nil _
  | succ k ih =>
    intro z X m hz hx
    have := lvl_le hx
    obtain ⟨y, hy⟩ := exists_lvl (R := R) X (show m + 1 ≤ L by omega)
    exact .snoc (ih hy (by rw [hx]; congr 2; omega)) ((mem_edge ..).2 ⟨X, m, hy, hz⟩)

theorem reach_port (h : Organizational A) (hc : ∀ X b, (∃ c, A.inComponent X c b) →
      ∀ c, A.inComponent X c b ↔ c = c₁ X b ∨ c = c₂ X b) (X : Fin M) {ℓ : ℕ} (hℓ : ℓ ≤ L) (b : Fin R) :
    (∃ y a : Fin (O).n, (O).H.sub y = [] ∧ (b : ℕ) ∈ (O).μ y ∧ (O).H.SubStar a y ∧
      ∃ k ≤ ℓ, (O).H.Walk k a (ι (.inl X))) ↔ A.reaches b X ℓ := by
  have hl : ∀ {x : Blob M L R} {j}, lvl x = some (X, j) →
      (ConstituentOf (O).H (O).μ (ι x) b ↔ A.reaches b X j) := by
    intro x j hx
    rcases x with x | (⟨x, i⟩ | x | x | x | x) <;>
      simp only [lvl, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hx
    · obtain ⟨rfl, rfl⟩ := hx; rw [const_port A c₁ c₂ h hc, h.reaches_zero]
    · obtain ⟨rfl, rfl⟩ := hx; exact const_node ..
  constructor
  · rintro ⟨y, a, h1, h2, h3, k, hk, hw⟩
    obtain ⟨x, rfl⟩ := (ι).surjective a
    have hx := lvl_of_walk A c₁ c₂ hw (X := X) (m := 0) rfl
    rw [Nat.zero_add] at hx
    exact reaches_mono h hk ((hl hx).1 ⟨y, h3, h1, h2⟩)
  · intro hr
    obtain ⟨x, hx⟩ := exists_lvl (R := R) X hℓ
    obtain ⟨y, h3, h1, h2⟩ := (hl hx).2 hr
    exact ⟨y, _, h1, h2, h3, ℓ, le_rfl, walk_of_lvl A c₁ c₂ (X := X) (m := 0) rfl (by simpa using hx)⟩

theorem reach_port_beyond {X : Fin M} {ℓ : ℕ} (hℓ : L ≤ ℓ) (b : ℕ) :
    (∃ y a : Fin (O).n, (O).H.sub y = [] ∧ b ∈ (O).μ y ∧ (O).H.SubStar a y ∧
      ∃ k ≤ ℓ, (O).H.Walk k a (ι (.inl X))) ↔
    ∃ y a : Fin (O).n, (O).H.sub y = [] ∧ b ∈ (O).μ y ∧ (O).H.SubStar a y ∧
      ∃ k ≤ L, (O).H.Walk k a (ι (.inl X)) := by
  constructor
  · rintro ⟨y, a, h1, h2, h3, k, -, hw⟩
    obtain ⟨x, rfl⟩ := (ι).surjective a
    have := lvl_le (lvl_of_walk A c₁ c₂ hw (X := X) (m := 0) rfl)
    exact ⟨y, _, h1, h2, h3, k, by omega, hw⟩
  · rintro ⟨y, a, h1, h2, h3, k, hk, hw⟩
    exact ⟨y, a, h1, h2, h3, k, hk.trans hℓ, hw⟩

theorem lt_of_mem_mu {y : Fin (O).n} {b : ℕ} (h : b ∈ (O).μ y) : b < R := by
  obtain ⟨y, rfl⟩ := (ι).surjective y
  rw [mu_eq] at h
  rcases y with y | (y | y | y | y | y) <;> simp [mu] at h
  omega

theorem acyclic : (O).H.acyclicCheck = true := by
  let r : Blob M L R → ℕ
    | .inl _ => 2
    | .inr (node _ _) => 2
    | .inr (wrap _) => 1
    | _ => 0
  refine (O).H.check_of_acyclic ((O).H.acyclic_of_rank (r := fun x => r ((ι).symm x)) ?_)
  intro x y hy
  obtain ⟨x, rfl⟩ := (ι).surjective x
  obtain ⟨y, rfl⟩ := (ι).surjective y
  have hy := (mem_sub ..).1 hy
  simp only [Equiv.symm_apply_apply]
  rcases x with x | (x | x | x | x | x) <;> rcases y with y | (y | y | y | y | y) <;>
    simp only [child] at hy <;> simp [r]

theorem plus_iff (x : Blob M L R) (a) : (O).H.SubPlus (ι x) a ↔
    ∃ y, child A c₁ c₂ x y ∧ (ι y = a ∨ (O).H.SubPlus (ι y) a) := by
  rw [subPlus_iff, ex_sub]

theorem not_plus {x : Blob M L R} (hx : ∀ y, ¬ child A c₁ c₂ x y) (a) : ¬ (O).H.SubPlus (ι x) a := by
  rw [plus_iff]; rintro ⟨y, hy, -⟩; exact hx y hy

theorem plus_wrap (b : Fin R) (a : Blob M L R) (h : (O).H.SubPlus (ι (.inr (wrap b))) (ι a)) :
    a = .inr (atom b) ∨ a = .inr (pad b) := by
  obtain ⟨y, hy, h⟩ := (plus_iff ..).1 h
  rcases y with y | (_ | y | y | y | _) <;> simp only [child] at hy <;> subst hy <;>
    rcases h with h | h
  · exact .inl ((ι).injective h).symm
  · exact absurd h (not_plus A c₁ c₂ (by simp [child]) _)
  · exact .inr ((ι).injective h).symm
  · exact absurd h (not_plus A c₁ c₂ (by simp [child]) _)

theorem disjoint_strict {x y z : Blob M L R} (hy : child A c₁ c₂ x y) (hz : child A c₁ c₂ x z)
    (hne : y ≠ z) (a) : (O).H.SubPlus (ι y) a → ¬ (O).H.SubPlus (ι z) a := by
  obtain ⟨a, rfl⟩ := (ι).surjective a
  intro h1 h2
  have leaf : ∀ {w : Blob M L R}, (O).H.SubPlus (ι w) (ι a) → child A c₁ c₂ x w → ∃ b, w = .inr (wrap b) := by
    intro w hw hxw
    rcases w with w | (w | w | w | w | w)
    · rcases x with x | (x | x | x | x | x) <;> simp [child] at hxw
    · rcases x with x | (x | x | x | x | x) <;> simp [child] at hxw
    · exact absurd hw (not_plus A c₁ c₂ (by simp [child]) _)
    · exact ⟨w, rfl⟩
    · exact absurd hw (not_plus A c₁ c₂ (by simp [child]) _)
    · exact absurd hw (not_plus A c₁ c₂ (by simp [child]) _)
  obtain ⟨b, rfl⟩ := leaf h1 hy
  obtain ⟨b', rfl⟩ := leaf h2 hz
  apply hne
  rcases plus_wrap A c₁ c₂ b a h1 with e | e <;> rcases plus_wrap A c₁ c₂ b' a h2 with e' | e' <;>
    rw [e] at e' <;> simp at e' <;> rw [e']

theorem wellFormed : (O).wellFormed = true := by
  simp only [Org.wellFormed, Bool.and_eq_true]
  refine ⟨⟨acyclic A c₁ c₂, ?_⟩, ?_⟩
  · simp only [disjointSource, decide_eq_true_eq]
    intro x y hy z hz hne a ha ha'
    obtain ⟨x, rfl⟩ := (ι).surjective x
    obtain ⟨y, rfl⟩ := (ι).surjective y
    obtain ⟨z, rfl⟩ := (ι).surjective z
    exact disjoint_strict A c₁ c₂ ((mem_sub ..).1 hy) ((mem_sub ..).1 hz) (fun e => hne (by rw [e])) a
      (((O).H.mem_desc_iff (acyclic A c₁ c₂) _ _).1 ha) (((O).H.mem_desc_iff (acyclic A c₁ c₂) _ _).1 ha')
  · simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro x y
    obtain ⟨x, rfl⟩ := (ι).surjective x
    obtain ⟨y, rfl⟩ := (ι).surjective y
    by_cases hxy : x = y
    · simp [hxy]
    · rw [Bool.or_eq_true]
      right
      rw [mu_eq, mu_eq]
      rcases x with x | (x | x | x | x | x) <;> rcases y with y | (y | y | y | y | y) <;> simp [mu]
      intro e; exact hxy (by rw [Fin.ext e])

theorem star (hc : ∀ X b, c₁ X b = c₂ X b) : (O).H.disjointStar = true := by
  simp only [disjointStar, decide_eq_true_eq]
  intro x y hy z hz hne a ha ha'
  obtain ⟨x, rfl⟩ := (ι).surjective x
  obtain ⟨y, rfl⟩ := (ι).surjective y
  obtain ⟨z, rfl⟩ := (ι).surjective z
  have hy := (mem_sub ..).1 hy
  have hz := (mem_sub ..).1 hz
  rw [comp_eq, comp_eq] at hne
  -- a child of a blob with two labels has no child of its own
  have leaf : ∀ {w : Blob M L R}, child A c₁ c₂ x w → ∀ v, ¬ child A c₁ c₂ w v := by
    intro w hw v hv
    rcases x with x | (x | x | x | x | x) <;> rcases w with w | (w | w | w | w | w) <;>
      simp only [child] at hw <;> (try (simp [child] at hv; done))
    rcases hw with ⟨-, -, h⟩ | ⟨hp, -⟩
    · exact h (hc _ _).symm
    · apply hne
      rcases y with y | (y | y | y | y | y) <;> rcases z with z | (z | z | z | z | z) <;>
        simp only [child] at hy hz <;> simp [lab, hp]
  have eq : ∀ {w : Blob M L R}, child A c₁ c₂ x w → a ∈ ι w :: (O).H.desc (ι w) → a = ι w := by
    intro w hw h
    rcases List.mem_cons.1 h with h | h
    · exact h
    · exact absurd (((O).H.mem_desc_iff (acyclic A c₁ c₂) _ _).1 h) (not_plus A c₁ c₂ (leaf hw) _)
  exact hne (by rw [(ι).injective ((eq hy ha).symm.trans (eq hz ha'))])

end Blob

theorem exists_org_eq {A : Atoms} (h : Organizational A) {N L R : ℕ}
    (hR : ∀ k b, k.whole < N → A.holds k b → b < R)
    (hL : ∀ X b ℓ, X < N → A.reaches b X ℓ → A.reaches b X L) :
    ∃ O : Org, O.wellFormed = true ∧ O.n = N + (N * L + 3 * R + 2) ∧
      (ComponentsDisjoint A → O.H.disjointStar = true) ∧
      ∀ k, k.whole < N → ∀ b, (O.atoms.holds k b ↔ A.holds k b) := by
  -- the two components of a bearer
  have hex : ∀ X b, ∃ p : ℕ × ℕ, ((∃ c, A.inComponent X c b) →
      ∀ c, A.inComponent X c b ↔ c = p.1 ∨ c = p.2) ∧ (ComponentsDisjoint A → p.1 = p.2) := by
    intro X b
    by_cases h0 : ∃ c, A.inComponent X c b
    · obtain ⟨c, hc⟩ := h0
      by_cases h1 : ∃ c', A.inComponent X c' b ∧ c' ≠ c
      · obtain ⟨c', hc', hne⟩ := h1
        refine ⟨(c, c'), fun _ d => ⟨fun hd => ?_, ?_⟩, fun hd => hd _ _ _ _ hc hc'⟩
        · rcases h.overlap X b _ _ _ hd hc hc' with e | e | e
          · exact .inl e
          · exact .inr e
          · exact absurd e.symm hne
        · rintro (e | e)
          · exact e ▸ hc
          · exact e ▸ hc'
      · push Not at h1
        exact ⟨(c, c), fun _ d => ⟨fun hd => .inl (h1 d hd), fun e => (or_self_iff.1 e) ▸ hc⟩, fun _ => rfl⟩
    · exact ⟨(0, 0), fun h => absurd h h0, fun _ => rfl⟩
  choose p hp hd using hex
  let c₁ := fun X b => (p X b).1
  let c₂ := fun X b => (p X b).2
  have key : ∀ (X : ℕ) (hX : X < N) (hX' : X < (Blob.org N L R A c₁ c₂).n),
      (⟨X, hX'⟩ : Fin (Blob.org N L R A c₁ c₂).n) = Blob.ox A c₁ c₂ (.inl ⟨X, hX⟩) :=
    fun X hX hX' => Fin.ext (Blob.ix_inl ⟨X, hX⟩).symm
  refine ⟨Blob.org N L R A c₁ c₂, Blob.wellFormed A c₁ c₂, congrArg (N + ·) (card_inner N L R),
    fun hs => Blob.star A c₁ c₂ fun X b => hd X b hs, ?_⟩
  intro k hX b
  by_cases hbR : b < R
  swap
  · refine iff_of_false (fun ho => ?_) fun ha => hbR (hR k b hX ha)
    obtain ⟨y, hy⟩ := exists_mem_of_holds (Blob.wellFormed A c₁ c₂) ho
    exact hbR (Blob.lt_of_mem_mu A c₁ c₂ hy)
  have hX' : k.whole < (Blob.org N L R A c₁ c₂).n := Nat.lt_of_lt_of_le hX (Nat.le_add_right _ _)
  cases k with
  | constituent X =>
    simp only [Atoms.holds, Org.atoms, Key.whole] at *
    rw [exists_prop_of_true hX', key X hX hX']
    exact Blob.const_port A c₁ c₂ h hp ⟨X, hX⟩ ⟨b, hbR⟩
  | member X =>
    simp only [Atoms.holds, Org.atoms, Key.whole] at *
    rw [exists_prop_of_true hX', key X hX hX']
    exact Blob.member_port A c₁ c₂ ⟨X, hX⟩ h ⟨b, hbR⟩
  | inComponent X c =>
    simp only [Atoms.holds, Org.atoms, Key.whole] at *
    rw [exists_prop_of_true hX', key X hX hX']
    exact Blob.comp_port A c₁ c₂ hp ⟨X, hX⟩ c ⟨b, hbR⟩
  | reaches X ℓ =>
    simp only [Atoms.holds, Org.atoms, Key.whole] at *
    rw [exists_prop_of_true hX', key X hX hX']
    rcases Nat.le_total ℓ L with hℓ | hℓ
    · exact Blob.reach_port A c₁ c₂ h hp ⟨X, hX⟩ hℓ ⟨b, hbR⟩
    · exact (Blob.reach_port_beyond A c₁ c₂ hℓ b).trans
        ((Blob.reach_port A c₁ c₂ h hp ⟨X, hX⟩ le_rfl ⟨b, hbR⟩).trans
          ⟨reaches_mono h hℓ, hL X b ℓ hX⟩)

theorem exists_org_agree {A : Atoms} (h : Organizational A) (keys : List Key) (bearers : List ℕ) (N : ℕ) :
    ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ (ComponentsDisjoint A → O.H.disjointStar = true) ∧
      ∀ k ∈ keys, ∀ b ∈ bearers, (O.atoms.holds k b ↔ A.holds k b) := by
  let len : Key → ℕ := fun k => match k with | .reaches _ ℓ => ℓ | _ => 0
  let M := N + (keys.map Key.whole).sum + 1
  let L := (keys.map len).sum
  -- `A` at the listed bearers, with every length beyond `L` read as `L`
  let B : Atoms := ⟨fun X b => b ∈ bearers ∧ A.constituent X b, fun X b => b ∈ bearers ∧ A.member X b,
    fun X c b => b ∈ bearers ∧ A.inComponent X c b, fun b X ℓ => b ∈ bearers ∧ A.reaches b X (min ℓ L)⟩
  have hB : Organizational B := by
    refine ⟨fun X b => ?_, fun X b ℓ h' => ⟨h'.1, reaches_mono h (by omega) h'.2⟩,
      fun X b h' => ⟨h'.1, h.constituent_of_member X b h'.2⟩, ?_,
      fun X b c₁ c₂ c₃ h₁ h₂ h₃ => h.overlap X b _ _ _ h₁.2 h₂.2 h₃.2⟩
    · simp only [B, Nat.zero_min, h.reaches_zero]
    · rintro X ⟨c, b₀, -, hc⟩ b
      have := h.components X ⟨c, b₀, hc⟩ b
      refine ⟨fun h' => this.1 h'.2, fun h' => ?_, fun ⟨c', h'⟩ => ⟨h'.1, this.2.2 ⟨c', h'.2⟩⟩⟩
      obtain ⟨c', hc'⟩ := this.2.1 h'.2
      exact ⟨c', h'.1, hc'⟩
  obtain ⟨O, hO, hn, hs, hag⟩ := exists_org_eq hB (N := M) (L := L) (R := bearers.sum + 1)
    (fun k b _ hk => by
      have hb : b ∈ bearers := by cases k <;> exact hk.1
      have := List.single_le_sum (by simp) _ hb; omega)
    (fun X b ℓ _ h' => ⟨h'.1, reaches_mono h (by omega) h'.2⟩)
  refine ⟨O, hO, ?_, fun hd => hs fun X b c₁ c₂ h₁ h₂ => hd X b _ _ h₁.2 h₂.2, fun k hk b hb => ?_⟩
  · rw [hn]; exact (show N ≤ M by omega).trans (Nat.le_add_right _ _)
  have hM : k.whole < M := by
    have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := Key.whole) hk); omega
  have hl : len k ≤ L := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := len) hk)
  refine (hag k hM b).trans ?_
  cases k with
  | reaches X ℓ => simp only [len] at hl; simp only [Atoms.holds, B, hb, true_and, Nat.min_eq_left hl]
  | _ => simp only [Atoms.holds, B, hb, true_and]

end Cascade.Organization.Supplier.Realization
