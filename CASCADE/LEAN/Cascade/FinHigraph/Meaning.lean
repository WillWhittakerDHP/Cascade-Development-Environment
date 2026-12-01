import Cascade.FinHigraph
import Mathlib.Data.List.Sections

/-!
# Cascade.FinHigraph.Meaning — label-ordered meanings of blobs, and constituency

Harel's model `M = (D, μ)` assigns subsets of a domain `D` to atomic blobs and extends `μ` to
compound blobs: an unpartitioned blob means the union of its subblobs' meanings, and a
partitioned blob means the *unordered* Cartesian product of the unions of its orthogonal
components [Harel 1988, appendix].  The source definitions and the readings of the unordered
product that the source supports are in `Cascade.PriorArt.Harel`.

Cascade's own meaning, defined here, is **label-ordered and nested**:

* a meaning value (`Value D`) is a domain element or a tuple of values;
* a product element is a tuple with one entry per orthogonal component, in the order of
  `labels x`, and an entry may itself be a tuple (`OrdMeans`, `OrdMeansTup`);
* `ordMean` is an executable interpreter and `mem_ordMeaning` proves that it computes exactly
  `OrdMeans` for **every** presentation passing the acyclicity check — any nesting depth and any
  orthogonal structure.

The ordered meaning is not Harel's unordered product.  Flattening it gives exactly the
set-of-entries reading of Harel's meaning for every presentation
(`Cascade.Correspondence.Harel.setMeans_iff_exists_ordMeans`), but the flattening is not
injective: Cascade keeps degenerate pairs `(a, a)` and the order of entries.  At the top level of
a binary product, forgetting the order is injective exactly when the two component unions share
at most one element (`Cascade.Correspondence.Harel.means_forget_injOn_iff`).

**Constituency** (`ConstituentOf H μ x b`: `b` lies in `μ` of some atomic blob in `σ*(x)`) is a
second, different relation.  It coincides with membership of the domain element `b` in the
meaning of `x` in a region without partitioned blobs
(`means_atom_iff_constituent_of_unpartitioned`), and comes apart exactly where π matters: no
domain element is itself an element of the meaning of a partitioned blob
(`not_means_atom_of_partitioned`), and constituency does not depend on π at all
(`constituent_pi_blind`).
-/

namespace Cascade.FinHigraph

/-- Meaning values: a domain element, or a label-ordered tuple of values (tuples may nest). -/
inductive Value (D : Type) where
  | atom (d : D)
  | tup (es : List (Value D))
  deriving Repr

namespace Value
variable {D : Type} [DecidableEq D]
mutual
def decEq : (a b : Value D) → Decidable (a = b)
  | .atom d, .atom e =>
    if h : d = e then isTrue (h ▸ rfl) else isFalse (fun h' => h (by cases h'; rfl))
  | .atom _, .tup _ => isFalse (fun h => by cases h)
  | .tup _, .atom _ => isFalse (fun h => by cases h)
  | .tup as, .tup bs => match decEqList as bs with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun h' => h (by cases h'; rfl))
def decEqList : (as bs : List (Value D)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun h => by cases h)
  | _ :: _, [] => isFalse (fun h => by cases h)
  | a :: as, b :: bs => match decEq a b, decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (h1 ▸ h2 ▸ rfl)
    | isFalse h1, _ => isFalse (fun h => h1 (by cases h; rfl))
    | _, isFalse h2 => isFalse (fun h => h2 (by cases h; rfl))
end
instance : DecidableEq (Value D) := decEq
end Value

variable {n : ℕ} {D : Type} (H : FinHigraph n) (μ : Fin n → List D)

/-! ## Declarative label-ordered meaning -/

mutual
/-- `OrdMeans H μ x v`: `v` belongs to the label-ordered meaning of blob `x` in the model `μ`. -/
inductive OrdMeans : Fin n → Value D → Prop
  | atom {x : Fin n} {d : D} : H.sub x = [] → d ∈ μ x → OrdMeans x (.atom d)
  | union {x y : Fin n} {v : Value D} :
      H.sub x ≠ [] → H.partitioned x = false → y ∈ H.sub x → OrdMeans y v → OrdMeans x v
  | prod {x : Fin n} {vs : List (Value D)} :
      H.partitioned x = true → OrdMeansTup x (H.labels x) vs → OrdMeans x (.tup vs)
/-- One entry per orthogonal component (in label order), each drawn from the union of that
component's meanings. -/
inductive OrdMeansTup : Fin n → List ℕ → List (Value D) → Prop
  | nil {x : Fin n} : OrdMeansTup x [] []
  | cons {x y : Fin n} {c : ℕ} {cs : List ℕ} {v : Value D} {vs : List (Value D)} :
      y ∈ H.component x c → OrdMeans y v → OrdMeansTup x cs vs → OrdMeansTup x (c :: cs) (v :: vs)
end

/-! ## Executable interpreter -/

/-- Interpreter with fuel. -/
def ordMean : ℕ → Fin n → List (Value D)
  | 0, _ => []
  | k + 1, x =>
    if (H.sub x).isEmpty then (μ x).map Value.atom
    else if H.partitioned x then
      ((H.labels x).map (fun c => (H.component x c).flatMap (ordMean k))).sections.map Value.tup
    else (H.sub x).flatMap (ordMean k)

/-- The interpreter at the fuel that suffices under the acyclicity check. -/
def ordMeaning (x : Fin n) : List (Value D) := ordMean H μ (n + 1) x

/-- Inversion: which clause produced a meaning value. -/
theorem ordMeans_cases {x : Fin n} {v : Value D} (h : OrdMeans H μ x v) :
    (H.sub x = [] ∧ ∃ d ∈ μ x, v = .atom d) ∨
    (H.sub x ≠ [] ∧ H.partitioned x = false ∧ ∃ y ∈ H.sub x, OrdMeans H μ y v) ∨
    (H.partitioned x = true ∧ ∃ vs, v = .tup vs ∧ OrdMeansTup H μ x (H.labels x) vs) := by
  cases h with
  | atom h1 h2 => exact Or.inl ⟨h1, _, h2, rfl⟩
  | union h1 h2 h3 h4 => exact Or.inr (Or.inl ⟨h1, h2, _, h3, h4⟩)
  | prod h1 h2 => exact Or.inr (Or.inr ⟨h1, _, rfl, h2⟩)

/-- Tuple clause ↔ `Forall₂` membership in the per-component lists. -/
theorem forall₂_iff_ordMeansTup {x : Fin n} (F : ℕ → List (Value D))
    (hF : ∀ c ∈ H.labels x, ∀ v, v ∈ F c ↔ ∃ y ∈ H.component x c, OrdMeans H μ y v) :
    ∀ (cs : List ℕ), (∀ c ∈ cs, c ∈ H.labels x) → ∀ vs : List (Value D),
      List.Forall₂ (fun v l => v ∈ l) vs (cs.map F) ↔ OrdMeansTup H μ x cs vs
  | [], _, vs => by
    constructor
    · intro h; cases h; exact OrdMeansTup.nil
    · intro h; cases h; exact List.Forall₂.nil
  | c :: cs, hcs, vs => by
    have hc : c ∈ H.labels x := hcs c (by simp)
    have hrest : ∀ c' ∈ cs, c' ∈ H.labels x := fun c' h' => hcs c' (by simp [h'])
    constructor
    · intro h
      cases h with
      | cons h1 h2 =>
        obtain ⟨y, hy, hm⟩ := (hF c hc _).mp h1
        exact OrdMeansTup.cons hy hm ((forall₂_iff_ordMeansTup F hF cs hrest _).mp h2)
    · intro h
      cases h with
      | cons hy hm ht =>
        exact List.Forall₂.cons ((hF c hc _).mpr ⟨_, hy, hm⟩)
          ((forall₂_iff_ordMeansTup F hF cs hrest _).mpr ht)

/-- **Exactness of the interpreter.**  Under any rank certificate `r` for σ, the fuel-`k`
interpreter computes exactly the declarative meaning of every blob of rank `< k`. -/
theorem mem_ordMean {r : Fin n → ℕ} (hr : H.RankOK r) :
    ∀ (k : ℕ) (x : Fin n), r x < k → ∀ v, v ∈ ordMean H μ k x ↔ OrdMeans H μ x v
  | 0, x, hx, _ => absurd hx (Nat.not_lt_zero _)
  | k + 1, x, hx, v => by
    have ih : ∀ y ∈ H.sub x, ∀ v, v ∈ ordMean H μ k y ↔ OrdMeans H μ y v := fun y hy v =>
      mem_ordMean hr k y (by have := hr x y hy; omega) v
    simp only [ordMean]
    by_cases hs : (H.sub x).isEmpty
    · have hs' : H.sub x = [] := List.isEmpty_iff.mp hs
      simp only [hs, ite_true, List.mem_map]
      constructor
      · rintro ⟨d, hd, rfl⟩; exact OrdMeans.atom hs' hd
      · intro h
        rcases ordMeans_cases H μ h with ⟨_, d, hd, rfl⟩ | ⟨hne, _⟩ | ⟨hp, _⟩
        · exact ⟨d, hd, rfl⟩
        · exact absurd hs' hne
        · rw [H.partitioned_false_of_sub_nil hs'] at hp; cases hp
    · have hne : H.sub x ≠ [] := fun e => hs (List.isEmpty_iff.mpr e)
      simp only [hs, Bool.false_eq_true, ite_false]
      by_cases hp : H.partitioned x = true
      · simp only [hp, ite_true, List.mem_map, List.mem_sections]
        have hF : ∀ c ∈ H.labels x, ∀ v,
            v ∈ (H.component x c).flatMap (ordMean H μ k) ↔
              ∃ y ∈ H.component x c, OrdMeans H μ y v := by
          intro c _ v
          simp only [List.mem_flatMap]
          exact ⟨fun ⟨y, hy, hv⟩ => ⟨y, hy, (ih y (H.mem_sub_of_mem_component hy) v).mp hv⟩,
            fun ⟨y, hy, hv⟩ => ⟨y, hy, (ih y (H.mem_sub_of_mem_component hy) v).mpr hv⟩⟩
        constructor
        · rintro ⟨vs, hvs, rfl⟩
          exact OrdMeans.prod hp ((forall₂_iff_ordMeansTup H μ _ hF _ (fun _ h => h) vs).mp hvs)
        · intro h
          rcases ordMeans_cases H μ h with ⟨hs', _⟩ | ⟨_, hpf, _⟩ | ⟨_, vs, rfl, ht⟩
          · exact absurd hs' hne
          · rw [hp] at hpf; cases hpf
          · exact ⟨vs, (forall₂_iff_ordMeansTup H μ _ hF _ (fun _ h => h) vs).mpr ht, rfl⟩
      · have hpf : H.partitioned x = false := by simpa using hp
        simp only [hpf, Bool.false_eq_true, ite_false, List.mem_flatMap]
        constructor
        · rintro ⟨y, hy, hv⟩; exact OrdMeans.union hne hpf hy ((ih y hy v).mp hv)
        · intro h
          rcases ordMeans_cases H μ h with ⟨hs', _⟩ | ⟨_, _, y, hy, hm⟩ | ⟨hpt, _⟩
          · exact absurd hs' hne
          · exact ⟨y, hy, (ih y hy v).mpr hm⟩
          · rw [hpf] at hpt; cases hpt

/-- **Exactness theorem.**  For every presentation passing the executable acyclicity check,
`ordMeaning` computes the declarative label-ordered meaning of every blob. -/
theorem mem_ordMeaning (h : H.acyclicCheck = true) (x : Fin n) (v : Value D) :
    v ∈ ordMeaning H μ x ↔ OrdMeans H μ x v :=
  mem_ordMean H μ (H.rankOK_of_check h) (n + 1) x (by have := H.rankF_le n x; omega) v


/-! ## Constituency and its relation to meaning -/

/-- Organisational *constituency*: `b` is in `μ` of some atomic blob in `σ*(x)`. -/
def ConstituentOf (x : Fin n) (b : D) : Prop :=
  ∃ a, H.SubStar x a ∧ H.sub a = [] ∧ b ∈ μ a

/-- In a region with no partitioned blob, meaning membership of a domain element coincides with
constituency (the meaning is a pure union).  Holds for every presentation. -/
theorem means_atom_iff_constituent_of_unpartitioned {x : Fin n} {b : D}
    (hreg : ∀ y, H.SubStar x y → H.partitioned y = false) :
    OrdMeans H μ x (.atom b) ↔ ConstituentOf H μ x b := by
  constructor
  · intro h
    suffices key : ∀ x' (v : Value D), OrdMeans H μ x' v → ∀ b', v = .atom b' →
        ∃ a, H.SubStar x' a ∧ H.sub a = [] ∧ b' ∈ μ a by
      exact key x _ h b rfl
    intro x' v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h1 h2 => intro b' e; cases e; exact ⟨_, Relation.ReflTransGen.refl, h1, h2⟩
    | union _ _ hy _ ih =>
      intro b' e
      obtain ⟨a, ha, h1, h2⟩ := ih b' e
      exact ⟨a, Relation.ReflTransGen.head hy ha, h1, h2⟩
    | prod _ _ _ => intro b' e; cases e
    | nil => trivial
    | cons _ _ _ _ _ => trivial
  · rintro ⟨a, ha, hat, hb⟩
    revert hreg
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact OrdMeans.atom hat hb
    | @head x₀ y₀ hxy _ ih =>
      intro hreg
      have hxy' : y₀ ∈ H.sub x₀ := hxy
      have hne : H.sub x₀ ≠ [] := List.ne_nil_of_mem hxy'
      refine OrdMeans.union hne (hreg x₀ Relation.ReflTransGen.refl) hxy' (ih ?_)
      intro z hz
      exact hreg z (Relation.ReflTransGen.head hxy hz)

/-- If `x` itself is partitioned, no domain element is (as an element) in its meaning. -/
theorem not_means_atom_of_partitioned {x : Fin n} (hp : H.partitioned x = true) (b : D) :
    ¬ OrdMeans H μ x (.atom b) := by
  intro h
  rcases ordMeans_cases H μ h with ⟨hs, _⟩ | ⟨_, hpf, _⟩ | ⟨_, vs, e, _⟩
  · rw [H.partitioned_false_of_sub_nil hs] at hp; cases hp
  · rw [hp] at hpf; cases hpf
  · cases e

theorem ordMeansTup_component {x : Fin n} : ∀ {cs : List ℕ} {vs : List (Value D)},
    OrdMeansTup H μ x cs vs → ∀ {c : ℕ}, c ∈ cs →
      ∃ y ∈ H.component x c, ∃ v, OrdMeans H μ y v
  | [], _, _, _, hc => by simp at hc
  | c' :: cs, vs, h, c, hc => by
    cases h with
    | cons hy hm ht =>
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact ⟨_, hy, _, hm⟩
      · exact ordMeansTup_component ht hc'

/-- **Annihilation.**  If one orthogonal component of a partitioned blob has an empty
meaning-union, the blob's meaning is empty: an empty sibling component removes every
configuration, however unrelated it is to the others. -/
theorem annihilation {x : Fin n} (hp : H.partitioned x = true) {c : ℕ} (hc : c ∈ H.labels x)
    (hempty : ∀ y ∈ H.component x c, ∀ v, ¬ OrdMeans H μ y v) : ∀ v, ¬ OrdMeans H μ x v := by
  intro v h
  rcases ordMeans_cases H μ h with ⟨hs, _⟩ | ⟨_, hpf, _⟩ | ⟨_, vs, -, ht⟩
  · rw [H.labels_nil_of_sub_nil hs] at hc; simp at hc
  · rw [hp] at hpf; cases hpf
  · obtain ⟨y, hy, w, hw⟩ := ordMeansTup_component H μ ht hc
    exact hempty y hy w hw

/-- Constituency depends on σ and μ only: it is blind to π. -/
theorem constituent_pi_blind (H' : FinHigraph n) (hs : H'.sub = H.sub) (x : Fin n) (b : D) :
    ConstituentOf H' μ x b ↔ ConstituentOf H μ x b := by
  have hr : H'.SubRel = H.SubRel := by funext a c; simp [SubRel, hs]
  simp only [ConstituentOf, SubStar, hr, hs]

/-- The interpreter reads `μ` only at atomic blobs. -/
theorem ordMean_mu_congr {μ μ' : Fin n → List D}
    (hμ : ∀ x, H.sub x = [] → μ x = μ' x) :
    ∀ (k : ℕ) (x : Fin n), ordMean H μ k x = ordMean H μ' k x
  | 0, _ => rfl
  | k + 1, x => by
    simp only [ordMean]
    by_cases hs : (H.sub x).isEmpty
    · rw [ite_eq_left hs, ite_eq_left hs, hμ x (List.isEmpty_iff.mp hs)]
    · rw [ite_eq_right hs, ite_eq_right hs]
      have ih : ordMean H μ k = ordMean H μ' k := funext (ordMean_mu_congr hμ k)
      rw [ih]

/-- Meaning does not depend on the values of `μ` at non-atomic blobs (under the check). -/
theorem ordMeans_mu_congr {μ μ' : Fin n → List D} (h : H.acyclicCheck = true)
    (hμ : ∀ x, H.sub x = [] → μ x = μ' x) (x : Fin n) (v : Value D) :
    OrdMeans H μ x v ↔ OrdMeans H μ' x v := by
  rw [← mem_ordMeaning H μ h, ← mem_ordMeaning H μ' h, ordMeaning, ordMeaning,
    ordMean_mu_congr H hμ]

/-- Constituency reads `μ` only at atomic blobs (for every presentation). -/
theorem constituent_mu_congr {μ μ' : Fin n → List D}
    (hμ : ∀ x, H.sub x = [] → μ x = μ' x) (x : Fin n) (b : D) :
    ConstituentOf H μ x b ↔ ConstituentOf H μ' x b := by
  simp only [ConstituentOf]
  constructor
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, h1, h2, by rwa [← hμ a h2]⟩
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, h1, h2, by rwa [hμ a h2]⟩

/-! ## Atomic disjointness and executable helpers -/

/-- Atomic disjointness of a model: distinct atomic blobs have disjoint `μ`. -/
def atomicDisjoint [DecidableEq D] : Bool :=
  decide (∀ x : Fin n, ∀ y : Fin n, H.atomic x = true → H.atomic y = true → x ≠ y →
    ∀ d ∈ μ x, d ∉ μ y)

/-- No partitioned blob lies strictly below a partitioned blob. -/
def flatOrth : Bool :=
  decide (∀ x : Fin n, H.partitioned x = true → ∀ y ∈ H.desc x, H.partitioned y = false)

/-- Domain elements below `x`: the union of `μ` over atomic blobs in `σ*(x)` (constituents,
computed; exact by `Cascade.Org.mem_constSet` under the check). -/
def atomsBelow (x : Fin n) : List D := ((x :: H.desc x).filter H.atomic).flatMap μ

end Cascade.FinHigraph
