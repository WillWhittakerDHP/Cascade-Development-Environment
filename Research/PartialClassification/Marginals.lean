import Mathlib

/-!
# Marginal adequacy of determined negatives

Completions are `x : ι → α` over a finite index type `ι`. A family `Γ` determines the
negative of a question `q` when it is nonempty and no member satisfies `q`. We ask when the
separate statuses of the coordinates (the marginals of `Γ`) already settle that.

Main results:
* `detNeg_iff_prodHull`: if the negatives of `q` are closed under coordinatewise mixing, a
  determined negative over `Γ` is a determined negative over the product hull (needs `ι`
  nonempty; `not_marginalAdequate_of_isEmpty` shows why).
* `marginalAdequate_iff_mixClosed`, `mixClosed_iff_pi`, `marginalAdequate_iff_clause`.
* Witnesses over `Fin 2 → Bool` and the bearer/signature instantiation.
-/

namespace PartialClassification.Marginals

open Set

variable {ι α : Type*}

/-- `Γ` determines the negative of `q`: nonempty, and no member satisfies `q`. -/
def DetNeg (Γ : Set (ι → α)) (q : (ι → α) → Prop) : Prop :=
  Γ.Nonempty ∧ ∀ x ∈ Γ, ¬ q x

/-- The separate status of coordinate `i` in `Γ`. -/
def marg (Γ : Set (ι → α)) (i : ι) : Set α := (fun x => x i) '' Γ

/-- Two families with the same separate statuses. -/
def SameMarg (Γ Γ' : Set (ι → α)) : Prop := ∀ i, marg Γ i = marg Γ' i

/-- The product hull: every completion whose coordinates each occur in `Γ`. -/
def prodHull (Γ : Set (ι → α)) : Set (ι → α) := {x | ∀ i, x i ∈ marg Γ i}

/-- `q`'s determined negatives are carried by separate statuses. -/
def MarginalAdequate (q : (ι → α) → Prop) : Prop :=
  ∀ Γ Γ' : Set (ι → α), SameMarg Γ Γ' → (DetNeg Γ q ↔ DetNeg Γ' q)

/-- Closure under coordinatewise mixing of two members. -/
def MixClosed (S : Set (ι → α)) : Prop :=
  ∀ x y z, x ∈ S → y ∈ S → (∀ i, z i = x i ∨ z i = y i) → z ∈ S

theorem prodHull_eq_pi (Γ : Set (ι → α)) : prodHull Γ = Set.pi univ (marg Γ) := by
  ext x; simp [prodHull, Set.mem_pi]

theorem subset_prodHull (Γ : Set (ι → α)) : Γ ⊆ prodHull Γ :=
  fun x hx _ => ⟨x, hx, rfl⟩

theorem prodHull_congr {Γ Γ' : Set (ι → α)} (h : SameMarg Γ Γ') :
    prodHull Γ = prodHull Γ' := by
  ext x
  exact forall_congr' fun i => by rw [h i]

theorem nonempty_of_prodHull_nonempty [Nonempty ι] {Γ : Set (ι → α)}
    (h : (prodHull Γ).Nonempty) : Γ.Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy, -⟩ := hx (Classical.arbitrary ι)
  exact ⟨y, hy⟩

/-- Monotonicity of determined negatives under passing to a nonempty subfamily. -/
theorem detNeg_mono {Γ Γ' : Set (ι → α)} {q : (ι → α) → Prop} (hsub : Γ' ⊆ Γ)
    (hne : Γ'.Nonempty) (h : DetNeg Γ q) : DetNeg Γ' q :=
  ⟨hne, fun x hx => h.2 x (hsub hx)⟩

/-- Transfer along a correspondence: if every `q'`-positive member of `Γ'` has a
`q`-positive `R`-partner in `Γ`, a determined negative of `q` over `Γ` gives one of `q'`
over any nonempty `Γ'`. (The relation `R` is carried but not used by the proof.) -/
theorem detNeg_transfer {β : Type*} (R : β → (ι → α) → Prop) {Γ : Set (ι → α)}
    {Γ' : Set β} {q : (ι → α) → Prop} {q' : β → Prop}
    (hR : ∀ x' ∈ Γ', q' x' → ∃ x ∈ Γ, R x' x ∧ q x) (h : DetNeg Γ q)
    (hne : Γ'.Nonempty) : Γ'.Nonempty ∧ ∀ x' ∈ Γ', ¬ q' x' :=
  ⟨hne, fun x' hx' hq' => by
    obtain ⟨x, hx, -, hqx⟩ := hR x' hx' hq'
    exact h.2 x hx hqx⟩

theorem mixClosed_pi (T : ι → Set α) : MixClosed (Set.pi univ T) := by
  intro x y z hx hy hz i _
  rcases hz i with h | h <;> rw [h]
  exacts [hx i (mem_univ i), hy i (mem_univ i)]

theorem mixClosed_empty : MixClosed (∅ : Set (ι → α)) := fun _ _ _ hx => hx.elim

theorem MixClosed.inter {S S' : Set (ι → α)} (h : MixClosed S) (h' : MixClosed S') :
    MixClosed (S ∩ S') :=
  fun x y z hx hy hz => ⟨h x y z hx.1 hy.1 hz, h' x y z hx.2 hy.2 hz⟩

/-- A literal `x i = a` is mix-closed. -/
theorem mixClosed_literal (i : ι) (a : α) : MixClosed {x : ι → α | x i = a} := by
  intro x y z hx hy hz
  rcases hz i with h | h
  · exact h.trans hx
  · exact h.trans hy

/-- From `x ∈ Γ`, `prodHull Γ` is nonempty (no hypothesis on `ι`). -/
theorem prodHull_nonempty {Γ : Set (ι → α)} (h : Γ.Nonempty) :
    (prodHull Γ).Nonempty :=
  let ⟨x, hx⟩ := h; ⟨x, subset_prodHull Γ hx⟩

section Finite

variable [Fintype ι] [DecidableEq ι]

/-- Core lemma: a mix-closed set containing some point contains every point whose
coordinates are each realised by some member. Proof by changing coordinates one at a time. -/
theorem MixClosed.mem_of_marg {S : Set (ι → α)} (hS : MixClosed S) {x₀ z : ι → α}
    (hx₀ : x₀ ∈ S) (hz : ∀ i, ∃ y ∈ S, y i = z i) : z ∈ S := by
  have key : ∀ D : Finset ι, ∀ x ∈ S, (∀ i ∉ D, x i = z i) → z ∈ S := by
    intro D
    induction D using Finset.induction_on with
    | empty =>
      intro x hx hxz
      have : x = z := funext fun i => hxz i (by simp)
      exact this ▸ hx
    | insert j D hj ih =>
      intro x hx hxz
      obtain ⟨y, hy, hyj⟩ := hz j
      apply ih (Function.update x j (z j))
      · apply hS x y _ hx hy
        intro i
        by_cases hij : i = j
        · subst hij; right; simp [hyj]
        · left; simp [hij]
      · intro i hi
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]
          exact hxz i (by simp [hij, hi])
  exact key Finset.univ x₀ hx₀ (fun i hi => absurd (Finset.mem_univ i) hi)

theorem MixClosed.prodHull_subset {S : Set (ι → α)} (hS : MixClosed S) (hne : S.Nonempty) :
    prodHull S ⊆ S :=
  fun _ hz => let ⟨_, hx₀⟩ := hne; hS.mem_of_marg hx₀ hz

/-- Forward half of target 1; needs no hypothesis on `ι`. -/
theorem detNeg_prodHull_of_detNeg {q : (ι → α) → Prop} (hq : MixClosed {x | ¬ q x})
    {Γ : Set (ι → α)} (h : DetNeg Γ q) : DetNeg (prodHull Γ) q := by
  obtain ⟨⟨x₀, hx₀⟩, hneg⟩ := h
  refine ⟨⟨x₀, subset_prodHull Γ hx₀⟩, fun z hz => ?_⟩
  exact hq.mem_of_marg (S := {x | ¬ q x}) (hneg x₀ hx₀)
    (fun i => let ⟨y, hy, hyi⟩ := hz i; ⟨y, hneg y hy, hyi⟩)

/-- Target 1. -/
theorem detNeg_iff_prodHull [Nonempty ι] {q : (ι → α) → Prop} (hq : MixClosed {x | ¬ q x})
    (Γ : Set (ι → α)) : DetNeg Γ q ↔ DetNeg (prodHull Γ) q :=
  ⟨detNeg_prodHull_of_detNeg hq, fun ⟨hne, hneg⟩ =>
    ⟨nonempty_of_prodHull_nonempty hne, fun x hx => hneg x (subset_prodHull Γ hx)⟩⟩

end Finite

/-- Forward half of target 2; needs neither finiteness nor nonemptiness of `ι`. -/
theorem mixClosed_of_marginalAdequate {q : (ι → α) → Prop} (h : MarginalAdequate q) :
    MixClosed {x | ¬ q x} := by
  intro x y z hx hy hz
  have hsame : SameMarg ({x, y} : Set (ι → α)) {x, y, z} := by
    intro i
    simp only [marg, Set.image_insert_eq, Set.image_singleton]
    rcases hz i with h | h <;> rw [h] <;> ext a <;> simp; tauto
  have hdn : DetNeg ({x, y} : Set (ι → α)) q := by
    refine ⟨⟨x, by simp⟩, ?_⟩
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    exacts [hx, hy]
  exact ((h _ _ hsame).1 hdn).2 z (by simp)

section Finite

variable [Fintype ι] [DecidableEq ι]

theorem marginalAdequate_of_mixClosed [Nonempty ι] {q : (ι → α) → Prop}
    (hq : MixClosed {x | ¬ q x}) : MarginalAdequate q := by
  intro Γ Γ' h
  rw [detNeg_iff_prodHull hq Γ, detNeg_iff_prodHull hq Γ', prodHull_congr h]

/-- Target 2. -/
theorem marginalAdequate_iff_mixClosed [Nonempty ι] (q : (ι → α) → Prop) :
    MarginalAdequate q ↔ MixClosed {x | ¬ q x} :=
  ⟨mixClosed_of_marginalAdequate, marginalAdequate_of_mixClosed⟩

/-- Target 3: mix-closed sets are exactly the empty set and the products. -/
theorem mixClosed_iff_pi (S : Set (ι → α)) :
    MixClosed S ↔ (S = ∅ ∨ ∃ T : ι → Set α, S = Set.pi univ T) := by
  constructor
  · intro hS
    rcases S.eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · refine Or.inr ⟨marg S, ?_⟩
      rw [← prodHull_eq_pi]
      exact Subset.antisymm (subset_prodHull S) (hS.prodHull_subset h)
  · rintro (rfl | ⟨T, rfl⟩)
    exacts [mixClosed_empty, mixClosed_pi T]

/-- Target 3, clause form: `q`'s determined negatives are carried by separate statuses
exactly when `q` is trivially true or a clause "some coordinate falls outside its allowed
set". -/
theorem marginalAdequate_iff_clause [Nonempty ι] (q : (ι → α) → Prop) :
    MarginalAdequate q ↔ ((∀ x, q x) ∨ ∃ T : ι → Set α, ∀ x, q x ↔ ∃ i, x i ∉ T i) := by
  rw [marginalAdequate_iff_mixClosed, mixClosed_iff_pi]
  apply or_congr
  · rw [Set.eq_empty_iff_forall_notMem]
    simp
  · apply exists_congr
    intro T
    rw [Set.ext_iff]
    apply forall_congr'
    intro x
    simp only [mem_ofPred_eq, mem_pi, mem_univ, true_implies]
    rw [not_iff_comm, not_forall]
    exact Iff.comm

end Finite

/-! ### Boundary: an empty index type -/

/-- With no coordinates, every set is mix-closed, yet `fun _ => False` is not marginally
adequate: `∅` and the singleton of the unique completion have the same (vacuous) marginals.
So `[Nonempty ι]` cannot be dropped from `marginalAdequate_iff_mixClosed` or
`detNeg_iff_prodHull`. -/
theorem mixClosed_of_isEmpty : MixClosed {x : Empty → Bool | ¬ (fun _ => False) x} :=
  fun _ _ _ _ _ _ h => h

theorem not_marginalAdequate_of_isEmpty :
    ¬ MarginalAdequate (fun _ : Empty → Bool => False) := by
  intro h
  have := (h ∅ {fun e => e.elim} (fun i => i.elim)).2 ⟨⟨_, rfl⟩, fun _ _ h => h⟩
  exact Set.not_nonempty_empty this.1

theorem not_detNeg_iff_prodHull_of_isEmpty :
    ¬ (DetNeg (∅ : Set (Empty → Bool)) (fun _ => False) ↔
      DetNeg (prodHull (∅ : Set (Empty → Bool))) (fun _ => False)) := by
  intro h
  have := h.2 ⟨⟨fun e => e.elim, fun i => i.elim⟩, fun _ _ h => h⟩
  exact Set.not_nonempty_empty this.1

/-! ### Witnesses over `Fin 2 → Bool` (P = coordinate 0, Q = coordinate 1) -/

namespace Witness

/-- `{(1,0),(0,1)}`. -/
def Γ₁ : Set (Fin 2 → Bool) := {![true, false], ![false, true]}
/-- `{(0,0),(1,1)}`. -/
def Γ₂ : Set (Fin 2 → Bool) := {![false, false], ![true, true]}
/-- The literal `P`. -/
def P : Set (Fin 2 → Bool) := {x | x 0 = true}

theorem sameMarg : SameMarg Γ₁ Γ₂ := by
  intro i
  ext a
  fin_cases i <;> cases a <;> simp [marg, Γ₁, Γ₂]

theorem detNeg_Γ₁ : DetNeg Γ₁ (fun x => x 0 = true ∧ x 1 = true) := by
  refine ⟨⟨_, Or.inl rfl⟩, ?_⟩
  intro x hx
  simp only [Γ₁, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> simp

theorem not_detNeg_Γ₂ : ¬ DetNeg Γ₂ (fun x => x 0 = true ∧ x 1 = true) :=
  fun h => h.2 ![true, true] (by simp [Γ₂]) (by simp)

/-- After restricting to `P`, `Q` is a determined negative in `Γ₁` ... -/
theorem detNeg_Γ₁_P : DetNeg (Γ₁ ∩ P) (fun x => x 1 = true) := by
  refine ⟨⟨![true, false], by simp [Γ₁, P]⟩, ?_⟩
  intro x hx
  simp only [Γ₁, P, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq] at hx
  rcases hx with ⟨rfl | rfl, h⟩ <;> simp_all

/-- ... and a determined positive in `Γ₂`. -/
theorem detNeg_Γ₂_P : DetNeg (Γ₂ ∩ P) (fun x => ¬ x 1 = true) := by
  refine ⟨⟨![true, true], by simp [Γ₂, P]⟩, ?_⟩
  intro x hx
  simp only [Γ₂, P, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq] at hx
  rcases hx with ⟨rfl | rfl, h⟩ <;> simp_all

/-- Target 4: the conjunction `P ∧ Q` is not marginally adequate. -/
theorem not_marginalAdequate_and :
    ¬ MarginalAdequate (fun x : Fin 2 → Bool => x 0 = true ∧ x 1 = true) :=
  fun h => not_detNeg_Γ₂ ((h _ _ sameMarg).1 detNeg_Γ₁)

/-- Literal restriction keeps a product a product. -/
theorem pi_inter_literal {ι α : Type*} [DecidableEq ι] (T : ι → Set α) (i : ι) (a : α) :
    Set.pi univ T ∩ {x | x i = a} = Set.pi univ (Function.update T i (T i ∩ {a})) := by
  ext x
  simp only [mem_inter_iff, mem_pi, mem_univ, true_implies, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, rfl⟩ j
    by_cases hj : j = i
    · subst hj; simp [hx]
    · rw [Function.update_of_ne hj]; exact hx j
  · intro hx
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj; have := hx j; simp at this; exact this.1
      · have := hx j; rwa [Function.update_of_ne hj] at this
    · have := hx i; simp at this; exact this.2

/-- The diagonal restriction of the full product is not a product (nor empty). -/
theorem diag_not_product :
    ¬ ((Set.pi univ (fun _ : Fin 2 => (univ : Set Bool))) ∩ {x | x 0 = x 1} = ∅ ∨
      ∃ T : Fin 2 → Set Bool,
        Set.pi univ (fun _ => univ) ∩ {x | x 0 = x 1} = Set.pi univ T) := by
  rw [← mixClosed_iff_pi]
  intro h
  have := h ![true, true] ![false, false] ![true, false] (by simp) (by simp)
    (by intro i; fin_cases i <;> simp)
  simp at this

end Witness

/-! ### Bearers and signatures (instantiation `ι = Bearer`, `α = Set Klass`) -/

namespace Bearers

variable {Bearer Klass : Type*}

/-- A separable law on signature assignments: a per-bearer supply of allowed signatures. -/
def Separable (S : Set (Bearer → Set Klass)) : Prop :=
  ∃ T : Bearer → Set (Set Klass), S = Set.pi univ T

variable [Fintype Bearer] [DecidableEq Bearer]

theorem mixClosed_iff_separable (S : Set (Bearer → Set Klass)) :
    MixClosed S ↔ S = ∅ ∨ Separable S :=
  mixClosed_iff_pi S

/-- Separable supplies carry exactly the clause questions "some bearer's signature lies
outside `T b`". -/
theorem marginalAdequate_iff_clause [Nonempty Bearer] (q : (Bearer → Set Klass) → Prop) :
    MarginalAdequate q ↔
      ((∀ x, q x) ∨ ∃ T : Bearer → Set (Set Klass), ∀ x, q x ↔ ∃ b, x b ∉ T b) :=
  Marginals.marginalAdequate_iff_clause q

/-- "Two bearers in the class". -/
def twoInClass (x : Fin 2 → Set Unit) : Prop := x 0 = {()} ∧ x 1 = {()}

/-- Its negative, the coupling law "at most one bearer in the class", is not mix-closed. -/
theorem not_mixClosed_atMostOne : ¬ MixClosed {x : Fin 2 → Set Unit | ¬ twoInClass x} := by
  intro h
  have := h ![{()}, ∅] ![∅, {()}] ![{()}, {()}] (by simp [twoInClass])
    (by simp [twoInClass]) (by intro i; fin_cases i <;> simp)
  exact this ⟨rfl, rfl⟩

theorem not_separable_atMostOne : ¬ Separable {x : Fin 2 → Set Unit | ¬ twoInClass x} := by
  intro hs
  exact not_mixClosed_atMostOne ((mixClosed_iff_separable _).2 (Or.inr hs))

theorem not_marginalAdequate_twoInClass : ¬ MarginalAdequate twoInClass :=
  fun h => not_mixClosed_atMostOne (mixClosed_of_marginalAdequate h)

end Bearers

end PartialClassification.Marginals
