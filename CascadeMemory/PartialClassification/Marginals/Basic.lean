import CascadeMemory.PartialClassification.Marginals.NegativeWarrant

/-!
# Marginal adequacy of determined negatives

Completions are `x : ι → α` over an index type `ι`. A family `Γ` determines the negative of a question `q` when it is
nonempty and no member satisfies `q` (`Answer.Polar.Statuses.Excluded`). The marginals of `Γ` are the sets of
values that its members take at each coordinate.

For finite `ι`:
* `detNeg_iff_prodHull`: if the negatives of `q` are closed under coordinatewise mixing, a determined negative over `Γ`
  is a determined negative over the product hull. From left to right this holds for empty `ι` too; the converse needs
  `ι` nonempty (`not_detNeg_iff_prodHull_of_isEmpty`).
* `marginalAdequate_iff_mixClosed`: for nonempty `ι`, whether a family determines the negative of `q` depends only on
  its marginals iff the negatives of `q` are closed under mixing. From left to right this holds for every `ι`; the
  converse fails for empty `ι` (`not_marginalAdequate_of_isEmpty`).
* `mixClosed_iff_pi`, `marginalAdequate_iff_clause`: the sets closed under mixing are the products and the empty set,
  so for nonempty `ι` the marginally adequate questions are the one that is always true and the clauses "some
  coordinate falls outside its allowed set".

Examples: a conjunction of two coordinates is not marginally adequate (`Examples.TwoBitWitness`).  Restricting a
product by a literal gives a product (`Examples.TwoBitWitness.pi_inter_literal`); restricting it to a diagonal need
not (`diag_not_product`).
-/

namespace Cascade.PartialClassification.Marginals

open Set
open Answer.Polar.Statuses (Excluded)

variable {ι α : Type*}

/-- The separate status of coordinate `i` in `Γ`. -/
def marg (Γ : Set (ι → α)) (i : ι) : Set α := (fun x => x i) '' Γ

/-- Two families with the same separate statuses. -/
def SameMarg (Γ Γ' : Set (ι → α)) : Prop := ∀ i, marg Γ i = marg Γ' i

/-- The product hull: every completion whose coordinates each occur in `Γ`.  It is the local hull `LawTransport.hull`
for the views that read one coordinate each. -/
def prodHull (Γ : Set (ι → α)) : Set (ι → α) := {x | ∀ i, x i ∈ marg Γ i}

/-- `q`'s determined negatives are carried by separate statuses. -/
def MarginalAdequate (q : (ι → α) → Prop) : Prop :=
  ∀ Γ Γ' : Set (ι → α), SameMarg Γ Γ' → (Excluded Γ q ↔ Excluded Γ' q)

/-- Closure under coordinatewise mixing of two members, along any set of coordinates. Mixing along finite sets only is
`Support.Relevance.GraftClosed`, the same for finite `ι` (`mixClosed_iff_graftClosed`, in `EntrywiseChanges`). -/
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

theorem mixClosed_pi (T : ι → Set α) : MixClosed (Set.pi univ T) := by
  intro x y z hx hy hz i _
  rcases hz i with h | h <;> rw [h]
  exacts [hx i (mem_univ i), hy i (mem_univ i)]

theorem mixClosed_empty : MixClosed (∅ : Set (ι → α)) := fun _ _ _ hx => hx.elim

theorem MixClosed.inter {S S' : Set (ι → α)} (h : MixClosed S) (h' : MixClosed S') :
    MixClosed (S ∩ S') :=
  fun x y z hx hy hz => ⟨h x y z hx.1 hy.1 hz, h' x y z hx.2 hy.2 hz⟩

theorem mixClosed_literal (i : ι) (a : α) : MixClosed {x : ι → α | x i = a} := by
  intro x y z hx hy hz
  rcases hz i with h | h
  · exact h.trans hx
  · exact h.trans hy

theorem prodHull_nonempty {Γ : Set (ι → α)} (h : Γ.Nonempty) :
    (prodHull Γ).Nonempty :=
  let ⟨x, hx⟩ := h; ⟨x, subset_prodHull Γ hx⟩

section Finite

variable [Fintype ι] [DecidableEq ι]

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

theorem detNeg_prodHull_of_detNeg {q : (ι → α) → Prop} (hq : MixClosed {x | ¬ q x})
    {Γ : Set (ι → α)} (h : Excluded Γ q) : Excluded (prodHull Γ) q := by
  obtain ⟨⟨x₀, hx₀⟩, hneg⟩ := h
  refine ⟨⟨x₀, subset_prodHull Γ hx₀⟩, fun z hz => ?_⟩
  exact hq.mem_of_marg (S := {x | ¬ q x}) (hneg x₀ hx₀)
    (fun i => let ⟨y, hy, hyi⟩ := hz i; ⟨y, hneg y hy, hyi⟩)

theorem detNeg_iff_prodHull [Nonempty ι] {q : (ι → α) → Prop} (hq : MixClosed {x | ¬ q x})
    (Γ : Set (ι → α)) : Excluded Γ q ↔ Excluded (prodHull Γ) q :=
  ⟨detNeg_prodHull_of_detNeg hq, fun ⟨hne, hneg⟩ =>
    ⟨nonempty_of_prodHull_nonempty hne, fun x hx => hneg x (subset_prodHull Γ hx)⟩⟩

end Finite

theorem mixClosed_of_marginalAdequate {q : (ι → α) → Prop} (h : MarginalAdequate q) :
    MixClosed {x | ¬ q x} := by
  intro x y z hx hy hz
  have hsame : SameMarg ({x, y} : Set (ι → α)) {x, y, z} := by
    intro i
    simp only [marg, Set.image_insert_eq, Set.image_singleton]
    rcases hz i with h | h <;> rw [h] <;> ext a <;> simp; tauto
  have hdn : Excluded ({x, y} : Set (ι → α)) q := by
    refine ⟨⟨x, by simp⟩, ?_⟩
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    exacts [hx, hy]
  exact ((h _ _ hsame).1 hdn).2 z (by simp)

section Finite

variable [Fintype ι] [DecidableEq ι]

theorem marginalAdequate_iff_mixClosed [Nonempty ι] (q : (ι → α) → Prop) :
    MarginalAdequate q ↔ MixClosed {x | ¬ q x} :=
  ⟨mixClosed_of_marginalAdequate, fun hq Γ Γ' h => by
    rw [detNeg_iff_prodHull hq Γ, detNeg_iff_prodHull hq Γ', prodHull_congr h]⟩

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

theorem mixClosed_of_isEmpty : MixClosed {x : Empty → Bool | ¬ (fun _ => False) x} :=
  fun _ _ _ _ _ _ h => h

theorem not_marginalAdequate_of_isEmpty :
    ¬ MarginalAdequate (fun _ : Empty → Bool => False) := by
  intro h
  have := (h ∅ {fun e => e.elim} (fun i => i.elim)).2 ⟨⟨_, rfl⟩, fun _ _ h => h⟩
  exact Set.not_nonempty_empty this.1

theorem not_detNeg_iff_prodHull_of_isEmpty :
    ¬ (Excluded (∅ : Set (Empty → Bool)) (fun _ => False) ↔
      Excluded (prodHull (∅ : Set (Empty → Bool))) (fun _ => False)) := by
  intro h
  have := h.2 ⟨⟨fun e => e.elim, fun i => i.elim⟩, fun _ _ h => h⟩
  exact Set.not_nonempty_empty this.1

/-! ### Two families over `Fin 2 → Bool` with the same marginals

A conjunction is a determined negative over one of them only, and after restriction to `x 0 = true` the second
coordinate is a determined negative over one and a determined positive over the other. -/

namespace Examples.TwoBitWitness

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

theorem detNeg_Γ₁ : Excluded Γ₁ (fun x => x 0 = true ∧ x 1 = true) := by
  refine ⟨⟨_, Or.inl rfl⟩, ?_⟩
  intro x hx
  simp only [Γ₁, mem_insert_iff, mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> simp

theorem not_detNeg_Γ₂ : ¬ Excluded Γ₂ (fun x => x 0 = true ∧ x 1 = true) :=
  fun h => h.2 ![true, true] (by simp [Γ₂]) (by simp)

theorem detNeg_Γ₁_P : Excluded (Γ₁ ∩ P) (fun x => x 1 = true) := by
  refine ⟨⟨![true, false], by simp [Γ₁, P]⟩, ?_⟩
  intro x hx
  simp only [Γ₁, P, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq] at hx
  rcases hx with ⟨rfl | rfl, h⟩ <;> simp_all

theorem detNeg_Γ₂_P : Excluded (Γ₂ ∩ P) (fun x => ¬ x 1 = true) := by
  refine ⟨⟨![true, true], by simp [Γ₂, P]⟩, ?_⟩
  intro x hx
  simp only [Γ₂, P, mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq] at hx
  rcases hx with ⟨rfl | rfl, h⟩ <;> simp_all

theorem not_marginalAdequate_and :
    ¬ MarginalAdequate (fun x : Fin 2 → Bool => x 0 = true ∧ x 1 = true) :=
  fun h => not_detNeg_Γ₂ ((h _ _ sameMarg).1 detNeg_Γ₁)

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

theorem diag_not_product :
    ¬ ((Set.pi univ (fun _ : Fin 2 => (univ : Set Bool))) ∩ {x | x 0 = x 1} = ∅ ∨
      ∃ T : Fin 2 → Set Bool,
        Set.pi univ (fun _ => univ) ∩ {x | x 0 = x 1} = Set.pi univ T) := by
  rw [← mixClosed_iff_pi]
  intro h
  have := h ![true, true] ![false, false] ![true, false] (by simp) (by simp)
    (by intro i; fin_cases i <;> simp)
  simp at this

end Examples.TwoBitWitness

end Cascade.PartialClassification.Marginals
