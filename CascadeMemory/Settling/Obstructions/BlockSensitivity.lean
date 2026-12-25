import CascadeMemory.Settling.Strategies.FreeAccess

/-!
# Block-sensitivity certificates for non-settleability

* `branch`/`leaf`: the tests a strategy asks along the branch a situation `x` follows, and the
  response it reaches there.
* `leaf_eq_of_agree`: two situations agreeing on the tests asked along `x`'s branch reach the
  same leaf (and the same branch).
* `not_settleable_of_blockCert`: a block-sensitivity certificate (a case `x`, `n+1` pairwise
  disjoint blocks, and for each block a partner in `Γ` agreeing with `x` off the block
  on accessible tests and sharing no acceptable response with `x`) shows `Γ` is not settleable
  within `n` readings.
* `not_settleable_of_sensitivity`: the singleton-block corollary.
* `exists_mem_branch_ne`: a settling strategy reads, along the branch of a case, some test that tells
  the case from any other case with which it shares no acceptable response.
* `settleable_iff_of_sensitive`: when the tests in `B` determine an answer, and at one case each of
  them alone tells it from such a case, settling takes access to all of `B` and `B.card` readings,
  and no more.
-/

namespace Cascade.Settling.BlockSensitivity

open Settling _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O : Type}

/-- The tests asked along the branch that `x` follows through `σ`, in order. -/
abbrev branch (t : ι → X → O) (σ : Tree ι O Y) (x : X) : List ι := σ.path (fun x i => t i x) x

/-- The response reached at the end of `x`'s branch. -/
abbrev leaf (t : ι → X → O) (σ : Tree ι O Y) (x : X) : Y := σ.run (fun x i => t i x) x

theorem branch_within (t : ι → X → O) (A : Set ι) :
    ∀ (σ : Tree ι O Y) (n : ℕ) (x : X), σ.Within A n →
      (branch t σ x).length ≤ n ∧ ∀ i ∈ branch t σ x, i ∈ A
  | .done _, _, _, _ => by simp [branch, Tree.path]
  | .ask _ _, 0, _, h => h.elim
  | .ask i k, n + 1, x, ⟨hi, hk⟩ => by
      obtain ⟨hl, hA⟩ := branch_within t A (k (t i x)) n x (hk _)
      refine ⟨by simp [branch, Tree.path]; omega, ?_⟩
      intro j hj
      simp only [branch, Tree.path, List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact hi
      · exact hA j hj

theorem leaf_eq_of_agree (t : ι → X → O) (σ : Tree ι O Y) (x x' : X) (h : ∀ i ∈ branch t σ x, t i x' = t i x) :
    branch t σ x' = branch t σ x ∧ leaf t σ x' = leaf t σ x :=
  (σ.run_eq_of_agree _ h).symm

/-- A block-sensitivity certificate at allowance `n`: a case `x ∈ Γ`, `n+1` pairwise disjoint
blocks of tests, and for each block `j` a partner `xs j ∈ Γ` that agrees with `x` on
every accessible test outside `B j` and shares no acceptable response with `x`. -/
structure BlockCert (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X)
    (x : X) (B : Fin (n + 1) → Set ι) (xs : Fin (n + 1) → X) : Prop where
  mem : x ∈ Γ
  disjoint : Pairwise fun j k => Disjoint (B j) (B k)
  partner_mem : ∀ j, xs j ∈ Γ
  agree : ∀ j, ∀ i ∈ A \ B j, t i (xs j) = t i x
  separated : ∀ j, ∀ y, ¬ (R x y ∧ R (xs j) y)

theorem exists_block_avoiding {n : ℕ} (B : Fin (n + 1) → Set ι)
    (hd : Pairwise fun j k => Disjoint (B j) (B k))
    (L : List ι) (hL : L.length ≤ n) : ∃ j, ∀ i ∈ L, i ∉ B j := by
  classical
  by_contra hc
  push_neg at hc
  choose g hgL hgB using hc
  have hinj : Function.Injective g := by
    intro j j' hjj
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) (hgB j) (hjj ▸ hgB j')
  have h1 : (Finset.univ : Finset (Fin (n + 1))).card ≤ L.toFinset.card :=
    Finset.card_le_card_of_injOn g (fun j _ => List.mem_toFinset.2 (hgL j))
      (fun a _ b _ h => hinj h)
  have h2 := List.toFinset_card_le L
  simp at h1
  omega

theorem not_settleable_of_blockCert {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ : Set X} {x : X} {B : Fin (n + 1) → Set ι} {xs : Fin (n + 1) → X}
    (hc : BlockCert R t A n Γ x B xs) : ¬ Settleable R t A n Γ := by
  rintro ⟨σ, hw, hs⟩
  obtain ⟨hlen, hA⟩ := branch_within t A σ n x hw
  obtain ⟨j, hj⟩ := exists_block_avoiding B hc.disjoint (branch t σ x) hlen
  have hag : ∀ i ∈ branch t σ x, t i (xs j) = t i x :=
    fun i hi => hc.agree j i ⟨hA i hi, hj i hi⟩
  have hleaf := (leaf_eq_of_agree t σ x (xs j) hag).2
  apply hc.separated j (leaf t σ x)
  refine ⟨(settles_iff_run R t σ Γ).1 hs x hc.mem, ?_⟩
  rw [← hleaf]
  exact (settles_iff_run R t σ Γ).1 hs (xs j) (hc.partner_mem j)

theorem not_settleable_of_sensitivity {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ : Set X} {x : X} (hx : x ∈ Γ) (f : Fin (n + 1) → ι) (hf : Function.Injective f)
    (xs : Fin (n + 1) → X) (hxs : ∀ j, xs j ∈ Γ)
    (hag : ∀ j, ∀ i ∈ A, i ≠ f j → t i (xs j) = t i x)
    (hsep : ∀ j, ∀ y, ¬ (R x y ∧ R (xs j) y)) : ¬ Settleable R t A n Γ :=
  not_settleable_of_blockCert (B := fun j => {f j}) (xs := xs)
    { mem := hx
      disjoint := fun _ _ hne => Set.disjoint_singleton.2 (fun h => hne (hf h))
      partner_mem := hxs
      agree := fun j i hi => hag j i hi.1 hi.2
      separated := hsep }

/-! ## Tests that alone tell a case from another -/

section

variable {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X}

theorem exists_mem_branch_ne {σ : Tree ι O Y} (hs : settles R t σ Γ) {x x' : X} (hx : x ∈ Γ) (hx' : x' ∈ Γ)
    (h : ∀ y, ¬ (R x y ∧ R x' y)) : ∃ i ∈ branch t σ x, t i x' ≠ t i x := by
  by_contra! hc
  exact h (leaf t σ x) ⟨(settles_iff_run R t σ Γ).1 hs x hx, by
    rw [← (leaf_eq_of_agree t σ x x' hc).2]; exact (settles_iff_run R t σ Γ).1 hs x' hx'⟩

theorem settleable_iff_of_sensitive [Nonempty Y] {B : Finset ι}
    (hB : ∀ x ∈ Γ, ∃ y, ∀ x' ∈ Γ, (∀ i ∈ B, t i x' = t i x) → R x' y) {x : X} (hx : x ∈ Γ)
    (h : ∀ i ∈ B, ∃ x' ∈ Γ, (∀ k ≠ i, t k x' = t k x) ∧ ∀ y, ¬ (R x y ∧ R x' y)) :
    Settleable R t A n Γ ↔ ↑B ⊆ A ∧ B.card ≤ n := by
  classical
  constructor
  · rintro ⟨σ, hw, hs⟩
    have hb : ∀ i ∈ B, i ∈ branch t σ x := fun i hi => by
      obtain ⟨x', hx', ha, hn⟩ := h i hi
      obtain ⟨k, hk, hne⟩ := exists_mem_branch_ne hs hx hx' hn
      exact (not_not.1 fun e => hne (ha k e) : k = i) ▸ hk
    obtain ⟨hl, hA⟩ := branch_within t A σ n x hw
    exact ⟨fun i hi => hA i (hb i hi), (Finset.card_le_card fun i hi => List.mem_toFinset.2 (hb i hi)).trans
      ((List.toFinset_card_le _).trans hl)⟩
  · rintro ⟨hA, hn⟩
    exact settleable_mono R t subset_rfl (by simpa using hn) subset_rfl
      (FreeAccess.settleable_readAll R t A B.toList (fun i hi => hA (by simpa using hi)) Γ (by simpa using hB))

end

end Cascade.Settling.BlockSensitivity
