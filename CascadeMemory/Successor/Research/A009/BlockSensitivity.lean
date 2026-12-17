import Research.A009.Settle

open B050.Remedy (cell)


/-!
# A009 — block-sensitivity certificates for non-settleability

Research Lean (not adopted), commission B012, participant formalizer-3.
Built on `A009.Settle` (A009/Settle.lean at exp:b59ce8805e81a49c5d4d5b62a6423b041d5da65b,
imported unchanged from this workspace's base commit).

* `branch`/`leaf`: the tests a strategy asks along the branch a situation `x` follows, and the
  response it reaches there.
* `leaf_eq_of_agree`: two situations agreeing on the tests asked along `x`'s branch reach the
  same leaf (and the same branch).
* `not_settleable_of_blockCert`: a block-sensitivity certificate (a case `x`, `n+1` pairwise
  disjoint accessible blocks, and for each block a partner in `Γ` agreeing with `x` off the block
  on accessible tests and sharing no acceptable response with `x`) shows `Γ` is not settleable
  within `n` readings.
* `not_settleable_of_sensitivity`: the singleton-block corollary.
* `Gap.no_blockCert_one`: on A009's `Gap`, no certificate exists at `n = 1`, although
  `Gap.not_uniform` holds: the certificate is sound but incomplete.
-/

namespace A009.Settle.BlockSensitivity

open A009.Settle

variable {X Y ι O : Type}

/-- The tests asked along the branch that `x` follows through `σ`, in order. -/
def branch (t : ι → X → O) : Strat ι O Y → X → List ι
  | .stop _, _ => []
  | .ask i k, x => i :: branch t (k (t i x)) x

/-- The response reached at the end of `x`'s branch. -/
def leaf (t : ι → X → O) : Strat ι O Y → X → Y
  | .stop y, _ => y
  | .ask i k, x => leaf t (k (t i x)) x

/-- Along a strategy within `n` readings from `A`, every branch asks at most `n` tests, all in
`A`. -/
theorem branch_within (t : ι → X → O) (A : Set ι) :
    ∀ (σ : Strat ι O Y) (n : ℕ) (x : X), σ.Within A n →
      (branch t σ x).length ≤ n ∧ ∀ i ∈ branch t σ x, i ∈ A
  | .stop _, _, _, _ => by simp [branch]
  | .ask _ _, 0, _, h => h.elim
  | .ask i k, n + 1, x, ⟨hi, hk⟩ => by
      obtain ⟨hl, hA⟩ := branch_within t A (k (t i x)) n x (hk _)
      refine ⟨by simp [branch]; omega, ?_⟩
      intro j hj
      simp only [branch, List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact hi
      · exact hA j hj

/-- Two situations that agree on every test asked along `x`'s branch follow the same branch and
reach the same leaf. -/
theorem leaf_eq_of_agree (t : ι → X → O) :
    ∀ (σ : Strat ι O Y) (x x' : X), (∀ i ∈ branch t σ x, t i x' = t i x) →
      branch t σ x' = branch t σ x ∧ leaf t σ x' = leaf t σ x
  | .stop _, _, _, _ => ⟨rfl, rfl⟩
  | .ask i k, x, x', h => by
      have hi : t i x' = t i x := h i (by simp [branch])
      have ih := leaf_eq_of_agree t (k (t i x)) x x'
        (fun j hj => h j (by simp [branch, hj]))
      simp only [branch, leaf, hi]
      exact ⟨by rw [ih.1], ih.2⟩

/-- A settling strategy's leaf on `x ∈ Γ` is acceptable in `x`. -/
theorem settles_leaf (R : X → Y → Prop) (t : ι → X → O) :
    ∀ (σ : Strat ι O Y) (Γ : Set X), settles R t σ Γ → ∀ x ∈ Γ, R x (leaf t σ x)
  | .stop _, _, h, x, hx => h x hx
  | .ask i k, Γ, h, x, hx =>
      settles_leaf R t (k (t i x)) (cell t Γ i (t i x)) (h _) x ⟨hx, rfl⟩

/-- A block-sensitivity certificate at allowance `n`: a case `x ∈ Γ`, `n+1` pairwise disjoint
blocks of accessible tests, and for each block `j` a partner `xs j ∈ Γ` that agrees with `x` on
every accessible test outside `B j` and shares no acceptable response with `x`. -/
structure BlockCert (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X)
    (x : X) (B : Fin (n + 1) → Set ι) (xs : Fin (n + 1) → X) : Prop where
  mem : x ∈ Γ
  disjoint : Pairwise fun j k => Disjoint (B j) (B k)
  sub : ∀ j, B j ⊆ A
  partner_mem : ∀ j, xs j ∈ Γ
  agree : ∀ j, ∀ i ∈ A \ B j, t i (xs j) = t i x
  separated : ∀ j, ∀ y, ¬ (R x y ∧ R (xs j) y)

/-- Pigeonhole: `n+1` pairwise disjoint sets cannot all meet a list of length at most `n`. -/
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

/-- **Soundness of the block-sensitivity certificate.** If a certificate exists at allowance
`n`, then `Γ` is not settleable with tests from `A` within `n` readings. -/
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
  refine ⟨settles_leaf R t σ Γ hs x hc.mem, ?_⟩
  rw [← hleaf]
  exact settles_leaf R t σ Γ hs (xs j) (hc.partner_mem j)

/-- **Sensitivity corollary** (singleton blocks). If `x ∈ Γ` has `n+1` distinct accessible
tests `f j`, each with a partner in `Γ` that agrees with `x` on every other accessible test and
shares no acceptable response with `x`, then `Γ` is not settleable within `n` readings. -/
theorem not_settleable_of_sensitivity {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ}
    {Γ : Set X} {x : X} (hx : x ∈ Γ) (f : Fin (n + 1) → ι) (hf : Function.Injective f)
    (hfA : ∀ j, f j ∈ A) (xs : Fin (n + 1) → X) (hxs : ∀ j, xs j ∈ Γ)
    (hag : ∀ j, ∀ i ∈ A, i ≠ f j → t i (xs j) = t i x)
    (hsep : ∀ j, ∀ y, ¬ (R x y ∧ R (xs j) y)) : ¬ Settleable R t A n Γ :=
  not_settleable_of_blockCert (B := fun j => {f j}) (xs := xs)
    { mem := hx
      disjoint := fun _ _ hne => Set.disjoint_singleton.2 (fun h => hne (hf h))
      sub := fun j => Set.singleton_subset_iff.2 (hfA j)
      partner_mem := hxs
      agree := fun j i hi => hag j i hi.1 hi.2
      separated := hsep }

/-! ## Incompleteness on A009's `Gap` -/

namespace Gap

/-- In `Gap`, any partner of `x` forces `x`'s own test into the block: test `x` reads `true` on
`x` and `false` on any other case. -/
theorem mem_block {x z : Fin 3} {S : Set (Fin 3)}
    (hag : ∀ i ∈ (Set.univ : Set (Fin 3)) \ S, A009.Settle.Gap.t i z = A009.Settle.Gap.t i x)
    (hsep : ∀ y, ¬ (A009.Settle.Gap.R x y ∧ A009.Settle.Gap.R z y)) : x ∈ S := by
  by_contra hx
  have h := hag x ⟨trivial, hx⟩
  simp only [A009.Settle.Gap.t, decide_true, decide_eq_true_eq] at h
  exact hsep x ⟨rfl, h⟩

/-- **Incompleteness.** On `Gap` (three cases, identity answers, tests "is it `i`?", all tests
accessible, `Γ = univ`), there is no block-sensitivity certificate at allowance `1`: every block
with a partner contains `x`'s own test, so no two such blocks are disjoint. Yet `Gap.not_uniform`
says `Γ` is not settleable within one reading. -/
theorem no_blockCert_one :
    ¬ ∃ (x : Fin 3) (B : Fin 2 → Set (Fin 3)) (xs : Fin 2 → Fin 3),
      BlockCert A009.Settle.Gap.R A009.Settle.Gap.t Set.univ 1 Set.univ x B xs := by
  rintro ⟨x, B, xs, hc⟩
  have h0 := mem_block (hc.agree 0) (hc.separated 0)
  have h1 := mem_block (hc.agree 1) (hc.separated 1)
  exact Set.disjoint_left.1 (hc.disjoint (show (0 : Fin 2) ≠ 1 by decide)) h0 h1

/-- The certificate is strictly weaker than non-settleability: the two side by side. -/
theorem certificate_incomplete :
    ¬ Settleable A009.Settle.Gap.R A009.Settle.Gap.t Set.univ 1 (Set.univ : Set (Fin 3)) ∧
      ¬ ∃ (x : Fin 3) (B : Fin 2 → Set (Fin 3)) (xs : Fin 2 → Fin 3),
        BlockCert A009.Settle.Gap.R A009.Settle.Gap.t Set.univ 1 Set.univ x B xs :=
  ⟨A009.Settle.Gap.not_uniform, no_blockCert_one⟩

/-- Boundary check: at allowance `0` a certificate does exist on `Gap` (case `0`, the whole
test set as the one block, partner `1`), recovering `¬ Settleable … 0`. -/
theorem blockCert_zero :
    BlockCert A009.Settle.Gap.R A009.Settle.Gap.t Set.univ 0 Set.univ 0 (fun _ => Set.univ)
      (fun _ => 1) where
  mem := trivial
  disjoint := fun j j' h => absurd (Fin.ext (by have := j.isLt; have := j'.isLt; omega)) h
  sub := fun _ => subset_rfl
  partner_mem := fun _ => trivial
  agree := fun _ i hi => absurd trivial hi.2
  separated := fun _ y ⟨h0, h1⟩ => by
    simp only [A009.Settle.Gap.R] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)

theorem not_settleable_zero :
    ¬ Settleable A009.Settle.Gap.R A009.Settle.Gap.t Set.univ 0 (Set.univ : Set (Fin 3)) :=
  not_settleable_of_blockCert blockCert_zero

end Gap

end A009.Settle.BlockSensitivity
