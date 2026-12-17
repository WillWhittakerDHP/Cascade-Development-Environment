import Research.B048.OrderedCuts

/-!
# B048 · Blocks of shared occurrences and possible joint returns

Nothing here is adopted.  Builds on `Research/B048/OrderedCuts.lean` (lab/formal-b048-ordered-cuts
@ 7028eb83), unchanged.

* `block A B x i`: the number of shared occurrences among the first `i` letters of `x`.
* `consistentCut_iff_block` (block lemma): for a joinable pair, a cut is consistent iff it is a cut
  and the two prefixes have the same number of shared occurrences.
* `joint_return_iff_blocks`: some realizing joint word has a joint return iff one part returns
  within one block (`ReturnWithinBlock`), or both parts return between the same two blocks
  (`CrossReturn`).
* `joint_return_of_one_shared`: with exactly one shared occurrence, part-wise returns always give
  a possible joint return.
* `Witness2.two_shared_no_joint_return`: with two shared occurrences, each part can return while
  no realizing word has a joint return.
-/

set_option autoImplicit false

namespace Research.B048.BlockReturns

open Research.B048.OrderedCuts
open CascadeResearch.Histories (exists_merge_iff proj proj_cons_neg proj_cons_pos proj_nil proj_of_all proj_proj)
open Research.A010.Joint (proj_append)

variable {L : Type}

/-- A discrete intermediate value property: a function starting at `0` that increases by at most
one per step takes every value below its value at `m`, at some point `≤ m`. -/
theorem exists_eq_of_step (f : ℕ → ℕ) (h0 : f 0 = 0) (hs : ∀ i, f (i + 1) ≤ f i + 1) :
    ∀ m n, n ≤ f m → ∃ k ≤ m, f k = n := by
  intro m
  induction m with
  | zero => intro n hn; exact ⟨0, le_rfl, by omega⟩
  | succ m ih =>
    intro n hn
    by_cases h : n ≤ f m
    · obtain ⟨k, hk, e⟩ := ih n h
      exact ⟨k, by omega, e⟩
    · exact ⟨m + 1, le_rfl, by have := hs m; omega⟩

section
variable (A B : L → Prop) [DecidablePred A] [DecidablePred B]

/-- The block index of position `i` in `x`: the number of shared occurrences (letters in `A ∩ B`)
among the first `i` letters of `x`. -/
def block (x : List L) (i : ℕ) : ℕ := (proj (fun a => A a ∧ B a) (x.take i)).length

theorem shared_take_prefix (x : List L) (i : ℕ) : proj (fun a => A a ∧ B a) (x.take i) <+: proj (fun a => A a ∧ B a) x :=
  (List.take_prefix i x).filter _

@[simp] theorem block_zero (x : List L) : block A B x 0 = 0 := by simp [block]

theorem block_length (x : List L) : block A B x x.length = (proj (fun a => A a ∧ B a) x).length := by
  simp [block]

theorem block_le (x : List L) (i : ℕ) : block A B x i ≤ (proj (fun a => A a ∧ B a) x).length :=
  (shared_take_prefix A B x i).length_le

theorem block_mono (x : List L) {i j : ℕ} (h : i ≤ j) : block A B x i ≤ block A B x j :=
  (proj_take_prefix (fun a => A a ∧ B a) x h).length_le

theorem block_succ_le (x : List L) (i : ℕ) : block A B x (i + 1) ≤ block A B x i + 1 := by
  unfold block
  rw [List.take_add_one, proj_append, List.length_append]
  have : (proj (fun a => A a ∧ B a) x[i]?.toList).length ≤ 1 :=
    (List.length_filter_le _ _).trans (by cases x[i]? <;> simp)
  omega

/-- Every block index up to the total number of shared occurrences is attained at some position. -/
theorem exists_block_eq (x : List L) {n : ℕ} (hn : n ≤ (proj (fun a => A a ∧ B a) x).length) :
    ∃ k ≤ x.length, block A B x k = n :=
  exists_eq_of_step (block A B x) (block_zero A B x) (block_succ_le A B x) x.length n
    (by rw [block_length]; exact hn)

/-- **Block lemma.**  For a joinable pair (equal shared projections), a cut is consistent iff its
two prefixes contain the same number of shared occurrences. -/
theorem consistentCut_iff_block {u v : List L} (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (c : ℕ × ℕ) :
    ConsistentCut A B u v c ↔ IsCut u v c ∧ block A B u c.1 = block A B v c.2 := by
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, by simp only [block, h]⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    have p1 := shared_take_prefix A B u c.1
    have p2 := shared_take_prefix A B v c.2
    rw [hj] at p1
    exact (List.prefix_of_prefix_length_le p1 p2 (le_of_eq h)).eq_of_length h

/-- Some joint word realizing `(u, v)` has two distinct prefixes with the same pair of local
states (the left side of `joint_return_iff`). -/
def PossibleJointReturn {X Y : Type} (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  ∃ w, Realizes A B w u v ∧ ∃ k₁ k₂, k₁ < k₂ ∧ k₂ ≤ w.length ∧
    jointState A B sA sB w k₁ = jointState A B sA sB w k₂

/-- The local state sequence `s` along `x` returns within one block: two positions `i₁ < i₂ ≤ |x|`
with equal state and no shared occurrence between them. -/
def ReturnWithinBlock {X : Type} (x : List L) (s : ℕ → X) : Prop :=
  ∃ i₁ i₂, i₁ < i₂ ∧ i₂ ≤ x.length ∧ s i₁ = s i₂ ∧ block A B x i₁ = block A B x i₂

/-- Both parts return between the same two blocks: `A` returns from `a₁` to `a₂`, `B` from `b₁` to
`b₂`, with `a₁, b₁` in one block and `a₂, b₂` in one block. -/
def CrossReturn {X Y : Type} (u v : List L) (sA : ℕ → X) (sB : ℕ → Y) : Prop :=
  ∃ a₁ a₂ b₁ b₂, a₁ < a₂ ∧ a₂ ≤ u.length ∧ b₁ < b₂ ∧ b₂ ≤ v.length ∧
    sA a₁ = sA a₂ ∧ sB b₁ = sB b₂ ∧ block A B u a₁ = block A B v b₁ ∧
    block A B u a₂ = block A B v b₂

/-- **Occurrence characterization of a possible joint return.**  For a joinable pair `(u, v)`
(`u` over `A`, `v` over `B`) with local state sequences `sA`, `sB` (indexed by prefix length),
some realizing joint word has a joint return iff `A` returns within one block, or `B` returns within
one block, or both return between the same two blocks. -/
theorem joint_return_iff_blocks {X Y : Type} {u v : List L} (hu : ∀ a ∈ u, A a)
    (hv : ∀ b ∈ v, B b) (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y) :
    PossibleJointReturn A B u v sA sB ↔
      ReturnWithinBlock A B u sA ∨ ReturnWithinBlock A B v sB ∨ CrossReturn A B u v sA sB := by
  unfold PossibleJointReturn
  rw [joint_return_iff A B hu hv hj sA sB]
  constructor
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, h12, hne, h₁, h₂, eA, eB⟩
    rw [consistentCut_iff_block A B hj] at h₁ h₂
    obtain ⟨⟨-, -⟩, e₁⟩ := h₁
    obtain ⟨⟨ha₂, hb₂⟩, e₂⟩ := h₂
    obtain ⟨la, lb⟩ := Prod.le_def.1 h12
    simp only at la lb ha₂ hb₂ e₁ e₂ eA eB
    rcases Nat.lt_or_eq_of_le la with ha | ha
    · rcases Nat.lt_or_eq_of_le lb with hb | hb
      · exact Or.inr (Or.inr ⟨a₁, a₂, b₁, b₂, ha, ha₂, hb, hb₂, eA, eB, e₁, e₂⟩)
      · subst hb
        exact Or.inl ⟨a₁, a₂, ha, ha₂, eA, e₁.trans e₂.symm⟩
    · subst ha
      have hb : b₁ < b₂ := by
        rcases Nat.lt_or_eq_of_le lb with hb | hb
        · exact hb
        · exact absurd (by rw [hb]) hne
      exact Or.inr (Or.inl ⟨b₁, b₂, hb, hb₂, eB, e₁.symm.trans e₂⟩)
  · rintro (⟨a₁, a₂, h, ha₂, eA, eb⟩ | ⟨b₁, b₂, h, hb₂, eB, eb⟩ |
      ⟨a₁, a₂, b₁, b₂, ha, ha₂, hb, hb₂, eA, eB, e₁, e₂⟩)
    · obtain ⟨b, hb, hbe⟩ := exists_block_eq A B v (n := block A B u a₁)
        (by rw [← hj]; exact block_le A B u a₁)
      refine ⟨(a₁, b), (a₂, b), Prod.le_def.2 ⟨h.le, le_rfl⟩,
        fun e => by simp only [Prod.mk.injEq] at e; omega, ?_, ?_, eA, rfl⟩
      · exact (consistentCut_iff_block A B hj _).2 ⟨⟨by show a₁ ≤ u.length; omega, hb⟩, hbe.symm⟩
      · exact (consistentCut_iff_block A B hj _).2 ⟨⟨ha₂, hb⟩, eb.symm.trans hbe.symm⟩
    · obtain ⟨a, ha, hae⟩ := exists_block_eq A B u (n := block A B v b₁)
        (by rw [hj]; exact block_le A B v b₁)
      refine ⟨(a, b₁), (a, b₂), Prod.le_def.2 ⟨le_rfl, h.le⟩,
        fun e => by simp only [Prod.mk.injEq] at e; omega, ?_, ?_, rfl, eB⟩
      · exact (consistentCut_iff_block A B hj _).2 ⟨⟨ha, by show b₁ ≤ v.length; omega⟩, hae⟩
      · exact (consistentCut_iff_block A B hj _).2 ⟨⟨ha, hb₂⟩, hae.trans eb⟩
    · refine ⟨(a₁, b₁), (a₂, b₂), Prod.le_def.2 ⟨ha.le, hb.le⟩,
        fun e => by simp only [Prod.mk.injEq] at e; omega, ?_, ?_, eA, eB⟩
      · exact (consistentCut_iff_block A B hj _).2
          ⟨⟨by show a₁ ≤ u.length; omega, by show b₁ ≤ v.length; omega⟩, e₁⟩
      · exact (consistentCut_iff_block A B hj _).2 ⟨⟨ha₂, hb₂⟩, e₂⟩

/-- **One shared occurrence suffices.**  If the joinable pair has exactly one shared occurrence and
each part returns somewhere along its own word, some realizing joint word has a joint return. -/
theorem joint_return_of_one_shared {X Y : Type} {u v : List L} (hu : ∀ a ∈ u, A a)
    (hv : ∀ b ∈ v, B b) (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y)
    (h1 : (proj (fun a => A a ∧ B a) u).length = 1)
    (hA : ∃ a₁ a₂, a₁ < a₂ ∧ a₂ ≤ u.length ∧ sA a₁ = sA a₂)
    (hB : ∃ b₁ b₂, b₁ < b₂ ∧ b₂ ≤ v.length ∧ sB b₁ = sB b₂) :
    PossibleJointReturn A B u v sA sB := by
  rw [joint_return_iff_blocks A B hu hv hj]
  obtain ⟨a₁, a₂, ha, ha₂, eA⟩ := hA
  obtain ⟨b₁, b₂, hb, hb₂, eB⟩ := hB
  have h1' : (proj (fun a => A a ∧ B a) v).length = 1 := hj ▸ h1
  have x1 := block_le A B u a₁
  have x2 := block_le A B u a₂
  have y1 := block_le A B v b₁
  have y2 := block_le A B v b₂
  have m1 := block_mono A B u ha.le
  have m2 := block_mono A B v hb.le
  by_cases ea : block A B u a₁ = block A B u a₂
  · exact Or.inl ⟨a₁, a₂, ha, ha₂, eA, ea⟩
  by_cases eb : block A B v b₁ = block A B v b₂
  · exact Or.inr (Or.inl ⟨b₁, b₂, hb, hb₂, eB, eb⟩)
  exact Or.inr (Or.inr ⟨a₁, a₂, b₁, b₂, ha, ha₂, hb, hb₂, eA, eB, by omega, by omega⟩)

end

/-! ## Witnesses -/

namespace Witness2

open Research.B048.OrderedCuts.Witness
open Research.A010.Joint.Witness1 (all)

/-- `A`'s states along `u = [true, true]`: `0, 1, 0` (its return `0 → 2` straddles both shared
occurrences). -/
def sA : ℕ → ℕ := fun i => if i = 1 then 1 else 0

/-- `B`'s states along `v = [true, true]`: `0, 0, 1` (its return `0 → 1` straddles only the
first). -/
def sB : ℕ → ℕ := fun i => if i = 2 then 1 else 0

/-- **Two shared occurrences can block.**  All letters shared (`all`), `u = v = [true, true]`: the
pair is joinable with two shared occurrences, each part returns along its word, and no realizing
joint word has a joint return. -/
theorem two_shared_no_joint_return :
    proj (fun a => all a ∧ all a) [true, true] = proj (fun a => all a ∧ all a) [true, true] ∧
    (proj (fun a => all a ∧ all a) [true, true]).length = 2 ∧
    (∃ a₁ a₂, a₁ < a₂ ∧ a₂ ≤ [true, true].length ∧ sA a₁ = sA a₂) ∧
    (∃ b₁ b₂, b₁ < b₂ ∧ b₂ ≤ [true, true].length ∧ sB b₁ = sB b₂) ∧
    ¬ PossibleJointReturn all all [true, true] [true, true] sA sB := by
  refine ⟨rfl, by decide, ⟨0, 2, by decide, le_rfl, rfl⟩, ⟨0, 1, by decide, by decide, rfl⟩, ?_⟩
  rw [joint_return_iff_blocks all all (fun _ _ => trivial) (fun _ _ => trivial) rfl]
  rintro (⟨a₁, a₂, h, h2, e, eb⟩ | ⟨a₁, a₂, h, h2, e, eb⟩ |
      ⟨a₁, a₂, b₁, b₂, ha, ha2, hb, hb2, eA, eB, e₁, e₂⟩)
  · simp only [List.length_cons, List.length_nil] at h2
    interval_cases a₂ <;> interval_cases a₁ <;> revert e eb <;> decide
  · simp only [List.length_cons, List.length_nil] at h2
    interval_cases a₂ <;> interval_cases a₁ <;> revert e eb <;> decide
  · simp only [List.length_cons, List.length_nil] at ha2 hb2
    interval_cases a₂ <;> interval_cases a₁ <;> interval_cases b₂ <;> interval_cases b₁ <;>
      revert eA eB e₁ e₂ <;> decide

/-- Positive hand-built example with one shared occurrence (alphabets `A3 = {0,1}`,
`B3 = {1,2}`, `u = [0,1,0]`, `v = [2,1,2]`): both returns straddle the shared occurrence; the
theorem gives a joint return, and the explicit word `[0,2,1,0,2]` has one at prefixes `0` and `3`. -/
def sA3 : ℕ → ℕ := fun i => if i = 1 then 1 else 0
def sB3 : ℕ → ℕ := fun i => if i = 1 then 1 else 0

theorem one_shared_example :
    PossibleJointReturn A3 B3 [0, 1, 0] [2, 1, 2] sA3 sB3 ∧
    (Realizes A3 B3 [0, 2, 1, 0, 2] [0, 1, 0] [2, 1, 2] ∧
      jointState A3 B3 sA3 sB3 [0, 2, 1, 0, 2] 0 = jointState A3 B3 sA3 sB3 [0, 2, 1, 0, 2] 3) := by
  refine ⟨?_, ⟨?_, by decide, by decide⟩, by decide⟩
  · refine joint_return_of_one_shared A3 B3 (by decide) (by decide) (by decide) sA3 sB3
      (by decide) ⟨0, 2, by decide, by decide, rfl⟩ ⟨0, 2, by decide, by decide, rfl⟩
  · intro a _; revert a; decide

end Witness2

end Research.B048.BlockReturns
