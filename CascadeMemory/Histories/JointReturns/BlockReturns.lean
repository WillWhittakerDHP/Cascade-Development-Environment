import CascadeMemory.Histories.JointReturns.UnavoidableCuts

/-!
# Blocks of shared occurrences and possible joint returns

* `block A B x i`: the number of shared occurrences among the first `i` letters of `x`.
* `consistentCut_iff_block`: for a joinable pair, a cut is consistent iff it is a cut and the two prefixes have the
  same number of shared occurrences.
* `joint_return_iff_blocks`: for a joinable pair, some realizing joint word has a joint return iff one part returns
  within one block (`ReturnWithinBlock`), or both parts return between the same two blocks (`CrossReturn`).
* `exists_cuts_of_one_shared`: with exactly one shared occurrence, for a pair `a₁ < a₂` of positions in one word and a
  pair `b₁ < b₂` in the other there are consistent cuts `c₁ < c₂` such that each part either stands still between them
  or moves between its two given positions, and at least one moves.
* `joint_return_of_one_shared`: with exactly one shared occurrence, if each part returns along its own word, some
  realizing joint word has a joint return.
* `Examples.SharedOccurrences.two_shared_no_joint_return`: with two shared occurrences, each part can return while no
  realizing word has a joint return.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.BlockReturns

open OrderedCuts
open UnavoidableCuts (PossibleReturn)
open JointReturns (exists_merge_iff proj proj_append proj_cons_neg proj_cons_pos proj_nil proj_of_all proj_proj)

variable {L : Type}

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

theorem shared_take_prefix (x : List L) (i : ℕ) :
    proj (fun a => A a ∧ B a) (x.take i) <+: proj (fun a => A a ∧ B a) x :=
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

theorem exists_block_eq (x : List L) {n : ℕ} (hn : n ≤ (proj (fun a => A a ∧ B a) x).length) :
    ∃ k ≤ x.length, block A B x k = n :=
  exists_eq_of_step (block A B x) (block_zero A B x) (block_succ_le A B x) x.length n
    (by rw [block_length]; exact hn)

theorem consistentCut_iff_block {u v : List L} (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v)
    (c : ℕ × ℕ) :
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

theorem joint_return_iff_blocks {X Y : Type} {u v : List L} (hu : ∀ a ∈ u, A a)
    (hv : ∀ b ∈ v, B b) (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y) :
    PossibleReturn A B u v sA sB ↔
      ReturnWithinBlock A B u sA ∨ ReturnWithinBlock A B v sB ∨ CrossReturn A B u v sA sB := by
  refine (joint_return_iff A B hu hv hj sA sB).trans ?_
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

theorem exists_cuts_of_one_shared {u v : List L} (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v)
    (h1 : (proj (fun a => A a ∧ B a) u).length = 1) {D E : ℕ → Prop} (hD : D 0) (hE : E 0) {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ < a₂) (ha₂ : a₂ ≤ u.length) (hb : b₁ < b₂) (hb₂ : b₂ ≤ v.length) (d₁ : D a₁) (d₂ : D a₂) (e₁ : E b₁)
    (e₂ : E b₂) : ∃ c₁ c₂ : ℕ × ℕ, c₁ < c₂ ∧ ConsistentCut A B u v c₁ ∧ ConsistentCut A B u v c₂ ∧ D c₁.1 ∧ E c₁.2 ∧
      (c₁.1 = c₂.1 ∨ c₁.1 = a₁ ∧ c₂.1 = a₂) ∧ (c₁.2 = c₂.2 ∨ c₁.2 = b₁ ∧ c₂.2 = b₂) := by
  have h1' : (proj (fun a => A a ∧ B a) v).length = 1 := hj ▸ h1
  have x2 := block_le A B u a₂
  have y2 := block_le A B v b₂
  have m1 := block_mono A B u ha.le
  have m2 := block_mono A B v hb.le
  have cc := fun a b (h : a ≤ u.length ∧ b ≤ v.length ∧ block A B u a = block A B v b) =>
    (consistentCut_iff_block A B hj (a, b)).2 ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have lt := fun {a a' b b' : ℕ} (h : a < a' ∧ b ≤ b' ∨ a ≤ a' ∧ b < b') =>
    (Prod.lt_iff (x := (a, b)) (y := (a', b'))).2 h
  have z := block_zero A B u
  have z' := block_zero A B v
  by_cases hA0 : block A B u a₂ = 0
  · exact ⟨(a₁, 0), (a₂, 0), lt (by omega), cc _ _ (by omega), cc _ _ (by omega), d₁, hE, by simp, by simp⟩
  by_cases hB0 : block A B v b₂ = 0
  · exact ⟨(0, b₁), (0, b₂), lt (by omega), cc _ _ (by omega), cc _ _ (by omega), hD, e₁, by simp, by simp⟩
  by_cases hA1 : block A B u a₁ = 1
  · exact ⟨(a₁, b₂), (a₂, b₂), lt (by omega), cc _ _ (by omega), cc _ _ (by omega), d₁, e₂, by simp, by simp⟩
  by_cases hB1 : block A B v b₁ = 1
  · exact ⟨(a₂, b₁), (a₂, b₂), lt (by omega), cc _ _ (by omega), cc _ _ (by omega), d₂, e₁, by simp, by simp⟩
  exact ⟨(a₁, b₁), (a₂, b₂), lt (by omega), cc _ _ (by omega), cc _ _ (by omega), d₁, e₁, by simp, by simp⟩

theorem joint_return_of_one_shared {X Y : Type} {u v : List L} (hu : ∀ a ∈ u, A a)
    (hv : ∀ b ∈ v, B b) (hj : proj (fun a => A a ∧ B a) u = proj (fun a => A a ∧ B a) v) (sA : ℕ → X) (sB : ℕ → Y)
    (h1 : (proj (fun a => A a ∧ B a) u).length = 1)
    (hA : ∃ a₁ a₂, a₁ < a₂ ∧ a₂ ≤ u.length ∧ sA a₁ = sA a₂)
    (hB : ∃ b₁ b₂, b₁ < b₂ ∧ b₂ ≤ v.length ∧ sB b₁ = sB b₂) :
    PossibleReturn A B u v sA sB := by
  obtain ⟨a₁, a₂, ha, ha₂, eA⟩ := hA
  obtain ⟨b₁, b₂, hb, hb₂, eB⟩ := hB
  obtain ⟨c₁, c₂, h, h₁, h₂, -, -, x, y⟩ := exists_cuts_of_one_shared A B (D := fun _ => True) (E := fun _ => True) hj
    h1 trivial trivial ha ha₂ hb hb₂ trivial trivial trivial trivial
  exact (joint_return_iff A B hu hv hj sA sB).2 ⟨c₁, c₂, h.le, h.ne, h₁, h₂,
    x.elim (congrArg sA) fun x => by rw [x.1, x.2, eA], y.elim (congrArg sB) fun y => by rw [y.1, y.2, eB]⟩

end

/-! ## Examples -/

namespace Examples.SharedOccurrences

open Examples.SharedLetters
open Dynamics.Composition.Examples.ComponentsReturnWholeNever (all)

/-- `A`'s states along `u = [true, true]`: `0, 1, 0` (its return `0 → 2` straddles both shared
occurrences). -/
def sA : ℕ → ℕ := fun i => if i = 1 then 1 else 0

/-- `B`'s states along `v = [true, true]`: `0, 0, 1` (its return `0 → 1` straddles only the
first). -/
def sB : ℕ → ℕ := fun i => if i = 2 then 1 else 0

theorem two_shared_no_joint_return :
    proj (fun a => all a ∧ all a) [true, true] = proj (fun a => all a ∧ all a) [true, true] ∧
    (proj (fun a => all a ∧ all a) [true, true]).length = 2 ∧
    (∃ a₁ a₂, a₁ < a₂ ∧ a₂ ≤ [true, true].length ∧ sA a₁ = sA a₂) ∧
    (∃ b₁ b₂, b₁ < b₂ ∧ b₂ ≤ [true, true].length ∧ sB b₁ = sB b₂) ∧
    ¬ PossibleReturn all all [true, true] [true, true] sA sB := by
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

end Examples.SharedOccurrences

end Cascade.Histories.JointReturns.BlockReturns
