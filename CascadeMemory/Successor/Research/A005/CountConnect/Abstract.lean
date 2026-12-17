import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Relation
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# A005: when is a count set an interval? (abstract part)

Commission A005, formalizer-1.

* `ivt_up`, `ivt_down`: a discrete intermediate value theorem along paths whose steps change a
  natural-number function by at most one.
* `image_ordConnected_iff`: the exact (and essentially tautological) criterion: `f '' S` is
  gap-free iff `S` is connected under moves changing `f` by at most one.
* `count_image_ordConnected_of_flipConnected` (part A): for Boolean vectors, connectivity under
  single-coordinate flips (Hamming distance ≤ 1) is sufficient for the image of the
  number-of-`true`-coordinates map to be gap-free; `count_image_eq_Icc_of_flipConnected` gives the
  `[min, max]` form for finite sets.
* `flipConnected_of_mixClosed`: a set closed under coordinatewise mixing (a product set) is
  flip-connected.
* Part B witnesses: `converse_witness` ({01,10} ⊆ Bool², interval image {1}, not flip-connected);
  `fin_one_flipConnected` (no witness in dimension 1); `coupled_shape_not_interval` ({00,11}).
-/

namespace A005.CountConnect

open Relation

/-! ## Discrete intermediate value theorem -/

/-- A move inside `S` that changes `f` by at most one. -/
def StepLE1 {β : Type*} (f : β → ℕ) (S : Set β) (x y : β) : Prop :=
  x ∈ S ∧ y ∈ S ∧ f y ≤ f x + 1 ∧ f x ≤ f y + 1

theorem stepLE1_symm {β : Type*} (f : β → ℕ) (S : Set β) :
    ∀ x y, StepLE1 f S x y → StepLE1 f S y x :=
  fun _ _ ⟨hx, hy, h1, h2⟩ => ⟨hy, hx, h2, h1⟩

theorem rtg_symm {β : Type*} {r : β → β → Prop} (hr : ∀ x y, r x y → r y x) {a b : β}
    (h : ReflTransGen r a b) : ReflTransGen r b a := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head (hr _ _ hbc) ih

/-- Going up along a path of small steps, every intermediate value is attained in `S`. -/
theorem ivt_up {β : Type*} (f : β → ℕ) (S : Set β) {a b : β} (ha : a ∈ S)
    (h : ReflTransGen (StepLE1 f S) a b) :
    ∀ k, f a ≤ k → k ≤ f b → ∃ c ∈ S, f c = k := by
  induction h with
  | refl => intro k h1 h2; exact ⟨a, ha, le_antisymm h1 h2⟩
  | @tail b c _ hbc ih =>
    intro k h1 h2
    obtain ⟨_, hc, h3, _⟩ := hbc
    by_cases hk : k ≤ f b
    · exact ih k h1 hk
    · exact ⟨c, hc, by omega⟩

/-- Going down along a path of small steps, every intermediate value is attained in `S`: this is
`ivt_up` along the reversed path (small steps are symmetric). -/
theorem ivt_down {β : Type*} (f : β → ℕ) (S : Set β) {a b : β} (ha : a ∈ S)
    (h : ReflTransGen (StepLE1 f S) a b) :
    ∀ k, f b ≤ k → k ≤ f a → ∃ c ∈ S, f c = k := by
  have hb : b ∈ S := by
    rcases ReflTransGen.cases_tail h with rfl | ⟨_, _, hcb⟩
    · exact ha
    · exact hcb.2.1
  exact ivt_up f S hb (rtg_symm (stepLE1_symm f S) h)

/-- **Exact criterion (essentially a restatement).** The image `f '' S` is gap-free iff any two
points of `S` are joined inside `S` by moves that change `f` by at most one. -/
theorem image_ordConnected_iff {β : Type*} (f : β → ℕ) (S : Set β) :
    (f '' S).OrdConnected ↔ ∀ a ∈ S, ∀ b ∈ S, ReflTransGen (StepLE1 f S) a b := by
  constructor
  · intro h
    have key : ∀ d, ∀ a ∈ S, ∀ b ∈ S, f a + d = f b → ReflTransGen (StepLE1 f S) a b := by
      intro d
      induction d with
      | zero => intro a ha b hb e; exact ReflTransGen.single ⟨ha, hb, by omega, by omega⟩
      | succ d ih =>
        intro a ha b hb e
        have hmem : f a + d ∈ f '' S :=
          h.out (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb) ⟨by omega, by omega⟩
        obtain ⟨c, hc, hfc⟩ := hmem
        exact (ih a ha c hc hfc.symm).tail ⟨hc, hb, by omega, by omega⟩
    intro a ha b hb
    rcases le_total (f a) (f b) with hab | hab
    · exact key (f b - f a) a ha b hb (by omega)
    · exact rtg_symm (stepLE1_symm f S) (key (f a - f b) b hb a ha (by omega))
  · intro h
    refine ⟨fun x hx y hy z hz => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    obtain ⟨c, hc, e⟩ := ivt_up f S ha (h a ha b hb) z hz.1 hz.2
    exact ⟨c, hc, e⟩

/-! ## Boolean vectors and flips -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of `true` coordinates. -/
def wt (v : α → Bool) : ℕ := (Finset.univ.filter (fun i => v i = true)).card

/-- A move inside `S` between vectors that agree off one coordinate (Hamming distance ≤ 1). -/
def FlipAdj (S : Set (α → Bool)) (v w : α → Bool) : Prop :=
  v ∈ S ∧ w ∈ S ∧ ∃ i, ∀ j, j ≠ i → v j = w j

/-- `S` is connected under single-coordinate flips staying in `S`. -/
def FlipConnected (S : Set (α → Bool)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, ReflTransGen (FlipAdj S) v w

omit [DecidableEq α] in
/-- Agreeing off one coordinate is Hamming distance at most one (for a nonempty index type). -/
theorem flipAdj_iff_hammingDist [Nonempty α] (v w : α → Bool) :
    (∃ i, ∀ j, j ≠ i → v j = w j) ↔ hammingDist v w ≤ 1 := by
  classical
  unfold hammingDist
  constructor
  · rintro ⟨i, hi⟩
    calc (Finset.univ.filter fun j => v j ≠ w j).card ≤ ({i} : Finset α).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_singleton]
          by_contra hne; exact hj (hi j hne)
      _ = 1 := Finset.card_singleton i
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp h
    exact ⟨i, fun j hj => by
      by_contra hne
      have : j ∈ (Finset.univ.filter fun j => v j ≠ w j) := by simp [hne]
      exact hj (Finset.mem_singleton.mp (hi this))⟩

theorem wt_le_of_agree_off {v w : α → Bool} (i : α) (h : ∀ j, j ≠ i → v j = w j) :
    wt w ≤ wt v + 1 := by
  unfold wt
  calc (Finset.univ.filter fun j => w j = true).card
      ≤ (insert i (Finset.univ.filter fun j => v j = true)).card := by
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_cases hji : j = i
        · simp [hji]
        · simp [h j hji, hj]
    _ ≤ _ := Finset.card_insert_le _ _

theorem flipAdj_le_step (S : Set (α → Bool)) {v w : α → Bool} (h : FlipAdj S v w) :
    StepLE1 wt S v w := by
  obtain ⟨hv, hw, i, hi⟩ := h
  exact ⟨hv, hw, wt_le_of_agree_off i hi,
    wt_le_of_agree_off i (fun j hj => (hi j hj).symm)⟩

/-- **(A)** Flip-connected sets of Boolean vectors have gap-free count images. -/
theorem count_image_ordConnected_of_flipConnected (S : Set (α → Bool)) (hS : FlipConnected S) :
    (wt '' S).OrdConnected :=
  (image_ordConnected_iff wt S).mpr fun v hv w hw => by
    have h := hS v hv w hw
    clear hw
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail (flipAdj_le_step S hbc)

/-- **(A), finite form.** For a nonempty finite flip-connected set, the attained counts are exactly
`[min, max]`. -/
theorem count_image_eq_Icc_of_flipConnected (S : Finset (α → Bool)) (hne : S.Nonempty)
    (hS : FlipConnected (S : Set (α → Bool))) :
    S.image wt = Finset.Icc ((S.image wt).min' (hne.image wt)) ((S.image wt).max' (hne.image wt)) := by
  have hoc := count_image_ordConnected_of_flipConnected (S : Set (α → Bool)) hS
  rw [← Finset.coe_image] at hoc
  ext k
  constructor
  · intro hk
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hk, Finset.le_max' _ _ hk⟩
  · intro hk
    have h1 := Finset.min'_mem (S.image wt) (hne.image wt)
    have h2 := Finset.max'_mem (S.image wt) (hne.image wt)
    have := hoc.out (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) (Finset.mem_Icc.mp hk)
    exact Finset.mem_coe.mp this

/-! ## Product (mix-closed) sets are flip-connected -/

/-- Take `w` on `s` and `v` elsewhere. -/
def mix (v w : α → Bool) (s : Finset α) : α → Bool := fun j => if j ∈ s then w j else v j

/-- Closed under coordinatewise mixing; for nonempty sets this is being a product of
per-coordinate subsets of `Bool`. -/
def MixClosed (S : Set (α → Bool)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, ∀ s : Finset α, mix v w s ∈ S

theorem flipConnected_of_mixClosed (S : Set (α → Bool)) (hS : MixClosed S) : FlipConnected S := by
  intro v hv w hw
  have key : ∀ s : Finset α, ReflTransGen (FlipAdj S) v (mix v w s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : mix v w ∅ = v := by funext j; simp [mix]
      rw [this]
    | @insert a s _ ih =>
      refine ih.tail ⟨hS v hv w hw s, hS v hv w hw (insert a s), a, fun j hj => ?_⟩
      simp [mix, hj]
  have : mix v w Finset.univ = w := by funext j; simp [mix]
  simpa [this] using key Finset.univ

/-! ## (B) The converse fails; minimal witness -/

/-- `{01, 10}` in `Bool²`. -/
def antiDiag : Set (Fin 2 → Bool) := {![false, true], ![true, false]}

/-- **(B)** Its count image is `{1}`, an interval, -/
theorem antiDiag_image : wt '' antiDiag = {1} := by
  ext k
  simp only [antiDiag, Set.image_insert_eq, Set.image_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have h1 : wt ![false, true] = 1 := by decide
  have h2 : wt ![true, false] = 1 := by decide
  rw [h1, h2]; simp

/-- **(B)** but it is not flip-connected. -/
theorem antiDiag_not_flipConnected : ¬ FlipConnected antiDiag := by
  intro h
  have hpath := h ![false, true] (by simp [antiDiag]) ![true, false] (by simp [antiDiag])
  -- every flip move inside `antiDiag` is trivial
  have triv : ∀ x y, FlipAdj antiDiag x y → x = y := by
    rintro x y ⟨hx, hy, i, hi⟩
    simp only [antiDiag, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> try rfl
    all_goals
      exfalso
      fin_cases i
      · have := hi 1 (by decide); simp at this
      · have := hi 0 (by decide); simp at this
  have hall : ∀ x y, ReflTransGen (FlipAdj antiDiag) x y → x = y := by
    intro x y hxy
    induction hxy with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (triv _ _ hbc)
  have : ![false, true] = ![true, false] := hall _ _ hpath
  have := congrFun this 0
  simp at this

/-- **(B)** The converse fails: a gap-free count image from a set that is not flip-connected. -/
theorem converse_witness :
    ∃ S : Set (Fin 2 → Bool), (wt '' S).OrdConnected ∧ ¬ FlipConnected S :=
  ⟨antiDiag, by rw [antiDiag_image]; exact Set.ordConnected_singleton, antiDiag_not_flipConnected⟩

/-- Minimality in the dimension: in dimension ≤ 1 every set is flip-connected. -/
theorem fin_one_flipConnected (S : Set (Fin 1 → Bool)) : FlipConnected S :=
  fun _ hv _ hw => ReflTransGen.single ⟨hv, hw, 0, fun j hj => absurd (Subsingleton.elim j 0) hj⟩

/-- The coupled shape `{00, 11}`: count image `{0, 2}`, not gap-free. -/
theorem coupled_shape_not_interval :
    ¬ (wt '' ({![false, false], ![true, true]} : Set (Fin 2 → Bool))).OrdConnected := by
  intro h
  have h0 : (0 : ℕ) ∈ wt '' ({![false, false], ![true, true]} : Set (Fin 2 → Bool)) :=
    ⟨![false, false], by simp, by decide⟩
  have h2 : (2 : ℕ) ∈ wt '' ({![false, false], ![true, true]} : Set (Fin 2 → Bool)) :=
    ⟨![true, true], by simp, by decide⟩
  obtain ⟨v, hv, e⟩ := h.out h0 h2 (show (1 : ℕ) ∈ Set.Icc 0 2 from ⟨by norm_num, by norm_num⟩)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl <;> revert e <;> decide

end A005.CountConnect
