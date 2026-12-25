import CascadeMemory.Form.Splits.RelativeSplitNonVacuity
import CascadeMemory.Form.Splits.RivalRoots
import CascadeMemory.Form.Splits.Closure.OneGate
import CascadeMemory.Inquiry.Wanted

/-!
# Which new cases decide between rival roots

With an admitted verdict-changing flip at every coordinate, three configurations always decide between a proper AND
root and a proper OR root (`three_cases_decide`), for any two partitions, value types and number of coordinates. Two
cases can be too few even when the second is chosen after the first answer
(`Examples.AdaptiveReads.two_reads_insufficient`).

A set of cases decides iff every AND completion differs from every OR completion somewhere on it (`decides_iff`), so
enlarging the admitted family inside a set where one AND and one OR completion agree keeps every decision
(`Decides.mono`); the families with both roots are the subfamilies of such sets (`relSplits_and_compl_iff`). When
neither of two cases decides alone, the pair decides iff one root forces both answers and the other root cannot give
those two together (`decides_pair_iff`).  Both kinds of rival without a single deciding case occur: one on six bits
has a deciding pair (`Examples.SixBits.no_single_decides`, `Examples.SixBits.pair_decides`), and one on three-valued
cells has none (`Examples.Sharpness.no_pair_decides`).  Such rivals pass to finer cells: roots pull back along maps of
the cells, and a set that decides the finer family has an image that decides the coarser one (`rows_pull_back`).  So
replacing one of the six bits by a disjunction of bits gives a rival without a single deciding case on every larger
number of bits (`Examples.SixBits.more_bits`), and coding each of the three values by two bits gives one on eight bits
that no pair decides (`Examples.Sharpness.eight_bits`).  The wanted statement `single_case_le_five_bits` is that on at
most five bits every rival on two cuts with two nonempty blocks each has a single deciding case.

On three bits with the second implying the first, `x₁ ∧ (x₂ ∨ x₃)` has an AND root along `1 | 23` and an OR root along
`2 | 13` (`Examples.Threshold.rival`), with an admitted flip at every coordinate
(`RelativeSplit.NonVacuity.classification_nonvacuous`).  At both holes every AND completion fails and every OR
completion passes (`Examples.Threshold.holes_forced`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.RivalRoots

open Cascade.DutyAssignment.Contribution (Equipped)
open ProductHull (relSplits_iff_hull)

section Partitions

variable {ι κ κ' : Type} {X : ι → Type} {P : ι → κ} {Q : ι → κ'} {Γ Γ' C C' : Set (∀ i, X i)}

/-- The criterion `C` on the admitted `Γ` is a conjunction along `P` and a disjunction along `Q`, with an admitted
verdict-changing flip at every coordinate.  By `ProductHull.relSplits_iff_hull` the two splittings are the two hull
tests.  The cuts may coincide or have a single block, along
which every family splits. -/
def Rival (P : ι → κ) (Q : ι → κ') (Γ C : Set (∀ i, X i)) : Prop :=
  RelSplits P Γ C ∧ RelSplits Q Γ Cᶜ ∧ ∀ i, Equipped Γ C i

def single_case_le_five_bits : Cascade.Wanted := ⟨∀ n ≤ 5, ∀ (P Q : Fin n → Bool) (Γ C : Set (Fin n → Bool)),
    P.Surjective → Q.Surjective → Rival P Q Γ C →
    ∃ x, ∀ C', C' ∩ Γ = C ∩ Γ → ¬ (RelSplits P (Γ ∪ {x}) C' ∧ RelSplits Q (Γ ∪ {x}) C'ᶜ)⟩

theorem equipped_mono (h : Γ ⊆ Γ') (e : C' ∩ Γ = C ∩ Γ) {i : ι} : Equipped Γ C i → Equipped Γ' C' i := by
  rintro ⟨y, hy, hyC, n, hn, hyn, hnC⟩
  exact ⟨y, h hy, (e.symm ▸ ⟨hyC, hy⟩ : y ∈ C' ∩ Γ).1, n, h hn, hyn, fun h' => hnC (e ▸ ⟨h', hn⟩ : n ∈ C ∩ Γ).1⟩

theorem relSplits_and_compl_iff : RelSplits P Γ C ∧ RelSplits Q Γ Cᶜ ↔
    ∃ F G, Splits P F ∧ Splits Q Gᶜ ∧ Γ ⊆ {x | x ∈ F ↔ x ∈ G} ∧ C ∩ Γ = F ∩ Γ := by
  constructor
  · rintro ⟨⟨p, hp, hF⟩, q, hq, hG⟩
    refine ⟨{x | ∀ k, p k x}, {x | ∀ k, q k x}ᶜ, (splits_iff_conj _ _).2 ⟨p, hp, fun _ => Iff.rfl⟩,
      (splits_iff_conj _ _).2 ⟨q, hq, fun _ => by simp⟩, fun x hx => ?_, Set.ext fun x => and_congr_left (hF x)⟩
    exact (hF x hx).symm.trans (by simpa using (hG x hx).not)
  · rintro ⟨F, G, hF, hG, hΓ, e⟩
    have e' (x) (hx : x ∈ Γ) : x ∈ C ↔ x ∈ F := by simpa [hx] using Set.ext_iff.1 e x
    refine ⟨(relSplits_iff_hull ..).2 fun x hx h =>
        (e' x hx).2 (ProductHull.hull_min P hF (e ▸ Set.inter_subset_left) h),
      (relSplits_iff_hull ..).2 fun x hx h hC => ProductHull.hull_min Q hG ?_ h ((hΓ hx).1 ((e' x hx).1 hC))⟩
    exact fun y hy hG => hy.1 ((e' y hy.2).2 ((hΓ hy.2).2 hG))

theorem three_cases_decide (hP : ∃ i j, P i ≠ P j) (hQ : ∃ i j, Q i ≠ Q j) (hf : ∀ i, Equipped Γ C i) :
    ∃ u v w, ∀ C', C' ∩ Γ = C ∩ Γ →
      ¬ (RelSplits P (Γ ∪ {u, v, w}) C' ∧ RelSplits Q (Γ ∪ {u, v, w}) C'ᶜ) := by
  classical
  obtain ⟨i, j, hi, hj⟩ : ∃ i j, P i ≠ P j ∧ Q i ≠ Q j := by
    by_contra! h
    rcases Closure.eq_top_or_eq_top (r := Setoid.ker P) (s := Setoid.ker Q)
      fun i j => or_iff_not_imp_left.2 (h i j) with e | e
    · obtain ⟨i, j, hij⟩ := hP
      exact hij (e ▸ trivial : Setoid.ker P i j)
    · obtain ⟨i, j, hij⟩ := hQ
      exact hij (e ▸ trivial : Setoid.ker Q i j)
  obtain ⟨y, hy, hyC, n, hn, hyn, hnC⟩ := hf i
  obtain ⟨y', hy', hy'C, n', hn', hyn', hn'C⟩ := hf j
  let m (a b : ∀ l, X l) : ∀ l, X l := fun l => if Q l = Q i then a l else b l
  have m1 (a b : ∀ l, X l) : Agree Q (Q i) (m a b) a := fun l hl => if_pos hl
  have m2 (a b : ∀ l, X l) {k} (hk : k ≠ Q i) : Agree Q k (m a b) b := fun l hl => if_neg (hl ▸ hk)
  refine ⟨m n y', m y n', m n n', fun C' e ⟨hA, hO⟩ => ?_⟩
  rw [relSplits_iff_hull] at hA hO
  have hC (x) (hx : x ∈ Γ) : x ∈ C' ↔ x ∈ C := by simpa [hx] using Set.ext_iff.1 e x
  have fail {x} (hx : x ∈ Γ) (h : x ∉ C) : x ∈ C'ᶜ ∩ (Γ ∪ {m n y', m y n', m n n'}) :=
    ⟨mt (hC x hx).1 h, .inl hx⟩
  -- the disjunction answers fail at `m n n'` and pass at the other two
  have h0 : m n n' ∉ C' := hO _ (.inr (by simp)) fun k => by
    by_cases hk : k = Q i
    exacts [⟨n, fail hn hnC, hk ▸ m1 n n'⟩, ⟨n', fail hn' hn'C, m2 n n' hk⟩]
  have h1 : m n y' ∈ C' := by_contra fun h => hO y' (.inl hy') (fun k => by
    by_cases hk : k = Q i
    · exact ⟨n', fail hn' hn'C, fun l hl => hyn' l fun e => hj (by rw [← hk, ← hl, e])⟩
    · exact ⟨_, ⟨h, .inr (by simp)⟩, fun l hl => (m2 n y' hk l hl).symm⟩) ((hC y' hy').2 hy'C)
  have h2 : m y n' ∈ C' := by_contra fun h => hO y (.inl hy) (fun k => by
    by_cases hk : k = Q i
    · exact ⟨_, ⟨h, .inr (by simp)⟩, fun l hl => (m1 y n' l (hl.trans hk)).symm⟩
    · exact ⟨n, fail hn hnC, fun l hl => hyn l fun e => hk (by rw [← hl, e])⟩) ((hC y hy).2 hyC)
  -- the conjunction then passes `m n n'`
  refine h0 (hA _ (.inr (by simp)) fun k => ?_)
  by_cases hk : k = P i
  · refine ⟨_, ⟨h1, .inr (by simp)⟩, fun l hl => ?_⟩
    simp only [m]
    rw [hyn' l fun e => hi (by rw [← hk, ← hl, e])]
  · refine ⟨_, ⟨h2, .inr (by simp)⟩, fun l hl => ?_⟩
    simp only [m]
    rw [hyn l fun e => hk (by rw [← hl, e])]

end Partitions

section Views

variable {Ω U V U' V' : Type*} {π₁ : Ω → U} {π₂ : Ω → V} {ρ₁ : Ω → U'} {ρ₂ : Ω → V'} {Γ Γ' : Set Ω}
  {T T' : Ω → Bool} {S : Set Ω}

theorem decides_iff : Decides π₁ π₂ ρ₁ ρ₂ Γ T S ↔ ∀ f g p q, AndFits π₁ π₂ Γ T f g → OrFits ρ₁ ρ₂ Γ T p q →
    ∃ s ∈ S, (f (π₁ s) && g (π₂ s)) ≠ (p (ρ₁ s) || q (ρ₂ s)) := by
  constructor
  · intro h f g p q hf hp
    by_contra! e
    have hT : ∀ y ∈ Γ, (f (π₁ y) && g (π₂ y)) = T y := fun y hy => (hf y hy).symm
    exact h _ hT ⟨⟨f, g, fun _ _ => rfl⟩, p, q, (orFits_union hT).2 ⟨hp, e⟩⟩
  · rintro h T' hT ⟨⟨f, g, hf⟩, p, q, hp⟩
    obtain ⟨hf, hf'⟩ := (andFits_union hT).1 hf
    obtain ⟨hp, hp'⟩ := (orFits_union hT).1 hp
    obtain ⟨s, hs, e⟩ := h f g p q hf hp
    exact e ((hf' s hs).symm.trans (hp' s hs))

theorem Decides.mono (h : Decides π₁ π₂ ρ₁ ρ₂ Γ T S) (hΓ : Γ ⊆ Γ') (hT : ∀ y ∈ Γ, T' y = T y) :
    Decides π₁ π₂ ρ₁ ρ₂ Γ' T' S :=
  decides_iff.2 fun f g p q hf hp => decides_iff.1 h f g p q
    (fun y hy => (hT y hy).symm.trans (hf y (hΓ hy))) fun y hy => (hT y hy).symm.trans (hp y (hΓ hy))

private theorem and4 : ∀ a b c d : Bool, ((a && b) && (c && d)) = ((a && c) && (b && d)) := by decide

private theorem or4 : ∀ a b c d : Bool, ((a || b) || (c || d)) = ((a || c) || (b || d)) := by decide

set_option synthInstance.maxSize 2000 in
private theorem pair_key : ∀ A O : Bool → Bool → Bool, (∀ a b c d, A a b → A c d → A (a && c) (b && d)) →
    (∀ a b c d, O a b → O c d → O (a || c) (b || d)) → (∃ a b c, A a b ∧ O a c) → (∃ a b c, A b a ∧ O c a) →
    (∀ a b, A a b → ¬ O a b) →
    ∃ a b, ((∀ c d, A c d → c = a ∧ d = b) ∧ ¬ O a b) ∨ ((∀ c d, O c d → c = a ∧ d = b) ∧ ¬ A a b) := by
  decide +kernel

theorem decides_pair_iff {x y : Ω} (hx : ¬ Decides π₁ π₂ ρ₁ ρ₂ Γ T {x}) (hy : ¬ Decides π₁ π₂ ρ₁ ρ₂ Γ T {y}) :
    Decides π₁ π₂ ρ₁ ρ₂ Γ T {x, y} ↔ ∃ a b,
      ((∀ f g, AndFits π₁ π₂ Γ T f g → (f (π₁ x) && g (π₂ x)) = a ∧ (f (π₁ y) && g (π₂ y)) = b) ∧
        ∀ p q, OrFits ρ₁ ρ₂ Γ T p q → ¬ ((p (ρ₁ x) || q (ρ₂ x)) = a ∧ (p (ρ₁ y) || q (ρ₂ y)) = b)) ∨
      ((∀ p q, OrFits ρ₁ ρ₂ Γ T p q → (p (ρ₁ x) || q (ρ₂ x)) = a ∧ (p (ρ₁ y) || q (ρ₂ y)) = b) ∧
        ∀ f g, AndFits π₁ π₂ Γ T f g → ¬ ((f (π₁ x) && g (π₂ x)) = a ∧ (f (π₁ y) && g (π₂ y)) = b)) := by
  classical
  rw [decides_iff] at *
  push Not at hx hy
  simp only [Set.mem_singleton_iff, forall_eq] at hx hy
  obtain ⟨f, g, p, q, hf, hp, ex⟩ := hx
  obtain ⟨f', g', p', q', hf', hp', ey⟩ := hy
  constructor
  · intro h
    -- the answers of the AND completions are closed under `&&`, those of the OR completions under `||`
    let A a b := ∃ f g, AndFits π₁ π₂ Γ T f g ∧ (f (π₁ x) && g (π₂ x)) = a ∧ (f (π₁ y) && g (π₂ y)) = b
    let O a b := ∃ p q, OrFits ρ₁ ρ₂ Γ T p q ∧ (p (ρ₁ x) || q (ρ₂ x)) = a ∧ (p (ρ₁ y) || q (ρ₂ y)) = b
    have hA : ∀ a b c d, A a b → A c d → A (a && c) (b && d) := by
      rintro _ _ _ _ ⟨f, g, hf, rfl, rfl⟩ ⟨f', g', hf', rfl, rfl⟩
      exact ⟨fun u => f u && f' u, fun v => g v && g' v,
        fun z hz => by beta_reduce; rw [and4, ← hf z hz, ← hf' z hz, Bool.and_self],
        and4 .., and4 ..⟩
    have hO : ∀ a b c d, O a b → O c d → O (a || c) (b || d) := by
      rintro _ _ _ _ ⟨f, g, hf, rfl, rfl⟩ ⟨f', g', hf', rfl, rfl⟩
      exact ⟨fun u => f u || f' u, fun v => g v || g' v,
        fun z hz => by beta_reduce; rw [or4, ← hf z hz, ← hf' z hz, Bool.or_self],
        or4 .., or4 ..⟩
    have hAO : ∀ a b, A a b → ¬ O a b := by
      rintro _ _ ⟨f, g, hf, rfl, rfl⟩ ⟨p, q, hp, e, e'⟩
      obtain ⟨s, rfl | rfl, hs⟩ := h f g p q hf hp
      exacts [hs e.symm, hs e'.symm]
    obtain ⟨a, b, h'⟩ := pair_key (fun a b => decide (A a b)) (fun a b => decide (O a b))
      (by simpa only [decide_eq_true_eq] using hA) (by simpa only [decide_eq_true_eq] using hO)
      ⟨_, _, _, decide_eq_true ⟨f, g, hf, rfl, rfl⟩, decide_eq_true ⟨p, q, hp, ex.symm, rfl⟩⟩
      ⟨_, _, _, decide_eq_true ⟨f', g', hf', rfl, rfl⟩, decide_eq_true ⟨p', q', hp', rfl, ey.symm⟩⟩
      (by simpa only [decide_eq_true_eq] using hAO)
    simp only [decide_eq_true_eq] at h'
    exact ⟨a, b, h'.imp
      (fun h => ⟨fun f g hf => h.1 _ _ ⟨f, g, hf, rfl, rfl⟩, fun p q hp e => h.2 ⟨p, q, hp, e⟩⟩)
      fun h => ⟨fun p q hp => h.1 _ _ ⟨p, q, hp, rfl, rfl⟩, fun f g hf e => h.2 ⟨f, g, hf, e⟩⟩⟩
  · rintro ⟨a, b, ⟨h, h'⟩ | ⟨h, h'⟩⟩ f g p q hf hp <;> by_contra! e <;>
      have e1 := e x (by simp) <;> have e2 := e y (by simp)
    · exact h' p q hp ⟨e1 ▸ (h f g hf).1, e2 ▸ (h f g hf).2⟩
    · exact h' f g hf ⟨e1 ▸ (h p q hp).1, e2 ▸ (h p q hp).2⟩

end Views

/-! ### Rivals given by lists of cells `(a, b, c, d)`, with AND along `ab | cd` and OR along `ac | bd` -/

section Lists

open Square

variable {A B C D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] {Y N : List (A × B × C × D)}

/-- The hull tests on admitted successes `Y` and failures `N`: both roots fit, no configuration is forced to pass by AND
and to fail by OR, and none is forced to fail by AND and to pass by OR. -/
def Unforced (Y N : List (A × B × C × D)) : Prop :=
  (∀ n ∈ N, (∃ y ∈ Y, row1 y = row1 n) → ¬ ∃ y ∈ Y, row2 y = row2 n) ∧
  (∀ y ∈ Y, (∃ n ∈ N, col1 n = col1 y) → ¬ ∃ n ∈ N, col2 n = col2 y) ∧
  (∀ y ∈ Y, ∀ y' ∈ Y, (∃ n ∈ N, n.1 = y.1 ∧ n.2.2.1 = y'.2.2.1) →
    ¬ ∃ n ∈ N, n.2.1 = y.2.1 ∧ n.2.2.2 = y'.2.2.2) ∧
  (∀ n ∈ N, (∃ y ∈ Y, row2 y = row2 n) → (¬ ∃ y ∈ Y, n.1 = y.1 ∧ ∃ z ∈ N, col2 z = col2 y) ∧
    ¬ ∃ y ∈ Y, n.2.1 = y.2.1 ∧ ∃ z ∈ N, col1 z = col1 y) ∧
  ∀ n ∈ N, (∃ y ∈ Y, row1 y = row1 n) → (¬ ∃ y ∈ Y, n.2.2.1 = y.2.2.1 ∧ ∃ z ∈ N, col2 z = col2 y) ∧
    ¬ ∃ y ∈ Y, n.2.2.2 = y.2.2.2 ∧ ∃ z ∈ N, col1 z = col1 y

instance : Decidable (Unforced Y N) := by unfold Unforced; infer_instance

theorem Unforced.not_decides (h : Unforced Y N) :
    AndRoot row1 row2 {x | x ∈ Y ++ N} (· ∈ Y) ∧ OrRoot col1 col2 {x | x ∈ Y ++ N} (· ∈ Y) ∧
      ∀ x, ¬ Decides row1 row2 col1 col2 {x | x ∈ Y ++ N} (· ∈ Y) {x} := by
  obtain ⟨hA, hO, hI, hF, hG⟩ := h
  have hY : Yes {x | x ∈ Y ++ N} (· ∈ Y) = {x | x ∈ Y} := by ext; simp [Yes]; tauto
  have hN : No {x | x ∈ Y ++ N} (· ∈ Y) = {x | x ∈ N} := by
    ext x
    have := fun h h' => hA x h ⟨x, h', rfl⟩ ⟨x, h', rfl⟩
    simp [No]; tauto
  have h1 : AndRoot row1 row2 {x | x ∈ Y ++ N} (· ∈ Y) := andRoot_iff_hull.2 fun x hx h => by
    rw [hY] at h
    exact decide_eq_true ((List.mem_append.1 hx).resolve_right fun hx => hA x hx h.1 h.2)
  have h2 : OrRoot col1 col2 {x | x ∈ Y ++ N} (· ∈ Y) := orRoot_iff_hull.2 fun x hx h => by
    rw [hN] at h
    exact decide_eq_false fun hx => hO x hx h.1 h.2
  refine ⟨h1, h2, fun x hD => ?_⟩
  by_cases hx : x ∈ Y ++ N
  · obtain ⟨f, g, hf⟩ := h1
    obtain ⟨p, q, hp⟩ := h2
    obtain ⟨_, rfl, h⟩ := decides_iff.1 hD f g p q hf hp
    exact h ((hf _ hx).symm.trans (hp _ hx))
  · rw [decides_single_iff (fun x y h h' => by simp only [row1, row2, Prod.ext_iff] at *; tauto)
      (fun x y h h' => by simp only [col1, col2, Prod.ext_iff] at *; tauto) h1 h2 hx] at hD
    simp only [hull, K1, K2, L1, L2, hY, hN, Set.mem_setOf_eq] at hD
    simp only [row1, row2, col1, col2, Prod.mk.injEq] at hD hI hF hG
    rcases hD with ⟨⟨⟨y, hy, e⟩, y', hy', e'⟩, ⟨n, hn, i⟩, n', hn', i'⟩ |
      ⟨⟨n, hn, e, h⟩ | ⟨n, hn, e, h⟩, ⟨y, hy, e', h'⟩ | ⟨y, hy, e', h'⟩⟩
    · exact hI y hy y' hy' ⟨n, hn, i.1.trans e.1.symm, i.2.trans e'.1.symm⟩
        ⟨n', hn', i'.1.trans e.2.symm, i'.2.trans e'.2.symm⟩
    · exact (hF n hn h).1 ⟨y, hy, e.1.trans e'.1.symm, h'⟩
    · exact (hF n hn h).2 ⟨y, hy, e.2.trans e'.1.symm, h'⟩
    · exact (hG n hn h).1 ⟨y, hy, e.1.trans e'.2.symm, h'⟩
    · exact (hG n hn h).2 ⟨y, hy, e.2.trans e'.2.symm, h'⟩

end Lists

open Square in
theorem rows_pull_back {A B C D A' B' C' D' : Type} (α : A' → A) (β : B' → B) (γ : C' → C) (δ : D' → D)
    {Γ : Set (A × B × C × D)} {T : A × B × C × D → Bool} :
    let φ := Prod.map α (Prod.map β (Prod.map γ δ))
    (AndRoot row1 row2 Γ T → AndRoot row1 row2 (φ ⁻¹' Γ) (T ∘ φ)) ∧
      (OrRoot col1 col2 Γ T → OrRoot col1 col2 (φ ⁻¹' Γ) (T ∘ φ)) ∧
      ∀ S, Decides row1 row2 col1 col2 (φ ⁻¹' Γ) (T ∘ φ) S → Decides row1 row2 col1 col2 Γ T (φ '' S) := by
  intro φ
  have hA {f g} (h : AndFits row1 row2 Γ T f g) :
      AndFits row1 row2 (φ ⁻¹' Γ) (T ∘ φ) (f ∘ Prod.map α β) (g ∘ Prod.map γ δ) := fun y hy => h (φ y) hy
  have hO {p q} (h : OrFits col1 col2 Γ T p q) :
      OrFits col1 col2 (φ ⁻¹' Γ) (T ∘ φ) (p ∘ Prod.map α γ) (q ∘ Prod.map β δ) := fun y hy => h (φ y) hy
  refine ⟨fun ⟨f, g, h⟩ => ⟨_, _, hA h⟩, fun ⟨p, q, h⟩ => ⟨_, _, hO h⟩, fun S hS => ?_⟩
  refine decides_iff.2 fun f g p q hf hp => ?_
  obtain ⟨s, hs, e⟩ := decides_iff.1 hS _ _ _ _ (hA hf) (hO hp)
  exact ⟨φ s, ⟨s, hs, rfl⟩, e⟩

namespace Examples

namespace Threshold

open ThreeCoords RelativeSplit.NonVacuity

instance : DecidablePred (· ∈ Γm) := fun x => inferInstanceAs (Decidable (x.2.1 = true → x.1 = true))

theorem rival : AndRoot Prod.fst Prod.snd Γm Qm ∧ OrRoot v2 v13 Γm Qm :=
  ⟨⟨id, fun x => x.1 || x.2, fun _ _ => rfl⟩, id, fun x => x.1 && x.2, by unfold OrFits; decide⟩

theorem holes_forced : ∀ x ∉ Γm, (∀ f g, AndFits Prod.fst Prod.snd Γm Qm f g → (f x.1 && g x.2) = false) ∧
    ∀ p q, OrFits v2 v13 Γm Qm p q → (p (v2 x) || q (v13 x)) = true := by
  unfold AndFits OrFits
  decide +kernel

end Threshold

namespace SixBits

open Square

/-- Six bits in cells of sizes 2, 2, 1, 1. -/
abbrev Row := (Bool × Bool) × (Bool × Bool) × Bool × Bool

def bit (x : Row) : Fin 6 → Bool := ![x.1.1, x.1.2, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2]

def passes : List Row := [((false, true), (true, true), true, false), ((true, false), (true, false), false, true),
  ((true, false), (true, true), true, false), ((true, true), (false, true), false, true),
  ((true, true), (true, false), false, true)]

def fails : List Row := [((false, false), (true, true), true, false), ((true, false), (true, false), false, false),
  ((true, false), (true, true), false, false), ((true, true), (false, false), false, true)]

theorem flips : ∀ i, ∃ y ∈ passes, ∃ n ∈ fails, ∀ j, j ≠ i → bit y j = bit n j := by decide +kernel

theorem no_single_decides : AndRoot row1 row2 {x | x ∈ passes ++ fails} (· ∈ passes) ∧
    OrRoot col1 col2 {x | x ∈ passes ++ fails} (· ∈ passes) ∧
    ∀ x, ¬ Decides row1 row2 col1 col2 {x | x ∈ passes ++ fails} (· ∈ passes) {x} :=
  Unforced.not_decides (by decide +kernel)

theorem pair_decides : Decides row1 row2 col1 col2 {x | x ∈ passes ++ fails} (· ∈ passes)
    {((false, false), (true, false), false, true), ((false, false), (true, false), true, false)} := by
  rw [decides_iff]
  intro f g p q hf hp
  by_contra! h
  have h1 := h _ (.inl rfl)
  have h2 := h _ (.inr rfl)
  simp only [AndFits, OrFits, passes, fails, Set.mem_setOf_eq, List.cons_append, List.nil_append,
    List.forall_mem_cons, row1, row2, col1, col2] at hf hp h1 h2
  simp at hf hp
  grind

/-- The last bit is replaced by the disjunction of `m + 1` bits. -/
def merge (m : ℕ) : (Bool × Bool) × (Bool × Bool) × Bool × (Fin (m + 1) → Bool) → Row :=
  Prod.map id (Prod.map id (Prod.map id fun v => decide (∃ k, v k = true)))

theorem more_bits (m : ℕ) : let Γ := merge m ⁻¹' {x | x ∈ passes ++ fails}
    let T : _ → Bool := (fun x => decide (x ∈ passes)) ∘ merge m
    AndRoot row1 row2 Γ T ∧ OrRoot col1 col2 Γ T ∧
      (∀ i : Fin 5 ⊕ Fin (m + 1), ∃ y n, merge m y ∈ passes ∧ merge m n ∈ fails ∧ ∀ j, j ≠ i →
        Sum.elim (fun k : Fin 5 => bit (merge m y) k.castSucc) y.2.2.2 j =
          Sum.elim (fun k : Fin 5 => bit (merge m n) k.castSucc) n.2.2.2 j) ∧
      ∀ x, ¬ Decides row1 row2 col1 col2 Γ T {x} := by
  intro Γ T
  obtain ⟨hA, hO, hD⟩ := no_single_decides
  obtain ⟨h1, h2, h3⟩ := rows_pull_back id id id (fun v : Fin (m + 1) → Bool => decide (∃ k, v k = true))
    (Γ := {x | x ∈ passes ++ fails}) (T := (· ∈ passes))
  refine ⟨h1 hA, h2 hO, fun i => ?_, fun x h => hD (merge m x) (Set.image_singleton ▸ h3 _ h)⟩
  let L (k : Fin (m + 1)) (x : Row) := (x.1, x.2.1, x.2.2.1, fun l => decide (l = k) && x.2.2.2)
  have hL (k x) : merge m (L k x) = x := by simp [merge, L]
  rcases i with i | k
  · obtain ⟨y, hy, n, hn, e⟩ := flips i.castSucc
    refine ⟨L 0 y, L 0 n, by rwa [hL], by rwa [hL], ?_⟩
    rintro (j | j) hj
    · simpa only [Sum.elim_inl, hL] using e _ fun h => hj (congrArg _ (Fin.castSucc_injective _ h))
    · have : y.2.2.2 = n.2.2.2 := e 5 (Fin.castSucc_lt_last i).ne'
      simp [L, this]
  · obtain ⟨y, hy, n, hn, e⟩ := flips 5
    refine ⟨L k y, L k n, by rwa [hL], by rwa [hL], ?_⟩
    rintro (j | j) hj
    · simpa only [Sum.elim_inl, hL] using e _ (Fin.castSucc_lt_last j).ne
    · have : j ≠ k := fun h => hj (h ▸ rfl)
      simp [L, this]

end SixBits

namespace Sharpness

open Square

/-- Two bits code the number of ones among them. -/
def ones (x : Bool × Bool) : Fin 3 := if x.1 && x.2 then 2 else if x.1 || x.2 then 1 else 0

set_option synthInstance.maxSize 2000 in
theorem eight_bits : let φ := Prod.map ones (Prod.map ones (Prod.map ones ones))
    AndRoot row1 row2 (φ ⁻¹' Γ6) (T6 ∘ φ) ∧ OrRoot col1 col2 (φ ⁻¹' Γ6) (T6 ∘ φ) ∧
      (∀ i : Fin 8, ∃ y n, φ y ∈ Γ6 ∧ φ n ∈ Γ6 ∧ T6 (φ y) = true ∧ T6 (φ n) = false ∧
        let bit x := ![x.1.1, x.1.2, x.2.1.1, x.2.1.2, x.2.2.1.1, x.2.2.1.2, x.2.2.2.1, x.2.2.2.2]
        ∀ j, j ≠ i → bit y j = bit n j) ∧
      ∀ x y, ¬ Decides row1 row2 col1 col2 (φ ⁻¹' Γ6) (T6 ∘ φ) {x, y} := by
  intro φ
  obtain ⟨h1, h2, h3⟩ := rows_pull_back ones ones ones ones (Γ := Γ6) (T := T6)
  refine ⟨h1 rival.1, h2 rival.2, fun i => ?_, fun x y h => no_pair_decides _ _ (Set.image_pair .. ▸ h3 _ h)⟩
  let v (j : Fin 8) := decide (j = i) || decide (4 ≤ i.val)
  let w (j : Fin 8) := decide (j = i) || decide (i.val < 4)
  let a := decide (4 ≤ i.val)
  let b := decide (i.val < 4)
  refine ⟨((v 0, v 1), (v 2, v 3), (w 4, w 5), w 6, w 7), ((a, a), (a, a), (b, b), b, b), ?_⟩
  simp only [Γ6, Set.mem_insert_iff, Set.mem_singleton_iff, φ, v, w, a, b]
  clear * -
  revert i
  decide +kernel

end Sharpness

end Examples

end Cascade.Form.Splits.RivalRoots
